/-
P2LmainB41 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `main` leaf batch 41: 25 leaves (global indices 2454–2492), cells [14].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT14

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2LmainB41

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

namespace L2454
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨110, by decide⟩
  hi := CT755Cell14.leafHi ⟨110, by decide⟩
  cq := ![⟨(104608253 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(81729821757321 : Int), 999999999999⟩, ⟨(40864910878661 : Int), 499999999999⟩⟩, ⟨⟨(4206078989503 : Int), 62499999999⟩, ⟨(93971303117957 : Int), 999999999999⟩⟩), (⟨⟨(41396010806529 : Int), 499999999999⟩, ⟨(82792021613059 : Int), 999999999999⟩⟩, ⟨⟨(66678400291771 : Int), 999999999999⟩, ⟨(96244629045389 : Int), 999999999999⟩⟩), (⟨⟨(49164545865581 : Int), 499999999999⟩, ⟨(98329091731163 : Int), 999999999999⟩⟩, ⟨⟨(3229271872411 : Int), 39999999999⟩, ⟨(113223661595689 : Int), 999999999999⟩⟩),
    (⟨⟨(2045563521379 : Int), 999999999999⟩, ⟨(102278176069 : Int), 49999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12434826588659 : Int), 999999999999⟩, ⟨(621741329433 : Int), 49999999999⟩⟩, ⟨⟨(717960102623 : Int), 62499999999⟩, ⟨(13315042136121 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨110, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2454
namespace L2455
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨111, by decide⟩
  hi := CT755Cell14.leafHi ⟨111, by decide⟩
  cq := ![⟨(113824759 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(90504166325659 : Int), 999999999999⟩, ⟨(4525208316283 : Int), 49999999999⟩⟩, ⟨⟨(38295705147967 : Int), 499999999999⟩, ⟨(51273199903763 : Int), 499999999999⟩⟩), (⟨⟨(10986291694671 : Int), 124999999999⟩, ⟨(87890333557369 : Int), 999999999999⟩⟩, ⟨⟨(72639462373817 : Int), 999999999999⟩, ⟨(10086094373787 : Int), 99999999999⟩⟩), (⟨⟨(104384172559953 : Int), 999999999999⟩, ⟨(52192086279977 : Int), 499999999999⟩⟩, ⟨⟨(17565355002171 : Int), 199999999999⟩, ⟨(23730628776537 : Int), 199999999999⟩⟩),
    (⟨⟨(2133773736833 : Int), 999999999999⟩, ⟨(1066886868417 : Int), 499999999999⟩⟩, ⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12434826588659 : Int), 999999999999⟩, ⟨(621741329433 : Int), 49999999999⟩⟩, ⟨⟨(717960102623 : Int), 62499999999⟩, ⟨(13315042136121 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨111, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2455
namespace L2456
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨112, by decide⟩
  hi := CT755Cell14.leafHi ⟨112, by decide⟩
  cq := ![⟨(104608253 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(20225073612377 : Int), 249999999999⟩, ⟨(80900294449509 : Int), 999999999999⟩⟩, ⟨⟨(65870689948669 : Int), 999999999999⟩, ⟨(1461649015383 : Int), 15624999999⟩⟩), (⟨⟨(81951713371581 : Int), 999999999999⟩, ⟨(40975856685791 : Int), 499999999999⟩⟩, ⟨⟨(2608841176459 : Int), 39999999999⟩, ⟨(95803882862769 : Int), 999999999999⟩⟩), (⟨⟨(19466217600777 : Int), 199999999999⟩, ⟨(48665544001943 : Int), 499999999999⟩⟩, ⟨⟨(79011248393991 : Int), 999999999999⟩, ⟨(112711596613939 : Int), 999999999999⟩⟩),
    (⟨⟨(2045563521379 : Int), 999999999999⟩, ⟨(102278176069 : Int), 49999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12434826588659 : Int), 999999999999⟩, ⟨(621741329433 : Int), 49999999999⟩⟩, ⟨⟨(717960102623 : Int), 62499999999⟩, ⟨(13315042136121 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨112, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2456
namespace L2457
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨113, by decide⟩
  hi := CT755Cell14.leafHi ⟨113, by decide⟩
  cq := ![⟨(113824759 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(22465598679703 : Int), 249999999999⟩, ⟨(89862394718813 : Int), 999999999999⟩⟩, ⟨⟨(4715929909739 : Int), 62499999999⟩, ⟨(102259773475817 : Int), 999999999999⟩⟩), (⟨⟨(43633548414119 : Int), 499999999999⟩, ⟨(87267096828239 : Int), 999999999999⟩⟩, ⟨⟨(35762390040221 : Int), 499999999999⟩, ⟨(12571854857741 : Int), 124999999999⟩⟩), (⟨⟨(103643976822311 : Int), 999999999999⟩, ⟨(12955497102789 : Int), 124999999999⟩⟩, ⟨⟨(2703442148989 : Int), 31249999999⟩, ⟨(59161097909199 : Int), 499999999999⟩⟩),
    (⟨⟨(2133773736833 : Int), 999999999999⟩, ⟨(1066886868417 : Int), 499999999999⟩⟩, ⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12434826588659 : Int), 999999999999⟩, ⟨(621741329433 : Int), 49999999999⟩⟩, ⟨⟨(717960102623 : Int), 62499999999⟩, ⟨(13315042136121 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨113, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2457
namespace L2458
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨114, by decide⟩
  hi := CT755Cell14.leafHi ⟨114, by decide⟩
  cq := ![⟨(104608253 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(40813171381803 : Int), 499999999999⟩, ⟨(81626342763607 : Int), 999999999999⟩⟩, ⟨⟨(33359323333159 : Int), 499999999999⟩, ⟨(11775465657551 : Int), 124999999999⟩⟩), (⟨⟨(16537439551369 : Int), 199999999999⟩, ⟨(41343598878423 : Int), 499999999999⟩⟩, ⟨⟨(66070491585953 : Int), 999999999999⟩, ⟨(12060417882057 : Int), 124999999999⟩⟩), (⟨⟨(98204596225769 : Int), 999999999999⟩, ⟨(9820459622577 : Int), 99999999999⟩⟩, ⟨⟨(80026701113249 : Int), 999999999999⟩, ⟨(113507764265991 : Int), 999999999999⟩⟩),
    (⟨⟨(2045563521379 : Int), 999999999999⟩, ⟨(102278176069 : Int), 49999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1203326977207 : Int), 99999999999⟩, ⟨(12033269772071 : Int), 999999999999⟩⟩, ⟨⟨(2198512940833 : Int), 199999999999⟩, ⟨(6495434628253 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨114, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2458
namespace L2459
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨115, by decide⟩
  hi := CT755Cell14.leafHi ⟨115, by decide⟩
  cq := ![⟨(113824759 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(45228090279891 : Int), 499999999999⟩, ⟨(90456180559783 : Int), 999999999999⟩⟩, ⟨⟨(19031161336001 : Int), 249999999999⟩, ⟨(102808946955883 : Int), 999999999999⟩⟩), (⟨⟨(4392186682941 : Int), 49999999999⟩, ⟨(87843733658821 : Int), 999999999999⟩⟩, ⟨⟨(18041509314473 : Int), 249999999999⟩, ⟨(2527981674273 : Int), 24999999999⟩⟩), (⟨⟨(104328827544701 : Int), 999999999999⟩, ⟨(52164413772351 : Int), 499999999999⟩⟩, ⟨⟨(17455679574501 : Int), 199999999999⟩, ⟨(118960034375049 : Int), 999999999999⟩⟩),
    (⟨⟨(2133773736833 : Int), 999999999999⟩, ⟨(1066886868417 : Int), 499999999999⟩⟩, ⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1203326977207 : Int), 99999999999⟩, ⟨(12033269772071 : Int), 999999999999⟩⟩, ⟨⟨(2198512940833 : Int), 199999999999⟩, ⟨(6495434628253 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨115, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2459
namespace L2460
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨116, by decide⟩
  hi := CT755Cell14.leafHi ⟨116, by decide⟩
  cq := ![⟨(104608253 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(4037984247937 : Int), 49999999999⟩, ⟨(80759684958741 : Int), 999999999999⟩⟩, ⟨⟨(65220970299033 : Int), 999999999999⟩, ⟨(93757551495987 : Int), 999999999999⟩⟩), (⟨⟨(10226159556577 : Int), 124999999999⟩, ⟨(81809276452617 : Int), 999999999999⟩⟩, ⟨⟨(64538951065021 : Int), 999999999999⟩, ⟨(96022076747111 : Int), 999999999999⟩⟩), (⟨⟨(19432384164661 : Int), 199999999999⟩, ⟨(48580960411653 : Int), 499999999999⟩⟩, ⟨⟨(78220327859689 : Int), 999999999999⟩, ⟨(112971049502389 : Int), 999999999999⟩⟩),
    (⟨⟨(2045563521379 : Int), 999999999999⟩, ⟨(102278176069 : Int), 49999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1203326977207 : Int), 99999999999⟩, ⟨(12033269772071 : Int), 999999999999⟩⟩, ⟨⟨(2198512940833 : Int), 199999999999⟩, ⟨(6495434628253 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨116, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2460
namespace L2461
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨117, by decide⟩
  hi := CT755Cell14.leafHi ⟨117, by decide⟩
  cq := ![⟨(113824759 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(4489224927973 : Int), 49999999999⟩, ⟨(89784498559461 : Int), 999999999999⟩⟩, ⟨⟨(74905168005111 : Int), 999999999999⟩, ⟨(20505343858881 : Int), 199999999999⟩⟩), (⟨⟨(87191450372321 : Int), 999999999999⟩, ⟨(43595725186161 : Int), 499999999999⟩⟩, ⟨⟨(14193701268411 : Int), 199999999999⟩, ⟨(50418670013289 : Int), 499999999999⟩⟩), (⟨⟨(12944266782587 : Int), 124999999999⟩, ⟨(103554134260697 : Int), 999999999999⟩⟩, ⟨⟨(10733203778819 : Int), 124999999999⟩, ⟨(59316968461973 : Int), 499999999999⟩⟩),
    (⟨⟨(2133773736833 : Int), 999999999999⟩, ⟨(1066886868417 : Int), 499999999999⟩⟩, ⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1203326977207 : Int), 99999999999⟩, ⟨(12033269772071 : Int), 999999999999⟩⟩, ⟨⟨(2198512940833 : Int), 199999999999⟩, ⟨(6495434628253 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨117, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2461
namespace L2463
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨119, by decide⟩
  hi := CT755Cell14.leafHi ⟨119, by decide⟩
  cq := ![⟨(54608253 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(46165726286497 : Int), 499999999999⟩, ⟨(18466290514599 : Int), 199999999999⟩⟩, ⟨⟨(35780805017321 : Int), 499999999999⟩, ⟨(27305139440369 : Int), 249999999999⟩⟩), (⟨⟨(97599531150023 : Int), 999999999999⟩, ⟨(12199941393753 : Int), 124999999999⟩⟩, ⟨⟨(77471247417859 : Int), 999999999999⟩, ⟨(114234595394433 : Int), 999999999999⟩⟩), (⟨⟨(54357563696617 : Int), 499999999999⟩, ⟨(21743025478647 : Int), 199999999999⟩⟩, ⟨⟨(21835639866849 : Int), 249999999999⟩, ⟨(126527606291823 : Int), 999999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6576373011001 : Int), 499999999999⟩, ⟨(13152746022003 : Int), 999999999999⟩⟩, ⟨⟨(6170897631667 : Int), 499999999999⟩, ⟨(6958260298317 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨119, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2463
namespace L2464
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨120, by decide⟩
  hi := CT755Cell14.leafHi ⟨120, by decide⟩
  cq := ![⟨(54608253 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(92482814279641 : Int), 999999999999⟩, ⟨(46241407139821 : Int), 499999999999⟩⟩, ⟨⟨(35695528748659 : Int), 499999999999⟩, ⟨(10958767623953 : Int), 99999999999⟩⟩), (⟨⟨(48879764487577 : Int), 499999999999⟩, ⟨(19551905795031 : Int), 199999999999⟩⟩, ⟨⟨(9661349775977 : Int), 124999999999⟩, ⟨(57314883589009 : Int), 499999999999⟩⟩), (⟨⟨(108893347347129 : Int), 999999999999⟩, ⟨(10889334734713 : Int), 99999999999⟩⟩, ⟨⟨(1089343539693 : Int), 12499999999⟩, ⟨(31741965882243 : Int), 249999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12791273990599 : Int), 999999999999⟩, ⟨(63956369953 : Int), 4999999999⟩⟩, ⟨⟨(11904277631443 : Int), 999999999999⟩, ⟨(340515743651 : Int), 24999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨120, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2464
namespace L2466
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨122, by decide⟩
  hi := CT755Cell14.leafHi ⟨122, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(96809537794397 : Int), 999999999999⟩, ⟨(48404768897199 : Int), 499999999999⟩⟩, ⟨⟨(75396531725407 : Int), 999999999999⟩, ⟨(114278327865389 : Int), 999999999999⟩⟩), (⟨⟨(88776796023319 : Int), 999999999999⟩, ⟨(2219419900583 : Int), 24999999999⟩⟩, ⟨⟨(69266252282057 : Int), 999999999999⟩, ⟨(104713061836289 : Int), 999999999999⟩⟩), (⟨⟨(100191879365869 : Int), 999999999999⟩, ⟨(10019187936587 : Int), 99999999999⟩⟩, ⟨⟨(79430228275759 : Int), 999999999999⟩, ⟨(117335690298351 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5909041521937 : Int), 499999999999⟩, ⟨(94544664351 : Int), 7999999999⟩⟩, ⟨⟨(85718860157 : Int), 7999999999⟩, ⟨(801673060109 : Int), 62499999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨122, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2466
namespace L2467
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨123, by decide⟩
  hi := CT755Cell14.leafHi ⟨123, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(24184190030171 : Int), 249999999999⟩, ⟨(19347352024137 : Int), 199999999999⟩⟩, ⟨⟨(75763056201681 : Int), 999999999999⟩, ⟨(7119504687903 : Int), 62499999999⟩⟩), (⟨⟨(8871005705481 : Int), 99999999999⟩, ⟨(88710057054811 : Int), 999999999999⟩⟩, ⟨⟨(34794551131561 : Int), 499999999999⟩, ⟨(104385369145049 : Int), 999999999999⟩⟩), (⟨⟨(1251456987229 : Int), 12499999999⟩, ⟨(100116558978321 : Int), 999999999999⟩⟩, ⟨⟨(39904158993101 : Int), 499999999999⟩, ⟨(58474958622329 : Int), 499999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5678660412973 : Int), 499999999999⟩, ⟨(11357320825947 : Int), 999999999999⟩⟩, ⟨⟨(10137284265781 : Int), 999999999999⟩, ⟨(6229224277583 : Int), 499999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2271966282827 : Int), 199999999999⟩, ⟨(1419978926767 : Int), 124999999999⟩⟩, ⟨⟨(10011106718073 : Int), 999999999999⟩, ⟨(6282302161519 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨123, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2467
namespace L2468
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨124, by decide⟩
  hi := CT755Cell14.leafHi ⟨124, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(96304491986821 : Int), 999999999999⟩, ⟨(48152245993411 : Int), 499999999999⟩⟩, ⟨⟨(37313402494893 : Int), 499999999999⟩, ⟨(113929584966751 : Int), 999999999999⟩⟩), (⟨⟨(88313656237063 : Int), 999999999999⟩, ⟨(11039207029633 : Int), 124999999999⟩⟩, ⟨⟨(68542118558289 : Int), 999999999999⟩, ⟨(52202925539327 : Int), 499999999999⟩⟩), (⟨⟨(24917297054003 : Int), 249999999999⟩, ⟨(99669188216013 : Int), 999999999999⟩⟩, ⟨⟨(39313887180879 : Int), 499999999999⟩, ⟨(116985329243433 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5678660412973 : Int), 499999999999⟩, ⟨(11357320825947 : Int), 999999999999⟩⟩, ⟨⟨(10137284265781 : Int), 999999999999⟩, ⟨(6229224277583 : Int), 499999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1085543291429 : Int), 99999999999⟩, ⟨(10855432914291 : Int), 999999999999⟩⟩, ⟨⟨(146152275141 : Int), 15624999999⟩, ⟨(12173261296587 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨124, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2468
namespace L2469
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨125, by decide⟩
  hi := CT755Cell14.leafHi ⟨125, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(102974195202147 : Int), 999999999999⟩, ⟨(25743548800537 : Int), 249999999999⟩⟩, ⟨⟨(82209909565241 : Int), 999999999999⟩, ⟨(30050894874711 : Int), 249999999999⟩⟩), (⟨⟨(94429942869281 : Int), 999999999999⟩, ⟨(47214971434641 : Int), 499999999999⟩⟩, ⟨⟨(9444442895951 : Int), 124999999999⟩, ⟨(13764417507903 : Int), 124999999999⟩⟩), (⟨⟨(11215103017967 : Int), 99999999999⟩, ⟨(112151030179671 : Int), 999999999999⟩⟩, ⟨⟨(9152343993329 : Int), 99999999999⟩, ⟨(32383606079601 : Int), 249999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(3060490892677 : Int), 249999999999⟩, ⟨(12241963570709 : Int), 999999999999⟩⟩, ⟨⟨(10991026714867 : Int), 999999999999⟩, ⟨(13376422387403 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨125, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2469
namespace L2470
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨126, by decide⟩
  hi := CT755Cell14.leafHi ⟨126, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(25927297616493 : Int), 249999999999⟩, ⟨(103709190465973 : Int), 999999999999⟩⟩, ⟨⟨(4151975915691 : Int), 49999999999⟩, ⟨(120895123029937 : Int), 999999999999⟩⟩), (⟨⟨(101402779028739 : Int), 999999999999⟩, ⟨(5070138951437 : Int), 49999999999⟩⟩, ⟨⟨(82030619686371 : Int), 999999999999⟩, ⟨(23525326457563 : Int), 199999999999⟩⟩), (⟨⟨(3354143525341 : Int), 31249999999⟩, ⟨(107332592810913 : Int), 999999999999⟩⟩, ⟨⟨(17486538354723 : Int), 199999999999⟩, ⟨(124081003252901 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(12403489433247 : Int), 999999999999⟩, ⟨(387609044789 : Int), 31249999999⟩⟩, ⟨⟨(11158542112409 : Int), 999999999999⟩, ⟨(1691800253091 : Int), 124999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨126, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2470
namespace L2471
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨127, by decide⟩
  hi := CT755Cell14.leafHi ⟨127, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(21997432350647 : Int), 199999999999⟩, ⟨(27496790438309 : Int), 249999999999⟩⟩, ⟨⟨(90104194829713 : Int), 999999999999⟩, ⟨(12678953259301 : Int), 99999999999⟩⟩), (⟨⟨(42008255131 : Int), 390624999⟩, ⟨(107541133135361 : Int), 999999999999⟩⟩, ⟨⟨(3559622702699 : Int), 39999999999⟩, ⟨(15416544236273 : Int), 124999999999⟩⟩), (⟨⟨(119788976966009 : Int), 999999999999⟩, ⟨(11978897696601 : Int), 99999999999⟩⟩, ⟨⟨(20043846795711 : Int), 199999999999⟩, ⟨(27316590670051 : Int), 199999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2595836160691 : Int), 199999999999⟩, ⟨(101399850027 : Int), 7812499999⟩⟩, ⟨⟨(1190285744677 : Int), 99999999999⟩, ⟨(1397283984233 : Int), 99999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨127, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2471
namespace L2473
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨129, by decide⟩
  hi := CT755Cell14.leafHi ⟨129, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3189988019809 : Int), 31249999999⟩, ⟨(102079616633889 : Int), 999999999999⟩⟩, ⟨⟨(80429158728501 : Int), 999999999999⟩, ⟨(119881802999743 : Int), 999999999999⟩⟩), (⟨⟨(93609591683949 : Int), 999999999999⟩, ⟨(1872191833679 : Int), 19999999999⟩⟩, ⟨⟨(1478178855897 : Int), 19999999999⟩, ⟨(27457899006273 : Int), 249999999999⟩⟩), (⟨⟨(111176728726671 : Int), 999999999999⟩, ⟨(6948545545417 : Int), 62499999999⟩⟩, ⟨⟨(17922876532791 : Int), 199999999999⟩, ⟨(129188979562833 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(3060490892677 : Int), 249999999999⟩, ⟨(12241963570709 : Int), 999999999999⟩⟩, ⟨⟨(10991026714867 : Int), 999999999999⟩, ⟨(13376422387403 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨129, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2473
namespace L2475
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨131, by decide⟩
  hi := CT755Cell14.leafHi ⟨131, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(109038858657337 : Int), 999999999999⟩, ⟨(54519429328669 : Int), 499999999999⟩⟩, ⟨⟨(44176551332313 : Int), 499999999999⟩, ⟨(12638304729719 : Int), 99999999999⟩⟩), (⟨⟨(106613919560039 : Int), 999999999999⟩, ⟨(2665347989001 : Int), 24999999999⟩⟩, ⟨⟨(87272590264557 : Int), 999999999999⟩, ⟨(61474691289229 : Int), 499999999999⟩⟩), (⟨⟨(29689040793253 : Int), 249999999999⟩, ⟨(118756163173013 : Int), 999999999999⟩⟩, ⟨⟨(49168879789673 : Int), 499999999999⟩, ⟨(13614601582149 : Int), 99999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2595836160691 : Int), 199999999999⟩, ⟨(101399850027 : Int), 7812499999⟩⟩, ⟨⟨(1190285744677 : Int), 99999999999⟩, ⟨(1397283984233 : Int), 99999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨131, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2475
namespace L2478
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨134, by decide⟩
  hi := CT755Cell14.leafHi ⟨134, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3142321764569 : Int), 31249999999⟩, ⟨(100554296466209 : Int), 999999999999⟩⟩, ⟨⟨(20073855586749 : Int), 249999999999⟩, ⟨(58683426590789 : Int), 499999999999⟩⟩), (⟨⟨(104067472800653 : Int), 999999999999⟩, ⟨(52033736400327 : Int), 499999999999⟩⟩, ⟨⟨(16894953843393 : Int), 199999999999⟩, ⟨(941530760567 : Int), 7812499999⟩⟩), (⟨⟨(98318047408719 : Int), 999999999999⟩, ⟨(1228975592609 : Int), 12499999999⟩⟩, ⟨⟨(19840378689429 : Int), 249999999999⟩, ⟨(57084645194411 : Int), 499999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(13238219572431 : Int), 999999999999⟩, ⟨(827388723277 : Int), 62499999999⟩⟩, ⟨⟨(12451711376713 : Int), 999999999999⟩, ⟨(559222029161 : Int), 39999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(13334536767939 : Int), 999999999999⟩, ⟨(666726838397 : Int), 49999999999⟩⟩, ⟨⟨(1535174303339 : Int), 124999999999⟩, ⟨(223599751277 : Int), 15624999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨134, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2478
namespace L2479
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨135, by decide⟩
  hi := CT755Cell14.leafHi ⟨135, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(12628864349781 : Int), 124999999999⟩, ⟨(101030914798249 : Int), 999999999999⟩⟩, ⟨⟨(40308495021417 : Int), 499999999999⟩, ⟨(117963521507183 : Int), 999999999999⟩⟩), (⟨⟨(20912148654583 : Int), 199999999999⟩, ⟨(26140185818229 : Int), 249999999999⟩⟩, ⟨⟨(84818866503793 : Int), 999999999999⟩, ⟨(121126619504471 : Int), 999999999999⟩⟩), (⟨⟨(98784066121117 : Int), 999999999999⟩, ⟨(49392033060559 : Int), 499999999999⟩⟩, ⟨⟨(39834896606997 : Int), 499999999999⟩, ⟨(57378801591011 : Int), 499999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(647320333807 : Int), 49999999999⟩, ⟨(12946406676141 : Int), 999999999999⟩⟩, ⟨⟨(12087449555203 : Int), 999999999999⟩, ⟨(2750363284357 : Int), 199999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(13334536767939 : Int), 999999999999⟩, ⟨(666726838397 : Int), 49999999999⟩⟩, ⟨⟨(1535174303339 : Int), 124999999999⟩, ⟨(223599751277 : Int), 15624999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨135, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2479
namespace L2481
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨137, by decide⟩
  hi := CT755Cell14.leafHi ⟨137, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(20794406327421 : Int), 199999999999⟩, ⟨(51986015818553 : Int), 499999999999⟩⟩, ⟨⟨(20845608577953 : Int), 249999999999⟩, ⟨(15138803811383 : Int), 124999999999⟩⟩), (⟨⟨(113237791614529 : Int), 999999999999⟩, ⟨(11323779161453 : Int), 99999999999⟩⟩, ⟨⟨(92681286849183 : Int), 999999999999⟩, ⟨(26119551272907 : Int), 199999999999⟩⟩), (⟨⟨(794216990761 : Int), 7812499999⟩, ⟨(101659774817409 : Int), 999999999999⟩⟩, ⟨⟨(20600967366609 : Int), 249999999999⟩, ⟨(4712370431757 : Int), 39999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(685690524079 : Int), 49999999999⟩, ⟨(13713810481581 : Int), 999999999999⟩⟩, ⟨⟨(3258199981251 : Int), 249999999999⟩, ⟨(897660418211 : Int), 62499999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(13812867763703 : Int), 999999999999⟩, ⟨(1726608470463 : Int), 124999999999⟩⟩, ⟨⟨(1611795499261 : Int), 124999999999⟩, ⟨(14673990898971 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨137, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2481
namespace L2482
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨138, by decide⟩
  hi := CT755Cell14.leafHi ⟨138, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3272477155799 : Int), 31249999999⟩, ⟨(104719268985569 : Int), 999999999999⟩⟩, ⟨⟨(84029267539771 : Int), 999999999999⟩, ⟨(4877922966259 : Int), 39999999999⟩⟩), (⟨⟨(57025810560297 : Int), 499999999999⟩, ⟨(22810324224119 : Int), 199999999999⟩⟩, ⟨⟨(93409693925853 : Int), 999999999999⟩, ⟨(131492104862421 : Int), 999999999999⟩⟩), (⟨⟨(102390394190559 : Int), 999999999999⟩, ⟨(639939963691 : Int), 6249999999⟩⟩, ⟨⟨(41515625195429 : Int), 499999999999⟩, ⟨(23726269916299 : Int), 199999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(6729512682827 : Int), 499999999999⟩, ⟨(2691805073131 : Int), 199999999999⟩⟩, ⟨⟨(12716154803043 : Int), 999999999999⟩, ⟨(442593270771 : Int), 31249999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(13812867763703 : Int), 999999999999⟩, ⟨(1726608470463 : Int), 124999999999⟩⟩, ⟨⟨(1611795499261 : Int), 124999999999⟩, ⟨(14673990898971 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨138, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2482
namespace L2486
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨142, by decide⟩
  hi := CT755Cell14.leafHi ⟨142, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(2538914381001 : Int), 24999999999⟩, ⟨(101556575240041 : Int), 999999999999⟩⟩, ⟨⟨(80251324784319 : Int), 999999999999⟩, ⟨(3722188643813 : Int), 31249999999⟩⟩), (⟨⟨(52552384646597 : Int), 499999999999⟩, ⟨(21020953858639 : Int), 199999999999⟩⟩, ⟨⟨(84499168995311 : Int), 999999999999⟩, ⟨(61143101604869 : Int), 499999999999⟩⟩), (⟨⟨(99298036285031 : Int), 999999999999⟩, ⟨(12412254535629 : Int), 124999999999⟩⟩, ⟨⟨(15873195715893 : Int), 199999999999⟩, ⟨(11585008184827 : Int), 99999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(13098983809967 : Int), 999999999999⟩, ⟨(818686488123 : Int), 62499999999⟩⟩, ⟨⟨(12086050894367 : Int), 999999999999⟩, ⟨(14039021600039 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(6334791514451 : Int), 499999999999⟩, ⟨(12669583028903 : Int), 999999999999⟩⟩, ⟨⟨(5692196514469 : Int), 499999999999⟩, ⟨(3458976217893 : Int), 249999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨142, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2486
namespace L2488
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨144, by decide⟩
  hi := CT755Cell14.leafHi ⟨144, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(21126465681201 : Int), 199999999999⟩, ⟨(52816164203003 : Int), 499999999999⟩⟩, ⟨⟨(20992987962433 : Int), 249999999999⟩, ⟨(12355196846467 : Int), 99999999999⟩⟩), (⟨⟨(28761512599721 : Int), 249999999999⟩, ⟨(23009210079777 : Int), 199999999999⟩⟩, ⟨⟨(93459102766859 : Int), 999999999999⟩, ⟨(133178765329833 : Int), 999999999999⟩⟩), (⟨⟨(103283147882249 : Int), 999999999999⟩, ⟨(413132591529 : Int), 3999999999⟩⟩, ⟨⟨(83031777282207 : Int), 999999999999⟩, ⟨(24033760616509 : Int), 199999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(6796330003701 : Int), 499999999999⟩, ⟨(13592660007403 : Int), 999999999999⟩⟩, ⟨⟨(12714825301459 : Int), 999999999999⟩, ⟨(14417143604303 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(13222554786497 : Int), 999999999999⟩, ⟨(6611277393249 : Int), 499999999999⟩⟩, ⟨⟨(12105298678773 : Int), 999999999999⟩, ⟨(3563124103767 : Int), 249999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨144, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2488
namespace L2492
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨148, by decide⟩
  hi := CT755Cell14.leafHi ⟨148, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(20289273257443 : Int), 199999999999⟩, ⟨(6340397892951 : Int), 62499999999⟩⟩, ⟨⟨(128350352781 : Int), 1599999999⟩, ⟨(11894388273293 : Int), 99999999999⟩⟩), (⟨⟨(5249535492433 : Int), 49999999999⟩, ⟨(104990709848661 : Int), 999999999999⟩⟩, ⟨⟨(84436057078469 : Int), 999999999999⟩, ⟨(122133740522809 : Int), 999999999999⟩⟩), (⟨⟨(24797569573321 : Int), 249999999999⟩, ⟨(19838055658657 : Int), 199999999999⟩⟩, ⟨⟨(79289746183281 : Int), 999999999999⟩, ⟨(1808087217539 : Int), 15624999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(12403489433247 : Int), 999999999999⟩, ⟨(387609044789 : Int), 31249999999⟩⟩, ⟨⟨(11158542112409 : Int), 999999999999⟩, ⟨(1691800253091 : Int), 124999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(13334536767939 : Int), 999999999999⟩, ⟨(666726838397 : Int), 49999999999⟩⟩, ⟨⟨(1535174303339 : Int), 124999999999⟩, ⟨(223599751277 : Int), 15624999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨148, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2492
end

end P2LmainB41
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
