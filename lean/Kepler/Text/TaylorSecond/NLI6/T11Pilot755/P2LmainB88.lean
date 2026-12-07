/-
P2LmainB88 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `main` leaf batch 88: 25 leaves (global indices 4469–4533), cells [25].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT25

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2LmainB88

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

namespace L4469
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨149, by decide⟩
  hi := CT755Cell25.leafHi ⟨149, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(24347154557583 : Int), 249999999999⟩, ⟨(97388618230333 : Int), 999999999999⟩⟩, ⟨⟨(19139364012129 : Int), 249999999999⟩, ⟨(28622589248929 : Int), 249999999999⟩⟩), (⟨⟨(24347154557583 : Int), 249999999999⟩, ⟨(97388618230333 : Int), 999999999999⟩⟩, ⟨⟨(38244121157929 : Int), 499999999999⟩, ⟨(57268304298839 : Int), 499999999999⟩⟩), (⟨⟨(103083692627113 : Int), 999999999999⟩, ⟨(51541846313557 : Int), 499999999999⟩⟩, ⟨⟨(81480871032799 : Int), 999999999999⟩, ⟨(60442871844037 : Int), 499999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(11718447017259 : Int), 999999999999⟩, ⟨(585922350863 : Int), 49999999999⟩⟩, ⟨⟨(5289753962031 : Int), 499999999999⟩, ⟨(12756097094227 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2283065257009 : Int), 249999999999⟩, ⟨(9132261028037 : Int), 999999999999⟩⟩, ⟨⟨(6602755127079 : Int), 999999999999⟩, ⟨(138744373591 : Int), 12499999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(50902867243 : Int), 4999999999⟩, ⟨(10180573448601 : Int), 999999999999⟩⟩, ⟨⟨(8164870658413 : Int), 999999999999⟩, ⟨(1482307315767 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨149, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4469
namespace L4470
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨150, by decide⟩
  hi := CT755Cell25.leafHi ⟨150, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(48655132724699 : Int), 499999999999⟩, ⟨(97310265449399 : Int), 999999999999⟩⟩, ⟨⟨(76908227258449 : Int), 999999999999⟩, ⟨(114121427013631 : Int), 999999999999⟩⟩), (⟨⟨(48655132724699 : Int), 499999999999⟩, ⟨(97310265449399 : Int), 999999999999⟩⟩, ⟨⟨(7688955586731 : Int), 99999999999⟩, ⟨(114134007737363 : Int), 999999999999⟩⟩), (⟨⟨(103000757946109 : Int), 999999999999⟩, ⟨(10300075794611 : Int), 99999999999⟩⟩, ⟨⟨(5115260012853 : Int), 62499999999⟩, ⟨(120498322457943 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(11170111096213 : Int), 999999999999⟩, ⟨(5585055548107 : Int), 499999999999⟩⟩, ⟨⟨(9903418676659 : Int), 999999999999⟩, ⟨(6153557148477 : Int), 499999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2283065257009 : Int), 249999999999⟩, ⟨(9132261028037 : Int), 999999999999⟩⟩, ⟨⟨(6602755127079 : Int), 999999999999⟩, ⟨(138744373591 : Int), 12499999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5267669350967 : Int), 499999999999⟩, ⟨(2107067740387 : Int), 199999999999⟩⟩, ⟨⟨(9110544073347 : Int), 999999999999⟩, ⟨(5894588828251 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨150, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4470
namespace L4471
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨151, by decide⟩
  hi := CT755Cell25.leafHi ⟨151, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(48341051126009 : Int), 499999999999⟩, ⟨(96682102252019 : Int), 999999999999⟩⟩, ⟨⟨(9458089029877 : Int), 124999999999⟩, ⟨(113884630716907 : Int), 999999999999⟩⟩), (⟨⟨(48341051126009 : Int), 499999999999⟩, ⟨(96682102252019 : Int), 999999999999⟩⟩, ⟨⟨(1890822972493 : Int), 24999999999⟩, ⟨(11390574774983 : Int), 99999999999⟩⟩), (⟨⟨(12791982641543 : Int), 124999999999⟩, ⟨(20467172226469 : Int), 199999999999⟩⟩, ⟨⟨(40262738120071 : Int), 499999999999⟩, ⟨(120253501502847 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(11170111096213 : Int), 999999999999⟩, ⟨(5585055548107 : Int), 499999999999⟩⟩, ⟨⟨(9903418676659 : Int), 999999999999⟩, ⟨(6153557148477 : Int), 499999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2283065257009 : Int), 249999999999⟩, ⟨(9132261028037 : Int), 999999999999⟩⟩, ⟨⟨(6602755127079 : Int), 999999999999⟩, ⟨(138744373591 : Int), 12499999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(9797343491199 : Int), 999999999999⟩, ⟨(3061669841 : Int), 312499999⟩⟩, ⟨⟨(1633388176729 : Int), 199999999999⟩, ⟨(11192718864161 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨151, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4471
namespace L4472
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨152, by decide⟩
  hi := CT755Cell25.leafHi ⟨152, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(51733040139451 : Int), 499999999999⟩, ⟨(103466080278903 : Int), 999999999999⟩⟩, ⟨⟨(83366140663601 : Int), 999999999999⟩, ⟨(60126005453999 : Int), 499999999999⟩⟩), (⟨⟨(51733040139451 : Int), 499999999999⟩, ⟨(103466080278903 : Int), 999999999999⟩⟩, ⟨⟨(83345691160083 : Int), 999999999999⟩, ⟨(60133092598021 : Int), 499999999999⟩⟩), (⟨⟨(115249816939277 : Int), 999999999999⟩, ⟨(57624908469639 : Int), 499999999999⟩⟩, ⟨⟨(46917390120179 : Int), 499999999999⟩, ⟨(133266929980087 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(151682365287 : Int), 12499999999⟩, ⟨(12134589222961 : Int), 999999999999⟩⟩, ⟨⟨(86451703559 : Int), 7999999999⟩, ⟨(13331049090039 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2283065257009 : Int), 249999999999⟩, ⟨(9132261028037 : Int), 999999999999⟩⟩, ⟨⟨(6602755127079 : Int), 999999999999⟩, ⟨(138744373591 : Int), 12499999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(5502903095651 : Int), 499999999999⟩, ⟨(11005806191303 : Int), 999999999999⟩⟩, ⟨⟨(9325859766749 : Int), 999999999999⟩, ⟨(1246129525579 : Int), 99999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨152, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4472
namespace L4484
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨164, by decide⟩
  hi := CT755Cell25.leafHi ⟨164, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(42507055740417 : Int), 499999999999⟩, ⟨(17002822296167 : Int), 199999999999⟩⟩, ⟨⟨(32930635505527 : Int), 499999999999⟩, ⟨(50291876288721 : Int), 499999999999⟩⟩), (⟨⟨(45322339230403 : Int), 499999999999⟩, ⟨(90644678460807 : Int), 999999999999⟩⟩, ⟨⟨(35427305722601 : Int), 499999999999⟩, ⟨(13353685998323 : Int), 124999999999⟩⟩), (⟨⟨(95945381940197 : Int), 999999999999⟩, ⟨(47972690970099 : Int), 499999999999⟩⟩, ⟨⟨(4717625926139 : Int), 62499999999⟩, ⟨(1127541487941 : Int), 9999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5267669350967 : Int), 499999999999⟩, ⟨(2107067740387 : Int), 199999999999⟩⟩, ⟨⟨(9110544073347 : Int), 999999999999⟩, ⟨(5894588828251 : Int), 499999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(9147172010133 : Int), 999999999999⟩, ⟨(4573586005067 : Int), 499999999999⟩⟩, ⟨⟨(452076936211 : Int), 62499999999⟩, ⟨(2144965092163 : Int), 199999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(10820489088409 : Int), 999999999999⟩, ⟨(1082048908841 : Int), 99999999999⟩⟩, ⟨⟨(4730049977589 : Int), 499999999999⟩, ⟨(2405597448143 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨164, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4484
namespace L4486
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨166, by decide⟩
  hi := CT755Cell25.leafHi ⟨166, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(80769778117061 : Int), 999999999999⟩, ⟨(40384889058531 : Int), 499999999999⟩⟩, ⟨⟨(66197988332649 : Int), 999999999999⟩, ⟨(93087810452653 : Int), 999999999999⟩⟩), (⟨⟨(87631310577109 : Int), 999999999999⟩, ⟨(8763131057711 : Int), 99999999999⟩⟩, ⟨⟨(17569457584819 : Int), 249999999999⟩, ⟨(102076048854409 : Int), 999999999999⟩⟩), (⟨⟨(18551159772443 : Int), 199999999999⟩, ⟨(11594474857777 : Int), 124999999999⟩⟩, ⟨⟨(37420372942141 : Int), 499999999999⟩, ⟨(21546358579231 : Int), 199999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5267669350967 : Int), 499999999999⟩, ⟨(2107067740387 : Int), 199999999999⟩⟩, ⟨⟨(9110544073347 : Int), 999999999999⟩, ⟨(5894588828251 : Int), 499999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8817953932637 : Int), 999999999999⟩, ⟨(4408976966319 : Int), 499999999999⟩⟩, ⟨⟨(7234399468177 : Int), 999999999999⟩, ⟨(10157563066557 : Int), 999999999999⟩⟩),
    (⟨⟨(254549233941 : Int), 124999999999⟩, ⟨(2036393871529 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(9915283656951 : Int), 999999999999⟩, ⟨(1239410457119 : Int), 124999999999⟩⟩, ⟨⟨(4330472074733 : Int), 499999999999⟩, ⟨(5513931139293 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨166, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4486
namespace L4487
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨167, by decide⟩
  hi := CT755Cell25.leafHi ⟨167, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(88024118932177 : Int), 999999999999⟩, ⟨(44012059466089 : Int), 499999999999⟩⟩, ⟨⟨(36933331828871 : Int), 499999999999⟩, ⟨(50100416733911 : Int), 499999999999⟩⟩), (⟨⟨(92288623372831 : Int), 999999999999⟩, ⟨(2884019480401 : Int), 31249999999⟩⟩, ⟨⟨(1514480445937 : Int), 19999999999⟩, ⟨(106302645570517 : Int), 999999999999⟩⟩), (⟨⟨(97685461172107 : Int), 999999999999⟩, ⟨(24421365293027 : Int), 249999999999⟩⟩, ⟨⟨(80607700319711 : Int), 999999999999⟩, ⟨(22438625000639 : Int), 199999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5267669350967 : Int), 499999999999⟩, ⟨(2107067740387 : Int), 199999999999⟩⟩, ⟨⟨(9110544073347 : Int), 999999999999⟩, ⟨(5894588828251 : Int), 499999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(9455821652707 : Int), 999999999999⟩, ⟨(2363955413177 : Int), 249999999999⟩⟩, ⟨⟨(2012645564863 : Int), 249999999999⟩, ⟨(10677698794189 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(10460123010719 : Int), 999999999999⟩, ⟨(65375768817 : Int), 6249999999⟩⟩, ⟨⟨(29131060581 : Int), 3124999999⟩, ⟨(2871517378539 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨167, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4487
namespace L4489
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨169, by decide⟩
  hi := CT755Cell25.leafHi ⟨169, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(91012383200083 : Int), 999999999999⟩, ⟨(22753095800021 : Int), 249999999999⟩⟩, ⟨⟨(448692372717 : Int), 6249999999⟩, ⟨(106829732523099 : Int), 999999999999⟩⟩), (⟨⟨(485201107641 : Int), 4999999999⟩, ⟨(97040221528201 : Int), 999999999999⟩⟩, ⟨⟨(38593968026903 : Int), 499999999999⟩, ⟨(3545963775603 : Int), 31249999999⟩⟩), (⟨⟨(108092118080871 : Int), 999999999999⟩, ⟨(13511514760109 : Int), 124999999999⟩⟩, ⟨⟨(86900553374849 : Int), 999999999999⟩, ⟨(12576210003639 : Int), 99999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(70743309919 : Int), 6249999999⟩, ⟨(11318929587041 : Int), 999999999999⟩⟩, ⟨⟨(5062686102349 : Int), 499999999999⟩, ⟨(6199055809337 : Int), 499999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(952980943097 : Int), 99999999999⟩, ⟨(9529809430971 : Int), 999999999999⟩⟩, ⟨⟨(72308934353 : Int), 9999999999⟩, ⟨(11373157684151 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2825776517349 : Int), 249999999999⟩, ⟨(11303106069397 : Int), 999999999999⟩⟩, ⟨⟨(4870176218133 : Int), 499999999999⟩, ⟨(25349236521 : Int), 1999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨169, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4489
namespace L4492
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨172, by decide⟩
  hi := CT755Cell25.leafHi ⟨172, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(704491131393 : Int), 7812499999⟩, ⟨(18034972963661 : Int), 199999999999⟩⟩, ⟨⟨(35117026173963 : Int), 499999999999⟩, ⟨(53221683505851 : Int), 499999999999⟩⟩), (⟨⟨(16914696241649 : Int), 199999999999⟩, ⟨(42286740604123 : Int), 499999999999⟩⟩, ⟨⟨(4082282496081 : Int), 62499999999⟩, ⟨(3131103363371 : Int), 31249999999⟩⟩), (⟨⟨(4772404730929 : Int), 49999999999⟩, ⟨(95448094618581 : Int), 999999999999⟩⟩, ⟨⟨(74849052580837 : Int), 999999999999⟩, ⟨(28082798182769 : Int), 249999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4732580544009 : Int), 499999999999⟩, ⟨(9465161088019 : Int), 999999999999⟩⟩, ⟨⟨(7698649471651 : Int), 999999999999⟩, ⟨(10950312559783 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9147172010133 : Int), 999999999999⟩, ⟨(4573586005067 : Int), 499999999999⟩⟩, ⟨⟨(452076936211 : Int), 62499999999⟩, ⟨(2144965092163 : Int), 199999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(11718447017259 : Int), 999999999999⟩, ⟨(585922350863 : Int), 49999999999⟩⟩, ⟨⟨(5289753962031 : Int), 499999999999⟩, ⟨(12756097094227 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨172, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4492
namespace L4494
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨174, by decide⟩
  hi := CT755Cell25.leafHi ⟨174, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(43191901472613 : Int), 499999999999⟩, ⟨(86383802945227 : Int), 999999999999⟩⟩, ⟨⟨(2827242672301 : Int), 39999999999⟩, ⟨(99641906934329 : Int), 999999999999⟩⟩), (⟨⟨(82265201314357 : Int), 999999999999⟩, ⟨(41132600657179 : Int), 499999999999⟩⟩, ⟨⟨(65070066037623 : Int), 999999999999⟩, ⟨(2411044016661 : Int), 24999999999⟩⟩), (⟨⟨(46421505930063 : Int), 499999999999⟩, ⟨(92843011860127 : Int), 999999999999⟩⟩, ⟨⟨(2327097887323 : Int), 31249999999⟩, ⟨(6758760488561 : Int), 62499999999⟩⟩),
    (⟨⟨(2175890622251 : Int), 999999999999⟩, ⟨(543972655563 : Int), 249999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4732580544009 : Int), 499999999999⟩, ⟨(9465161088019 : Int), 999999999999⟩⟩, ⟨⟨(7698649471651 : Int), 999999999999⟩, ⟨(10950312559783 : Int), 999999999999⟩⟩),
    (⟨⟨(2175890622251 : Int), 999999999999⟩, ⟨(543972655563 : Int), 249999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(8841345768267 : Int), 999999999999⟩, ⟨(2210336442067 : Int), 249999999999⟩⟩, ⟨⟨(7234399468177 : Int), 999999999999⟩, ⟨(1274768694233 : Int), 124999999999⟩⟩),
    (⟨⟨(2175890622251 : Int), 999999999999⟩, ⟨(543972655563 : Int), 249999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(10946458298507 : Int), 999999999999⟩, ⟨(2736614574627 : Int), 249999999999⟩⟩, ⟨⟨(990427214637 : Int), 99999999999⟩, ⟨(11897701114609 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨174, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4494
namespace L4495
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨175, by decide⟩
  hi := CT755Cell25.leafHi ⟨175, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(11637418116787 : Int), 124999999999⟩, ⟨(93099344934297 : Int), 999999999999⟩⟩, ⟨⟨(77777592398739 : Int), 999999999999⟩, ⟨(106233809001871 : Int), 999999999999⟩⟩), (⟨⟨(86031390164891 : Int), 999999999999⟩, ⟨(21507847541223 : Int), 249999999999⟩⟩, ⟨⟨(69486451643683 : Int), 999999999999⟩, ⟨(12484010539347 : Int), 124999999999⟩⟩), (⟨⟨(97093464184207 : Int), 999999999999⟩, ⟨(6068341511513 : Int), 62499999999⟩⟩, ⟨⟨(39731938373171 : Int), 499999999999⟩, ⟨(55990565872793 : Int), 499999999999⟩⟩),
    (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4732580544009 : Int), 499999999999⟩, ⟨(9465161088019 : Int), 999999999999⟩⟩, ⟨⟨(7698649471651 : Int), 999999999999⟩, ⟨(10950312559783 : Int), 999999999999⟩⟩),
    (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9433953555741 : Int), 999999999999⟩, ⟨(4716976777871 : Int), 499999999999⟩⟩, ⟨⟨(500076237831 : Int), 62499999999⟩, ⟨(2135223089151 : Int), 199999999999⟩⟩),
    (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(11381791495301 : Int), 999999999999⟩, ⟨(5690895747651 : Int), 499999999999⟩⟩, ⟨⟨(5210568876427 : Int), 499999999999⟩, ⟨(306686162083 : Int), 24999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨175, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4495
namespace L4497
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨177, by decide⟩
  hi := CT755Cell25.leafHi ⟨177, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(48369341015667 : Int), 499999999999⟩, ⟨(19347736406267 : Int), 199999999999⟩⟩, ⟨⟨(19230277880863 : Int), 249999999999⟩, ⟨(22627317829841 : Int), 199999999999⟩⟩), (⟨⟨(22682393600957 : Int), 249999999999⟩, ⟨(90729574403829 : Int), 999999999999⟩⟩, ⟨⟨(71547215590091 : Int), 999999999999⟩, ⟨(53255767960627 : Int), 499999999999⟩⟩), (⟨⟨(107756236295071 : Int), 999999999999⟩, ⟨(3367382384221 : Int), 31249999999⟩⟩, ⟨⟨(43310582473667 : Int), 499999999999⟩, ⟨(31344443989451 : Int), 249999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2597585156251 : Int), 249999999999⟩, ⟨(2078068125001 : Int), 199999999999⟩⟩, ⟨⟨(447501598223 : Int), 49999999999⟩, ⟨(2913495371139 : Int), 249999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(952980943097 : Int), 99999999999⟩, ⟨(9529809430971 : Int), 999999999999⟩⟩, ⟨⟨(72308934353 : Int), 9999999999⟩, ⟨(11373157684151 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(151682365287 : Int), 12499999999⟩, ⟨(12134589222961 : Int), 999999999999⟩⟩, ⟨⟨(86451703559 : Int), 7999999999⟩, ⟨(13331049090039 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨177, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4497
namespace L4499
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨179, by decide⟩
  hi := CT755Cell25.leafHi ⟨179, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(19740727376343 : Int), 199999999999⟩, ⟨(24675909220429 : Int), 249999999999⟩⟩, ⟨⟨(19596712150317 : Int), 249999999999⟩, ⟨(57750146826041 : Int), 499999999999⟩⟩), (⟨⟨(19740727376343 : Int), 199999999999⟩, ⟨(24675909220429 : Int), 249999999999⟩⟩, ⟨⟨(9806347498441 : Int), 124999999999⟩, ⟨(57728439669507 : Int), 499999999999⟩⟩), (⟨⟨(6529725669167 : Int), 62499999999⟩, ⟨(104475610706673 : Int), 999999999999⟩⟩, ⟨⟨(10440056188027 : Int), 124999999999⟩, ⟨(60939808376131 : Int), 499999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(50902867243 : Int), 4999999999⟩, ⟨(10180573448601 : Int), 999999999999⟩⟩, ⟨⟨(8164870658413 : Int), 999999999999⟩, ⟨(1482307315767 : Int), 124999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(265035124021 : Int), 24999999999⟩, ⟨(10601404960841 : Int), 999999999999⟩⟩, ⟨⟨(8749054260591 : Int), 999999999999⟩, ⟨(487004926189 : Int), 39999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2863565483109 : Int), 249999999999⟩, ⟨(11454261932437 : Int), 999999999999⟩⟩, ⟨⟨(77357121223 : Int), 7812499999⟩, ⟨(6410076869213 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨179, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4499
namespace L4500
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨180, by decide⟩
  hi := CT755Cell25.leafHi ⟨180, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(104935920533709 : Int), 999999999999⟩, ⟨(10493592053371 : Int), 99999999999⟩⟩, ⟨⟨(4310194417223 : Int), 49999999999⟩, ⟨(120797286686457 : Int), 999999999999⟩⟩), (⟨⟨(104935920533709 : Int), 999999999999⟩, ⟨(10493592053371 : Int), 99999999999⟩⟩, ⟨⟨(86234147540049 : Int), 999999999999⟩, ⟨(188712011353 : Int), 1562499999⟩⟩), (⟨⟨(29221764271113 : Int), 249999999999⟩, ⟨(116887057084453 : Int), 999999999999⟩⟩, ⟨⟨(48521727225553 : Int), 499999999999⟩, ⟨(133819789926319 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(5502903095651 : Int), 499999999999⟩, ⟨(11005806191303 : Int), 999999999999⟩⟩, ⟨⟨(9325859766749 : Int), 999999999999⟩, ⟨(1246129525579 : Int), 99999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(265035124021 : Int), 24999999999⟩, ⟨(10601404960841 : Int), 999999999999⟩⟩, ⟨⟨(8749054260591 : Int), 999999999999⟩, ⟨(487004926189 : Int), 39999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(151682365287 : Int), 12499999999⟩, ⟨(12134589222961 : Int), 999999999999⟩⟩, ⟨⟨(86451703559 : Int), 7999999999⟩, ⟨(13331049090039 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨180, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4500
namespace L4504
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨184, by decide⟩
  hi := CT755Cell25.leafHi ⟨184, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(43525658347759 : Int), 499999999999⟩, ⟨(87051316695519 : Int), 999999999999⟩⟩, ⟨⟨(72351673844129 : Int), 999999999999⟩, ⟨(99604712583289 : Int), 999999999999⟩⟩), (⟨⟨(91268691786757 : Int), 999999999999⟩, ⟨(45634345893379 : Int), 499999999999⟩⟩, ⟨⟨(74130169964257 : Int), 999999999999⟩, ⟨(105662983594079 : Int), 999999999999⟩⟩), (⟨⟨(48302943103543 : Int), 499999999999⟩, ⟨(96605886207087 : Int), 999999999999⟩⟩, ⟨⟨(2466093741753 : Int), 31249999999⟩, ⟨(111524962749893 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5267669350967 : Int), 499999999999⟩, ⟨(2107067740387 : Int), 199999999999⟩⟩, ⟨⟨(9110544073347 : Int), 999999999999⟩, ⟨(5894588828251 : Int), 499999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8624293140811 : Int), 999999999999⟩, ⟨(2156073285203 : Int), 249999999999⟩⟩, ⟨⟨(3484181708797 : Int), 499999999999⟩, ⟨(1251241730977 : Int), 124999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(10460123010719 : Int), 999999999999⟩, ⟨(65375768817 : Int), 6249999999⟩⟩, ⟨⟨(29131060581 : Int), 3124999999⟩, ⟨(2871517378539 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨184, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4504
namespace L4508
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨188, by decide⟩
  hi := CT755Cell25.leafHi ⟨188, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(86414702866731 : Int), 999999999999⟩, ⟨(21603675716683 : Int), 249999999999⟩⟩, ⟨⟨(71161488910589 : Int), 999999999999⟩, ⟨(19870625797009 : Int), 199999999999⟩⟩), (⟨⟨(90601235928163 : Int), 999999999999⟩, ⟨(22650308982041 : Int), 249999999999⟩⟩, ⟨⟨(72883074873237 : Int), 999999999999⟩, ⟨(52690666394637 : Int), 499999999999⟩⟩), (⟨⟨(95899398982811 : Int), 999999999999⟩, ⟨(23974849745703 : Int), 249999999999⟩⟩, ⟨⟨(77593151604571 : Int), 999999999999⟩, ⟨(111232604368499 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(9797343491199 : Int), 999999999999⟩, ⟨(3061669841 : Int), 312499999⟩⟩, ⟨⟨(1633388176729 : Int), 199999999999⟩, ⟨(11192718864161 : Int), 999999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8624293140811 : Int), 999999999999⟩, ⟨(2156073285203 : Int), 249999999999⟩⟩, ⟨⟨(3484181708797 : Int), 499999999999⟩, ⟨(1251241730977 : Int), 124999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(10460123010719 : Int), 999999999999⟩, ⟨(65375768817 : Int), 6249999999⟩⟩, ⟨⟨(29131060581 : Int), 3124999999⟩, ⟨(2871517378539 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨188, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4508
namespace L4511
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨191, by decide⟩
  hi := CT755Cell25.leafHi ⟨191, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(2234235106569 : Int), 24999999999⟩, ⟨(89369404262761 : Int), 999999999999⟩⟩, ⟨⟨(439649747223 : Int), 6249999999⟩, ⟨(52501209963653 : Int), 499999999999⟩⟩), (⟨⟨(95288426503851 : Int), 999999999999⟩, ⟨(23822106625963 : Int), 249999999999⟩⟩, ⟨⟨(18908416479421 : Int), 249999999999⟩, ⟨(111531686219711 : Int), 999999999999⟩⟩), (⟨⟨(53070405689467 : Int), 499999999999⟩, ⟨(21228162275787 : Int), 199999999999⟩⟩, ⟨⟨(85200018434187 : Int), 999999999999⟩, ⟨(6179138398509 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(70743309919 : Int), 6249999999⟩, ⟨(11318929587041 : Int), 999999999999⟩⟩, ⟨⟨(5062686102349 : Int), 499999999999⟩, ⟨(6199055809337 : Int), 499999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4136942725633 : Int), 499999999999⟩, ⟨(8273885451267 : Int), 999999999999⟩⟩, ⟨⟨(2986349993297 : Int), 499999999999⟩, ⟨(2515467349613 : Int), 249999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(11021193874269 : Int), 999999999999⟩, ⟨(1102119387427 : Int), 99999999999⟩⟩, ⟨⟨(2435521968067 : Int), 249999999999⟩, ⟨(12166558786997 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨191, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4511
namespace L4514
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨194, by decide⟩
  hi := CT755Cell25.leafHi ⟨194, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(89010373734941 : Int), 999999999999⟩, ⟨(44505186867471 : Int), 499999999999⟩⟩, ⟨⟨(69456931143531 : Int), 999999999999⟩, ⟨(104982989007699 : Int), 999999999999⟩⟩), (⟨⟨(94905617036283 : Int), 999999999999⟩, ⟨(23726404259071 : Int), 249999999999⟩⟩, ⟨⟨(7470870152851 : Int), 99999999999⟩, ⟨(111502296864233 : Int), 999999999999⟩⟩), (⟨⟨(52857201898713 : Int), 499999999999⟩, ⟨(105714403797427 : Int), 999999999999⟩⟩, ⟨⟨(42086838040959 : Int), 499999999999⟩, ⟨(7722193714423 : Int), 62499999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(10669138784783 : Int), 999999999999⟩, ⟨(666821174049 : Int), 62499999999⟩⟩, ⟨⟨(4663836160217 : Int), 499999999999⟩, ⟨(11859830264407 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4136942725633 : Int), 499999999999⟩, ⟨(8273885451267 : Int), 999999999999⟩⟩, ⟨⟨(2986349993297 : Int), 499999999999⟩, ⟨(2515467349613 : Int), 249999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(11021193874269 : Int), 999999999999⟩, ⟨(1102119387427 : Int), 99999999999⟩⟩, ⟨⟨(2435521968067 : Int), 249999999999⟩, ⟨(12166558786997 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨194, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4514
namespace L4518
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨198, by decide⟩
  hi := CT755Cell25.leafHi ⟨198, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(92071338521969 : Int), 999999999999⟩, ⟨(9207133852197 : Int), 99999999999⟩⟩, ⟨⟨(19041251720231 : Int), 249999999999⟩, ⟨(105608496255193 : Int), 999999999999⟩⟩), (⟨⟨(85081428370709 : Int), 999999999999⟩, ⟨(8508142837071 : Int), 99999999999⟩⟩, ⟨⟨(8498036831971 : Int), 124999999999⟩, ⟨(12409569510159 : Int), 124999999999⟩⟩), (⟨⟨(48010677279651 : Int), 499999999999⟩, ⟨(96021354559303 : Int), 999999999999⟩⟩, ⟨⟨(77771470063841 : Int), 999999999999⟩, ⟨(55659229932949 : Int), 499999999999⟩⟩),
    (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4732580544009 : Int), 499999999999⟩, ⟨(9465161088019 : Int), 999999999999⟩⟩, ⟨⟨(7698649471651 : Int), 999999999999⟩, ⟨(10950312559783 : Int), 999999999999⟩⟩),
    (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(344091056021 : Int), 39999999999⟩, ⟨(4301138200263 : Int), 499999999999⟩⟩, ⟨⟨(1729041523373 : Int), 249999999999⟩, ⟨(10008244856583 : Int), 999999999999⟩⟩),
    (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(11381791495301 : Int), 999999999999⟩, ⟨(5690895747651 : Int), 499999999999⟩⟩, ⟨⟨(5210568876427 : Int), 499999999999⟩, ⟨(306686162083 : Int), 24999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨198, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4518
namespace L4522
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨202, by decide⟩
  hi := CT755Cell25.leafHi ⟨202, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(91118974435131 : Int), 999999999999⟩, ⟨(22779743608783 : Int), 249999999999⟩⟩, ⟨⟨(37270414820887 : Int), 499999999999⟩, ⟨(105114222256249 : Int), 999999999999⟩⟩), (⟨⟨(42100683128253 : Int), 499999999999⟩, ⟨(84201366256507 : Int), 999999999999⟩⟩, ⟨⟨(66467720436237 : Int), 999999999999⟩, ⟨(98801732266873 : Int), 999999999999⟩⟩), (⟨⟨(11878516555437 : Int), 124999999999⟩, ⟨(95028132443497 : Int), 999999999999⟩⟩, ⟨⟨(4754252541531 : Int), 62499999999⟩, ⟨(6924352717059 : Int), 62499999999⟩⟩),
    (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4301200906811 : Int), 499999999999⟩, ⟨(8602401813623 : Int), 999999999999⟩⟩, ⟨⟨(6505071662637 : Int), 999999999999⟩, ⟨(10280402549997 : Int), 999999999999⟩⟩),
    (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(344091056021 : Int), 39999999999⟩, ⟨(4301138200263 : Int), 499999999999⟩⟩, ⟨⟨(1729041523373 : Int), 249999999999⟩, ⟨(10008244856583 : Int), 999999999999⟩⟩),
    (⟨⟨(280298390113 : Int), 124999999999⟩, ⟨(448477424181 : Int), 199999999999⟩⟩, ⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(11381791495301 : Int), 999999999999⟩, ⟨(5690895747651 : Int), 499999999999⟩⟩, ⟨⟨(5210568876427 : Int), 499999999999⟩, ⟨(306686162083 : Int), 24999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨202, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4522
namespace L4525
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨205, by decide⟩
  hi := CT755Cell25.leafHi ⟨205, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(95093058885829 : Int), 999999999999⟩, ⟨(9509305888583 : Int), 99999999999⟩⟩, ⟨⟨(75378163501331 : Int), 999999999999⟩, ⟨(111371056220611 : Int), 999999999999⟩⟩), (⟨⟨(89186172276721 : Int), 999999999999⟩, ⟨(44593086138361 : Int), 499999999999⟩⟩, ⟨⟨(70113561946539 : Int), 999999999999⟩, ⟨(52422407141209 : Int), 499999999999⟩⟩), (⟨⟨(105923193371639 : Int), 999999999999⟩, ⟨(2648079834291 : Int), 24999999999⟩⟩, ⟨⟨(8493644518807 : Int), 99999999999⟩, ⟨(123390623901923 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2597585156251 : Int), 249999999999⟩, ⟨(2078068125001 : Int), 199999999999⟩⟩, ⟨⟨(447501598223 : Int), 49999999999⟩, ⟨(2913495371139 : Int), 249999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4136942725633 : Int), 499999999999⟩, ⟨(8273885451267 : Int), 999999999999⟩⟩, ⟨⟨(2986349993297 : Int), 499999999999⟩, ⟨(2515467349613 : Int), 249999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2376370424333 : Int), 199999999999⟩, ⟨(5940926060833 : Int), 499999999999⟩⟩, ⟨⟨(10808027197749 : Int), 999999999999⟩, ⟨(12866365756303 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨205, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4525
namespace L4528
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨208, by decide⟩
  hi := CT755Cell25.leafHi ⟨208, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(94494268719999 : Int), 999999999999⟩, ⟨(1181178359 : Int), 12499999⟩⟩, ⟨⟨(3708353653947 : Int), 49999999999⟩, ⟨(27791161941297 : Int), 249999999999⟩⟩), (⟨⟨(2769518034481 : Int), 31249999999⟩, ⟨(88624577103393 : Int), 999999999999⟩⟩, ⟨⟨(13795554444619 : Int), 199999999999⟩, ⟨(104645584104869 : Int), 999999999999⟩⟩), (⟨⟨(105256207081921 : Int), 999999999999⟩, ⟨(52628103540961 : Int), 499999999999⟩⟩, ⟨⟨(83603160203193 : Int), 999999999999⟩, ⟨(3078986223437 : Int), 24999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1931054017373 : Int), 199999999999⟩, ⟨(4827635043433 : Int), 499999999999⟩⟩, ⟨⟨(8004402943133 : Int), 999999999999⟩, ⟨(5531229845717 : Int), 499999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4136942725633 : Int), 499999999999⟩, ⟨(8273885451267 : Int), 999999999999⟩⟩, ⟨⟨(2986349993297 : Int), 499999999999⟩, ⟨(2515467349613 : Int), 249999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2376370424333 : Int), 199999999999⟩, ⟨(5940926060833 : Int), 499999999999⟩⟩, ⟨⟨(10808027197749 : Int), 999999999999⟩, ⟨(12866365756303 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨208, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4528
namespace L4530
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨210, by decide⟩
  hi := CT755Cell25.leafHi ⟨210, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(19501467429633 : Int), 199999999999⟩, ⟨(48753668574083 : Int), 499999999999⟩⟩, ⟨⟨(76766350190829 : Int), 999999999999⟩, ⟨(14319070038889 : Int), 124999999999⟩⟩), (⟨⟨(19501467429633 : Int), 199999999999⟩, ⟨(48753668574083 : Int), 499999999999⟩⟩, ⟨⟨(76791506493193 : Int), 999999999999⟩, ⟨(22907139608391 : Int), 199999999999⟩⟩), (⟨⟨(103209353968831 : Int), 999999999999⟩, ⟨(1612646155763 : Int), 15624999999⟩⟩, ⟨⟨(81724138518649 : Int), 999999999999⟩, ⟨(120935961056717 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5267669350967 : Int), 499999999999⟩, ⟨(2107067740387 : Int), 199999999999⟩⟩, ⟨⟨(9110544073347 : Int), 999999999999⟩, ⟨(5894588828251 : Int), 499999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2283065257009 : Int), 249999999999⟩, ⟨(9132261028037 : Int), 999999999999⟩⟩, ⟨⟨(6602755127079 : Int), 999999999999⟩, ⟨(138744373591 : Int), 12499999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2863565483109 : Int), 249999999999⟩, ⟨(11454261932437 : Int), 999999999999⟩⟩, ⟨⟨(77357121223 : Int), 7812499999⟩, ⟨(6410076869213 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨210, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4530
namespace L4532
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨212, by decide⟩
  hi := CT755Cell25.leafHi ⟨212, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(48341051126009 : Int), 499999999999⟩, ⟨(96682102252019 : Int), 999999999999⟩⟩, ⟨⟨(1890822972493 : Int), 24999999999⟩, ⟨(11390574774983 : Int), 99999999999⟩⟩), (⟨⟨(48341051126009 : Int), 499999999999⟩, ⟨(96682102252019 : Int), 999999999999⟩⟩, ⟨⟨(9458089029877 : Int), 124999999999⟩, ⟨(113884630716907 : Int), 999999999999⟩⟩), (⟨⟨(12791982641543 : Int), 124999999999⟩, ⟨(20467172226469 : Int), 199999999999⟩⟩, ⟨⟨(40262738120071 : Int), 499999999999⟩, ⟨(120253501502847 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(9797343491199 : Int), 999999999999⟩, ⟨(3061669841 : Int), 312499999⟩⟩, ⟨⟨(1633388176729 : Int), 199999999999⟩, ⟨(11192718864161 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2283065257009 : Int), 249999999999⟩, ⟨(9132261028037 : Int), 999999999999⟩⟩, ⟨⟨(6602755127079 : Int), 999999999999⟩, ⟨(138744373591 : Int), 12499999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(11170111096213 : Int), 999999999999⟩, ⟨(5585055548107 : Int), 499999999999⟩⟩, ⟨⟨(9903418676659 : Int), 999999999999⟩, ⟨(6153557148477 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨212, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4532
namespace L4533
def p : Pmain where
  lo := CT755Cell25.leafLo ⟨213, by decide⟩
  hi := CT755Cell25.leafHi ⟨213, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(51733040139451 : Int), 499999999999⟩, ⟨(103466080278903 : Int), 999999999999⟩⟩, ⟨⟨(83345691160083 : Int), 999999999999⟩, ⟨(60133092598021 : Int), 499999999999⟩⟩), (⟨⟨(51733040139451 : Int), 499999999999⟩, ⟨(103466080278903 : Int), 999999999999⟩⟩, ⟨⟨(83366140663601 : Int), 999999999999⟩, ⟨(60126005453999 : Int), 499999999999⟩⟩), (⟨⟨(115249816939277 : Int), 999999999999⟩, ⟨(57624908469639 : Int), 499999999999⟩⟩, ⟨⟨(46917390120179 : Int), 499999999999⟩, ⟨(133266929980087 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(5502903095651 : Int), 499999999999⟩, ⟨(11005806191303 : Int), 999999999999⟩⟩, ⟨⟨(9325859766749 : Int), 999999999999⟩, ⟨(1246129525579 : Int), 99999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2283065257009 : Int), 249999999999⟩, ⟨(9132261028037 : Int), 999999999999⟩⟩, ⟨⟨(6602755127079 : Int), 999999999999⟩, ⟨(138744373591 : Int), 12499999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(151682365287 : Int), 12499999999⟩, ⟨(12134589222961 : Int), 999999999999⟩⟩, ⟨⟨(86451703559 : Int), 7999999999⟩, ⟨(13331049090039 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨213, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L4533
end

end P2LmainB88
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
