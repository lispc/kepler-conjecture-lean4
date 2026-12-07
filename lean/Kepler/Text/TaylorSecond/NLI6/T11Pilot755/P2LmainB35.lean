/-
P2LmainB35 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `main` leaf batch 35: 25 leaves (global indices 2239–2264), cells [12, 13].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT12
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT13

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2LmainB35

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

namespace L2239
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨62, by decide⟩
  hi := CT755Cell12.leafHi ⟨62, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(25925227303397 : Int), 199999999999⟩, ⟨(64813068258493 : Int), 499999999999⟩⟩, ⟨⟨(103290104289067 : Int), 999999999999⟩, ⟨(15144974378517 : Int), 99999999999⟩⟩), (⟨⟨(122197151890491 : Int), 999999999999⟩, ⟨(30549287972623 : Int), 249999999999⟩⟩, ⟨⟨(49064436413141 : Int), 499999999999⟩, ⟨(28449964624329 : Int), 199999999999⟩⟩), (⟨⟨(13159552380331 : Int), 99999999999⟩, ⟨(131595523803311 : Int), 999999999999⟩⟩, ⟨⟨(108036422314161 : Int), 999999999999⟩, ⟨(15153512867877 : Int), 99999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6959966470729 : Int), 499999999999⟩, ⟨(13919932941459 : Int), 999999999999⟩⟩, ⟨⟨(13019666962073 : Int), 999999999999⟩, ⟨(14765410200401 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(11263322412981 : Int), 999999999999⟩, ⟨(5631661206491 : Int), 499999999999⟩⟩, ⟨⟨(9187318959029 : Int), 999999999999⟩, ⟨(1626528290479 : Int), 124999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(489487580227 : Int), 49999999999⟩, ⟨(9789751604541 : Int), 999999999999⟩⟩, ⟨⟨(7614308032337 : Int), 999999999999⟩, ⟨(5781452805003 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨62, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2239
namespace L2240
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨63, by decide⟩
  hi := CT755Cell12.leafHi ⟨63, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3289487992493 : Int), 24999999999⟩, ⟨(131579519699721 : Int), 999999999999⟩⟩, ⟨⟨(106218299973251 : Int), 999999999999⟩, ⟨(38196868948589 : Int), 249999999999⟩⟩), (⟨⟨(8291810450249 : Int), 62499999999⟩, ⟨(26533793440797 : Int), 199999999999⟩⟩, ⟨⟨(27210668169079 : Int), 249999999999⟩, ⟨(15282467838219 : Int), 99999999999⟩⟩), (⟨⟨(63466764182517 : Int), 499999999999⟩, ⟨(25386705673007 : Int), 199999999999⟩⟩, ⟨⟨(4199216976519 : Int), 39999999999⟩, ⟨(72806853620497 : Int), 499999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(7037221343651 : Int), 499999999999⟩, ⟨(14074442687303 : Int), 999999999999⟩⟩, ⟨⟨(3305528966359 : Int), 249999999999⟩, ⟨(14878021574031 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(3035020135983 : Int), 249999999999⟩, ⟨(12140080543933 : Int), 999999999999⟩⟩, ⟨⟨(5227510083259 : Int), 499999999999⟩, ⟨(13618210768821 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(516578540017 : Int), 49999999999⟩, ⟨(10331570800341 : Int), 999999999999⟩⟩, ⟨⟨(2068026613299 : Int), 249999999999⟩, ⟨(12043876669573 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨63, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2240
namespace L2241
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨64, by decide⟩
  hi := CT755Cell12.leafHi ⟨64, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(137936843286311 : Int), 999999999999⟩, ⟨(17242105410789 : Int), 124999999999⟩⟩, ⟨⟨(22623132197993 : Int), 199999999999⟩, ⟨(6357105342577 : Int), 39999999999⟩⟩), (⟨⟨(139078927936013 : Int), 999999999999⟩, ⟨(69539463968007 : Int), 499999999999⟩⟩, ⟨⟨(23173371246693 : Int), 199999999999⟩, ⟨(158936364681703 : Int), 999999999999⟩⟩), (⟨⟨(7001624684563 : Int), 49999999999⟩, ⟨(140032493691261 : Int), 999999999999⟩⟩, ⟨⟨(7381095715093 : Int), 62499999999⟩, ⟨(158969090222637 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1450291556059 : Int), 99999999999⟩, ⟨(14502915560591 : Int), 999999999999⟩⟩, ⟨⟨(13759490597637 : Int), 999999999999⟩, ⟨(15210047271747 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(3035020135983 : Int), 249999999999⟩, ⟨(12140080543933 : Int), 999999999999⟩⟩, ⟨⟨(5227510083259 : Int), 499999999999⟩, ⟨(13618210768821 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨64, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2241
namespace L2242
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨65, by decide⟩
  hi := CT755Cell12.leafHi ⟨65, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(65284968751293 : Int), 499999999999⟩, ⟨(130569937502587 : Int), 999999999999⟩⟩, ⟨⟨(52089613748057 : Int), 499999999999⟩, ⟨(152458865656189 : Int), 999999999999⟩⟩), (⟨⟨(131651025903491 : Int), 999999999999⟩, ⟨(32912756475873 : Int), 249999999999⟩⟩, ⟨⟨(1668632733879 : Int), 15624999999⟩, ⟨(152510157895593 : Int), 999999999999⟩⟩), (⟨⟨(7872474618119 : Int), 62499999999⟩, ⟨(25191918777981 : Int), 199999999999⟩⟩, ⟨⟨(10303062641693 : Int), 99999999999⟩, ⟨(145314584973271 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(7037221343651 : Int), 499999999999⟩, ⟨(14074442687303 : Int), 999999999999⟩⟩, ⟨⟨(3305528966359 : Int), 249999999999⟩, ⟨(14878021574031 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(3035020135983 : Int), 249999999999⟩, ⟨(12140080543933 : Int), 999999999999⟩⟩, ⟨⟨(5227510083259 : Int), 499999999999⟩, ⟨(13618210768821 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(1776580940501 : Int), 199999999999⟩, ⟨(4441452351253 : Int), 499999999999⟩⟩, ⟨⟨(6144015328407 : Int), 999999999999⟩, ⟨(1369666174839 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨65, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2242
namespace L2243
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨66, by decide⟩
  hi := CT755Cell12.leafHi ⟨66, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(68676643020163 : Int), 499999999999⟩, ⟨(137353286040327 : Int), 999999999999⟩⟩, ⟨⟨(5580992167959 : Int), 49999999999⟩, ⟨(158974403413329 : Int), 999999999999⟩⟩), (⟨⟨(69245269486579 : Int), 499999999999⟩, ⟨(138490538973159 : Int), 999999999999⟩⟩, ⟨⟨(114364983891587 : Int), 999999999999⟩, ⟨(158996569867493 : Int), 999999999999⟩⟩), (⟨⟨(27888014112361 : Int), 199999999999⟩, ⟨(69720035280903 : Int), 499999999999⟩⟩, ⟨⟨(11661920688799 : Int), 99999999999⟩, ⟨(39754738036317 : Int), 249999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1450291556059 : Int), 99999999999⟩, ⟨(14502915560591 : Int), 999999999999⟩⟩, ⟨⟨(13759490597637 : Int), 999999999999⟩, ⟨(15210047271747 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(3035020135983 : Int), 249999999999⟩, ⟨(12140080543933 : Int), 999999999999⟩⟩, ⟨⟨(5227510083259 : Int), 499999999999⟩, ⟨(13618210768821 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(489487580227 : Int), 49999999999⟩, ⟨(9789751604541 : Int), 999999999999⟩⟩, ⟨⟨(7614308032337 : Int), 999999999999⟩, ⟨(5781452805003 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨66, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2243
namespace L2244
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨67, by decide⟩
  hi := CT755Cell12.leafHi ⟨67, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(31209883822243 : Int), 249999999999⟩, ⟨(124839535288973 : Int), 999999999999⟩⟩, ⟨⟨(49771458105119 : Int), 499999999999⟩, ⟨(72905807338467 : Int), 499999999999⟩⟩), (⟨⟨(117684874868163 : Int), 999999999999⟩, ⟨(29421218717041 : Int), 249999999999⟩⟩, ⟨⟨(47250511372533 : Int), 499999999999⟩, ⟨(5480002371621 : Int), 39999999999⟩⟩), (⟨⟨(120431528628799 : Int), 999999999999⟩, ⟨(75269705393 : Int), 624999999⟩⟩, ⟨⟨(49196642742019 : Int), 499999999999⟩, ⟨(34754736680231 : Int), 249999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(3199781758563 : Int), 249999999999⟩, ⟨(12799127034253 : Int), 999999999999⟩⟩, ⟨⟨(11541706275797 : Int), 999999999999⟩, ⟨(13943612226431 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(12363466102873 : Int), 999999999999⟩, ⟨(6181733051437 : Int), 499999999999⟩⟩, ⟨⟨(10707487118693 : Int), 999999999999⟩, ⟨(13822456646951 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(516578540017 : Int), 49999999999⟩, ⟨(10331570800341 : Int), 999999999999⟩⟩, ⟨⟨(2068026613299 : Int), 249999999999⟩, ⟨(12043876669573 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨67, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2244
namespace L2245
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨68, by decide⟩
  hi := CT755Cell12.leafHi ⟨68, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(131469276800533 : Int), 999999999999⟩, ⟨(65734638400267 : Int), 499999999999⟩⟩, ⟨⟨(106775693108529 : Int), 999999999999⟩, ⟨(152208057756821 : Int), 999999999999⟩⟩), (⟨⟨(495738640919 : Int), 3999999999⟩, ⟨(123934660229751 : Int), 999999999999⟩⟩, ⟨⟨(101373159127863 : Int), 999999999999⟩, ⟨(142979308366507 : Int), 999999999999⟩⟩), (⟨⟨(133466666595757 : Int), 999999999999⟩, ⟨(66733333297879 : Int), 499999999999⟩⟩, ⟨⟨(6969079299293 : Int), 62499999999⟩, ⟨(30458678380211 : Int), 199999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6670502040907 : Int), 499999999999⟩, ⟨(2668200816363 : Int), 199999999999⟩⟩, ⟨⟨(6123244591107 : Int), 499999999999⟩, ⟨(14352291891259 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(12363466102873 : Int), 999999999999⟩, ⟨(6181733051437 : Int), 499999999999⟩⟩, ⟨⟨(10707487118693 : Int), 999999999999⟩, ⟨(13822456646951 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨68, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2245
namespace L2246
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨69, by decide⟩
  hi := CT755Cell12.leafHi ⟨69, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(7744526078511 : Int), 62499999999⟩, ⟨(123912417256177 : Int), 999999999999⟩⟩, ⟨⟨(97574176324051 : Int), 999999999999⟩, ⟨(145560483700833 : Int), 999999999999⟩⟩), (⟨⟨(58405445380943 : Int), 499999999999⟩, ⟨(116810890761887 : Int), 999999999999⟩⟩, ⟨⟨(46319756616361 : Int), 499999999999⟩, ⟨(136775323027127 : Int), 999999999999⟩⟩), (⟨⟨(29884286639861 : Int), 249999999999⟩, ⟨(23907429311889 : Int), 199999999999⟩⟩, ⟨⟨(96524589251467 : Int), 999999999999⟩, ⟨(138784950498907 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(3199781758563 : Int), 249999999999⟩, ⟨(12799127034253 : Int), 999999999999⟩⟩, ⟨⟨(11541706275797 : Int), 999999999999⟩, ⟨(13943612226431 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(12363466102873 : Int), 999999999999⟩, ⟨(6181733051437 : Int), 499999999999⟩⟩, ⟨⟨(10707487118693 : Int), 999999999999⟩, ⟨(13822456646951 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(1776580940501 : Int), 199999999999⟩, ⟨(4441452351253 : Int), 499999999999⟩⟩, ⟨⟨(6144015328407 : Int), 999999999999⟩, ⟨(1369666174839 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨69, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2246
namespace L2247
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨70, by decide⟩
  hi := CT755Cell12.leafHi ⟨70, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(1022934675497 : Int), 7812499999⟩, ⟨(130935638463617 : Int), 999999999999⟩⟩, ⟨⟨(21067079580739 : Int), 199999999999⟩, ⟨(19036452198767 : Int), 124999999999⟩⟩), (⟨⟨(61715802580911 : Int), 499999999999⟩, ⟨(123431605161823 : Int), 999999999999⟩⟩, ⟨⟨(100011024856439 : Int), 999999999999⟩, ⟨(143068225727493 : Int), 999999999999⟩⟩), (⟨⟨(132924920784649 : Int), 999999999999⟩, ⟨(2658498415693 : Int), 19999999999⟩⟩, ⟨⟨(22014493371831 : Int), 199999999999⟩, ⟨(38097015279047 : Int), 249999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6670502040907 : Int), 499999999999⟩, ⟨(2668200816363 : Int), 199999999999⟩⟩, ⟨⟨(6123244591107 : Int), 499999999999⟩, ⟨(14352291891259 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(12363466102873 : Int), 999999999999⟩, ⟨(6181733051437 : Int), 499999999999⟩⟩, ⟨⟨(10707487118693 : Int), 999999999999⟩, ⟨(13822456646951 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(489487580227 : Int), 49999999999⟩, ⟨(9789751604541 : Int), 999999999999⟩⟩, ⟨⟨(7614308032337 : Int), 999999999999⟩, ⟨(5781452805003 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨70, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2247
namespace L2248
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨71, by decide⟩
  hi := CT755Cell12.leafHi ⟨71, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(1324605902259 : Int), 9999999999⟩, ⟨(132460590225901 : Int), 999999999999⟩⟩, ⟨⟨(107175569412159 : Int), 999999999999⟩, ⟨(2400612981573 : Int), 15624999999⟩⟩), (⟨⟨(26711466557417 : Int), 199999999999⟩, ⟨(66778666393543 : Int), 499999999999⟩⟩, ⟨⟨(54884811907553 : Int), 499999999999⟩, ⟨(76853353814083 : Int), 499999999999⟩⟩), (⟨⟨(127783488836707 : Int), 999999999999⟩, ⟨(31945872209177 : Int), 249999999999⟩⟩, ⟨⟨(105847133949853 : Int), 999999999999⟩, ⟨(73235278850367 : Int), 499999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(13510005860203 : Int), 999999999999⟩, ⟨(3377501465051 : Int), 249999999999⟩⟩, ⟨⟨(2494005469233 : Int), 199999999999⟩, ⟨(452358116861 : Int), 31249999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6559792872617 : Int), 499999999999⟩, ⟨(2623917149047 : Int), 199999999999⟩⟩, ⟨⟨(1468528870809 : Int), 124999999999⟩, ⟨(359014388127 : Int), 24999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(516578540017 : Int), 49999999999⟩, ⟨(10331570800341 : Int), 999999999999⟩⟩, ⟨⟨(2068026613299 : Int), 249999999999⟩, ⟨(12043876669573 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨71, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2248
namespace L2249
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨72, by decide⟩
  hi := CT755Cell12.leafHi ⟨72, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(139223384130031 : Int), 999999999999⟩, ⟨(8701461508127 : Int), 62499999999⟩⟩, ⟨⟨(57251392280109 : Int), 499999999999⟩, ⟨(32034614844067 : Int), 199999999999⟩⟩), (⟨⟨(28075224207121 : Int), 199999999999⟩, ⟨(70188060517803 : Int), 499999999999⟩⟩, ⟨⟨(58614394792379 : Int), 499999999999⟩, ⟨(160213362758849 : Int), 999999999999⟩⟩), (⟨⟨(141338580725657 : Int), 999999999999⟩, ⟨(70669290362829 : Int), 499999999999⟩⟩, ⟨⟨(59728755414097 : Int), 499999999999⟩, ⟨(80129725928987 : Int), 499999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(13989185409353 : Int), 999999999999⟩, ⟨(6994592704677 : Int), 499999999999⟩⟩, ⟨⟨(2616152332669 : Int), 199999999999⟩, ⟨(14842112084919 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6559792872617 : Int), 499999999999⟩, ⟨(2623917149047 : Int), 199999999999⟩⟩, ⟨⟨(1468528870809 : Int), 124999999999⟩, ⟨(359014388127 : Int), 24999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨72, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2249
namespace L2250
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨73, by decide⟩
  hi := CT755Cell12.leafHi ⟨73, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(5256255555321 : Int), 39999999999⟩, ⟨(65703194441513 : Int), 499999999999⟩⟩, ⟨⟨(105064983440931 : Int), 999999999999⟩, ⟨(76643048173189 : Int), 499999999999⟩⟩), (⟨⟨(132494402904809 : Int), 999999999999⟩, ⟨(13249440290481 : Int), 99999999999⟩⟩, ⟨⟨(26911903066513 : Int), 249999999999⟩, ⟨(153367288479721 : Int), 999999999999⟩⟩), (⟨⟨(126766510690233 : Int), 999999999999⟩, ⟨(63383255345117 : Int), 499999999999⟩⟩, ⟨⟨(51919419439567 : Int), 499999999999⟩, ⟨(146140316153303 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(13510005860203 : Int), 999999999999⟩, ⟨(3377501465051 : Int), 249999999999⟩⟩, ⟨⟨(2494005469233 : Int), 199999999999⟩, ⟨(452358116861 : Int), 31249999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6559792872617 : Int), 499999999999⟩, ⟨(2623917149047 : Int), 199999999999⟩⟩, ⟨⟨(1468528870809 : Int), 124999999999⟩, ⟨(359014388127 : Int), 24999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(1776580940501 : Int), 199999999999⟩, ⟨(4441452351253 : Int), 499999999999⟩⟩, ⟨⟨(6144015328407 : Int), 999999999999⟩, ⟨(1369666174839 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨73, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2250
namespace L2251
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨74, by decide⟩
  hi := CT755Cell12.leafHi ⟨74, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(138571815700181 : Int), 999999999999⟩, ⟨(69285907850091 : Int), 499999999999⟩⟩, ⟨⟨(56456825688711 : Int), 499999999999⟩, ⟨(40042792380081 : Int), 249999999999⟩⟩), (⟨⟨(139719157772263 : Int), 999999999999⟩, ⟨(17464894721533 : Int), 124999999999⟩⟩, ⟨⟨(28908276853891 : Int), 249999999999⟩, ⟨(80112219053341 : Int), 499999999999⟩⟩), (⟨⟨(3516927828257 : Int), 24999999999⟩, ⟨(140677113130281 : Int), 999999999999⟩⟩, ⟨⟨(29469622390551 : Int), 249999999999⟩, ⟨(10016541400329 : Int), 62499999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(13989185409353 : Int), 999999999999⟩, ⟨(6994592704677 : Int), 499999999999⟩⟩, ⟨⟨(2616152332669 : Int), 199999999999⟩, ⟨(14842112084919 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6559792872617 : Int), 499999999999⟩, ⟨(2623917149047 : Int), 199999999999⟩⟩, ⟨⟨(1468528870809 : Int), 124999999999⟩, ⟨(359014388127 : Int), 24999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(489487580227 : Int), 49999999999⟩, ⟨(9789751604541 : Int), 999999999999⟩⟩, ⟨⟨(7614308032337 : Int), 999999999999⟩, ⟨(5781452805003 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨74, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2251
namespace L2252
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨75, by decide⟩
  hi := CT755Cell12.leafHi ⟨75, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(124627471509421 : Int), 999999999999⟩, ⟨(62313735754711 : Int), 499999999999⟩⟩, ⟨⟨(1226255761571 : Int), 12499999999⟩, ⟨(146425110127439 : Int), 999999999999⟩⟩), (⟨⟨(11748496464499 : Int), 99999999999⟩, ⟨(117484964644991 : Int), 999999999999⟩⟩, ⟨⟨(93155455557003 : Int), 999999999999⟩, ⟨(4299288519359 : Int), 31249999999⟩⟩), (⟨⟨(120226952689943 : Int), 999999999999⟩, ⟨(15028369086243 : Int), 124999999999⟩⟩, ⟨⟨(12128187575971 : Int), 124999999999⟩, ⟨(13962482779947 : Int), 99999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(3199781758563 : Int), 249999999999⟩, ⟨(12799127034253 : Int), 999999999999⟩⟩, ⟨⟨(11541706275797 : Int), 999999999999⟩, ⟨(13943612226431 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(11263322412981 : Int), 999999999999⟩, ⟨(5631661206491 : Int), 499999999999⟩⟩, ⟨⟨(9187318959029 : Int), 999999999999⟩, ⟨(1626528290479 : Int), 124999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(516578540017 : Int), 49999999999⟩, ⟨(10331570800341 : Int), 999999999999⟩⟩, ⟨⟨(2068026613299 : Int), 249999999999⟩, ⟨(12043876669573 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨75, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2252
namespace L2253
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨76, by decide⟩
  hi := CT755Cell12.leafHi ⟨76, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(131247239193497 : Int), 999999999999⟩, ⟨(65623619596749 : Int), 499999999999⟩⟩, ⟨⟨(2106739747151 : Int), 19999999999⟩, ⟨(152826027515819 : Int), 999999999999⟩⟩), (⟨⟨(61862673893833 : Int), 499999999999⟩, ⟨(123725347787667 : Int), 999999999999⟩⟩, ⟨⟨(100033455415293 : Int), 999999999999⟩, ⟨(71779577819939 : Int), 499999999999⟩⟩), (⟨⟨(133241255610079 : Int), 999999999999⟩, ⟨(832757847563 : Int), 6249999999⟩⟩, ⟨⟨(13759085121329 : Int), 124999999999⟩, ⟨(3058788603159 : Int), 19999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6670502040907 : Int), 499999999999⟩, ⟨(2668200816363 : Int), 199999999999⟩⟩, ⟨⟨(6123244591107 : Int), 499999999999⟩, ⟨(14352291891259 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(11263322412981 : Int), 999999999999⟩, ⟨(5631661206491 : Int), 499999999999⟩⟩, ⟨⟨(9187318959029 : Int), 999999999999⟩, ⟨(1626528290479 : Int), 124999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨76, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2253
namespace L2254
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨77, by decide⟩
  hi := CT755Cell12.leafHi ⟨77, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(30930062734841 : Int), 249999999999⟩, ⟨(24744050187873 : Int), 199999999999⟩⟩, ⟨⟨(24039786926411 : Int), 249999999999⟩, ⟨(18271741885321 : Int), 124999999999⟩⟩), (⟨⟨(116629737660863 : Int), 999999999999⟩, ⟨(1822339650951 : Int), 15624999999⟩⟩, ⟨⟨(91319745367823 : Int), 999999999999⟩, ⟨(137352449995039 : Int), 999999999999⟩⟩), (⟨⟨(119351765516243 : Int), 999999999999⟩, ⟨(29837941379061 : Int), 249999999999⟩⟩, ⟨⟨(19036934653267 : Int), 199999999999⟩, ⟨(69694988770481 : Int), 499999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(3199781758563 : Int), 249999999999⟩, ⟨(12799127034253 : Int), 999999999999⟩⟩, ⟨⟨(11541706275797 : Int), 999999999999⟩, ⟨(13943612226431 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(11263322412981 : Int), 999999999999⟩, ⟨(5631661206491 : Int), 499999999999⟩⟩, ⟨⟨(9187318959029 : Int), 999999999999⟩, ⟨(1626528290479 : Int), 124999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(1776580940501 : Int), 199999999999⟩, ⟨(4441452351253 : Int), 499999999999⟩⟩, ⟨⟨(6144015328407 : Int), 999999999999⟩, ⟨(1369666174839 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨77, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2254
namespace L2255
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨78, by decide⟩
  hi := CT755Cell12.leafHi ⟨78, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(130759214840177 : Int), 999999999999⟩, ⟨(65379607420089 : Int), 499999999999⟩⟩, ⟨⟨(103982781273561 : Int), 999999999999⟩, ⟨(76458364045169 : Int), 499999999999⟩⟩), (⟨⟨(61632646263483 : Int), 499999999999⟩, ⟨(123265292526967 : Int), 999999999999⟩⟩, ⟨⟨(49376218371361 : Int), 499999999999⟩, ⟨(143654519319413 : Int), 999999999999⟩⟩), (⟨⟨(66372908393933 : Int), 499999999999⟩, ⟨(132745816787867 : Int), 999999999999⟩⟩, ⟨⟨(108736504927613 : Int), 999999999999⟩, ⟨(153033578816817 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6670502040907 : Int), 499999999999⟩, ⟨(2668200816363 : Int), 199999999999⟩⟩, ⟨⟨(6123244591107 : Int), 499999999999⟩, ⟨(14352291891259 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(11263322412981 : Int), 999999999999⟩, ⟨(5631661206491 : Int), 499999999999⟩⟩, ⟨⟨(9187318959029 : Int), 999999999999⟩, ⟨(1626528290479 : Int), 124999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(489487580227 : Int), 49999999999⟩, ⟨(9789751604541 : Int), 999999999999⟩⟩, ⟨⟨(7614308032337 : Int), 999999999999⟩, ⟨(5781452805003 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨78, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2255
namespace L2256
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨79, by decide⟩
  hi := CT755Cell12.leafHi ⟨79, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(26578564105271 : Int), 199999999999⟩, ⟨(33223205131589 : Int), 249999999999⟩⟩, ⟨⟨(107256192608961 : Int), 999999999999⟩, ⟨(154327938630469 : Int), 999999999999⟩⟩), (⟨⟨(133993141852861 : Int), 999999999999⟩, ⟨(66996570926431 : Int), 499999999999⟩⟩, ⟨⟨(109871086900449 : Int), 999999999999⟩, ⟨(77195641700999 : Int), 499999999999⟩⟩), (⟨⟨(25640091470599 : Int), 199999999999⟩, ⟨(32050114338249 : Int), 249999999999⟩⟩, ⟨⟨(105962105441927 : Int), 999999999999⟩, ⟨(73557370027327 : Int), 499999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(13510005860203 : Int), 999999999999⟩, ⟨(3377501465051 : Int), 249999999999⟩⟩, ⟨⟨(2494005469233 : Int), 199999999999⟩, ⟨(452358116861 : Int), 31249999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(3035020135983 : Int), 249999999999⟩, ⟨(12140080543933 : Int), 999999999999⟩⟩, ⟨⟨(5227510083259 : Int), 499999999999⟩, ⟨(13618210768821 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(516578540017 : Int), 49999999999⟩, ⟨(10331570800341 : Int), 999999999999⟩⟩, ⟨⟨(2068026613299 : Int), 249999999999⟩, ⟨(12043876669573 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨79, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2256
namespace L2257
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨80, by decide⟩
  hi := CT755Cell12.leafHi ⟨80, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(69822187839977 : Int), 499999999999⟩, ⟨(27928875135991 : Int), 199999999999⟩⟩, ⟨⟨(4583063998199 : Int), 39999999999⟩, ⟨(16085181398059 : Int), 99999999999⟩⟩), (⟨⟨(35200149574159 : Int), 249999999999⟩, ⟨(140800598296637 : Int), 999999999999⟩⟩, ⟨⟨(23465156824227 : Int), 199999999999⟩, ⟨(10055369628521 : Int), 62499999999⟩⟩), (⟨⟨(7088298416339 : Int), 49999999999⟩, ⟨(141765968326781 : Int), 999999999999⟩⟩, ⟨⟨(119582914089353 : Int), 999999999999⟩, ⟨(80459782203841 : Int), 499999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(13989185409353 : Int), 999999999999⟩, ⟨(6994592704677 : Int), 499999999999⟩⟩, ⟨⟨(2616152332669 : Int), 199999999999⟩, ⟨(14842112084919 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(3035020135983 : Int), 249999999999⟩, ⟨(12140080543933 : Int), 999999999999⟩⟩, ⟨⟨(5227510083259 : Int), 499999999999⟩, ⟨(13618210768821 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨80, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2257
namespace L2258
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨81, by decide⟩
  hi := CT755Cell12.leafHi ⟨81, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(32973865177547 : Int), 249999999999⟩, ⟨(131895460710189 : Int), 999999999999⟩⟩, ⟨⟨(105192117086047 : Int), 999999999999⟩, ⟨(154037150112761 : Int), 999999999999⟩⟩), (⟨⟨(66493762065889 : Int), 499999999999⟩, ⟨(132987524131779 : Int), 999999999999⟩⟩, ⟨⟨(21559410628461 : Int), 199999999999⟩, ⟨(19264263580541 : Int), 124999999999⟩⟩), (⟨⟨(12723831369413 : Int), 99999999999⟩, ⟨(127238313694131 : Int), 999999999999⟩⟩, ⟨⟨(52000186175247 : Int), 499999999999⟩, ⟨(9177737052239 : Int), 62499999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(13510005860203 : Int), 999999999999⟩, ⟨(3377501465051 : Int), 249999999999⟩⟩, ⟨⟨(2494005469233 : Int), 199999999999⟩, ⟨(452358116861 : Int), 31249999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(3035020135983 : Int), 249999999999⟩, ⟨(12140080543933 : Int), 999999999999⟩⟩, ⟨⟨(5227510083259 : Int), 499999999999⟩, ⟨(13618210768821 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(1776580940501 : Int), 199999999999⟩, ⟨(4441452351253 : Int), 499999999999⟩⟩, ⟨⟨(6144015328407 : Int), 999999999999⟩, ⟨(1369666174839 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨81, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2258
namespace L2259
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨82, by decide⟩
  hi := CT755Cell12.leafHi ⟨82, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(139070041140463 : Int), 999999999999⟩, ⟨(8691877571279 : Int), 62499999999⟩⟩, ⟨⟨(353365406591 : Int), 3124999999⟩, ⟨(80458934498783 : Int), 499999999999⟩⟩), (⟨⟨(35055377100529 : Int), 249999999999⟩, ⟨(140221508402117 : Int), 999999999999⟩⟩, ⟨⟨(11582028325107 : Int), 99999999999⟩, ⟨(80482614310129 : Int), 499999999999⟩⟩), (⟨⟨(14118290802279 : Int), 99999999999⟩, ⟨(141182908022791 : Int), 999999999999⟩⟩, ⟨⟨(118099206831451 : Int), 999999999999⟩, ⟨(16099007541251 : Int), 99999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(13989185409353 : Int), 999999999999⟩, ⟨(6994592704677 : Int), 499999999999⟩⟩, ⟨⟨(2616152332669 : Int), 199999999999⟩, ⟨(14842112084919 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(3035020135983 : Int), 249999999999⟩, ⟨(12140080543933 : Int), 999999999999⟩⟩, ⟨⟨(5227510083259 : Int), 499999999999⟩, ⟨(13618210768821 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(489487580227 : Int), 49999999999⟩, ⟨(9789751604541 : Int), 999999999999⟩⟩, ⟨⟨(7614308032337 : Int), 999999999999⟩, ⟨(5781452805003 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨82, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2259
namespace L2261
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨1, by decide⟩
  hi := CT755Cell13.leafHi ⟨1, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(12587608976953 : Int), 124999999999⟩, ⟨(32224278981 : Int), 319999999⟩⟩, ⟨⟨(82413229229971 : Int), 999999999999⟩, ⟨(116143836757453 : Int), 999999999999⟩⟩), (⟨⟨(83581506582863 : Int), 999999999999⟩, ⟨(5223844161429 : Int), 62499999999⟩⟩, ⟨⟨(3380276753599 : Int), 49999999999⟩, ⟨(96959930450437 : Int), 999999999999⟩⟩), (⟨⟨(5274579347983 : Int), 62499999999⟩, ⟨(84393269567729 : Int), 999999999999⟩⟩, ⟨⟨(67203705018933 : Int), 999999999999⟩, ⟨(12328897664881 : Int), 124999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(5358016693577 : Int), 499999999999⟩, ⟨(2143206677431 : Int), 199999999999⟩⟩, ⟨⟨(921203661397 : Int), 99999999999⟩, ⟨(12033500094823 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(11239972103413 : Int), 999999999999⟩, ⟨(5619986051707 : Int), 499999999999⟩⟩, ⟨⟨(1984363673359 : Int), 199999999999⟩, ⟨(6209498088963 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨1, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2261
namespace L2262
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨2, by decide⟩
  hi := CT755Cell13.leafHi ⟨2, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(115869607 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(106507349359471 : Int), 999999999999⟩, ⟨(6656709334967 : Int), 62499999999⟩⟩, ⟨⟨(89581141486431 : Int), 999999999999⟩, ⟨(60545127849293 : Int), 499999999999⟩⟩), (⟨⟨(148377482513 : Int), 1599999999⟩, ⟨(46367963285313 : Int), 499999999999⟩⟩, ⟨⟨(774537927267 : Int), 9999999999⟩, ⟨(52916949425667 : Int), 499999999999⟩⟩), (⟨⟨(89259440195267 : Int), 999999999999⟩, ⟨(22314860048817 : Int), 249999999999⟩⟩, ⟨⟨(73152628178563 : Int), 999999999999⟩, ⟨(102874624269127 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11367486674613 : Int), 999999999999⟩, ⟨(5683743337307 : Int), 499999999999⟩⟩, ⟨⟨(5020157103833 : Int), 499999999999⟩, ⟨(2511028452299 : Int), 199999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(5934141578491 : Int), 499999999999⟩, ⟨(11868283156983 : Int), 999999999999⟩⟩, ⟨⟨(10692639915199 : Int), 999999999999⟩, ⟨(2587506458601 : Int), 199999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨2, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2262
namespace L2263
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨3, by decide⟩
  hi := CT755Cell13.leafHi ⟨3, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(310959062521 : Int), 3124999999⟩, ⟨(99506900006721 : Int), 999999999999⟩⟩, ⟨⟨(82526051626023 : Int), 999999999999⟩, ⟨(113985512679963 : Int), 999999999999⟩⟩), (⟨⟨(1719784534597 : Int), 19999999999⟩, ⟨(85989226729851 : Int), 999999999999⟩⟩, ⟨⟨(70712039935121 : Int), 999999999999⟩, ⟨(98934835297833 : Int), 999999999999⟩⟩), (⟨⟨(23143709118889 : Int), 249999999999⟩, ⟨(92574836475557 : Int), 999999999999⟩⟩, ⟨⟨(18877853870129 : Int), 249999999999⟩, ⟨(53474823115839 : Int), 499999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2895105513977 : Int), 249999999999⟩, ⟨(11580422055909 : Int), 999999999999⟩⟩, ⟨⟨(5162767278847 : Int), 499999999999⟩, ⟨(2542405837657 : Int), 199999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(2656039472671 : Int), 249999999999⟩, ⟨(2124831578137 : Int), 199999999999⟩⟩, ⟨⟨(455619876569 : Int), 49999999999⟩, ⟨(11946115393821 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨3, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2263
namespace L2264
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨4, by decide⟩
  hi := CT755Cell13.leafHi ⟨4, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(115869607 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(105076255546013 : Int), 999999999999⟩, ⟨(52538127773007 : Int), 499999999999⟩⟩, ⟨⟨(89258512812537 : Int), 999999999999⟩, ⟨(118806383875769 : Int), 999999999999⟩⟩), (⟨⟨(95254808714187 : Int), 999999999999⟩, ⟨(23813702178547 : Int), 249999999999⟩⟩, ⟨⟨(80604174448957 : Int), 999999999999⟩, ⟨(107934814715897 : Int), 999999999999⟩⟩), (⟨⟨(97756207599463 : Int), 999999999999⟩, ⟨(12219525949933 : Int), 124999999999⟩⟩, ⟨⟨(2556013182339 : Int), 31249999999⟩, ⟨(27864125657879 : Int), 249999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3042732575001 : Int), 249999999999⟩, ⟨(2434186060001 : Int), 199999999999⟩⟩, ⟨⟨(11050092351439 : Int), 999999999999⟩, ⟨(3299228581803 : Int), 249999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(5656789089323 : Int), 499999999999⟩, ⟨(11313578178647 : Int), 999999999999⟩⟩, ⟨⟨(9980457430207 : Int), 999999999999⟩, ⟨(12505381717187 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨4, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2264
end

end P2LmainB35
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
