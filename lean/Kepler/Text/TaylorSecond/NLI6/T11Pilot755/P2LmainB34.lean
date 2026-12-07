/-
P2LmainB34 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `main` leaf batch 34: 25 leaves (global indices 2203–2238), cells [12].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT12

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2LmainB34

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

namespace L2203
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨26, by decide⟩
  hi := CT755Cell12.leafHi ⟨26, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(56499578365647 : Int), 499999999999⟩, ⟨(22599831346259 : Int), 199999999999⟩⟩, ⟨⟨(92962823978941 : Int), 999999999999⟩, ⟨(64991407512509 : Int), 499999999999⟩⟩), (⟨⟨(104439141116327 : Int), 999999999999⟩, ⟨(13054892639541 : Int), 124999999999⟩⟩, ⟨⟨(2082583253929 : Int), 24999999999⟩, ⟨(1905713524597 : Int), 15624999999⟩⟩), (⟨⟨(18939991527403 : Int), 199999999999⟩, ⟨(11837494704627 : Int), 124999999999⟩⟩, ⟨⟨(37869878159947 : Int), 499999999999⟩, ⟨(55226020283713 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11278369051187 : Int), 999999999999⟩, ⟨(2819592262797 : Int), 249999999999⟩⟩, ⟨⟨(2389997207767 : Int), 249999999999⟩, ⟨(12767530319503 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(12595249199053 : Int), 999999999999⟩, ⟨(6297624599527 : Int), 499999999999⟩⟩, ⟨⟨(2269443939317 : Int), 199999999999⟩, ⟨(13730302616111 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨26, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2203
namespace L2204
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨27, by decide⟩
  hi := CT755Cell12.leafHi ⟨27, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(27952912779133 : Int), 249999999999⟩, ⟨(111811651116533 : Int), 999999999999⟩⟩, ⟨⟨(93240355205399 : Int), 999999999999⟩, ⟨(63855161913469 : Int), 499999999999⟩⟩), (⟨⟨(3362320075609 : Int), 31249999999⟩, ⟨(107594242419489 : Int), 999999999999⟩⟩, ⟨⟨(87354072966819 : Int), 999999999999⟩, ⟨(15573569326223 : Int), 124999999999⟩⟩), (⟨⟨(20804477513571 : Int), 199999999999⟩, ⟨(6501399222991 : Int), 62499999999⟩⟩, ⟨⟨(17069900410953 : Int), 199999999999⟩, ⟨(11981976769147 : Int), 99999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3029962104619 : Int), 249999999999⟩, ⟨(12119848418477 : Int), 999999999999⟩⟩, ⟨⟨(5331118084967 : Int), 499999999999⟩, ⟨(13420065992023 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(3027183701259 : Int), 249999999999⟩, ⟨(12108734805037 : Int), 999999999999⟩⟩, ⟨⟨(5355372304903 : Int), 499999999999⟩, ⟨(1670155620841 : Int), 124999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨27, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2204
namespace L2205
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨28, by decide⟩
  hi := CT755Cell12.leafHi ⟨28, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(30555743424301 : Int), 249999999999⟩, ⟨(24444594739441 : Int), 199999999999⟩⟩, ⟨⟨(104023663117647 : Int), 999999999999⟩, ⟨(69021714174529 : Int), 499999999999⟩⟩), (⟨⟨(112964227051477 : Int), 999999999999⟩, ⟨(56482113525739 : Int), 499999999999⟩⟩, ⟨⟨(93474516258049 : Int), 999999999999⟩, ⟨(129554420985929 : Int), 999999999999⟩⟩), (⟨⟨(873712819081 : Int), 7999999999⟩, ⟨(54607051192563 : Int), 499999999999⟩⟩, ⟨⟨(22815407378691 : Int), 249999999999⟩, ⟨(124606401512471 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3029962104619 : Int), 249999999999⟩, ⟨(12119848418477 : Int), 999999999999⟩⟩, ⟨⟨(5331118084967 : Int), 499999999999⟩, ⟨(13420065992023 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(12595249199053 : Int), 999999999999⟩, ⟨(6297624599527 : Int), 499999999999⟩⟩, ⟨⟨(2269443939317 : Int), 199999999999⟩, ⟨(13730302616111 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨28, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2205
namespace L2208
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨31, by decide⟩
  hi := CT755Cell12.leafHi ⟨31, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(30252127702427 : Int), 249999999999⟩, ⟨(121008510809709 : Int), 999999999999⟩⟩, ⟨⟨(2550187132253 : Int), 24999999999⟩, ⟨(137406667675017 : Int), 999999999999⟩⟩), (⟨⟨(111841763268943 : Int), 999999999999⟩, ⟨(6990110204309 : Int), 62499999999⟩⟩, ⟨⟨(18315665880209 : Int), 199999999999⟩, ⟨(128959565780623 : Int), 999999999999⟩⟩), (⟨⟨(54064450770867 : Int), 499999999999⟩, ⟨(21625780308347 : Int), 199999999999⟩⟩, ⟨⟨(89447911030609 : Int), 999999999999⟩, ⟨(62013687822739 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3029962104619 : Int), 249999999999⟩, ⟨(12119848418477 : Int), 999999999999⟩⟩, ⟨⟨(5331118084967 : Int), 499999999999⟩, ⟨(13420065992023 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(12595249199053 : Int), 999999999999⟩, ⟨(6297624599527 : Int), 499999999999⟩⟩, ⟨⟨(2269443939317 : Int), 199999999999⟩, ⟨(13730302616111 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨31, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2208
namespace L2210
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨33, by decide⟩
  hi := CT755Cell12.leafHi ⟨33, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(60358363182667 : Int), 499999999999⟩, ⟨(24143345273067 : Int), 199999999999⟩⟩, ⟨⟨(101807132454953 : Int), 999999999999⟩, ⟨(34260366889113 : Int), 249999999999⟩⟩), (⟨⟨(119335067649191 : Int), 999999999999⟩, ⟨(14916883456149 : Int), 124999999999⟩⟩, ⟨⟨(98590757619283 : Int), 999999999999⟩, ⟨(136972914306917 : Int), 999999999999⟩⟩), (⟨⟨(101167736145683 : Int), 999999999999⟩, ⟨(25291934036421 : Int), 249999999999⟩⟩, ⟨⟨(41541939743221 : Int), 499999999999⟩, ⟨(23295399239479 : Int), 199999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1520071893621 : Int), 124999999999⟩, ⟨(12160575148969 : Int), 999999999999⟩⟩, ⟨⟨(5385293037891 : Int), 499999999999⟩, ⟨(6703611927379 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6659032632601 : Int), 499999999999⟩, ⟨(13318065265203 : Int), 999999999999⟩⟩, ⟨⟨(12284752900759 : Int), 999999999999⟩, ⟨(7138392168123 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨33, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2210
namespace L2211
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨34, by decide⟩
  hi := CT755Cell12.leafHi ⟨34, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(1947153760199 : Int), 15624999999⟩, ⟨(124617840652737 : Int), 999999999999⟩⟩, ⟨⟨(98512676053993 : Int), 999999999999⟩, ⟨(36532917583481 : Int), 249999999999⟩⟩), (⟨⟨(125649647090361 : Int), 999999999999⟩, ⟨(62824823545181 : Int), 499999999999⟩⟩, ⟨⟨(50479285378119 : Int), 499999999999⟩, ⟨(146229390406727 : Int), 999999999999⟩⟩), (⟨⟨(354924954673 : Int), 3124999999⟩, ⟨(113575985495361 : Int), 999999999999⟩⟩, ⟨⟨(91432834589131 : Int), 999999999999⟩, ⟨(16507122383933 : Int), 124999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(6453313454889 : Int), 499999999999⟩, ⟨(12906626909779 : Int), 999999999999⟩⟩, ⟨⟨(731903149157 : Int), 62499999999⟩, ⟨(3500244528257 : Int), 249999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6559792872617 : Int), 499999999999⟩, ⟨(2623917149047 : Int), 199999999999⟩⟩, ⟨⟨(1468528870809 : Int), 124999999999⟩, ⟨(359014388127 : Int), 24999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(9372058227937 : Int), 999999999999⟩, ⟨(4686029113969 : Int), 499999999999⟩⟩, ⟨⟨(6811937747559 : Int), 999999999999⟩, ⟨(11369628620983 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨34, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2211
namespace L2214
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨37, by decide⟩
  hi := CT755Cell12.leafHi ⟨37, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(64297901754511 : Int), 499999999999⟩, ⟨(128595803509023 : Int), 999999999999⟩⟩, ⟨⟨(109808366066837 : Int), 999999999999⟩, ⟨(36242140615237 : Int), 249999999999⟩⟩), (⟨⟨(31780991278517 : Int), 249999999999⟩, ⟨(127123965114069 : Int), 999999999999⟩⟩, ⟨⟨(665169596043 : Int), 6249999999⟩, ⟨(9055874705441 : Int), 62499999999⟩⟩), (⟨⟨(114908636452633 : Int), 999999999999⟩, ⟨(57454318226317 : Int), 499999999999⟩⟩, ⟨⟨(481802457249 : Int), 4999999999⟩, ⟨(65426762777857 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(6453313454889 : Int), 499999999999⟩, ⟨(12906626909779 : Int), 999999999999⟩⟩, ⟨⟨(731903149157 : Int), 62499999999⟩, ⟨(3500244528257 : Int), 249999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6659032632601 : Int), 499999999999⟩, ⟨(13318065265203 : Int), 999999999999⟩⟩, ⟨⟨(12284752900759 : Int), 999999999999⟩, ⟨(7138392168123 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨37, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2214
namespace L2216
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨39, by decide⟩
  hi := CT755Cell12.leafHi ⟨39, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(112816731083543 : Int), 999999999999⟩, ⟨(14102091385443 : Int), 124999999999⟩⟩, ⟨⟨(9167420719173 : Int), 99999999999⟩, ⟨(130579743300869 : Int), 999999999999⟩⟩), (⟨⟨(4170821389733 : Int), 39999999999⟩, ⟨(52135267371663 : Int), 499999999999⟩⟩, ⟨⟨(41027624008303 : Int), 499999999999⟩, ⟨(30630484309193 : Int), 249999999999⟩⟩), (⟨⟨(94547074185371 : Int), 999999999999⟩, ⟨(23636768546343 : Int), 249999999999⟩⟩, ⟨⟨(74629972955673 : Int), 999999999999⟩, ⟨(55472212887769 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11278369051187 : Int), 999999999999⟩, ⟨(2819592262797 : Int), 249999999999⟩⟩, ⟨⟨(2389997207767 : Int), 249999999999⟩, ⟨(12767530319503 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(5769810242151 : Int), 499999999999⟩, ⟨(11539620484303 : Int), 999999999999⟩⟩, ⟨⟨(9984301936877 : Int), 999999999999⟩, ⟨(100850689703 : Int), 7812499999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨39, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2216
namespace L2217
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨40, by decide⟩
  hi := CT755Cell12.leafHi ⟨40, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(27841813212183 : Int), 249999999999⟩, ⟨(111367252848733 : Int), 999999999999⟩⟩, ⟨⟨(9156971314661 : Int), 99999999999⟩, ⟨(128141787284221 : Int), 999999999999⟩⟩), (⟨⟨(107166606350447 : Int), 999999999999⟩, ⟨(6697912896903 : Int), 62499999999⟩⟩, ⟨⟨(10713551733361 : Int), 124999999999⟩, ⟨(31248430786367 : Int), 249999999999⟩⟩), (⟨⟨(103608947927299 : Int), 999999999999⟩, ⟨(1036089479273 : Int), 9999999999⟩⟩, ⟨⟨(4187207669593 : Int), 49999999999⟩, ⟨(120235373139041 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3029962104619 : Int), 249999999999⟩, ⟨(12119848418477 : Int), 999999999999⟩⟩, ⟨⟨(5331118084967 : Int), 499999999999⟩, ⟨(13420065992023 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(10959616573903 : Int), 999999999999⟩, ⟨(684976035869 : Int), 62499999999⟩⟩, ⟨⟨(2297778809993 : Int), 249999999999⟩, ⟨(12479975622553 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨40, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2217
namespace L2218
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨41, by decide⟩
  hi := CT755Cell12.leafHi ⟨41, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(122150464353283 : Int), 999999999999⟩, ⟨(30537616088321 : Int), 249999999999⟩⟩, ⟨⟨(103122624408571 : Int), 999999999999⟩, ⟨(138590029289753 : Int), 999999999999⟩⟩), (⟨⟨(112897210501787 : Int), 999999999999⟩, ⟨(28224302625447 : Int), 249999999999⟩⟩, ⟨⟨(92611045772223 : Int), 999999999999⟩, ⟨(32514183904053 : Int), 249999999999⟩⟩), (⟨⟨(54574655307111 : Int), 499999999999⟩, ⟨(109149310614223 : Int), 999999999999⟩⟩, ⟨⟨(9044689031169 : Int), 99999999999⟩, ⟨(125085986617467 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3029962104619 : Int), 249999999999⟩, ⟨(12119848418477 : Int), 999999999999⟩⟩, ⟨⟨(5331118084967 : Int), 499999999999⟩, ⟨(13420065992023 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(5769810242151 : Int), 499999999999⟩, ⟨(11539620484303 : Int), 999999999999⟩⟩, ⟨⟨(9984301936877 : Int), 999999999999⟩, ⟨(100850689703 : Int), 7812499999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨41, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2218
namespace L2221
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨44, by decide⟩
  hi := CT755Cell12.leafHi ⟨44, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(15116085873671 : Int), 124999999999⟩, ⟨(120928686989369 : Int), 999999999999⟩⟩, ⟨⟨(101008696024107 : Int), 999999999999⟩, ⟨(138002673892411 : Int), 999999999999⟩⟩), (⟨⟨(111767986335751 : Int), 999999999999⟩, ⟨(13970998291969 : Int), 124999999999⟩⟩, ⟨⟨(90620567366273 : Int), 999999999999⟩, ⟨(129507058916927 : Int), 999999999999⟩⟩), (⟨⟨(54028786907423 : Int), 499999999999⟩, ⟨(108057573814847 : Int), 999999999999⟩⟩, ⟨⟨(4427456219599 : Int), 49999999999⟩, ⟨(124546903160679 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3029962104619 : Int), 249999999999⟩, ⟨(12119848418477 : Int), 999999999999⟩⟩, ⟨⟨(5331118084967 : Int), 499999999999⟩, ⟨(13420065992023 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(5769810242151 : Int), 499999999999⟩, ⟨(11539620484303 : Int), 999999999999⟩⟩, ⟨⟨(9984301936877 : Int), 999999999999⟩, ⟨(100850689703 : Int), 7812499999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨44, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2221
namespace L2223
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨46, by decide⟩
  hi := CT755Cell12.leafHi ⟨46, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(60591547395943 : Int), 499999999999⟩, ⟨(121183094791887 : Int), 999999999999⟩⟩, ⟨⟨(12757480659741 : Int), 124999999999⟩, ⟨(27535048871229 : Int), 199999999999⟩⟩), (⟨⟨(119796098273593 : Int), 999999999999⟩, ⟨(59898049136797 : Int), 499999999999⟩⟩, ⟨⟨(988257713151 : Int), 9999999999⟩, ⟨(17200870820583 : Int), 124999999999⟩⟩), (⟨⟨(101558580391917 : Int), 999999999999⟩, ⟨(50779290195959 : Int), 499999999999⟩⟩, ⟨⟨(83294251881609 : Int), 999999999999⟩, ⟨(58502901863767 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1520071893621 : Int), 124999999999⟩, ⟨(12160575148969 : Int), 999999999999⟩⟩, ⟨⟨(5385293037891 : Int), 499999999999⟩, ⟨(6703611927379 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1546188606953 : Int), 124999999999⟩, ⟨(19791214169 : Int), 1599999999⟩⟩, ⟨⟨(1386840676353 : Int), 124999999999⟩, ⟨(1352466512403 : Int), 99999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨46, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2223
namespace L2224
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨47, by decide⟩
  hi := CT755Cell12.leafHi ⟨47, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3906734522479 : Int), 31249999999⟩, ⟨(125015504719329 : Int), 999999999999⟩⟩, ⟨⟨(98504783970423 : Int), 999999999999⟩, ⟨(146814714437611 : Int), 999999999999⟩⟩), (⟨⟨(6302530186099 : Int), 49999999999⟩, ⟨(126050603721981 : Int), 999999999999⟩⟩, ⟨⟨(12621293061831 : Int), 124999999999⟩, ⟨(73454916326247 : Int), 499999999999⟩⟩), (⟨⟨(113938414245711 : Int), 999999999999⟩, ⟨(7121150890357 : Int), 62499999999⟩⟩, ⟨⟨(22864563837051 : Int), 249999999999⟩, ⟨(132662398630197 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(6453313454889 : Int), 499999999999⟩, ⟨(12906626909779 : Int), 999999999999⟩⟩, ⟨⟨(731903149157 : Int), 62499999999⟩, ⟨(3500244528257 : Int), 249999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(3035020135983 : Int), 249999999999⟩, ⟨(12140080543933 : Int), 999999999999⟩⟩, ⟨⟨(5227510083259 : Int), 499999999999⟩, ⟨(13618210768821 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(9372058227937 : Int), 999999999999⟩, ⟨(4686029113969 : Int), 499999999999⟩⟩, ⟨⟨(6811937747559 : Int), 999999999999⟩, ⟨(11369628620983 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨47, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2224
namespace L2227
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨50, by decide⟩
  hi := CT755Cell12.leafHi ⟨50, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(129186528924153 : Int), 999999999999⟩, ⟨(64593264462077 : Int), 499999999999⟩⟩, ⟨⟨(1722406507963 : Int), 15624999999⟩, ⟨(3642353301361 : Int), 24999999999⟩⟩), (⟨⟨(2554158588077 : Int), 19999999999⟩, ⟨(127707929403851 : Int), 999999999999⟩⟩, ⟨⟨(21367032231249 : Int), 199999999999⟩, ⟨(145618950710259 : Int), 999999999999⟩⟩), (⟨⟨(577182438371 : Int), 4999999999⟩, ⟨(115436487674201 : Int), 999999999999⟩⟩, ⟨⟨(1511605973349 : Int), 15624999999⟩, ⟨(131499047323783 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(6453313454889 : Int), 499999999999⟩, ⟨(12906626909779 : Int), 999999999999⟩⟩, ⟨⟨(731903149157 : Int), 62499999999⟩, ⟨(3500244528257 : Int), 249999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1546188606953 : Int), 124999999999⟩, ⟨(19791214169 : Int), 1599999999⟩⟩, ⟨⟨(1386840676353 : Int), 124999999999⟩, ⟨(1352466512403 : Int), 99999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨50, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2227
namespace L2228
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨51, by decide⟩
  hi := CT755Cell12.leafHi ⟨51, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(620476994667 : Int), 4999999999⟩, ⟨(124095398933401 : Int), 999999999999⟩⟩, ⟨⟨(99127821387143 : Int), 999999999999⟩, ⟨(144820616971197 : Int), 999999999999⟩⟩), (⟨⟨(116983385602863 : Int), 999999999999⟩, ⟨(7311461600179 : Int), 62499999999⟩⟩, ⟨⟨(94139618967643 : Int), 999999999999⟩, ⟨(136043953025643 : Int), 999999999999⟩⟩), (⟨⟨(7482104204187 : Int), 62499999999⟩, ⟨(119713667266993 : Int), 999999999999⟩⟩, ⟨⟨(49002736822217 : Int), 499999999999⟩, ⟨(69024726360839 : Int), 499999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(3362275912709 : Int), 249999999999⟩, ⟨(13449103650837 : Int), 999999999999⟩⟩, ⟨⟨(1552205538273 : Int), 124999999999⟩, ⟨(14406904174977 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨51, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2228
namespace L2229
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨52, by decide⟩
  hi := CT755Cell12.leafHi ⟨52, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(130279014349961 : Int), 999999999999⟩, ⟨(65139507174981 : Int), 499999999999⟩⟩, ⟨⟨(105843822913047 : Int), 999999999999⟩, ⟨(75402798872367 : Int), 499999999999⟩⟩), (⟨⟨(122812612737091 : Int), 999999999999⟩, ⟨(30703153184273 : Int), 249999999999⟩⟩, ⟨⟨(20104371148973 : Int), 199999999999⟩, ⟨(28327535870407 : Int), 199999999999⟩⟩), (⟨⟨(66129160347673 : Int), 499999999999⟩, ⟨(132258320695347 : Int), 999999999999⟩⟩, ⟨⟨(55282963291217 : Int), 499999999999⟩, ⟨(150863191883487 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6959966470729 : Int), 499999999999⟩, ⟨(13919932941459 : Int), 999999999999⟩⟩, ⟨⟨(13019666962073 : Int), 999999999999⟩, ⟨(14765410200401 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨52, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2229
namespace L2230
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨53, by decide⟩
  hi := CT755Cell12.leafHi ⟨53, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(123158871775027 : Int), 999999999999⟩, ⟨(30789717943757 : Int), 249999999999⟩⟩, ⟨⟨(97175914136637 : Int), 999999999999⟩, ⟨(72272154225373 : Int), 499999999999⟩⟩), (⟨⟨(58050265808017 : Int), 499999999999⟩, ⟨(23220106323207 : Int), 199999999999⟩⟩, ⟨⟨(92294178398243 : Int), 999999999999⟩, ⟨(135795624071047 : Int), 999999999999⟩⟩), (⟨⟨(59405104151229 : Int), 499999999999⟩, ⟨(118810208302459 : Int), 999999999999⟩⟩, ⟨⟨(12019020609831 : Int), 124999999999⟩, ⟨(137791481532409 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(3362275912709 : Int), 249999999999⟩, ⟨(13449103650837 : Int), 999999999999⟩⟩, ⟨⟨(1552205538273 : Int), 124999999999⟩, ⟨(14406904174977 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨53, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2230
namespace L2231
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨54, by decide⟩
  hi := CT755Cell12.leafHi ⟨54, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(129736865765953 : Int), 999999999999⟩, ⟨(64868432882977 : Int), 499999999999⟩⟩, ⟨⟨(104424678439691 : Int), 999999999999⟩, ⟨(75430092155441 : Int), 499999999999⟩⟩), (⟨⟨(61150767575801 : Int), 499999999999⟩, ⟨(122301535151603 : Int), 999999999999⟩⟩, ⟨⟨(49589699385449 : Int), 499999999999⟩, ⟨(141699604305449 : Int), 999999999999⟩⟩), (⟨⟨(131707935342447 : Int), 999999999999⟩, ⟨(8231745958903 : Int), 62499999999⟩⟩, ⟨⟨(54581443982213 : Int), 499999999999⟩, ⟨(4716309836331 : Int), 31249999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6959966470729 : Int), 499999999999⟩, ⟨(13919932941459 : Int), 999999999999⟩⟩, ⟨⟨(13019666962073 : Int), 999999999999⟩, ⟨(14765410200401 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨54, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2231
namespace L2232
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨55, by decide⟩
  hi := CT755Cell12.leafHi ⟨55, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(2621578038229 : Int), 19999999999⟩, ⟨(131078901911451 : Int), 999999999999⟩⟩, ⟨⟨(26502749631319 : Int), 249999999999⟩, ⟨(152069146260171 : Int), 999999999999⟩⟩), (⟨⟨(132164204418063 : Int), 999999999999⟩, ⟨(8260262776129 : Int), 62499999999⟩⟩, ⟨⟨(108610814399447 : Int), 999999999999⟩, ⟨(30422652648583 : Int), 199999999999⟩⟩), (⟨⟨(31612646770191 : Int), 249999999999⟩, ⟨(25290117416153 : Int), 199999999999⟩⟩, ⟨⟨(13091325793283 : Int), 124999999999⟩, ⟨(144951723137341 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(7037221343651 : Int), 499999999999⟩, ⟨(14074442687303 : Int), 999999999999⟩⟩, ⟨⟨(3305528966359 : Int), 249999999999⟩, ⟨(14878021574031 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨55, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2232
namespace L2233
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨56, by decide⟩
  hi := CT755Cell12.leafHi ⟨56, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(137480365290393 : Int), 999999999999⟩, ⟨(68740182645197 : Int), 499999999999⟩⟩, ⟨⟨(56474392135307 : Int), 499999999999⟩, ⟨(158253827165571 : Int), 999999999999⟩⟩), (⟨⟨(69309335204777 : Int), 499999999999⟩, ⟨(27723734081911 : Int), 199999999999⟩⟩, ⟨⟨(722962375843 : Int), 6249999999⟩, ⟨(158271292065177 : Int), 999999999999⟩⟩), (⟨⟨(139569080504757 : Int), 999999999999⟩, ⟨(69784540252379 : Int), 499999999999⟩⟩, ⟨⟨(58942461501503 : Int), 499999999999⟩, ⟨(158310458891579 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1450291556059 : Int), 99999999999⟩, ⟨(14502915560591 : Int), 999999999999⟩⟩, ⟨⟨(13759490597637 : Int), 999999999999⟩, ⟨(15210047271747 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨56, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2233
namespace L2234
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨57, by decide⟩
  hi := CT755Cell12.leafHi ⟨57, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(32494045810633 : Int), 249999999999⟩, ⟨(129976183242533 : Int), 999999999999⟩⟩, ⟨⟨(25965395756679 : Int), 249999999999⟩, ⟨(75829394023323 : Int), 499999999999⟩⟩), (⟨⟨(65526177748843 : Int), 499999999999⟩, ⟨(131052355497687 : Int), 999999999999⟩⟩, ⟨⟨(53224695962747 : Int), 499999999999⟩, ⟨(4741147870151 : Int), 31249999999⟩⟩), (⟨⟨(5015472188999 : Int), 39999999999⟩, ⟨(7836675295311 : Int), 62499999999⟩⟩, ⟨⟨(102684368012443 : Int), 999999999999⟩, ⟨(144567016169539 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(7037221343651 : Int), 499999999999⟩, ⟨(14074442687303 : Int), 999999999999⟩⟩, ⟨⟨(3305528966359 : Int), 249999999999⟩, ⟨(14878021574031 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨57, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2234
namespace L2235
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨58, by decide⟩
  hi := CT755Cell12.leafHi ⟨58, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(136785038896469 : Int), 999999999999⟩, ⟨(13678503889647 : Int), 99999999999⟩⟩, ⟨⟨(55666750369343 : Int), 499999999999⟩, ⟨(158193379586777 : Int), 999999999999⟩⟩), (⟨⟨(137917586876477 : Int), 999999999999⟩, ⟨(68958793438239 : Int), 499999999999⟩⟩, ⟨⟨(1425637373143 : Int), 12499999999⟩, ⟨(31644837337909 : Int), 199999999999⟩⟩), (⟨⟨(138863190138189 : Int), 999999999999⟩, ⟨(13886319013819 : Int), 99999999999⟩⟩, ⟨⟨(726682678717 : Int), 6249999999⟩, ⟨(158263822880337 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1450291556059 : Int), 99999999999⟩, ⟨(14502915560591 : Int), 999999999999⟩⟩, ⟨⟨(13759490597637 : Int), 999999999999⟩, ⟨(15210047271747 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨58, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2235
namespace L2236
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨59, by decide⟩
  hi := CT755Cell12.leafHi ⟨59, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(123949839910127 : Int), 999999999999⟩, ⟨(7746864994383 : Int), 62499999999⟩⟩, ⟨⟨(1957996192187 : Int), 19999999999⟩, ⟨(145405477565137 : Int), 999999999999⟩⟩), (⟨⟨(7302885543223 : Int), 62499999999⟩, ⟨(116846168691569 : Int), 999999999999⟩⟩, ⟨⟨(18599849549821 : Int), 199999999999⟩, ⟨(68295670056559 : Int), 499999999999⟩⟩), (⟨⟨(59786623921333 : Int), 499999999999⟩, ⟨(119573247842667 : Int), 999999999999⟩⟩, ⟨⟨(19369402973507 : Int), 199999999999⟩, ⟨(138622432926763 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(3362275912709 : Int), 249999999999⟩, ⟨(13449103650837 : Int), 999999999999⟩⟩, ⟨⟨(1552205538273 : Int), 124999999999⟩, ⟨(14406904174977 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨59, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2236
namespace L2237
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨60, by decide⟩
  hi := CT755Cell12.leafHi ⟨60, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(65043465387469 : Int), 499999999999⟩, ⟨(130086930774939 : Int), 999999999999⟩⟩, ⟨⟨(3267064536327 : Int), 31249999999⟩, ⟨(151378133744387 : Int), 999999999999⟩⟩), (⟨⟨(61315768817927 : Int), 499999999999⟩, ⟨(24526307527171 : Int), 199999999999⟩⟩, ⟨⟨(19863505578429 : Int), 199999999999⟩, ⟨(71086244624507 : Int), 499999999999⟩⟩), (⟨⟨(26412663765613 : Int), 199999999999⟩, ⟨(66031659414033 : Int), 499999999999⟩⟩, ⟨⟨(54636459094593 : Int), 499999999999⟩, ⟨(37865609157739 : Int), 249999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6959966470729 : Int), 499999999999⟩, ⟨(13919932941459 : Int), 999999999999⟩⟩, ⟨⟨(13019666962073 : Int), 999999999999⟩, ⟨(14765410200401 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨60, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2237
namespace L2238
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨61, by decide⟩
  hi := CT755Cell12.leafHi ⟨61, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(123070905950941 : Int), 999999999999⟩, ⟨(61535452975471 : Int), 499999999999⟩⟩, ⟨⟨(96071233896851 : Int), 999999999999⟩, ⟨(72565855952899 : Int), 499999999999⟩⟩), (⟨⟨(116017607188477 : Int), 999999999999⟩, ⟨(58008803594239 : Int), 499999999999⟩⟩, ⟨⟨(91269764167321 : Int), 999999999999⟩, ⟨(2726903042231 : Int), 19999999999⟩⟩), (⟨⟨(11872534849713 : Int), 99999999999⟩, ⟨(118725348497131 : Int), 999999999999⟩⟩, ⟨⟨(95115290524733 : Int), 999999999999⟩, ⟨(69181822504047 : Int), 499999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(3362275912709 : Int), 249999999999⟩, ⟨(13449103650837 : Int), 999999999999⟩⟩, ⟨⟨(1552205538273 : Int), 124999999999⟩, ⟨(14406904174977 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨61, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2238
end

end P2LmainB34
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
