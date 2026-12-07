/-
P2LmainB36 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `main` leaf batch 36: 25 leaves (global indices 2265–2298), cells [13].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT13

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2LmainB36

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

namespace L2265
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨5, by decide⟩
  hi := CT755Cell13.leafHi ⟨5, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(55289869 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(28095664912169 : Int), 249999999999⟩, ⟨(112382659648677 : Int), 999999999999⟩⟩, ⟨⟨(5774644997511 : Int), 62499999999⟩, ⟨(25863498617563 : Int), 199999999999⟩⟩), (⟨⟨(19118365140039 : Int), 199999999999⟩, ⟨(23897956425049 : Int), 249999999999⟩⟩, ⟨⟨(37189021757607 : Int), 499999999999⟩, ⟨(112887115846947 : Int), 999999999999⟩⟩), (⟨⟨(50210573863103 : Int), 499999999999⟩, ⟨(100421147726207 : Int), 999999999999⟩⟩, ⟨⟨(80897687298833 : Int), 999999999999⟩, ⟨(1459043887009 : Int), 12499999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11886881384539 : Int), 999999999999⟩, ⟨(594344069227 : Int), 49999999999⟩⟩, ⟨⟨(516158801187 : Int), 49999999999⟩, ⟨(414610998599 : Int), 31249999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(5783071164177 : Int), 499999999999⟩, ⟨(2313228465671 : Int), 199999999999⟩⟩, ⟨⟨(9919839575891 : Int), 999999999999⟩, ⟨(13005694118657 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨5, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2265
namespace L2268
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨8, by decide⟩
  hi := CT755Cell13.leafHi ⟨8, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(54150709874161 : Int), 499999999999⟩, ⟨(108301419748323 : Int), 999999999999⟩⟩, ⟨⟨(91337835741067 : Int), 999999999999⟩, ⟨(12294630861129 : Int), 99999999999⟩⟩), (⟨⟨(17977988997357 : Int), 199999999999⟩, ⟨(44944972493393 : Int), 499999999999⟩⟩, ⟨⟨(74982224286291 : Int), 999999999999⟩, ⟨(102655104405651 : Int), 999999999999⟩⟩), (⟨⟨(48387148451119 : Int), 499999999999⟩, ⟨(96774296902239 : Int), 999999999999⟩⟩, ⟨⟨(20036204211879 : Int), 249999999999⟩, ⟨(27734609937679 : Int), 249999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2895105513977 : Int), 249999999999⟩, ⟨(11580422055909 : Int), 999999999999⟩⟩, ⟨⟨(5162767278847 : Int), 499999999999⟩, ⟨(2542405837657 : Int), 199999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(11239972103413 : Int), 999999999999⟩, ⟨(5619986051707 : Int), 499999999999⟩⟩, ⟨⟨(1984363673359 : Int), 199999999999⟩, ⟨(6209498088963 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨8, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2268
namespace L2269
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨9, by decide⟩
  hi := CT755Cell13.leafHi ⟨9, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(115869607 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(28502278368101 : Int), 249999999999⟩, ⟨(22801822694481 : Int), 199999999999⟩⟩, ⟨⟨(98137050520223 : Int), 999999999999⟩, ⟨(127926835436191 : Int), 999999999999⟩⟩), (⟨⟨(24816927749453 : Int), 249999999999⟩, ⟨(99267710997813 : Int), 999999999999⟩⟩, ⟨⟨(21225296744371 : Int), 249999999999⟩, ⟨(2236063088851 : Int), 19999999999⟩⟩), (⟨⟨(20374897803517 : Int), 199999999999⟩, ⟨(50937244508793 : Int), 499999999999⟩⟩, ⟨⟨(43097919617737 : Int), 499999999999⟩, ⟨(115443060959421 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3042732575001 : Int), 249999999999⟩, ⟨(2434186060001 : Int), 199999999999⟩⟩, ⟨⟨(11050092351439 : Int), 999999999999⟩, ⟨(3299228581803 : Int), 249999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(5934141578491 : Int), 499999999999⟩, ⟨(11868283156983 : Int), 999999999999⟩⟩, ⟨⟨(10692639915199 : Int), 999999999999⟩, ⟨(2587506458601 : Int), 199999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨9, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2269
namespace L2271
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨11, by decide⟩
  hi := CT755Cell13.leafHi ⟨11, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(24985721360171 : Int), 249999999999⟩, ⟨(19988577088137 : Int), 199999999999⟩⟩, ⟨⟨(4083305575457 : Int), 49999999999⟩, ⟨(57679734160701 : Int), 499999999999⟩⟩), (⟨⟨(82952379525227 : Int), 999999999999⟩, ⟨(20738094881307 : Int), 249999999999⟩⟩, ⟨⟨(535749708013 : Int), 7999999999⟩, ⟨(96319187858557 : Int), 999999999999⟩⟩), (⟨⟨(10469754035267 : Int), 124999999999⟩, ⟨(83758032282137 : Int), 999999999999⟩⟩, ⟨⟨(13300326707761 : Int), 199999999999⟩, ⟨(6126386539561 : Int), 62499999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(273523774293 : Int), 24999999999⟩, ⟨(10940950971721 : Int), 999999999999⟩⟩, ⟨⟨(2453518979699 : Int), 249999999999⟩, ⟨(598106867941 : Int), 49999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(1246029506423 : Int), 124999999999⟩, ⟨(1993647210277 : Int), 199999999999⟩⟩, ⟨⟨(1030484643183 : Int), 124999999999⟩, ⟨(2858867231557 : Int), 249999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨11, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2271
namespace L2272
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨12, by decide⟩
  hi := CT755Cell13.leafHi ⟨12, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(49618531259047 : Int), 499999999999⟩, ⟨(19847412503619 : Int), 199999999999⟩⟩, ⟨⟨(1001611413941 : Int), 12499999999⟩, ⟨(230437379237 : Int), 1999999999⟩⟩), (⟨⟨(82366548020621 : Int), 999999999999⟩, ⟨(41183274010311 : Int), 499999999999⟩⟩, ⟨⟨(32846014824669 : Int), 499999999999⟩, ⟨(48096397230503 : Int), 499999999999⟩⟩), (⟨⟨(8316651104603 : Int), 99999999999⟩, ⟨(83166511046031 : Int), 999999999999⟩⟩, ⟨⟨(32602940253201 : Int), 499999999999⟩, ⟨(1529457677651 : Int), 15624999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(10471651469943 : Int), 999999999999⟩, ⟨(1308956433743 : Int), 124999999999⟩⟩, ⟨⟨(9213358178191 : Int), 999999999999⟩, ⟨(5797089789203 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(1246029506423 : Int), 124999999999⟩, ⟨(1993647210277 : Int), 199999999999⟩⟩, ⟨⟨(1030484643183 : Int), 124999999999⟩, ⟨(2858867231557 : Int), 249999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨12, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2272
namespace L2273
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨13, by decide⟩
  hi := CT755Cell13.leafHi ⟨13, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(115869607 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(21179083421149 : Int), 199999999999⟩, ⟨(52947708552873 : Int), 499999999999⟩⟩, ⟨⟨(87850970762817 : Int), 999999999999⟩, ⟨(121284317469449 : Int), 999999999999⟩⟩), (⟨⟨(3688124691467 : Int), 39999999999⟩, ⟨(23050779321669 : Int), 249999999999⟩⟩, ⟨⟨(18984671749309 : Int), 249999999999⟩, ⟨(106000686280309 : Int), 999999999999⟩⟩), (⟨⟨(17749320975403 : Int), 199999999999⟩, ⟨(11093325609627 : Int), 124999999999⟩⟩, ⟨⟨(71645253454687 : Int), 999999999999⟩, ⟨(25761984361419 : Int), 249999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11367486674613 : Int), 999999999999⟩, ⟨(5683743337307 : Int), 499999999999⟩⟩, ⟨⟨(5020157103833 : Int), 499999999999⟩, ⟨(2511028452299 : Int), 199999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(428037955363 : Int), 39999999999⟩, ⟨(2675237221019 : Int), 249999999999⟩⟩, ⟨⟨(4597703471873 : Int), 499999999999⟩, ⟨(12019363759289 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨13, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2273
namespace L2274
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨14, by decide⟩
  hi := CT755Cell13.leafHi ⟨14, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(49040935329307 : Int), 499999999999⟩, ⟨(19616374131723 : Int), 199999999999⟩⟩, ⟨⟨(19937736855431 : Int), 249999999999⟩, ⟨(56744808328877 : Int), 499999999999⟩⟩), (⟨⟨(84757782762621 : Int), 999999999999⟩, ⟨(42378891381311 : Int), 499999999999⟩⟩, ⟨⟨(17075646255221 : Int), 249999999999⟩, ⟨(98501372361691 : Int), 999999999999⟩⟩), (⟨⟨(91249080584609 : Int), 999999999999⟩, ⟨(9124908058461 : Int), 99999999999⟩⟩, ⟨⟨(36440207457987 : Int), 499999999999⟩, ⟨(13311904057523 : Int), 124999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2895105513977 : Int), 249999999999⟩, ⟨(11580422055909 : Int), 999999999999⟩⟩, ⟨⟨(5162767278847 : Int), 499999999999⟩, ⟨(2542405837657 : Int), 199999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(9192147298487 : Int), 999999999999⟩, ⟨(1149018412311 : Int), 124999999999⟩⟩, ⟨⟨(1786588551743 : Int), 249999999999⟩, ⟨(10859132813567 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨14, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2274
namespace L2275
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨15, by decide⟩
  hi := CT755Cell13.leafHi ⟨15, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(115869607 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(52075280238863 : Int), 499999999999⟩, ⟨(104150560477727 : Int), 999999999999⟩⟩, ⟨⟨(21802010161697 : Int), 249999999999⟩, ⟨(118698930669983 : Int), 999999999999⟩⟩), (⟨⟨(94415638092821 : Int), 999999999999⟩, ⟨(47207819046411 : Int), 499999999999⟩⟩, ⟨⟨(78741206923677 : Int), 999999999999⟩, ⟨(4313411228279 : Int), 39999999999⟩⟩), (⟨⟨(96895000290551 : Int), 999999999999⟩, ⟨(12111875036319 : Int), 124999999999⟩⟩, ⟨⟨(19957511831457 : Int), 249999999999⟩, ⟨(111375247279493 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3042732575001 : Int), 249999999999⟩, ⟨(2434186060001 : Int), 199999999999⟩⟩, ⟨⟨(11050092351439 : Int), 999999999999⟩, ⟨(3299228581803 : Int), 249999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(2505024289789 : Int), 249999999999⟩, ⟨(10020097159157 : Int), 999999999999⟩⟩, ⟨⟨(2069195193577 : Int), 249999999999⟩, ⟨(1150215606623 : Int), 99999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨15, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2275
namespace L2276
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨16, by decide⟩
  hi := CT755Cell13.leafHi ⟨16, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(108436271852947 : Int), 999999999999⟩, ⟨(27109067963237 : Int), 249999999999⟩⟩, ⟨⟨(1424106111403 : Int), 15624999999⟩, ⟨(3083204677341 : Int), 24999999999⟩⟩), (⟨⟨(90001871942999 : Int), 999999999999⟩, ⟨(90001871943 : Int), 999999999⟩⟩, ⟨⟨(14965884740077 : Int), 199999999999⟩, ⟨(102962280739873 : Int), 999999999999⟩⟩), (⟨⟨(96894795946859 : Int), 999999999999⟩, ⟨(4844739797343 : Int), 49999999999⟩⟩, ⟨⟨(39953041886069 : Int), 499999999999⟩, ⟨(111320351865089 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2895105513977 : Int), 249999999999⟩, ⟨(11580422055909 : Int), 999999999999⟩⟩, ⟨⟨(5162767278847 : Int), 499999999999⟩, ⟨(2542405837657 : Int), 199999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(1246029506423 : Int), 124999999999⟩, ⟨(1993647210277 : Int), 199999999999⟩⟩, ⟨⟨(1030484643183 : Int), 124999999999⟩, ⟨(2858867231557 : Int), 249999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨16, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2276
namespace L2277
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨17, by decide⟩
  hi := CT755Cell13.leafHi ⟨17, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(115869607 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(114623761090731 : Int), 999999999999⟩, ⟨(28655940272683 : Int), 249999999999⟩⟩, ⟨⟨(98542719566099 : Int), 999999999999⟩, ⟨(128711093669843 : Int), 999999999999⟩⟩), (⟨⟨(99802884549147 : Int), 999999999999⟩, ⟨(24950721137287 : Int), 249999999999⟩⟩, ⟨⟨(85265376686639 : Int), 999999999999⟩, ⟨(22495374695387 : Int), 199999999999⟩⟩), (⟨⟨(819389730153 : Int), 7999999999⟩, ⟨(51211858134563 : Int), 499999999999⟩⟩, ⟨⟨(43256847423443 : Int), 499999999999⟩, ⟨(116174936680407 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3042732575001 : Int), 249999999999⟩, ⟨(2434186060001 : Int), 199999999999⟩⟩, ⟨⟨(11050092351439 : Int), 999999999999⟩, ⟨(3299228581803 : Int), 249999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(428037955363 : Int), 39999999999⟩, ⟨(2675237221019 : Int), 249999999999⟩⟩, ⟨⟨(4597703471873 : Int), 499999999999⟩, ⟨(12019363759289 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨17, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2277
namespace L2280
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨20, by decide⟩
  hi := CT755Cell13.leafHi ⟨20, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(107291577372403 : Int), 999999999999⟩, ⟨(26822894343101 : Int), 249999999999⟩⟩, ⟨⟨(1781725266209 : Int), 19999999999⟩, ⟨(61413766452437 : Int), 499999999999⟩⟩), (⟨⟨(1113147224889 : Int), 12499999999⟩, ⟨(89051777991121 : Int), 999999999999⟩⟩, ⟨⟨(36550723542583 : Int), 499999999999⟩, ⟨(51275278548279 : Int), 499999999999⟩⟩), (⟨⟨(95871937670579 : Int), 999999999999⟩, ⟨(4793596883529 : Int), 49999999999⟩⟩, ⟨⟨(4878332834359 : Int), 62499999999⟩, ⟨(5543134327091 : Int), 49999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2895105513977 : Int), 249999999999⟩, ⟨(11580422055909 : Int), 999999999999⟩⟩, ⟨⟨(5162767278847 : Int), 499999999999⟩, ⟨(2542405837657 : Int), 199999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(1246029506423 : Int), 124999999999⟩, ⟨(1993647210277 : Int), 199999999999⟩⟩, ⟨⟨(1030484643183 : Int), 124999999999⟩, ⟨(2858867231557 : Int), 249999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨20, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2280
namespace L2281
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨21, by decide⟩
  hi := CT755Cell13.leafHi ⟨21, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(115869607 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(113476538568461 : Int), 999999999999⟩, ⟨(56738269284231 : Int), 499999999999⟩⟩, ⟨⟨(96571579706057 : Int), 999999999999⟩, ⟨(64085449994589 : Int), 499999999999⟩⟩), (⟨⟨(98803998141541 : Int), 999999999999⟩, ⟨(49401999070771 : Int), 499999999999⟩⟩, ⟨⟨(83532388532659 : Int), 999999999999⟩, ⟨(4480500001301 : Int), 39999999999⟩⟩), (⟨⟨(101398599024669 : Int), 999999999999⟩, ⟨(10139859902467 : Int), 99999999999⟩⟩, ⟨⟨(42371243401397 : Int), 499999999999⟩, ⟨(57840432870981 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3042732575001 : Int), 249999999999⟩, ⟨(2434186060001 : Int), 199999999999⟩⟩, ⟨⟨(11050092351439 : Int), 999999999999⟩, ⟨(3299228581803 : Int), 249999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(428037955363 : Int), 39999999999⟩, ⟨(2675237221019 : Int), 249999999999⟩⟩, ⟨⟨(4597703471873 : Int), 499999999999⟩, ⟨(12019363759289 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨21, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2281
namespace L2283
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨23, by decide⟩
  hi := CT755Cell13.leafHi ⟨23, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(19901603643389 : Int), 199999999999⟩, ⟨(49754009108473 : Int), 499999999999⟩⟩, ⟨⟨(80876193034409 : Int), 999999999999⟩, ⟨(115163938709949 : Int), 999999999999⟩⟩), (⟨⟨(82591440666721 : Int), 999999999999⟩, ⟨(41295720333361 : Int), 499999999999⟩⟩, ⟨⟨(66334129186041 : Int), 999999999999⟩, ⟨(96137794066323 : Int), 999999999999⟩⟩), (⟨⟨(83393587901689 : Int), 999999999999⟩, ⟨(8339358790169 : Int), 99999999999⟩⟩, ⟨⟨(65933639727803 : Int), 999999999999⟩, ⟨(48892065201007 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9918626876119 : Int), 999999999999⟩, ⟨(247965671903 : Int), 24999999999⟩⟩, ⟨⟨(4249366127927 : Int), 499999999999⟩, ⟨(5579647575311 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨23, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2283
namespace L2284
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨24, by decide⟩
  hi := CT755Cell13.leafHi ⟨24, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(24603466740657 : Int), 249999999999⟩, ⟨(98413866962629 : Int), 999999999999⟩⟩, ⟨⟨(19729772334781 : Int), 249999999999⟩, ⟨(114640114091707 : Int), 999999999999⟩⟩), (⟨⟨(81683297483683 : Int), 999999999999⟩, ⟨(20420824370921 : Int), 249999999999⟩⟩, ⟨⟨(8087855615369 : Int), 124999999999⟩, ⟨(47848364743459 : Int), 499999999999⟩⟩), (⟨⟨(82476624621347 : Int), 999999999999⟩, ⟨(20619156155337 : Int), 249999999999⟩⟩, ⟨⟨(8034721474167 : Int), 124999999999⟩, ⟨(97330135472757 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9266899803317 : Int), 999999999999⟩, ⟨(4633449901659 : Int), 499999999999⟩⟩, ⟨⟨(3819146804297 : Int), 499999999999⟩, ⟨(2662321997317 : Int), 249999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨24, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2284
namespace L2285
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨25, by decide⟩
  hi := CT755Cell13.leafHi ⟨25, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(115869607 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(105444890721637 : Int), 999999999999⟩, ⟨(52722445360819 : Int), 499999999999⟩⟩, ⟨⟨(21723175759899 : Int), 249999999999⟩, ⟨(30297388622071 : Int), 249999999999⟩⟩), (⟨⟨(45905422029639 : Int), 499999999999⟩, ⟨(91810844059279 : Int), 999999999999⟩⟩, ⟨⟨(234852502547 : Int), 3124999999⟩, ⟨(2117594739643 : Int), 19999999999⟩⟩), (⟨⟨(44184518598329 : Int), 499999999999⟩, ⟨(88369037196659 : Int), 999999999999⟩⟩, ⟨⟨(70915830950529 : Int), 999999999999⟩, ⟨(12862930259279 : Int), 124999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(10387289922649 : Int), 999999999999⟩, ⟨(207745798453 : Int), 19999999999⟩⟩, ⟨⟨(8694340718557 : Int), 999999999999⟩, ⟨(11840609078253 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨25, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2285
namespace L2286
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨26, by decide⟩
  hi := CT755Cell13.leafHi ⟨26, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(6159023440481 : Int), 62499999999⟩, ⟨(98544375047697 : Int), 999999999999⟩⟩, ⟨⟨(79978688027069 : Int), 999999999999⟩, ⟨(57064431059441 : Int), 499999999999⟩⟩), (⟨⟨(85157457506519 : Int), 999999999999⟩, ⟨(2128936437663 : Int), 24999999999⟩⟩, ⟨⟨(68524650993047 : Int), 999999999999⟩, ⟨(49517565934299 : Int), 499999999999⟩⟩), (⟨⟨(91679364998911 : Int), 999999999999⟩, ⟨(358122519527 : Int), 3906249999⟩⟩, ⟨⟨(36582645700781 : Int), 499999999999⟩, ⟨(107037619869521 : Int), 999999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(332628916719 : Int), 31249999999⟩, ⟨(10644125335009 : Int), 999999999999⟩⟩, ⟨⟨(14481149617 : Int), 1599999999⟩, ⟨(1503533872333 : Int), 124999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨26, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2286
namespace L2287
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨27, by decide⟩
  hi := CT755Cell13.leafHi ⟨27, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(115869607 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(104640450998499 : Int), 999999999999⟩, ⟨(209280901997 : Int), 1999999999⟩⟩, ⟨⟨(87506109974763 : Int), 999999999999⟩, ⟨(119339552066461 : Int), 999999999999⟩⟩), (⟨⟨(94859738690093 : Int), 999999999999⟩, ⟨(47429869345047 : Int), 499999999999⟩⟩, ⟨⟨(19751420415769 : Int), 249999999999⟩, ⟨(108419750569989 : Int), 999999999999⟩⟩), (⟨⟨(4867538150249 : Int), 49999999999⟩, ⟨(97350763004981 : Int), 999999999999⟩⟩, ⟨⟨(80153538166719 : Int), 999999999999⟩, ⟨(22387275345303 : Int), 199999999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(5664729919029 : Int), 499999999999⟩, ⟨(11329459838059 : Int), 999999999999⟩⟩, ⟨⟨(4963231575849 : Int), 499999999999⟩, ⟨(12576909387539 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨27, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2287
namespace L2288
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨28, by decide⟩
  hi := CT755Cell13.leafHi ⟨28, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(108516678005511 : Int), 999999999999⟩, ⟨(13564584750689 : Int), 124999999999⟩⟩, ⟨⟨(45438895501797 : Int), 499999999999⟩, ⟨(61832365944161 : Int), 499999999999⟩⟩), (⟨⟨(90068608876341 : Int), 999999999999⟩, ⟨(45034304438171 : Int), 499999999999⟩⟩, ⟨⟨(37323295116939 : Int), 499999999999⟩, ⟨(25802852526773 : Int), 249999999999⟩⟩), (⟨⟨(12120830503139 : Int), 124999999999⟩, ⟨(96966644025113 : Int), 999999999999⟩⟩, ⟨⟨(39883182155161 : Int), 499999999999⟩, ⟨(13943181146901 : Int), 124999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(332628916719 : Int), 31249999999⟩, ⟨(10644125335009 : Int), 999999999999⟩⟩, ⟨⟨(14481149617 : Int), 1599999999⟩, ⟨(1503533872333 : Int), 124999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(11239972103413 : Int), 999999999999⟩, ⟨(5619986051707 : Int), 499999999999⟩⟩, ⟨⟨(1984363673359 : Int), 199999999999⟩, ⟨(6209498088963 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨28, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2288
namespace L2289
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨29, by decide⟩
  hi := CT755Cell13.leafHi ⟨29, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(115869607 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(11478688564147 : Int), 99999999999⟩, ⟨(114786885641471 : Int), 999999999999⟩⟩, ⟨⟨(9842108461763 : Int), 99999999999⟩, ⟨(16136792361143 : Int), 124999999999⟩⟩), (⟨⟨(99944917060989 : Int), 999999999999⟩, ⟨(9994491706099 : Int), 99999999999⟩⟩, ⟨⟨(85170171643917 : Int), 999999999999⟩, ⟨(112800774619689 : Int), 999999999999⟩⟩), (⟨⟨(102569478566073 : Int), 999999999999⟩, ⟨(51284739283037 : Int), 499999999999⟩⟩, ⟨⟨(2161294325849 : Int), 24999999999⟩, ⟨(58238919130417 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(5664729919029 : Int), 499999999999⟩, ⟨(11329459838059 : Int), 999999999999⟩⟩, ⟨⟨(4963231575849 : Int), 499999999999⟩, ⟨(12576909387539 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(5934141578491 : Int), 499999999999⟩, ⟨(11868283156983 : Int), 999999999999⟩⟩, ⟨⟨(10692639915199 : Int), 999999999999⟩, ⟨(2587506458601 : Int), 199999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨29, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2289
namespace L2292
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨32, by decide⟩
  hi := CT755Cell13.leafHi ⟨32, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(21470789480681 : Int), 199999999999⟩, ⟨(53676973701703 : Int), 499999999999⟩⟩, ⟨⟨(88789932220057 : Int), 999999999999⟩, ⟨(123150671872077 : Int), 999999999999⟩⟩), (⟨⟨(22275886245609 : Int), 249999999999⟩, ⟨(89103544982437 : Int), 999999999999⟩⟩, ⟨⟨(72882004281471 : Int), 999999999999⟩, ⟨(25699096419901 : Int), 249999999999⟩⟩), (⟨⟨(47963834656033 : Int), 499999999999⟩, ⟨(95927669312067 : Int), 999999999999⟩⟩, ⟨⟨(38943873190837 : Int), 499999999999⟩, ⟨(111075354795177 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(332628916719 : Int), 31249999999⟩, ⟨(10644125335009 : Int), 999999999999⟩⟩, ⟨⟨(14481149617 : Int), 1599999999⟩, ⟨(1503533872333 : Int), 124999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(11239972103413 : Int), 999999999999⟩, ⟨(5619986051707 : Int), 499999999999⟩⟩, ⟨⟨(1984363673359 : Int), 199999999999⟩, ⟨(6209498088963 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨32, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2292
namespace L2293
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨33, by decide⟩
  hi := CT755Cell13.leafHi ⟨33, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(115869607 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(11362345889037 : Int), 99999999999⟩, ⟨(113623458890371 : Int), 999999999999⟩⟩, ⟨⟨(48212575308811 : Int), 499999999999⟩, ⟨(25708186360607 : Int), 199999999999⟩⟩), (⟨⟨(98931921634767 : Int), 999999999999⟩, ⟨(6183245102173 : Int), 62499999999⟩⟩, ⟨⟨(834024912311 : Int), 9999999999⟩, ⟨(56167327453649 : Int), 499999999999⟩⟩), (⟨⟨(20305976359809 : Int), 199999999999⟩, ⟨(50764940899523 : Int), 499999999999⟩⟩, ⟨⟨(84644691630843 : Int), 999999999999⟩, ⟨(115982369241949 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(5664729919029 : Int), 499999999999⟩, ⟨(11329459838059 : Int), 999999999999⟩⟩, ⟨⟨(4963231575849 : Int), 499999999999⟩, ⟨(12576909387539 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2152854913829 : Int), 999999999999⟩, ⟨(215285491383 : Int), 99999999999⟩⟩, ⟨⟨(32861531521 : Int), 15624999999⟩, ⟨(550362326109 : Int), 249999999999⟩⟩), (⟨⟨(5934141578491 : Int), 499999999999⟩, ⟨(11868283156983 : Int), 999999999999⟩⟩, ⟨⟨(10692639915199 : Int), 999999999999⟩, ⟨(2587506458601 : Int), 199999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨33, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2293
namespace L2295
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨35, by decide⟩
  hi := CT755Cell13.leafHi ⟨35, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(24664871877051 : Int), 249999999999⟩, ⟨(19731897501641 : Int), 199999999999⟩⟩, ⟨⟨(19945562748979 : Int), 249999999999⟩, ⟨(11446476041467 : Int), 99999999999⟩⟩), (⟨⟨(16377432401433 : Int), 199999999999⟩, ⟨(40943581003583 : Int), 499999999999⟩⟩, ⟨⟨(8178039874161 : Int), 124999999999⟩, ⟨(47777277777831 : Int), 499999999999⟩⟩), (⟨⟨(41341234562191 : Int), 499999999999⟩, ⟨(82682469124383 : Int), 999999999999⟩⟩, ⟨⟨(13001499259821 : Int), 199999999999⟩, ⟨(97194685173269 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9918626876119 : Int), 999999999999⟩, ⟨(247965671903 : Int), 24999999999⟩⟩, ⟨⟨(4249366127927 : Int), 499999999999⟩, ⟨(5579647575311 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(2064643469047 : Int), 199999999999⟩, ⟨(2580804336309 : Int), 249999999999⟩⟩, ⟨⟨(9156163343019 : Int), 999999999999⟩, ⟨(11371117163669 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨35, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2295
namespace L2296
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨36, by decide⟩
  hi := CT755Cell13.leafHi ⟨36, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(76472041063 : Int), 781249999⟩, ⟨(97884212560641 : Int), 999999999999⟩⟩, ⟨⟨(39193855485411 : Int), 499999999999⟩, ⟨(114096471926121 : Int), 999999999999⟩⟩), (⟨⟨(8124368547151 : Int), 99999999999⟩, ⟨(81243685471511 : Int), 999999999999⟩⟩, ⟨⟨(16063583765209 : Int), 249999999999⟩, ⟨(19049885337059 : Int), 199999999999⟩⟩), (⟨⟨(82032742995311 : Int), 999999999999⟩, ⟨(5127046437207 : Int), 62499999999⟩⟩, ⟨⟨(63805603814613 : Int), 999999999999⟩, ⟨(48444779823327 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9918626876119 : Int), 999999999999⟩, ⟨(247965671903 : Int), 24999999999⟩⟩, ⟨⟨(4249366127927 : Int), 499999999999⟩, ⟨(5579647575311 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(9584142797329 : Int), 999999999999⟩, ⟨(958414279733 : Int), 99999999999⟩⟩, ⟨⟨(128829183057 : Int), 15624999999⟩, ⟨(537890427233 : Int), 49999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨36, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2296
namespace L2297
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨37, by decide⟩
  hi := CT755Cell13.leafHi ⟨37, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(609344684091 : Int), 6249999999⟩, ⟨(97495149454561 : Int), 999999999999⟩⟩, ⟨⟨(19432420498597 : Int), 249999999999⟩, ⟨(28470055399693 : Int), 249999999999⟩⟩), (⟨⟨(20230190982987 : Int), 249999999999⟩, ⟨(80920763931949 : Int), 999999999999⟩⟩, ⟨⟨(1991142447973 : Int), 31249999999⟩, ⟨(47530359415287 : Int), 499999999999⟩⟩), (⟨⟨(81706685166831 : Int), 999999999999⟩, ⟨(5106667822927 : Int), 62499999999⟩⟩, ⟨⟨(31639348567147 : Int), 499999999999⟩, ⟨(96683872961781 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9266899803317 : Int), 999999999999⟩, ⟨(4633449901659 : Int), 499999999999⟩⟩, ⟨⟨(3819146804297 : Int), 499999999999⟩, ⟨(2662321997317 : Int), 249999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(2064643469047 : Int), 199999999999⟩, ⟨(2580804336309 : Int), 249999999999⟩⟩, ⟨⟨(9156163343019 : Int), 999999999999⟩, ⟨(11371117163669 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨37, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2297
namespace L2298
def p : Pmain where
  lo := CT755Cell13.leafLo ⟨38, by decide⟩
  hi := CT755Cell13.leafHi ⟨38, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(105289869 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15810391343 : Int), 1279999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(5289869 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(24268608865037 : Int), 249999999999⟩, ⟨(97074435460149 : Int), 999999999999⟩⟩, ⟨⟨(19424376604767 : Int), 249999999999⟩, ⟨(56590612154473 : Int), 499999999999⟩⟩), (⟨⟨(40285786111641 : Int), 499999999999⟩, ⟨(80571572223283 : Int), 999999999999⟩⟩, ⟨⟨(12747762571977 : Int), 199999999999⟩, ⟨(1475790988609 : Int), 15624999999⟩⟩), (⟨⟨(8135410202727 : Int), 99999999999⟩, ⟨(81354102027271 : Int), 999999999999⟩⟩, ⟨⟨(790646261251 : Int), 12499999999⟩, ⟨(96105162018353 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9266899803317 : Int), 999999999999⟩, ⟨(4633449901659 : Int), 499999999999⟩⟩, ⟨⟨(3819146804297 : Int), 499999999999⟩, ⟨(2662321997317 : Int), 249999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(410443407061 : Int), 199999999999⟩, ⟨(1026108517653 : Int), 499999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(420627603469 : Int), 199999999999⟩⟩), (⟨⟨(9584142797329 : Int), 999999999999⟩, ⟨(958414279733 : Int), 99999999999⟩⟩, ⟨⟨(128829183057 : Int), 15624999999⟩, ⟨(537890427233 : Int), 49999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(8979967156067 : Int), 999999999999⟩, ⟨(2244991789017 : Int), 249999999999⟩⟩, ⟨⟨(1841798209543 : Int), 249999999999⟩, ⟨(10344278125287 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell13.leafB ⟨38, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2298
end

end P2LmainB36
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
