/-
P2LmainB30 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `main` leaf batch 30: 25 leaves (global indices 2020–2058), cells [11].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT11

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2LmainB30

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

namespace L2020
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨110, by decide⟩
  hi := CT755Cell11.leafHi ⟨110, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(48690417944979 : Int), 499999999999⟩, ⟨(97380835889959 : Int), 999999999999⟩⟩, ⟨⟨(8187549295467 : Int), 99999999999⟩, ⟨(27683995885127 : Int), 249999999999⟩⟩), (⟨⟨(22063981268563 : Int), 249999999999⟩, ⟨(88255925074253 : Int), 999999999999⟩⟩, ⟨⟨(14394408407851 : Int), 199999999999⟩, ⟨(6373235597171 : Int), 62499999999⟩⟩), (⟨⟨(24901008468587 : Int), 249999999999⟩, ⟨(99604033874349 : Int), 999999999999⟩⟩, ⟨⟨(82352190756259 : Int), 999999999999⟩, ⟨(57140274338091 : Int), 499999999999⟩⟩),
    (⟨⟨(2286391160759 : Int), 999999999999⟩, ⟨(57159779019 : Int), 24999999999⟩⟩, ⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(6105694792111 : Int), 499999999999⟩, ⟨(12211389584223 : Int), 999999999999⟩⟩, ⟨⟨(11208229534757 : Int), 999999999999⟩, ⟨(3284543935727 : Int), 249999999999⟩⟩),
    (⟨⟨(2286391160759 : Int), 999999999999⟩, ⟨(57159779019 : Int), 24999999999⟩⟩, ⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1126675494111 : Int), 124999999999⟩, ⟨(9013403952889 : Int), 999999999999⟩⟩, ⟨⟨(1846834114117 : Int), 249999999999⟩, ⟨(10387981599659 : Int), 999999999999⟩⟩),
    (⟨⟨(2286391160759 : Int), 999999999999⟩, ⟨(57159779019 : Int), 24999999999⟩⟩, ⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4653515399613 : Int), 499999999999⟩, ⟨(9307030799227 : Int), 999999999999⟩⟩, ⟨⟨(7478111883021 : Int), 999999999999⟩, ⟨(10831412062169 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨110, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2020
namespace L2022
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨112, by decide⟩
  hi := CT755Cell11.leafHi ⟨112, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(98857909351899 : Int), 999999999999⟩, ⟨(988579093519 : Int), 9999999999⟩⟩, ⟨⟨(39203986483519 : Int), 499999999999⟩, ⟨(57874783494319 : Int), 499999999999⟩⟩), (⟨⟨(45568150942293 : Int), 499999999999⟩, ⟨(91136301884587 : Int), 999999999999⟩⟩, ⟨⟨(72295761002303 : Int), 999999999999⟩, ⟨(53350196774461 : Int), 499999999999⟩⟩), (⟨⟨(108239291823681 : Int), 999999999999⟩, ⟨(54119645911841 : Int), 499999999999⟩⟩, ⟨⟨(87593353566201 : Int), 999999999999⟩, ⟨(125534429540309 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(13061139645037 : Int), 999999999999⟩, ⟨(6530569822519 : Int), 499999999999⟩⟩, ⟨⟨(6134396255981 : Int), 499999999999⟩, ⟨(3452023572783 : Int), 249999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(216340375637 : Int), 24999999999⟩, ⟨(8653615025481 : Int), 999999999999⟩⟩, ⟨⟨(397527972883 : Int), 62499999999⟩, ⟨(1306921554509 : Int), 124999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(9946607779287 : Int), 999999999999⟩, ⟨(1243325972411 : Int), 124999999999⟩⟩, ⟨⟨(1993690537851 : Int), 249999999999⟩, ⟨(5793815264109 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨112, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2022
namespace L2024
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨114, by decide⟩
  hi := CT755Cell11.leafHi ⟨114, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(9909435435653 : Int), 99999999999⟩, ⟨(99094354356531 : Int), 999999999999⟩⟩, ⟨⟨(9784001070967 : Int), 124999999999⟩, ⟨(11624489152409 : Int), 99999999999⟩⟩), (⟨⟨(22838569652397 : Int), 249999999999⟩, ⟨(91354278609589 : Int), 999999999999⟩⟩, ⟨⟨(2886198802223 : Int), 39999999999⟩, ⟨(53583739923683 : Int), 499999999999⟩⟩), (⟨⟨(108498174901669 : Int), 999999999999⟩, ⟨(10849817490167 : Int), 99999999999⟩⟩, ⟨⟨(3497855251731 : Int), 39999999999⟩, ⟨(31520666150061 : Int), 249999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6387934749 : Int), 499999999⟩, ⟨(12775869498001 : Int), 999999999999⟩⟩, ⟨⟨(11910292795259 : Int), 999999999999⟩, ⟨(543456505551 : Int), 39999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(216340375637 : Int), 24999999999⟩, ⟨(8653615025481 : Int), 999999999999⟩⟩, ⟨⟨(397527972883 : Int), 62499999999⟩, ⟨(1306921554509 : Int), 124999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(9946607779287 : Int), 999999999999⟩, ⟨(1243325972411 : Int), 124999999999⟩⟩, ⟨⟨(1993690537851 : Int), 249999999999⟩, ⟨(5793815264109 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨114, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2024
namespace L2026
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨116, by decide⟩
  hi := CT755Cell11.leafHi ⟨116, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(20086440733401 : Int), 199999999999⟩, ⟨(50216101833503 : Int), 499999999999⟩⟩, ⟨⟨(79061295569459 : Int), 999999999999⟩, ⟨(117993926155969 : Int), 999999999999⟩⟩), (⟨⟨(98719799514397 : Int), 999999999999⟩, ⟨(49359899757199 : Int), 499999999999⟩⟩, ⟨⟨(1567461353199 : Int), 19999999999⟩, ⟨(28884316568311 : Int), 249999999999⟩⟩), (⟨⟨(10449271849493 : Int), 99999999999⟩, ⟨(104492718494931 : Int), 999999999999⟩⟩, ⟨⟨(41741624563553 : Int), 499999999999⟩, ⟨(121934423163039 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(13238219572431 : Int), 999999999999⟩, ⟨(827388723277 : Int), 62499999999⟩⟩, ⟨⟨(12451711376713 : Int), 999999999999⟩, ⟨(559222029161 : Int), 39999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4732030295549 : Int), 499999999999⟩, ⟨(9464060591099 : Int), 999999999999⟩⟩, ⟨⟨(434227835223 : Int), 62499999999⟩, ⟨(11439716327167 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4489053212833 : Int), 499999999999⟩, ⟨(8978106425667 : Int), 999999999999⟩⟩, ⟨⟨(3253626963333 : Int), 499999999999⟩, ⟨(10902680235387 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨116, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2026
namespace L2027
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨117, by decide⟩
  hi := CT755Cell11.leafHi ⟨117, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(10064336760501 : Int), 99999999999⟩, ⟨(100643367605011 : Int), 999999999999⟩⟩, ⟨⟨(9859921935679 : Int), 124999999999⟩, ⟨(118474550046763 : Int), 999999999999⟩⟩), (⟨⟨(98927363033501 : Int), 999999999999⟩, ⟨(49463681516751 : Int), 499999999999⟩⟩, ⟨⟨(78185273925127 : Int), 999999999999⟩, ⟨(58009286443589 : Int), 499999999999⟩⟩), (⟨⟨(26178104969201 : Int), 249999999999⟩, ⟨(20942483975361 : Int), 199999999999⟩⟩, ⟨⟨(83288790430597 : Int), 999999999999⟩, ⟨(61221644745793 : Int), 499999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(647320333807 : Int), 49999999999⟩, ⟨(12946406676141 : Int), 999999999999⟩⟩, ⟨⟨(12087449555203 : Int), 999999999999⟩, ⟨(2750363284357 : Int), 199999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4732030295549 : Int), 499999999999⟩, ⟨(9464060591099 : Int), 999999999999⟩⟩, ⟨⟨(434227835223 : Int), 62499999999⟩, ⟨(11439716327167 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4489053212833 : Int), 499999999999⟩, ⟨(8978106425667 : Int), 999999999999⟩⟩, ⟨⟨(3253626963333 : Int), 499999999999⟩, ⟨(10902680235387 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨117, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2027
namespace L2028
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨118, by decide⟩
  hi := CT755Cell11.leafHi ⟨118, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(5316559564743 : Int), 49999999999⟩, ⟨(106331191294861 : Int), 999999999999⟩⟩, ⟨⟨(42432500539651 : Int), 499999999999⟩, ⟨(3879354417863 : Int), 31249999999⟩⟩), (⟨⟨(104518207342733 : Int), 999999999999⟩, ⟨(52259103671367 : Int), 499999999999⟩⟩, ⟨⟨(84139028040679 : Int), 999999999999⟩, ⟨(24305337103317 : Int), 199999999999⟩⟩), (⟨⟨(29105442649903 : Int), 249999999999⟩, ⟨(116421770599613 : Int), 999999999999⟩⟩, ⟨⟨(47379801914527 : Int), 499999999999⟩, ⟨(67321383715091 : Int), 499999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6796330003701 : Int), 499999999999⟩, ⟨(13592660007403 : Int), 999999999999⟩⟩, ⟨⟨(12714825301459 : Int), 999999999999⟩, ⟨(14417143604303 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4732030295549 : Int), 499999999999⟩, ⟨(9464060591099 : Int), 999999999999⟩⟩, ⟨⟨(434227835223 : Int), 62499999999⟩, ⟨(11439716327167 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(9946607779287 : Int), 999999999999⟩, ⟨(1243325972411 : Int), 124999999999⟩⟩, ⟨⟨(1993690537851 : Int), 249999999999⟩, ⟨(5793815264109 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨118, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2028
namespace L2030
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨120, by decide⟩
  hi := CT755Cell11.leafHi ⟨120, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(49030294451871 : Int), 499999999999⟩, ⟨(98060588903743 : Int), 999999999999⟩⟩, ⟨⟨(15361608618499 : Int), 199999999999⟩, ⟨(23093100881951 : Int), 199999999999⟩⟩), (⟨⟨(90401258653969 : Int), 999999999999⟩, ⟨(9040125865397 : Int), 99999999999⟩⟩, ⟨⟨(3540255536977 : Int), 49999999999⟩, ⟨(106449102511977 : Int), 999999999999⟩⟩), (⟨⟨(107366307545227 : Int), 999999999999⟩, ⟨(26841576886307 : Int), 249999999999⟩⟩, ⟨⟨(85863168102019 : Int), 999999999999⟩, ⟨(7826877858559 : Int), 62499999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(13061139645037 : Int), 999999999999⟩, ⟨(6530569822519 : Int), 499999999999⟩⟩, ⟨⟨(6134396255981 : Int), 499999999999⟩, ⟨(3452023572783 : Int), 249999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(216340375637 : Int), 24999999999⟩, ⟨(8653615025481 : Int), 999999999999⟩⟩, ⟨⟨(397527972883 : Int), 62499999999⟩, ⟨(1306921554509 : Int), 124999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1683748816069 : Int), 199999999999⟩, ⟨(4209372040173 : Int), 499999999999⟩⟩, ⟨⟨(2867516209657 : Int), 499999999999⟩, ⟨(10433595110513 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨120, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2030
namespace L2032
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨122, by decide⟩
  hi := CT755Cell11.leafHi ⟨122, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(49120674110049 : Int), 499999999999⟩, ⟨(98241348220099 : Int), 999999999999⟩⟩, ⟨⟨(38286000677941 : Int), 499999999999⟩, ⟨(115928657408599 : Int), 999999999999⟩⟩), (⟨⟨(90567899196257 : Int), 999999999999⟩, ⟨(45283949598129 : Int), 499999999999⟩⟩, ⟨⟨(70571625727293 : Int), 999999999999⟩, ⟨(1336081863361 : Int), 12499999999⟩⟩), (⟨⟨(2689105512361 : Int), 24999999999⟩, ⟨(107564220494441 : Int), 999999999999⟩⟩, ⟨⟨(85606965213513 : Int), 999999999999⟩, ⟨(15718008465653 : Int), 124999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6387934749 : Int), 499999999⟩, ⟨(12775869498001 : Int), 999999999999⟩⟩, ⟨⟨(11910292795259 : Int), 999999999999⟩, ⟨(543456505551 : Int), 39999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(216340375637 : Int), 24999999999⟩, ⟨(8653615025481 : Int), 999999999999⟩⟩, ⟨⟨(397527972883 : Int), 62499999999⟩, ⟨(1306921554509 : Int), 124999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1683748816069 : Int), 199999999999⟩, ⟨(4209372040173 : Int), 499999999999⟩⟩, ⟨⟨(2867516209657 : Int), 499999999999⟩, ⟨(10433595110513 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨122, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2032
namespace L2035
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨125, by decide⟩
  hi := CT755Cell11.leafHi ⟨125, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(52743191760661 : Int), 499999999999⟩, ⟨(105486383521323 : Int), 999999999999⟩⟩, ⟨⟨(8324505424979 : Int), 99999999999⟩, ⟨(61897122630549 : Int), 499999999999⟩⟩), (⟨⟨(51843901918409 : Int), 499999999999⟩, ⟨(103687803836819 : Int), 999999999999⟩⟩, ⟨⟨(82539123536077 : Int), 999999999999⟩, ⟨(24240143906257 : Int), 199999999999⟩⟩), (⟨⟨(57748396280291 : Int), 499999999999⟩, ⟨(115496792560583 : Int), 999999999999⟩⟩, ⟨⟨(93009295361319 : Int), 999999999999⟩, ⟨(67134732367001 : Int), 499999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6796330003701 : Int), 499999999999⟩, ⟨(13592660007403 : Int), 999999999999⟩⟩, ⟨⟨(12714825301459 : Int), 999999999999⟩, ⟨(14417143604303 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4732030295549 : Int), 499999999999⟩, ⟨(9464060591099 : Int), 999999999999⟩⟩, ⟨⟨(434227835223 : Int), 62499999999⟩, ⟨(11439716327167 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1683748816069 : Int), 199999999999⟩, ⟨(4209372040173 : Int), 499999999999⟩⟩, ⟨⟨(2867516209657 : Int), 499999999999⟩, ⟨(10433595110513 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨125, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2035
namespace L2038
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨128, by decide⟩
  hi := CT755Cell11.leafHi ⟨128, by decide⟩
  cq := ![⟨(226305383 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(44184657624153 : Int), 499999999999⟩, ⟨(88369315248307 : Int), 999999999999⟩⟩, ⟨⟨(4604725288389 : Int), 62499999999⟩, ⟨(25236601692331 : Int), 249999999999⟩⟩), (⟨⟨(86071615726131 : Int), 999999999999⟩, ⟨(21517903931533 : Int), 249999999999⟩⟩, ⟨⟨(1398087808551 : Int), 19999999999⟩, ⟨(99649497070313 : Int), 999999999999⟩⟩), (⟨⟨(51112073562709 : Int), 499999999999⟩, ⟨(102224147125419 : Int), 999999999999⟩⟩, ⟨⟨(10572841869239 : Int), 124999999999⟩, ⟨(29310102203373 : Int), 249999999999⟩⟩),
    (⟨⟨(531866269611 : Int), 249999999999⟩, ⟨(425493015689 : Int), 199999999999⟩⟩, ⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12434826588659 : Int), 999999999999⟩, ⟨(621741329433 : Int), 49999999999⟩⟩, ⟨⟨(717960102623 : Int), 62499999999⟩, ⟨(13315042136121 : Int), 999999999999⟩⟩),
    (⟨⟨(531866269611 : Int), 249999999999⟩, ⟨(425493015689 : Int), 199999999999⟩⟩, ⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(919624682437 : Int), 99999999999⟩, ⟨(9196246824371 : Int), 999999999999⟩⟩, ⟨⟨(3814507151847 : Int), 499999999999⟩, ⟨(10532808365461 : Int), 999999999999⟩⟩),
    (⟨⟨(531866269611 : Int), 249999999999⟩, ⟨(425493015689 : Int), 199999999999⟩⟩, ⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1797885014181 : Int), 199999999999⟩, ⟨(4494712535453 : Int), 499999999999⟩⟩, ⟨⟨(3538884280307 : Int), 499999999999⟩, ⟨(10560526426899 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨128, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2038
namespace L2041
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨131, by decide⟩
  hi := CT755Cell11.leafHi ⟨131, by decide⟩
  cq := ![⟨(226305383 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(88256205055837 : Int), 999999999999⟩, ⟨(44128102527919 : Int), 499999999999⟩⟩, ⟨⟨(73063150507309 : Int), 999999999999⟩, ⟨(20238667445919 : Int), 199999999999⟩⟩), (⟨⟨(2149036163081 : Int), 24999999999⟩, ⟨(85961446523241 : Int), 999999999999⟩⟩, ⟨⟨(34641447509623 : Int), 499999999999⟩, ⟨(19978609595753 : Int), 199999999999⟩⟩), (⟨⟨(25523325786243 : Int), 249999999999⟩, ⟨(102093303144973 : Int), 999999999999⟩⟩, ⟨⟨(20965644497381 : Int), 249999999999⟩, ⟨(58764685626347 : Int), 499999999999⟩⟩),
    (⟨⟨(531866269611 : Int), 249999999999⟩, ⟨(425493015689 : Int), 199999999999⟩⟩, ⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1203326977207 : Int), 99999999999⟩, ⟨(12033269772071 : Int), 999999999999⟩⟩, ⟨⟨(2198512940833 : Int), 199999999999⟩, ⟨(6495434628253 : Int), 499999999999⟩⟩),
    (⟨⟨(531866269611 : Int), 249999999999⟩, ⟨(425493015689 : Int), 199999999999⟩⟩, ⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(919624682437 : Int), 99999999999⟩, ⟨(9196246824371 : Int), 999999999999⟩⟩, ⟨⟨(3814507151847 : Int), 499999999999⟩, ⟨(10532808365461 : Int), 999999999999⟩⟩),
    (⟨⟨(531866269611 : Int), 249999999999⟩, ⟨(425493015689 : Int), 199999999999⟩⟩, ⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1797885014181 : Int), 199999999999⟩, ⟨(4494712535453 : Int), 499999999999⟩⟩, ⟨⟨(3538884280307 : Int), 499999999999⟩, ⟨(10560526426899 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨131, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2041
namespace L2044
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨134, by decide⟩
  hi := CT755Cell11.leafHi ⟨134, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(91120401656873 : Int), 999999999999⟩, ⟨(45560200828437 : Int), 499999999999⟩⟩, ⟨⟨(70804566668787 : Int), 999999999999⟩, ⟨(107668790905561 : Int), 999999999999⟩⟩), (⟨⟨(48258780236547 : Int), 499999999999⟩, ⟨(19303512094619 : Int), 199999999999⟩⟩, ⟨⟨(76518377418109 : Int), 999999999999⟩, ⟨(56515964285887 : Int), 499999999999⟩⟩), (⟨⟨(13438741404387 : Int), 124999999999⟩, ⟨(107509931235097 : Int), 999999999999⟩⟩, ⟨⟨(43142032419519 : Int), 499999999999⟩, ⟨(15648397872867 : Int), 124999999999⟩⟩),
    (⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(208584238139 : Int), 99999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6576373011001 : Int), 499999999999⟩, ⟨(13152746022003 : Int), 999999999999⟩⟩, ⟨⟨(6170897631667 : Int), 499999999999⟩, ⟨(6958260298317 : Int), 499999999999⟩⟩),
    (⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(208584238139 : Int), 99999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(9991666043957 : Int), 999999999999⟩, ⟨(4995833021979 : Int), 499999999999⟩⟩, ⟨⟨(8229955130441 : Int), 999999999999⟩, ⟨(5743139803689 : Int), 499999999999⟩⟩),
    (⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(208584238139 : Int), 99999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(8618349352151 : Int), 999999999999⟩, ⟨(1077293669019 : Int), 124999999999⟩⟩, ⟨⟨(596183144013 : Int), 99999999999⟩, ⟨(2126108717737 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨134, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2044
namespace L2045
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨135, by decide⟩
  hi := CT755Cell11.leafHi ⟨135, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(90378646720351 : Int), 999999999999⟩, ⟨(2824332710011 : Int), 31249999999⟩⟩, ⟨⟨(69432108496161 : Int), 999999999999⟩, ⟨(53655805547447 : Int), 499999999999⟩⟩), (⟨⟨(23932967649649 : Int), 249999999999⟩, ⟨(95731870598597 : Int), 999999999999⟩⟩, ⟨⟨(15016370493809 : Int), 199999999999⟩, ⟨(7041145127933 : Int), 62499999999⟩⟩), (⟨⟨(106634759256387 : Int), 999999999999⟩, ⟨(26658689814097 : Int), 249999999999⟩⟩, ⟨⟨(8468987962731 : Int), 99999999999⟩, ⟨(124778075205731 : Int), 999999999999⟩⟩),
    (⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(208584238139 : Int), 99999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6576373011001 : Int), 499999999999⟩, ⟨(13152746022003 : Int), 999999999999⟩⟩, ⟨⟨(6170897631667 : Int), 499999999999⟩, ⟨(6958260298317 : Int), 499999999999⟩⟩),
    (⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(208584238139 : Int), 99999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(9269129915659 : Int), 999999999999⟩, ⟨(463456495783 : Int), 49999999999⟩⟩, ⟨⟨(7232778022351 : Int), 999999999999⟩, ⟨(2733135343179 : Int), 249999999999⟩⟩),
    (⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(208584238139 : Int), 99999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(8618349352151 : Int), 999999999999⟩, ⟨(1077293669019 : Int), 124999999999⟩⟩, ⟨⟨(596183144013 : Int), 99999999999⟩, ⟨(2126108717737 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨135, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2045
namespace L2046
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨136, by decide⟩
  hi := CT755Cell11.leafHi ⟨136, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(18244797688979 : Int), 199999999999⟩, ⟨(2850749638903 : Int), 31249999999⟩⟩, ⟨⟨(2205219111493 : Int), 31249999999⟩, ⟨(107999671360529 : Int), 999999999999⟩⟩), (⟨⟨(3865091312693 : Int), 39999999999⟩, ⟨(48313641408663 : Int), 499999999999⟩⟩, ⟨⟨(4766559464187 : Int), 62499999999⟩, ⟨(22678025269549 : Int), 199999999999⟩⟩), (⟨⟨(13454018730121 : Int), 124999999999⟩, ⟨(107632149840969 : Int), 999999999999⟩⟩, ⟨⟨(21502936831409 : Int), 249999999999⟩, ⟨(15697998817907 : Int), 124999999999⟩⟩),
    (⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(208584238139 : Int), 99999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12791273990599 : Int), 999999999999⟩, ⟨(63956369953 : Int), 4999999999⟩⟩, ⟨⟨(11904277631443 : Int), 999999999999⟩, ⟨(340515743651 : Int), 24999999999⟩⟩),
    (⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(208584238139 : Int), 99999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(9991666043957 : Int), 999999999999⟩, ⟨(4995833021979 : Int), 499999999999⟩⟩, ⟨⟨(8229955130441 : Int), 999999999999⟩, ⟨(5743139803689 : Int), 499999999999⟩⟩),
    (⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(208584238139 : Int), 99999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(8618349352151 : Int), 999999999999⟩, ⟨(1077293669019 : Int), 124999999999⟩⟩, ⟨⟨(596183144013 : Int), 99999999999⟩, ⟨(2126108717737 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨136, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2046
namespace L2047
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨137, by decide⟩
  hi := CT755Cell11.leafHi ⟨137, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(45226026355213 : Int), 499999999999⟩, ⟨(90452052710427 : Int), 999999999999⟩⟩, ⟨⟨(34566732319943 : Int), 499999999999⟩, ⟨(107627653258561 : Int), 999999999999⟩⟩), (⟨⟨(95809624503949 : Int), 999999999999⟩, ⟨(1916192490079 : Int), 19999999999⟩⟩, ⟨⟨(14952716451041 : Int), 199999999999⟩, ⟨(5650082978051 : Int), 49999999999⟩⟩), (⟨⟨(106721368542581 : Int), 999999999999⟩, ⟨(53360684271291 : Int), 499999999999⟩⟩, ⟨⟨(84346837394103 : Int), 999999999999⟩, ⟨(12515794832457 : Int), 99999999999⟩⟩),
    (⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(208584238139 : Int), 99999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12791273990599 : Int), 999999999999⟩, ⟨(63956369953 : Int), 4999999999⟩⟩, ⟨⟨(11904277631443 : Int), 999999999999⟩, ⟨(340515743651 : Int), 24999999999⟩⟩),
    (⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(208584238139 : Int), 99999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(9269129915659 : Int), 999999999999⟩, ⟨(463456495783 : Int), 49999999999⟩⟩, ⟨⟨(7232778022351 : Int), 999999999999⟩, ⟨(2733135343179 : Int), 249999999999⟩⟩),
    (⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(208584238139 : Int), 99999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(8618349352151 : Int), 999999999999⟩, ⟨(1077293669019 : Int), 124999999999⟩⟩, ⟨⟨(596183144013 : Int), 99999999999⟩, ⟨(2126108717737 : Int), 199999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨137, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2047
namespace L2049
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨139, by decide⟩
  hi := CT755Cell11.leafHi ⟨139, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(11846582377937 : Int), 124999999999⟩, ⟨(94772659023497 : Int), 999999999999⟩⟩, ⟨⟨(36756631866163 : Int), 499999999999⟩, ⟨(5603461843403 : Int), 49999999999⟩⟩), (⟨⟨(10921267857821 : Int), 124999999999⟩, ⟨(87370142862569 : Int), 999999999999⟩⟩, ⟨⟨(1354216435381 : Int), 19999999999⟩, ⟨(12919418731489 : Int), 124999999999⟩⟩), (⟨⟨(9860435616043 : Int), 99999999999⟩, ⟨(98604356160431 : Int), 999999999999⟩⟩, ⟨⟨(7766724701213 : Int), 99999999999⟩, ⟨(57908196417223 : Int), 499999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5909041521937 : Int), 499999999999⟩, ⟨(94544664351 : Int), 7999999999⟩⟩, ⟨⟨(85718860157 : Int), 7999999999⟩, ⟨(801673060109 : Int), 62499999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(159029079489 : Int), 15624999999⟩, ⟨(10177861087297 : Int), 999999999999⟩⟩, ⟨⟨(1698988189721 : Int), 199999999999⟩, ⟨(11619539186401 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4489053212833 : Int), 499999999999⟩, ⟨(8978106425667 : Int), 999999999999⟩⟩, ⟨⟨(3253626963333 : Int), 499999999999⟩, ⟨(10902680235387 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨139, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2049
namespace L2050
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨140, by decide⟩
  hi := CT755Cell11.leafHi ⟨140, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(5613531249537 : Int), 62499999999⟩, ⟨(89816499992593 : Int), 999999999999⟩⟩, ⟨⟨(9212786792893 : Int), 124999999999⟩, ⟨(103450370470073 : Int), 999999999999⟩⟩), (⟨⟨(42138348648491 : Int), 499999999999⟩, ⟨(84276697296983 : Int), 999999999999⟩⟩, ⟨⟨(16771105597449 : Int), 249999999999⟩, ⟨(49256481013167 : Int), 499999999999⟩⟩), (⟨⟨(47556574843697 : Int), 499999999999⟩, ⟨(19022629937479 : Int), 199999999999⟩⟩, ⟨⟨(76841521427379 : Int), 999999999999⟩, ⟨(110401100862441 : Int), 999999999999⟩⟩),
    (⟨⟨(2208358236337 : Int), 999999999999⟩, ⟨(1104179118169 : Int), 499999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5909041521937 : Int), 499999999999⟩, ⟨(94544664351 : Int), 7999999999⟩⟩, ⟨⟨(85718860157 : Int), 7999999999⟩, ⟨(801673060109 : Int), 62499999999⟩⟩),
    (⟨⟨(2208358236337 : Int), 999999999999⟩, ⟨(1104179118169 : Int), 499999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4568993502899 : Int), 499999999999⟩, ⟨(9137987005799 : Int), 999999999999⟩⟩, ⟨⟨(1886523586133 : Int), 249999999999⟩, ⟨(10491047287077 : Int), 999999999999⟩⟩),
    (⟨⟨(2208358236337 : Int), 999999999999⟩, ⟨(1104179118169 : Int), 499999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2155602189309 : Int), 249999999999⟩, ⟨(8622408757237 : Int), 999999999999⟩⟩, ⟨⟨(6509758743959 : Int), 999999999999⟩, ⟨(10310912018303 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨140, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2050
namespace L2051
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨141, by decide⟩
  hi := CT755Cell11.leafHi ⟨141, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(49036925666349 : Int), 499999999999⟩, ⟨(98073851332699 : Int), 999999999999⟩⟩, ⟨⟨(82538680933457 : Int), 999999999999⟩, ⟨(22292892840743 : Int), 199999999999⟩⟩), (⟨⟨(44442001323253 : Int), 499999999999⟩, ⟨(88884002646507 : Int), 999999999999⟩⟩, ⟨⟨(72557130507001 : Int), 999999999999⟩, ⟨(20529193520953 : Int), 199999999999⟩⟩), (⟨⟨(20062574162679 : Int), 199999999999⟩, ⟨(25078217703349 : Int), 249999999999⟩⟩, ⟨⟨(83021718335041 : Int), 999999999999⟩, ⟨(57516820118873 : Int), 499999999999⟩⟩),
    (⟨⟨(2286391160759 : Int), 999999999999⟩, ⟨(57159779019 : Int), 24999999999⟩⟩, ⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5909041521937 : Int), 499999999999⟩, ⟨(94544664351 : Int), 7999999999⟩⟩, ⟨⟨(85718860157 : Int), 7999999999⟩, ⟨(801673060109 : Int), 62499999999⟩⟩),
    (⟨⟨(2286391160759 : Int), 999999999999⟩, ⟨(57159779019 : Int), 24999999999⟩⟩, ⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(122444164341 : Int), 12499999999⟩, ⟨(9795533147281 : Int), 999999999999⟩⟩, ⟨⟨(8395908206999 : Int), 999999999999⟩, ⟨(275469672399 : Int), 24999999999⟩⟩),
    (⟨⟨(2286391160759 : Int), 999999999999⟩, ⟨(57159779019 : Int), 24999999999⟩⟩, ⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4653515399613 : Int), 499999999999⟩, ⟨(9307030799227 : Int), 999999999999⟩⟩, ⟨⟨(7478111883021 : Int), 999999999999⟩, ⟨(10831412062169 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨141, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2051
namespace L2052
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨142, by decide⟩
  hi := CT755Cell11.leafHi ⟨142, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(90352060618029 : Int), 999999999999⟩, ⟨(9035206061803 : Int), 99999999999⟩⟩, ⟨⟨(74248365726323 : Int), 999999999999⟩, ⟨(103991201083641 : Int), 999999999999⟩⟩), (⟨⟨(84779225014249 : Int), 999999999999⟩, ⟨(339116900057 : Int), 3999999999⟩⟩, ⟨⟨(16896393381949 : Int), 249999999999⟩, ⟨(99031430560971 : Int), 999999999999⟩⟩), (⟨⟨(9568029334071 : Int), 99999999999⟩, ⟨(95680293340711 : Int), 999999999999⟩⟩, ⟨⟨(19353335852849 : Int), 249999999999⟩, ⟨(110980229452809 : Int), 999999999999⟩⟩),
    (⟨⟨(2208358236337 : Int), 999999999999⟩, ⟨(1104179118169 : Int), 499999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5678660412973 : Int), 499999999999⟩, ⟨(11357320825947 : Int), 999999999999⟩⟩, ⟨⟨(10137284265781 : Int), 999999999999⟩, ⟨(6229224277583 : Int), 499999999999⟩⟩),
    (⟨⟨(2208358236337 : Int), 999999999999⟩, ⟨(1104179118169 : Int), 499999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9873985568133 : Int), 999999999999⟩, ⟨(4936992784067 : Int), 499999999999⟩⟩, ⟨⟨(8496128719873 : Int), 999999999999⟩, ⟨(5540915510427 : Int), 499999999999⟩⟩),
    (⟨⟨(2208358236337 : Int), 999999999999⟩, ⟨(1104179118169 : Int), 499999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2155602189309 : Int), 249999999999⟩, ⟨(8622408757237 : Int), 999999999999⟩⟩, ⟨⟨(6509758743959 : Int), 999999999999⟩, ⟨(10310912018303 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨142, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2052
namespace L2053
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨143, by decide⟩
  hi := CT755Cell11.leafHi ⟨143, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(49236511901101 : Int), 499999999999⟩, ⟨(98473023802203 : Int), 999999999999⟩⟩, ⟨⟨(82912259159941 : Int), 999999999999⟩, ⟨(111890259247591 : Int), 999999999999⟩⟩), (⟨⟨(17849154263459 : Int), 199999999999⟩, ⟨(5577860707331 : Int), 62499999999⟩⟩, ⟨⟨(72885230801951 : Int), 999999999999⟩, ⟨(51520283692407 : Int), 499999999999⟩⟩), (⟨⟨(50360578181869 : Int), 499999999999⟩, ⟨(100721156363739 : Int), 999999999999⟩⟩, ⟨⟨(41698880964597 : Int), 499999999999⟩, ⟨(11547430876043 : Int), 99999999999⟩⟩),
    (⟨⟨(2286391160759 : Int), 999999999999⟩, ⟨(57159779019 : Int), 24999999999⟩⟩, ⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5678660412973 : Int), 499999999999⟩, ⟨(11357320825947 : Int), 999999999999⟩⟩, ⟨⟨(10137284265781 : Int), 999999999999⟩, ⟨(6229224277583 : Int), 499999999999⟩⟩),
    (⟨⟨(2286391160759 : Int), 999999999999⟩, ⟨(57159779019 : Int), 24999999999⟩⟩, ⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(326911575867 : Int), 31249999999⟩, ⟨(2092234085549 : Int), 199999999999⟩⟩, ⟨⟨(9229431595553 : Int), 999999999999⟩, ⟨(11562429063983 : Int), 999999999999⟩⟩),
    (⟨⟨(2286391160759 : Int), 999999999999⟩, ⟨(57159779019 : Int), 24999999999⟩⟩, ⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4653515399613 : Int), 499999999999⟩, ⟨(9307030799227 : Int), 999999999999⟩⟩, ⟨⟨(7478111883021 : Int), 999999999999⟩, ⟨(10831412062169 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨143, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2053
namespace L2054
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨144, by decide⟩
  hi := CT755Cell11.leafHi ⟨144, by decide⟩
  cq := ![⟨(48768461 : Int), 9999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(44715770340869 : Int), 499999999999⟩, ⟨(89431540681739 : Int), 999999999999⟩⟩, ⟨⟨(1135853092667 : Int), 15624999999⟩, ⟨(103496359207049 : Int), 999999999999⟩⟩), (⟨⟨(2097887048443 : Int), 24999999999⟩, ⟨(83915481937721 : Int), 999999999999⟩⟩, ⟨⟨(16527276029781 : Int), 249999999999⟩, ⟨(19711116224351 : Int), 199999999999⟩⟩), (⟨⟨(94705488594389 : Int), 999999999999⟩, ⟨(9470548859439 : Int), 99999999999⟩⟩, ⟨⟨(15151178990109 : Int), 199999999999⟩, ⟨(110450457310263 : Int), 999999999999⟩⟩),
    (⟨⟨(2208358236337 : Int), 999999999999⟩, ⟨(1104179118169 : Int), 499999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5678660412973 : Int), 499999999999⟩, ⟨(11357320825947 : Int), 999999999999⟩⟩, ⟨⟨(10137284265781 : Int), 999999999999⟩, ⟨(6229224277583 : Int), 499999999999⟩⟩),
    (⟨⟨(2208358236337 : Int), 999999999999⟩, ⟨(1104179118169 : Int), 499999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4568993502899 : Int), 499999999999⟩, ⟨(9137987005799 : Int), 999999999999⟩⟩, ⟨⟨(1886523586133 : Int), 249999999999⟩, ⟨(10491047287077 : Int), 999999999999⟩⟩),
    (⟨⟨(2208358236337 : Int), 999999999999⟩, ⟨(1104179118169 : Int), 499999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2155602189309 : Int), 249999999999⟩, ⟨(8622408757237 : Int), 999999999999⟩⟩, ⟨⟨(6509758743959 : Int), 999999999999⟩, ⟨(10310912018303 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨144, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2054
namespace L2055
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨145, by decide⟩
  hi := CT755Cell11.leafHi ⟨145, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(9773884201751 : Int), 99999999999⟩, ⟨(97738842017511 : Int), 999999999999⟩⟩, ⟨⟨(81621862730243 : Int), 999999999999⟩, ⟨(111551037656731 : Int), 999999999999⟩⟩), (⟨⟨(11072548103419 : Int), 124999999999⟩, ⟨(88580384827353 : Int), 999999999999⟩⟩, ⟨⟨(35849697270921 : Int), 499999999999⟩, ⟨(102723736179409 : Int), 999999999999⟩⟩), (⟨⟨(999702132579 : Int), 9999999999⟩, ⟨(99970213257901 : Int), 999999999999⟩⟩, ⟨⟨(41033159964903 : Int), 499999999999⟩, ⟨(3597580324367 : Int), 31249999999⟩⟩),
    (⟨⟨(2286391160759 : Int), 999999999999⟩, ⟨(57159779019 : Int), 24999999999⟩⟩, ⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5678660412973 : Int), 499999999999⟩, ⟨(11357320825947 : Int), 999999999999⟩⟩, ⟨⟨(10137284265781 : Int), 999999999999⟩, ⟨(6229224277583 : Int), 499999999999⟩⟩),
    (⟨⟨(2286391160759 : Int), 999999999999⟩, ⟨(57159779019 : Int), 24999999999⟩⟩, ⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(122444164341 : Int), 12499999999⟩, ⟨(9795533147281 : Int), 999999999999⟩⟩, ⟨⟨(8395908206999 : Int), 999999999999⟩, ⟨(275469672399 : Int), 24999999999⟩⟩),
    (⟨⟨(2286391160759 : Int), 999999999999⟩, ⟨(57159779019 : Int), 24999999999⟩⟩, ⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4653515399613 : Int), 499999999999⟩, ⟨(9307030799227 : Int), 999999999999⟩⟩, ⟨⟨(7478111883021 : Int), 999999999999⟩, ⟨(10831412062169 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨145, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2055
namespace L2056
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨146, by decide⟩
  hi := CT755Cell11.leafHi ⟨146, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(100558692670831 : Int), 999999999999⟩, ⟨(6284918291927 : Int), 62499999999⟩⟩, ⟨⟨(78692461523913 : Int), 999999999999⟩, ⟨(23691009132277 : Int), 199999999999⟩⟩), (⟨⟨(92704240181183 : Int), 999999999999⟩, ⟨(1448503752831 : Int), 15624999999⟩⟩, ⟨⟨(72521283843223 : Int), 999999999999⟩, ⟨(109219117762743 : Int), 999999999999⟩⟩), (⟨⟨(110101475468809 : Int), 999999999999⟩, ⟨(11010147546881 : Int), 99999999999⟩⟩, ⟨⟨(5494310490819 : Int), 62499999999⟩, ⟨(64258624269081 : Int), 499999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(3060490892677 : Int), 249999999999⟩, ⟨(12241963570709 : Int), 999999999999⟩⟩, ⟨⟨(10991026714867 : Int), 999999999999⟩, ⟨(13376422387403 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4921208721951 : Int), 499999999999⟩, ⟨(9842417443903 : Int), 999999999999⟩⟩, ⟨⟨(7542081631983 : Int), 999999999999⟩, ⟨(11698861779531 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(9946607779287 : Int), 999999999999⟩, ⟨(1243325972411 : Int), 124999999999⟩⟩, ⟨⟨(1993690537851 : Int), 249999999999⟩, ⟨(5793815264109 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨146, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2056
namespace L2057
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨147, by decide⟩
  hi := CT755Cell11.leafHi ⟨147, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(12739034059787 : Int), 124999999999⟩, ⟨(101912272478297 : Int), 999999999999⟩⟩, ⟨⟨(16083660670709 : Int), 199999999999⟩, ⟨(59802004667733 : Int), 499999999999⟩⟩), (⟨⟨(2504365815887 : Int), 24999999999⟩, ⟨(100174632635481 : Int), 999999999999⟩⟩, ⟨⟨(15937249088821 : Int), 199999999999⟩, ⟨(29283118360167 : Int), 249999999999⟩⟩), (⟨⟨(106032627090027 : Int), 999999999999⟩, ⟨(26508156772507 : Int), 249999999999⟩⟩, ⟨⟨(84914015347511 : Int), 999999999999⟩, ⟨(30898468826129 : Int), 249999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(12403489433247 : Int), 999999999999⟩, ⟨(387609044789 : Int), 31249999999⟩⟩, ⟨⟨(11158542112409 : Int), 999999999999⟩, ⟨(1691800253091 : Int), 124999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(10869347850601 : Int), 999999999999⟩, ⟨(5434673925301 : Int), 499999999999⟩⟩, ⟨⟨(8995272692189 : Int), 999999999999⟩, ⟨(249295418801 : Int), 19999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4489053212833 : Int), 499999999999⟩, ⟨(8978106425667 : Int), 999999999999⟩⟩, ⟨⟨(3253626963333 : Int), 499999999999⟩, ⟨(10902680235387 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨147, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2057
namespace L2058
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨148, by decide⟩
  hi := CT755Cell11.leafHi ⟨148, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(5410070962647 : Int), 49999999999⟩, ⟨(108201419252941 : Int), 999999999999⟩⟩, ⟨⟨(10953423233679 : Int), 124999999999⟩, ⟨(125445348667819 : Int), 999999999999⟩⟩), (⟨⟨(106356547260873 : Int), 999999999999⟩, ⟨(53178273630437 : Int), 499999999999⟩⟩, ⟨⟨(43410552316779 : Int), 499999999999⟩, ⟨(122823149612431 : Int), 999999999999⟩⟩), (⟨⟨(1480868484757 : Int), 12499999999⟩, ⟨(118469478780561 : Int), 999999999999⟩⟩, ⟨⟨(19555008408741 : Int), 199999999999⟩, ⟨(136051740005143 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2595836160691 : Int), 199999999999⟩, ⟨(101399850027 : Int), 7812499999⟩⟩, ⟨⟨(1190285744677 : Int), 99999999999⟩, ⟨(1397283984233 : Int), 99999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(10869347850601 : Int), 999999999999⟩, ⟨(5434673925301 : Int), 499999999999⟩⟩, ⟨⟨(8995272692189 : Int), 999999999999⟩, ⟨(249295418801 : Int), 19999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(9946607779287 : Int), 999999999999⟩, ⟨(1243325972411 : Int), 124999999999⟩⟩, ⟨⟨(1993690537851 : Int), 249999999999⟩, ⟨(5793815264109 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨148, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2058
end

end P2LmainB30
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
