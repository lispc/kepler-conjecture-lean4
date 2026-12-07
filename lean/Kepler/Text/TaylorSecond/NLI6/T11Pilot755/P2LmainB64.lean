/-
P2LmainB64 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `main` leaf batch 64: 25 leaves (global indices 3570–3594), cells [19, 20].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT19
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT20

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2LmainB64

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

namespace L3570
def p : Pmain where
  lo := CT755Cell19.leafLo ⟨26, by decide⟩
  hi := CT755Cell19.leafHi ⟨26, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(35635161497663 : Int), 249999999999⟩, ⟨(142540645990653 : Int), 999999999999⟩⟩, ⟨⟨(119971985215481 : Int), 999999999999⟩, ⟨(16199504400543 : Int), 99999999999⟩⟩), (⟨⟨(35635161497663 : Int), 249999999999⟩, ⟨(142540645990653 : Int), 999999999999⟩⟩, ⟨⟨(119971985215481 : Int), 999999999999⟩, ⟨(16199504400543 : Int), 99999999999⟩⟩), (⟨⟨(69520206692457 : Int), 499999999999⟩, ⟨(27808082676983 : Int), 199999999999⟩⟩, ⟨⟨(2792929541031 : Int), 24999999999⟩, ⟨(161813919162209 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12104652680233 : Int), 999999999999⟩, ⟨(6052326340117 : Int), 499999999999⟩⟩, ⟨⟨(5173897314737 : Int), 499999999999⟩, ⟨(13637022377499 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(3334833044527 : Int), 249999999999⟩, ⟨(13339332178109 : Int), 999999999999⟩⟩, ⟨⟨(12341127287713 : Int), 999999999999⟩, ⟨(7133935505461 : Int), 499999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12104652680233 : Int), 999999999999⟩, ⟨(6052326340117 : Int), 499999999999⟩⟩, ⟨⟨(5173897314737 : Int), 499999999999⟩, ⟨(13637022377499 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨26, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3570
namespace L3571
def p : Pmain where
  lo := CT755Cell19.leafLo ⟨27, by decide⟩
  hi := CT755Cell19.leafHi ⟨27, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(953784496773 : Int), 7812499999⟩, ⟨(24416883117389 : Int), 199999999999⟩⟩, ⟨⟨(97398917535121 : Int), 999999999999⟩, ⟨(35639391760907 : Int), 249999999999⟩⟩), (⟨⟨(953784496773 : Int), 7812499999⟩, ⟨(24416883117389 : Int), 199999999999⟩⟩, ⟨⟨(97398917535121 : Int), 999999999999⟩, ⟨(35639391760907 : Int), 249999999999⟩⟩), (⟨⟨(125320765968977 : Int), 999999999999⟩, ⟨(62660382984489 : Int), 499999999999⟩⟩, ⟨⟨(47695563730103 : Int), 499999999999⟩, ⟨(37342269588207 : Int), 249999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2289174537603 : Int), 199999999999⟩, ⟨(715367043001 : Int), 62499999999⟩⟩, ⟨⟨(1174057253401 : Int), 124999999999⟩, ⟨(13183236908577 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(11071460630571 : Int), 999999999999⟩, ⟨(2767865157643 : Int), 249999999999⟩⟩, ⟨⟨(1174507136323 : Int), 124999999999⟩, ⟨(6262359621961 : Int), 499999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2289174537603 : Int), 199999999999⟩, ⟨(715367043001 : Int), 62499999999⟩⟩, ⟨⟨(1174057253401 : Int), 124999999999⟩, ⟨(13183236908577 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨27, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3571
namespace L3572
def p : Pmain where
  lo := CT755Cell19.leafLo ⟨28, by decide⟩
  hi := CT755Cell19.leafHi ⟨28, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(32259173071369 : Int), 249999999999⟩, ⟨(129036692285477 : Int), 999999999999⟩⟩, ⟨⟨(52936144490107 : Int), 499999999999⟩, ⟨(74316879539651 : Int), 499999999999⟩⟩), (⟨⟨(27158370073947 : Int), 199999999999⟩, ⟨(16973981296217 : Int), 124999999999⟩⟩, ⟨⟨(55978004517911 : Int), 499999999999⟩, ⟨(4875871846563 : Int), 31249999999⟩⟩), (⟨⟨(26491468280491 : Int), 199999999999⟩, ⟨(16557167675307 : Int), 124999999999⟩⟩, ⟨⟨(104047534776639 : Int), 999999999999⟩, ⟨(38942269041587 : Int), 249999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12104652680233 : Int), 999999999999⟩, ⟨(6052326340117 : Int), 499999999999⟩⟩, ⟨⟨(5173897314737 : Int), 499999999999⟩, ⟨(13637022377499 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(11779143227171 : Int), 999999999999⟩, ⟨(2944785806793 : Int), 249999999999⟩⟩, ⟨⟨(1035106152771 : Int), 99999999999⟩, ⟨(13051894712341 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2289174537603 : Int), 199999999999⟩, ⟨(715367043001 : Int), 62499999999⟩⟩, ⟨⟨(1174057253401 : Int), 124999999999⟩, ⟨(13183236908577 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨28, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3572
namespace L3573
def p : Pmain where
  lo := CT755Cell19.leafLo ⟨29, by decide⟩
  hi := CT755Cell19.leafHi ⟨29, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(27158370073947 : Int), 199999999999⟩, ⟨(16973981296217 : Int), 124999999999⟩⟩, ⟨⟨(55978004517911 : Int), 499999999999⟩, ⟨(4875871846563 : Int), 31249999999⟩⟩), (⟨⟨(32259173071369 : Int), 249999999999⟩, ⟨(129036692285477 : Int), 999999999999⟩⟩, ⟨⟨(52936144490107 : Int), 499999999999⟩, ⟨(74316879539651 : Int), 499999999999⟩⟩), (⟨⟨(26491468280491 : Int), 199999999999⟩, ⟨(16557167675307 : Int), 124999999999⟩⟩, ⟨⟨(104047534776639 : Int), 999999999999⟩, ⟨(38942269041587 : Int), 249999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2289174537603 : Int), 199999999999⟩, ⟨(715367043001 : Int), 62499999999⟩⟩, ⟨⟨(1174057253401 : Int), 124999999999⟩, ⟨(13183236908577 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(11779143227171 : Int), 999999999999⟩, ⟨(2944785806793 : Int), 249999999999⟩⟩, ⟨⟨(1035106152771 : Int), 99999999999⟩, ⟨(13051894712341 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12104652680233 : Int), 999999999999⟩, ⟨(6052326340117 : Int), 499999999999⟩⟩, ⟨⟨(5173897314737 : Int), 499999999999⟩, ⟨(13637022377499 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨29, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3573
namespace L3574
def p : Pmain where
  lo := CT755Cell19.leafLo ⟨30, by decide⟩
  hi := CT755Cell19.leafHi ⟨30, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(143078962137611 : Int), 999999999999⟩, ⟨(35769740534403 : Int), 249999999999⟩⟩, ⟨⟨(6015346655379 : Int), 49999999999⟩, ⟨(10168390946911 : Int), 62499999999⟩⟩), (⟨⟨(143078962137611 : Int), 999999999999⟩, ⟨(35769740534403 : Int), 249999999999⟩⟩, ⟨⟨(6015346655379 : Int), 49999999999⟩, ⟨(10168390946911 : Int), 62499999999⟩⟩), (⟨⟨(139565510623563 : Int), 999999999999⟩, ⟨(34891377655891 : Int), 249999999999⟩⟩, ⟨⟨(112064016668583 : Int), 999999999999⟩, ⟨(162476828130463 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12104652680233 : Int), 999999999999⟩, ⟨(6052326340117 : Int), 499999999999⟩⟩, ⟨⟨(5173897314737 : Int), 499999999999⟩, ⟨(13637022377499 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6196903870723 : Int), 499999999999⟩, ⟨(12393807741447 : Int), 999999999999⟩⟩, ⟨⟨(11160425575747 : Int), 999999999999⟩, ⟨(1689387100549 : Int), 124999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12104652680233 : Int), 999999999999⟩, ⟨(6052326340117 : Int), 499999999999⟩⟩, ⟨⟨(5173897314737 : Int), 499999999999⟩, ⟨(13637022377499 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell19.leafB ⟨30, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3574
namespace L3575
def p : Pmain where
  lo := CT755Cell20.leafLo ⟨0, by decide⟩
  hi := CT755Cell20.leafHi ⟨0, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(104197805983507 : Int), 999999999999⟩, ⟨(26049451495877 : Int), 249999999999⟩⟩, ⟨⟨(16858883216647 : Int), 199999999999⟩, ⟨(24173387814487 : Int), 199999999999⟩⟩), (⟨⟨(104197805983507 : Int), 999999999999⟩, ⟨(26049451495877 : Int), 249999999999⟩⟩, ⟨⟨(16858883216647 : Int), 199999999999⟩, ⟨(24173387814487 : Int), 199999999999⟩⟩), (⟨⟨(23081579631059 : Int), 249999999999⟩, ⟨(92326318524237 : Int), 999999999999⟩⟩, ⟨⟨(14730587512109 : Int), 199999999999⟩, ⟨(13476567031553 : Int), 124999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2103994604017 : Int), 199999999999⟩, ⟨(5259986510043 : Int), 499999999999⟩⟩, ⟨⟨(2164503952521 : Int), 249999999999⟩, ⟨(6049347628443 : Int), 499999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2441050678789 : Int), 199999999999⟩, ⟨(6102626696973 : Int), 499999999999⟩⟩, ⟨⟨(5439769160223 : Int), 499999999999⟩, ⟨(20938203507 : Int), 1562499999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2103994604017 : Int), 199999999999⟩, ⟨(5259986510043 : Int), 499999999999⟩⟩, ⟨⟨(2164503952521 : Int), 249999999999⟩, ⟨(6049347628443 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell20.leafB ⟨0, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3575
namespace L3576
def p : Pmain where
  lo := CT755Cell20.leafLo ⟨1, by decide⟩
  hi := CT755Cell20.leafHi ⟨1, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(112549954472179 : Int), 999999999999⟩, ⟨(5627497723609 : Int), 49999999999⟩⟩, ⟨⟨(94589231938931 : Int), 999999999999⟩, ⟨(3200377097369 : Int), 24999999999⟩⟩), (⟨⟨(112549954472179 : Int), 999999999999⟩, ⟨(5627497723609 : Int), 49999999999⟩⟩, ⟨⟨(94589231938931 : Int), 999999999999⟩, ⟨(3200377097369 : Int), 24999999999⟩⟩), (⟨⟨(53165948311447 : Int), 499999999999⟩, ⟨(21266379324579 : Int), 199999999999⟩⟩, ⟨⟨(22218951604049 : Int), 249999999999⟩, ⟨(30325356049759 : Int), 249999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2863565483109 : Int), 249999999999⟩, ⟨(11454261932437 : Int), 999999999999⟩⟩, ⟨⟨(77357121223 : Int), 7812499999⟩, ⟨(6410076869213 : Int), 499999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2441050678789 : Int), 199999999999⟩, ⟨(6102626696973 : Int), 499999999999⟩⟩, ⟨⟨(5439769160223 : Int), 499999999999⟩, ⟨(20938203507 : Int), 1562499999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2863565483109 : Int), 249999999999⟩, ⟨(11454261932437 : Int), 999999999999⟩⟩, ⟨⟨(77357121223 : Int), 7812499999⟩, ⟨(6410076869213 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell20.leafB ⟨1, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3576
namespace L3577
def p : Pmain where
  lo := CT755Cell20.leafLo ⟨2, by decide⟩
  hi := CT755Cell20.leafHi ⟨2, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(55154643042749 : Int), 499999999999⟩, ⟨(110309286085499 : Int), 999999999999⟩⟩, ⟨⟨(91563836283179 : Int), 999999999999⟩, ⟨(63151288740793 : Int), 499999999999⟩⟩), (⟨⟨(14510506474173 : Int), 124999999999⟩, ⟨(23216810358677 : Int), 199999999999⟩⟩, ⟨⟨(48394286167473 : Int), 499999999999⟩, ⟨(66300426897007 : Int), 499999999999⟩⟩), (⟨⟨(24435376031149 : Int), 249999999999⟩, ⟨(97741504124597 : Int), 999999999999⟩⟩, ⟨⟨(8004245796471 : Int), 99999999999⟩, ⟨(112694312988921 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2825776517349 : Int), 249999999999⟩, ⟨(11303106069397 : Int), 999999999999⟩⟩, ⟨⟨(4870176218133 : Int), 499999999999⟩, ⟨(25349236521 : Int), 1999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1280523776913 : Int), 99999999999⟩, ⟨(12805237769131 : Int), 999999999999⟩⟩, ⟨⟨(11658585981809 : Int), 999999999999⟩, ⟨(2771466049243 : Int), 199999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2103994604017 : Int), 199999999999⟩, ⟨(5259986510043 : Int), 499999999999⟩⟩, ⟨⟨(2164503952521 : Int), 249999999999⟩, ⟨(6049347628443 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell20.leafB ⟨2, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3577
namespace L3578
def p : Pmain where
  lo := CT755Cell20.leafLo ⟨3, by decide⟩
  hi := CT755Cell20.leafHi ⟨3, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3705685254951 : Int), 31249999999⟩, ⟨(118581928158433 : Int), 999999999999⟩⟩, ⟨⟨(50702757011991 : Int), 499999999999⟩, ⟨(133567470205419 : Int), 999999999999⟩⟩), (⟨⟨(6239488613603 : Int), 49999999999⟩, ⟨(124789772272061 : Int), 999999999999⟩⟩, ⟨⟨(6697349139633 : Int), 62499999999⟩, ⟨(70111030230451 : Int), 499999999999⟩⟩), (⟨⟨(112030621295387 : Int), 999999999999⟩, ⟨(28007655323847 : Int), 249999999999⟩⟩, ⟨⟨(95273256727923 : Int), 999999999999⟩, ⟨(126588809806067 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(151682365287 : Int), 12499999999⟩, ⟨(12134589222961 : Int), 999999999999⟩⟩, ⟨⟨(86451703559 : Int), 7999999999⟩, ⟨(13331049090039 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1280523776913 : Int), 99999999999⟩, ⟨(12805237769131 : Int), 999999999999⟩⟩, ⟨⟨(11658585981809 : Int), 999999999999⟩, ⟨(2771466049243 : Int), 199999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2863565483109 : Int), 249999999999⟩, ⟨(11454261932437 : Int), 999999999999⟩⟩, ⟨⟨(77357121223 : Int), 7812499999⟩, ⟨(6410076869213 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell20.leafB ⟨3, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3578
namespace L3579
def p : Pmain where
  lo := CT755Cell20.leafLo ⟨4, by decide⟩
  hi := CT755Cell20.leafHi ⟨4, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(14510506474173 : Int), 124999999999⟩, ⟨(23216810358677 : Int), 199999999999⟩⟩, ⟨⟨(48394286167473 : Int), 499999999999⟩, ⟨(66300426897007 : Int), 499999999999⟩⟩), (⟨⟨(55154643042749 : Int), 499999999999⟩, ⟨(110309286085499 : Int), 999999999999⟩⟩, ⟨⟨(91563836283179 : Int), 999999999999⟩, ⟨(63151288740793 : Int), 499999999999⟩⟩), (⟨⟨(24435376031149 : Int), 249999999999⟩, ⟨(97741504124597 : Int), 999999999999⟩⟩, ⟨⟨(8004245796471 : Int), 99999999999⟩, ⟨(112694312988921 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2103994604017 : Int), 199999999999⟩, ⟨(5259986510043 : Int), 499999999999⟩⟩, ⟨⟨(2164503952521 : Int), 249999999999⟩, ⟨(6049347628443 : Int), 499999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(1280523776913 : Int), 99999999999⟩, ⟨(12805237769131 : Int), 999999999999⟩⟩, ⟨⟨(11658585981809 : Int), 999999999999⟩, ⟨(2771466049243 : Int), 199999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2825776517349 : Int), 249999999999⟩, ⟨(11303106069397 : Int), 999999999999⟩⟩, ⟨⟨(4870176218133 : Int), 499999999999⟩, ⟨(25349236521 : Int), 1999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell20.leafB ⟨4, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3579
namespace L3580
def p : Pmain where
  lo := CT755Cell20.leafLo ⟨5, by decide⟩
  hi := CT755Cell20.leafHi ⟨5, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(6239488613603 : Int), 49999999999⟩, ⟨(124789772272061 : Int), 999999999999⟩⟩, ⟨⟨(6697349139633 : Int), 62499999999⟩, ⟨(70111030230451 : Int), 499999999999⟩⟩), (⟨⟨(3705685254951 : Int), 31249999999⟩, ⟨(118581928158433 : Int), 999999999999⟩⟩, ⟨⟨(50702757011991 : Int), 499999999999⟩, ⟨(133567470205419 : Int), 999999999999⟩⟩), (⟨⟨(112030621295387 : Int), 999999999999⟩, ⟨(28007655323847 : Int), 249999999999⟩⟩, ⟨⟨(95273256727923 : Int), 999999999999⟩, ⟨(126588809806067 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2863565483109 : Int), 249999999999⟩, ⟨(11454261932437 : Int), 999999999999⟩⟩, ⟨⟨(77357121223 : Int), 7812499999⟩, ⟨(6410076869213 : Int), 499999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(1280523776913 : Int), 99999999999⟩, ⟨(12805237769131 : Int), 999999999999⟩⟩, ⟨⟨(11658585981809 : Int), 999999999999⟩, ⟨(2771466049243 : Int), 199999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(151682365287 : Int), 12499999999⟩, ⟨(12134589222961 : Int), 999999999999⟩⟩, ⟨⟨(86451703559 : Int), 7999999999⟩, ⟨(13331049090039 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell20.leafB ⟨5, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3580
namespace L3581
def p : Pmain where
  lo := CT755Cell20.leafLo ⟨6, by decide⟩
  hi := CT755Cell20.leafHi ⟨6, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(63515938590039 : Int), 499999999999⟩, ⟨(127031877180079 : Int), 999999999999⟩⟩, ⟨⟨(102808671454021 : Int), 999999999999⟩, ⟨(147324718610451 : Int), 999999999999⟩⟩), (⟨⟨(63515938590039 : Int), 499999999999⟩, ⟨(127031877180079 : Int), 999999999999⟩⟩, ⟨⟨(102808671454021 : Int), 999999999999⟩, ⟨(147324718610451 : Int), 999999999999⟩⟩), (⟨⟨(110558220977137 : Int), 999999999999⟩, ⟨(55279110488569 : Int), 499999999999⟩⟩, ⟨⟨(8242532682337 : Int), 99999999999⟩, ⟨(132861980827173 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11740932883421 : Int), 999999999999⟩, ⟨(5870466441711 : Int), 499999999999⟩⟩, ⟨⟨(9736880636323 : Int), 999999999999⟩, ⟨(1681201976173 : Int), 124999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(3334833044527 : Int), 249999999999⟩, ⟨(13339332178109 : Int), 999999999999⟩⟩, ⟨⟨(12341127287713 : Int), 999999999999⟩, ⟨(7133935505461 : Int), 499999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11740932883421 : Int), 999999999999⟩, ⟨(5870466441711 : Int), 499999999999⟩⟩, ⟨⟨(9736880636323 : Int), 999999999999⟩, ⟨(1681201976173 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell20.leafB ⟨6, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3581
namespace L3582
def p : Pmain where
  lo := CT755Cell20.leafLo ⟨7, by decide⟩
  hi := CT755Cell20.leafHi ⟨7, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(20746713841053 : Int), 199999999999⟩, ⟨(51866784602633 : Int), 499999999999⟩⟩, ⟨⟨(82632482932233 : Int), 999999999999⟩, ⟨(24243085219981 : Int), 199999999999⟩⟩), (⟨⟨(20746713841053 : Int), 199999999999⟩, ⟨(51866784602633 : Int), 499999999999⟩⟩, ⟨⟨(82632482932233 : Int), 999999999999⟩, ⟨(24243085219981 : Int), 199999999999⟩⟩), (⟨⟨(91914973273211 : Int), 999999999999⟩, ⟨(22978743318303 : Int), 249999999999⟩⟩, ⟨⟨(36075235513159 : Int), 499999999999⟩, ⟨(675781785529 : Int), 6249999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2103994604017 : Int), 199999999999⟩, ⟨(5259986510043 : Int), 499999999999⟩⟩, ⟨⟨(2164503952521 : Int), 249999999999⟩, ⟨(6049347628443 : Int), 499999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(11071460630571 : Int), 999999999999⟩, ⟨(2767865157643 : Int), 249999999999⟩⟩, ⟨⟨(1174507136323 : Int), 124999999999⟩, ⟨(6262359621961 : Int), 499999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2103994604017 : Int), 199999999999⟩, ⟨(5259986510043 : Int), 499999999999⟩⟩, ⟨⟨(2164503952521 : Int), 249999999999⟩, ⟨(6049347628443 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell20.leafB ⟨7, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3582
namespace L3583
def p : Pmain where
  lo := CT755Cell20.leafLo ⟨8, by decide⟩
  hi := CT755Cell20.leafHi ⟨8, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(28041069746687 : Int), 249999999999⟩, ⟨(112164278986749 : Int), 999999999999⟩⟩, ⟨⟨(23286152112509 : Int), 249999999999⟩, ⟨(64198389539621 : Int), 499999999999⟩⟩), (⟨⟨(28041069746687 : Int), 249999999999⟩, ⟨(112164278986749 : Int), 999999999999⟩⟩, ⟨⟨(23286152112509 : Int), 249999999999⟩, ⟨(64198389539621 : Int), 499999999999⟩⟩), (⟨⟨(105967528587037 : Int), 999999999999⟩, ⟨(52983764293519 : Int), 499999999999⟩⟩, ⟨⟨(43735072136053 : Int), 499999999999⟩, ⟨(121684872070057 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2863565483109 : Int), 249999999999⟩, ⟨(11454261932437 : Int), 999999999999⟩⟩, ⟨⟨(77357121223 : Int), 7812499999⟩, ⟨(6410076869213 : Int), 499999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(11071460630571 : Int), 999999999999⟩, ⟨(2767865157643 : Int), 249999999999⟩⟩, ⟨⟨(1174507136323 : Int), 124999999999⟩, ⟨(6262359621961 : Int), 499999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2863565483109 : Int), 249999999999⟩, ⟨(11454261932437 : Int), 999999999999⟩⟩, ⟨⟨(77357121223 : Int), 7812499999⟩, ⟨(6410076869213 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell20.leafB ⟨8, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3583
namespace L3584
def p : Pmain where
  lo := CT755Cell20.leafLo ⟨9, by decide⟩
  hi := CT755Cell20.leafHi ⟨9, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(2206420783777 : Int), 19999999999⟩, ⟨(110321039188851 : Int), 999999999999⟩⟩, ⟨⟨(1818585116313 : Int), 19999999999⟩, ⟨(31695163089409 : Int), 249999999999⟩⟩), (⟨⟨(116096420179643 : Int), 999999999999⟩, ⟨(29024105044911 : Int), 249999999999⟩⟩, ⟨⟨(96121596903619 : Int), 999999999999⟩, ⟨(133106709694721 : Int), 999999999999⟩⟩), (⟨⟨(4887595908539 : Int), 49999999999⟩, ⟨(97751918170781 : Int), 999999999999⟩⟩, ⟨⟨(39741879385069 : Int), 499999999999⟩, ⟨(113107060362757 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2825776517349 : Int), 249999999999⟩, ⟨(11303106069397 : Int), 999999999999⟩⟩, ⟨⟨(4870176218133 : Int), 499999999999⟩, ⟨(25349236521 : Int), 1999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(11779143227171 : Int), 999999999999⟩, ⟨(2944785806793 : Int), 249999999999⟩⟩, ⟨⟨(1035106152771 : Int), 99999999999⟩, ⟨(13051894712341 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2103994604017 : Int), 199999999999⟩, ⟨(5259986510043 : Int), 499999999999⟩⟩, ⟨⟨(2164503952521 : Int), 249999999999⟩, ⟨(6049347628443 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell20.leafB ⟨9, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3584
namespace L3585
def p : Pmain where
  lo := CT755Cell20.leafLo ⟨10, by decide⟩
  hi := CT755Cell20.leafHi ⟨10, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(59329685888199 : Int), 499999999999⟩, ⟨(118659371776399 : Int), 999999999999⟩⟩, ⟨⟨(12626115841107 : Int), 124999999999⟩, ⟨(67002406191539 : Int), 499999999999⟩⟩), (⟨⟨(124871270115787 : Int), 999999999999⟩, ⟨(31217817528947 : Int), 249999999999⟩⟩, ⟨⟨(21348153425689 : Int), 199999999999⟩, ⟨(140684316231381 : Int), 999999999999⟩⟩), (⟨⟨(112103786378557 : Int), 999999999999⟩, ⟨(56051893189279 : Int), 499999999999⟩⟩, ⟨⟨(94897757081849 : Int), 999999999999⟩, ⟨(25399947670539 : Int), 199999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(151682365287 : Int), 12499999999⟩, ⟨(12134589222961 : Int), 999999999999⟩⟩, ⟨⟨(86451703559 : Int), 7999999999⟩, ⟨(13331049090039 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(11779143227171 : Int), 999999999999⟩, ⟨(2944785806793 : Int), 249999999999⟩⟩, ⟨⟨(1035106152771 : Int), 99999999999⟩, ⟨(13051894712341 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2863565483109 : Int), 249999999999⟩, ⟨(11454261932437 : Int), 999999999999⟩⟩, ⟨⟨(77357121223 : Int), 7812499999⟩, ⟨(6410076869213 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell20.leafB ⟨10, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3585
namespace L3586
def p : Pmain where
  lo := CT755Cell20.leafLo ⟨11, by decide⟩
  hi := CT755Cell20.leafHi ⟨11, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(116096420179643 : Int), 999999999999⟩, ⟨(29024105044911 : Int), 249999999999⟩⟩, ⟨⟨(96121596903619 : Int), 999999999999⟩, ⟨(133106709694721 : Int), 999999999999⟩⟩), (⟨⟨(2206420783777 : Int), 19999999999⟩, ⟨(110321039188851 : Int), 999999999999⟩⟩, ⟨⟨(1818585116313 : Int), 19999999999⟩, ⟨(31695163089409 : Int), 249999999999⟩⟩), (⟨⟨(4887595908539 : Int), 49999999999⟩, ⟨(97751918170781 : Int), 999999999999⟩⟩, ⟨⟨(39741879385069 : Int), 499999999999⟩, ⟨(113107060362757 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2103994604017 : Int), 199999999999⟩, ⟨(5259986510043 : Int), 499999999999⟩⟩, ⟨⟨(2164503952521 : Int), 249999999999⟩, ⟨(6049347628443 : Int), 499999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(11779143227171 : Int), 999999999999⟩, ⟨(2944785806793 : Int), 249999999999⟩⟩, ⟨⟨(1035106152771 : Int), 99999999999⟩, ⟨(13051894712341 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2825776517349 : Int), 249999999999⟩, ⟨(11303106069397 : Int), 999999999999⟩⟩, ⟨⟨(4870176218133 : Int), 499999999999⟩, ⟨(25349236521 : Int), 1999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell20.leafB ⟨11, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3586
namespace L3587
def p : Pmain where
  lo := CT755Cell20.leafLo ⟨12, by decide⟩
  hi := CT755Cell20.leafHi ⟨12, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(124871270115787 : Int), 999999999999⟩, ⟨(31217817528947 : Int), 249999999999⟩⟩, ⟨⟨(21348153425689 : Int), 199999999999⟩, ⟨(140684316231381 : Int), 999999999999⟩⟩), (⟨⟨(59329685888199 : Int), 499999999999⟩, ⟨(118659371776399 : Int), 999999999999⟩⟩, ⟨⟨(12626115841107 : Int), 124999999999⟩, ⟨(67002406191539 : Int), 499999999999⟩⟩), (⟨⟨(112103786378557 : Int), 999999999999⟩, ⟨(56051893189279 : Int), 499999999999⟩⟩, ⟨⟨(94897757081849 : Int), 999999999999⟩, ⟨(25399947670539 : Int), 199999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2863565483109 : Int), 249999999999⟩, ⟨(11454261932437 : Int), 999999999999⟩⟩, ⟨⟨(77357121223 : Int), 7812499999⟩, ⟨(6410076869213 : Int), 499999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(11779143227171 : Int), 999999999999⟩, ⟨(2944785806793 : Int), 249999999999⟩⟩, ⟨⟨(1035106152771 : Int), 99999999999⟩, ⟨(13051894712341 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(151682365287 : Int), 12499999999⟩, ⟨(12134589222961 : Int), 999999999999⟩⟩, ⟨⟨(86451703559 : Int), 7999999999⟩, ⟨(13331049090039 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell20.leafB ⟨12, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3587
namespace L3588
def p : Pmain where
  lo := CT755Cell20.leafLo ⟨13, by decide⟩
  hi := CT755Cell20.leafHi ⟨13, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(12750231867473 : Int), 99999999999⟩, ⟨(127502318674731 : Int), 999999999999⟩⟩, ⟨⟨(20598888430847 : Int), 199999999999⟩, ⟨(148006173588141 : Int), 999999999999⟩⟩), (⟨⟨(12750231867473 : Int), 99999999999⟩, ⟨(127502318674731 : Int), 999999999999⟩⟩, ⟨⟨(20598888430847 : Int), 199999999999⟩, ⟨(148006173588141 : Int), 999999999999⟩⟩), (⟨⟨(110967655017451 : Int), 999999999999⟩, ⟨(27741913754363 : Int), 249999999999⟩⟩, ⟨⟨(258103620303 : Int), 3124999999⟩, ⟨(8339947890659 : Int), 62499999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11740932883421 : Int), 999999999999⟩, ⟨(5870466441711 : Int), 499999999999⟩⟩, ⟨⟨(9736880636323 : Int), 999999999999⟩, ⟨(1681201976173 : Int), 124999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6196903870723 : Int), 499999999999⟩, ⟨(12393807741447 : Int), 999999999999⟩⟩, ⟨⟨(11160425575747 : Int), 999999999999⟩, ⟨(1689387100549 : Int), 124999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11740932883421 : Int), 999999999999⟩, ⟨(5870466441711 : Int), 499999999999⟩⟩, ⟨⟨(9736880636323 : Int), 999999999999⟩, ⟨(1681201976173 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell20.leafB ⟨13, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3588
namespace L3589
def p : Pmain where
  lo := CT755Cell20.leafLo ⟨14, by decide⟩
  hi := CT755Cell20.leafHi ⟨14, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(20592809091283 : Int), 199999999999⟩, ⟨(3217626420513 : Int), 31249999999⟩⟩, ⟨⟨(20675805064691 : Int), 249999999999⟩, ⟨(59923631966721 : Int), 499999999999⟩⟩), (⟨⟨(20592809091283 : Int), 199999999999⟩, ⟨(3217626420513 : Int), 31249999999⟩⟩, ⟨⟨(82633891082331 : Int), 999999999999⟩, ⟨(11989507645477 : Int), 99999999999⟩⟩), (⟨⟨(91233123074181 : Int), 999999999999⟩, ⟨(45616561537091 : Int), 499999999999⟩⟩, ⟨⟨(72214725460117 : Int), 999999999999⟩, ⟨(3341266443103 : Int), 31249999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(10820489088409 : Int), 999999999999⟩, ⟨(1082048908841 : Int), 99999999999⟩⟩, ⟨⟨(4730049977589 : Int), 499999999999⟩, ⟨(2405597448143 : Int), 199999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2441050678789 : Int), 199999999999⟩, ⟨(6102626696973 : Int), 499999999999⟩⟩, ⟨⟨(5439769160223 : Int), 499999999999⟩, ⟨(20938203507 : Int), 1562499999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9052553281279 : Int), 999999999999⟩, ⟨(7072307251 : Int), 781249999⟩⟩, ⟨⟨(1625618090291 : Int), 249999999999⟩, ⟨(5513966245207 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell20.leafB ⟨14, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3589
namespace L3590
def p : Pmain where
  lo := CT755Cell20.leafLo ⟨15, by decide⟩
  hi := CT755Cell20.leafHi ⟨15, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(51192014550993 : Int), 499999999999⟩, ⟨(102384029101987 : Int), 999999999999⟩⟩, ⟨⟨(81444623528541 : Int), 999999999999⟩, ⟨(2394305922693 : Int), 19999999999⟩⟩), (⟨⟨(51192014550993 : Int), 499999999999⟩, ⟨(102384029101987 : Int), 999999999999⟩⟩, ⟨⟨(3255082883243 : Int), 39999999999⟩, ⟨(119761224817653 : Int), 999999999999⟩⟩), (⟨⟨(9071918927123 : Int), 99999999999⟩, ⟨(90719189271231 : Int), 999999999999⟩⟩, ⟨⟨(71091036963781 : Int), 999999999999⟩, ⟨(26699727371587 : Int), 249999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(10195578950633 : Int), 999999999999⟩, ⟨(5097789475317 : Int), 499999999999⟩⟩, ⟨⟨(4329984073181 : Int), 499999999999⟩, ⟨(5764213128893 : Int), 499999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2441050678789 : Int), 199999999999⟩, ⟨(6102626696973 : Int), 499999999999⟩⟩, ⟨⟨(5439769160223 : Int), 499999999999⟩, ⟨(20938203507 : Int), 1562499999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9052553281279 : Int), 999999999999⟩, ⟨(7072307251 : Int), 781249999⟩⟩, ⟨⟨(1625618090291 : Int), 249999999999⟩, ⟨(5513966245207 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell20.leafB ⟨15, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3590
namespace L3591
def p : Pmain where
  lo := CT755Cell20.leafLo ⟨16, by decide⟩
  hi := CT755Cell20.leafHi ⟨16, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(111659738342703 : Int), 999999999999⟩, ⟨(6978733646419 : Int), 62499999999⟩⟩, ⟨⟨(18499126050123 : Int), 199999999999⟩, ⟨(127985752011947 : Int), 999999999999⟩⟩), (⟨⟨(111659738342703 : Int), 999999999999⟩, ⟨(6978733646419 : Int), 62499999999⟩⟩, ⟨⟨(92463672901181 : Int), 999999999999⟩, ⟨(64004420798773 : Int), 499999999999⟩⟩), (⟨⟨(6593178896693 : Int), 62499999999⟩, ⟨(105490862347089 : Int), 999999999999⟩⟩, ⟨⟨(17377194523147 : Int), 199999999999⟩, ⟨(7579647872779 : Int), 62499999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2863565483109 : Int), 249999999999⟩, ⟨(11454261932437 : Int), 999999999999⟩⟩, ⟨⟨(77357121223 : Int), 7812499999⟩, ⟨(6410076869213 : Int), 499999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2441050678789 : Int), 199999999999⟩, ⟨(6102626696973 : Int), 499999999999⟩⟩, ⟨⟨(5439769160223 : Int), 499999999999⟩, ⟨(20938203507 : Int), 1562499999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(50902867243 : Int), 4999999999⟩, ⟨(10180573448601 : Int), 999999999999⟩⟩, ⟨⟨(8164870658413 : Int), 999999999999⟩, ⟨(1482307315767 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell20.leafB ⟨16, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3591
namespace L3592
def p : Pmain where
  lo := CT755Cell20.leafLo ⟨17, by decide⟩
  hi := CT755Cell20.leafHi ⟨17, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(108774752337753 : Int), 999999999999⟩, ⟨(54387376168877 : Int), 499999999999⟩⟩, ⟨⟨(22176364229071 : Int), 249999999999⟩, ⟨(125679096931639 : Int), 999999999999⟩⟩), (⟨⟨(114469184166429 : Int), 999999999999⟩, ⟨(11446918416643 : Int), 99999999999⟩⟩, ⟨⟨(93748728493113 : Int), 999999999999⟩, ⟨(2062119055337 : Int), 15624999999⟩⟩), (⟨⟨(19276360642987 : Int), 199999999999⟩, ⟨(12047725401867 : Int), 124999999999⟩⟩, ⟨⟨(77487000373931 : Int), 999999999999⟩, ⟨(56068415250869 : Int), 499999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2825776517349 : Int), 249999999999⟩, ⟨(11303106069397 : Int), 999999999999⟩⟩, ⟨⟨(4870176218133 : Int), 499999999999⟩, ⟨(25349236521 : Int), 1999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1280523776913 : Int), 99999999999⟩, ⟨(12805237769131 : Int), 999999999999⟩⟩, ⟨⟨(11658585981809 : Int), 999999999999⟩, ⟨(2771466049243 : Int), 199999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9052553281279 : Int), 999999999999⟩, ⟨(7072307251 : Int), 781249999⟩⟩, ⟨⟨(1625618090291 : Int), 249999999999⟩, ⟨(5513966245207 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell20.leafB ⟨17, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3592
namespace L3593
def p : Pmain where
  lo := CT755Cell20.leafLo ⟨18, by decide⟩
  hi := CT755Cell20.leafHi ⟨18, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(29413385193621 : Int), 249999999999⟩, ⟨(23530708154897 : Int), 199999999999⟩⟩, ⟨⟨(99347365053977 : Int), 999999999999⟩, ⟨(133472140802411 : Int), 999999999999⟩⟩), (⟨⟨(12381278318087 : Int), 99999999999⟩, ⟨(123812783180871 : Int), 999999999999⟩⟩, ⟨⟨(104968394106309 : Int), 999999999999⟩, ⟨(35036451372757 : Int), 249999999999⟩⟩), (⟨⟨(27788381153993 : Int), 249999999999⟩, ⟨(111153524615973 : Int), 999999999999⟩⟩, ⟨⟨(93319667959359 : Int), 999999999999⟩, ⟨(126497634922801 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(151682365287 : Int), 12499999999⟩, ⟨(12134589222961 : Int), 999999999999⟩⟩, ⟨⟨(86451703559 : Int), 7999999999⟩, ⟨(13331049090039 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1280523776913 : Int), 99999999999⟩, ⟨(12805237769131 : Int), 999999999999⟩⟩, ⟨⟨(11658585981809 : Int), 999999999999⟩, ⟨(2771466049243 : Int), 199999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(50902867243 : Int), 4999999999⟩, ⟨(10180573448601 : Int), 999999999999⟩⟩, ⟨⟨(8164870658413 : Int), 999999999999⟩, ⟨(1482307315767 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell20.leafB ⟨18, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3593
namespace L3594
def p : Pmain where
  lo := CT755Cell20.leafLo ⟨19, by decide⟩
  hi := CT755Cell20.leafHi ⟨19, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(57592475267473 : Int), 499999999999⟩, ⟨(115184950534947 : Int), 999999999999⟩⟩, ⟨⟨(94684727554743 : Int), 999999999999⟩, ⟨(132551680590479 : Int), 999999999999⟩⟩), (⟨⟨(21890982378731 : Int), 199999999999⟩, ⟨(13681863986707 : Int), 124999999999⟩⟩, ⟨⟨(89529584396487 : Int), 999999999999⟩, ⟨(25254868040113 : Int), 199999999999⟩⟩), (⟨⟨(96984470681997 : Int), 999999999999⟩, ⟨(48492235340999 : Int), 499999999999⟩⟩, ⟨⟨(7824837519931 : Int), 99999999999⟩, ⟨(28161550567221 : Int), 249999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2103994604017 : Int), 199999999999⟩, ⟨(5259986510043 : Int), 499999999999⟩⟩, ⟨⟨(2164503952521 : Int), 249999999999⟩, ⟨(6049347628443 : Int), 499999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(1280523776913 : Int), 99999999999⟩, ⟨(12805237769131 : Int), 999999999999⟩⟩, ⟨⟨(11658585981809 : Int), 999999999999⟩, ⟨(2771466049243 : Int), 199999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(125464844799 : Int), 12499999999⟩, ⟨(10037187583921 : Int), 999999999999⟩⟩, ⟨⟨(500143166799 : Int), 62499999999⟩, ⟨(11724061294701 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell20.leafB ⟨19, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L3594
end

end P2LmainB64
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
