/-
P2LmainB33 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `main` leaf batch 33: 25 leaves (global indices 2158–2201), cells [11, 12].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT11
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT12

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2LmainB33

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

namespace L2158
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨248, by decide⟩
  hi := CT755Cell11.leafHi ⟨248, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(116792746302779 : Int), 999999999999⟩, ⟨(5839637315139 : Int), 49999999999⟩⟩, ⟨⟨(22865905714549 : Int), 249999999999⟩, ⟨(137533620877023 : Int), 999999999999⟩⟩), (⟨⟨(2557522050149 : Int), 19999999999⟩, ⟨(127876102507451 : Int), 999999999999⟩⟩, ⟨⟨(51163105108487 : Int), 499999999999⟩, ⟨(149110502271381 : Int), 999999999999⟩⟩), (⟨⟨(124735972894731 : Int), 999999999999⟩, ⟨(31183993223683 : Int), 249999999999⟩⟩, ⟨⟨(47354803336519 : Int), 499999999999⟩, ⟨(36333683591 : Int), 244140624⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6913215990443 : Int), 499999999999⟩, ⟨(13826431980887 : Int), 999999999999⟩⟩, ⟨⟨(12638178326511 : Int), 999999999999⟩, ⟨(7460175789341 : Int), 499999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12344846518773 : Int), 999999999999⟩, ⟨(6172423259387 : Int), 499999999999⟩⟩, ⟨⟨(10986001615399 : Int), 999999999999⟩, ⟨(67841403223 : Int), 4999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1898588680181 : Int), 199999999999⟩, ⟨(4746471700453 : Int), 499999999999⟩⟩, ⟨⟨(1300448279467 : Int), 199999999999⟩, ⟨(2936332806797 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨248, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2158
namespace L2160
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨250, by decide⟩
  hi := CT755Cell11.leafHi ⟨250, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(56781158443997 : Int), 499999999999⟩, ⟨(22712463377599 : Int), 199999999999⟩⟩, ⟨⟨(92972366902831 : Int), 999999999999⟩, ⟨(26190791226249 : Int), 199999999999⟩⟩), (⟨⟨(118153687531877 : Int), 999999999999⟩, ⟨(59076843765939 : Int), 499999999999⟩⟩, ⟨⟨(24516567623961 : Int), 249999999999⟩, ⟨(27058155403351 : Int), 199999999999⟩⟩), (⟨⟨(124339112959167 : Int), 999999999999⟩, ⟨(1942798639987 : Int), 15624999999⟩⟩, ⟨⟨(10372842915491 : Int), 99999999999⟩, ⟨(141988883395849 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(13575360271867 : Int), 999999999999⟩, ⟨(3393840067967 : Int), 249999999999⟩⟩, ⟨⟨(3160213328137 : Int), 249999999999⟩, ⟨(3612388757393 : Int), 249999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2922435565743 : Int), 249999999999⟩, ⟨(11689742262973 : Int), 999999999999⟩⟩, ⟨⟨(10108643637511 : Int), 999999999999⟩, ⟨(6540555636933 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨250, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2160
namespace L2162
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨252, by decide⟩
  hi := CT755Cell11.leafHi ⟨252, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(29692744662571 : Int), 249999999999⟩, ⟨(23754195730057 : Int), 199999999999⟩⟩, ⟨⟨(98279780229559 : Int), 999999999999⟩, ⟨(27242742547051 : Int), 199999999999⟩⟩), (⟨⟨(65021032219843 : Int), 499999999999⟩, ⟨(130042064439687 : Int), 999999999999⟩⟩, ⟨⟨(54780172994473 : Int), 499999999999⟩, ⟨(73855276782119 : Int), 499999999999⟩⟩), (⟨⟨(65021032219843 : Int), 499999999999⟩, ⟨(130042064439687 : Int), 999999999999⟩⟩, ⟨⟨(109604060453009 : Int), 999999999999⟩, ⟨(147678119502127 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(7024234631139 : Int), 499999999999⟩, ⟨(14048469262279 : Int), 999999999999⟩⟩, ⟨⟨(13234127831503 : Int), 999999999999⟩, ⟨(3704531328031 : Int), 249999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12344846518773 : Int), 999999999999⟩, ⟨(6172423259387 : Int), 499999999999⟩⟩, ⟨⟨(10986001615399 : Int), 999999999999⟩, ⟨(67841403223 : Int), 4999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨252, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2162
namespace L2164
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨254, by decide⟩
  hi := CT755Cell11.leafHi ⟨254, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(23897528298999 : Int), 249999999999⟩, ⟨(95590113195997 : Int), 999999999999⟩⟩, ⟨⟨(36947144352021 : Int), 499999999999⟩, ⟨(14150184174249 : Int), 124999999999⟩⟩), (⟨⟨(26793253849933 : Int), 249999999999⟩, ⟨(107173015399733 : Int), 999999999999⟩⟩, ⟨⟨(42569362075053 : Int), 499999999999⟩, ⟨(979636041743 : Int), 7812499999⟩⟩), (⟨⟨(112783595216751 : Int), 999999999999⟩, ⟨(7048974701047 : Int), 62499999999⟩⟩, ⟨⟨(90049863237063 : Int), 999999999999⟩, ⟨(131648398512927 : Int), 999999999999⟩⟩),
    (⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(208584238139 : Int), 99999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(13733257205359 : Int), 999999999999⟩, ⟨(171665715067 : Int), 12499999999⟩⟩, ⟨⟨(1629408218259 : Int), 124999999999⟩, ⟨(14397449561169 : Int), 999999999999⟩⟩),
    (⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(208584238139 : Int), 99999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(1834904476633 : Int), 199999999999⟩, ⟨(4587261191583 : Int), 499999999999⟩⟩, ⟨⟨(3250732296227 : Int), 499999999999⟩, ⟨(5614149091169 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨254, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2164
namespace L2165
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨255, by decide⟩
  hi := CT755Cell11.leafHi ⟨255, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(23960381480257 : Int), 249999999999⟩, ⟨(95841525921029 : Int), 999999999999⟩⟩, ⟨⟨(18448987170487 : Int), 249999999999⟩, ⟨(14211215937967 : Int), 124999999999⟩⟩), (⟨⟨(107454892457417 : Int), 999999999999⟩, ⟨(53727446228709 : Int), 499999999999⟩⟩, ⟨⟨(3401310004587 : Int), 39999999999⟩, ⟨(6297328646737 : Int), 49999999999⟩⟩), (⟨⟨(113080228728987 : Int), 999999999999⟩, ⟨(28270057182247 : Int), 249999999999⟩⟩, ⟨⟨(8994171432339 : Int), 99999999999⟩, ⟨(132229967418017 : Int), 999999999999⟩⟩),
    (⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(208584238139 : Int), 99999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(104720030253 : Int), 7812499999⟩, ⟨(2680832774477 : Int), 199999999999⟩⟩, ⟨⟨(6321095296657 : Int), 499999999999⟩, ⟨(2825018479499 : Int), 199999999999⟩⟩),
    (⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(208584238139 : Int), 99999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(1834904476633 : Int), 199999999999⟩, ⟨(4587261191583 : Int), 499999999999⟩⟩, ⟨⟨(3250732296227 : Int), 499999999999⟩, ⟨(5614149091169 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨255, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2165
namespace L2167
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨257, by decide⟩
  hi := CT755Cell11.leafHi ⟨257, by decide⟩
  cq := ![⟨(108768461 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(12666077954919 : Int), 124999999999⟩, ⟨(101328623639353 : Int), 999999999999⟩⟩, ⟨⟨(79737544716601 : Int), 999999999999⟩, ⟨(59533402178649 : Int), 499999999999⟩⟩), (⟨⟨(59777136412523 : Int), 499999999999⟩, ⟨(119554272825047 : Int), 999999999999⟩⟩, ⟨⟨(97092664474351 : Int), 999999999999⟩, ⟨(34604427829689 : Int), 249999999999⟩⟩), (⟨⟨(59777136412523 : Int), 499999999999⟩, ⟨(119554272825047 : Int), 999999999999⟩⟩, ⟨⟨(9710363894203 : Int), 99999999999⟩, ⟨(138410012664067 : Int), 999999999999⟩⟩),
    (⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(208584238139 : Int), 99999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(7024234631139 : Int), 499999999999⟩, ⟨(14048469262279 : Int), 999999999999⟩⟩, ⟨⟨(13234127831503 : Int), 999999999999⟩, ⟨(3704531328031 : Int), 249999999999⟩⟩),
    (⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(208584238139 : Int), 99999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2028211745587 : Int), 199999999999⟩, ⟨(2475844416 : Int), 244140624⟩⟩, ⟨⟨(1600294360259 : Int), 199999999999⟩, ⟨(11902041558487 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨257, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2167
namespace L2169
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨259, by decide⟩
  hi := CT755Cell11.leafHi ⟨259, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3363180612527 : Int), 31249999999⟩, ⟨(21524355920173 : Int), 199999999999⟩⟩, ⟨⟨(85924080680683 : Int), 999999999999⟩, ⟨(62813110192247 : Int), 499999999999⟩⟩), (⟨⟨(6998310744183 : Int), 62499999999⟩, ⟨(111972971906929 : Int), 999999999999⟩⟩, ⟨⟨(18139746738409 : Int), 199999999999⟩, ⟨(129806134608497 : Int), 999999999999⟩⟩), (⟨⟨(6998310744183 : Int), 62499999999⟩, ⟨(111972971906929 : Int), 999999999999⟩⟩, ⟨⟨(4535278397361 : Int), 49999999999⟩, ⟨(129801359078833 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2611126755681 : Int), 199999999999⟩, ⟨(6527816889203 : Int), 499999999999⟩⟩, ⟨⟨(1497566840703 : Int), 124999999999⟩, ⟨(1756087334103 : Int), 124999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5230504745473 : Int), 499999999999⟩, ⟨(10461009490947 : Int), 999999999999⟩⟩, ⟨⟨(8429584730963 : Int), 999999999999⟩, ⟨(12157612446647 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨259, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2169
namespace L2170
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨260, by decide⟩
  hi := CT755Cell11.leafHi ⟨260, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(7122421671729 : Int), 62499999999⟩, ⟨(22791749349533 : Int), 199999999999⟩⟩, ⟨⟨(93030410776783 : Int), 999999999999⟩, ⟨(131599903462349 : Int), 999999999999⟩⟩), (⟨⟨(59283072605977 : Int), 499999999999⟩, ⟨(23713229042391 : Int), 199999999999⟩⟩, ⟨⟨(98152870743429 : Int), 999999999999⟩, ⟨(2124188467837 : Int), 15624999999⟩⟩), (⟨⟨(124773163077663 : Int), 999999999999⟩, ⟨(3899161346177 : Int), 31249999999⟩⟩, ⟨⟨(103773634698713 : Int), 999999999999⟩, ⟨(142715511386213 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(13575360271867 : Int), 999999999999⟩, ⟨(3393840067967 : Int), 249999999999⟩⟩, ⟨⟨(3160213328137 : Int), 249999999999⟩, ⟨(3612388757393 : Int), 249999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5230504745473 : Int), 499999999999⟩, ⟨(10461009490947 : Int), 999999999999⟩⟩, ⟨⟨(8429584730963 : Int), 999999999999⟩, ⟨(12157612446647 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨260, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2170
namespace L2171
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨261, by decide⟩
  hi := CT755Cell11.leafHi ⟨261, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3543297984707 : Int), 31249999999⟩, ⟨(181416856817 : Int), 1599999999⟩⟩, ⟨⟨(92404343813657 : Int), 999999999999⟩, ⟨(65524797921149 : Int), 499999999999⟩⟩), (⟨⟨(124145555445969 : Int), 999999999999⟩, ⟨(12414555544597 : Int), 99999999999⟩⟩, ⟨⟨(25769405242003 : Int), 249999999999⟩, ⟨(28424807425593 : Int), 199999999999⟩⟩), (⟨⟨(23593951762309 : Int), 199999999999⟩, ⟨(58984879405773 : Int), 499999999999⟩⟩, ⟨⟨(12189326165369 : Int), 124999999999⟩, ⟨(67684246610087 : Int), 499999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(13575360271867 : Int), 999999999999⟩, ⟨(3393840067967 : Int), 249999999999⟩⟩, ⟨⟨(3160213328137 : Int), 249999999999⟩, ⟨(3612388757393 : Int), 249999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(351524034267 : Int), 31249999999⟩, ⟨(2249753819309 : Int), 199999999999⟩⟩, ⟨⟨(1192973119557 : Int), 124999999999⟩, ⟨(6363681738579 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨261, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2171
namespace L2172
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨262, by decide⟩
  hi := CT755Cell11.leafHi ⟨262, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(119827587375973 : Int), 999999999999⟩, ⟨(59913793687987 : Int), 499999999999⟩⟩, ⟨⟨(99544948570413 : Int), 999999999999⟩, ⟨(68571321641789 : Int), 499999999999⟩⟩), (⟨⟨(65599471420879 : Int), 499999999999⟩, ⟨(131198942841759 : Int), 999999999999⟩⟩, ⟨⟨(110969516726271 : Int), 999999999999⟩, ⟨(148701350239761 : Int), 999999999999⟩⟩), (⟨⟨(65599471420879 : Int), 499999999999⟩, ⟨(131198942841759 : Int), 999999999999⟩⟩, ⟨⟨(13873105320557 : Int), 124999999999⟩, ⟨(580819968697 : Int), 3906249999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(7024234631139 : Int), 499999999999⟩, ⟨(14048469262279 : Int), 999999999999⟩⟩, ⟨⟨(13234127831503 : Int), 999999999999⟩, ⟨(3704531328031 : Int), 249999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(351524034267 : Int), 31249999999⟩, ⟨(2249753819309 : Int), 199999999999⟩⟩, ⟨⟨(1192973119557 : Int), 124999999999⟩, ⟨(6363681738579 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨262, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2172
namespace L2174
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨264, by decide⟩
  hi := CT755Cell11.leafHi ⟨264, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(11299318793423 : Int), 99999999999⟩, ⟨(112993187934231 : Int), 999999999999⟩⟩, ⟨⟨(22815946864391 : Int), 249999999999⟩, ⟨(16396380192163 : Int), 124999999999⟩⟩), (⟨⟨(117561548463117 : Int), 999999999999⟩, ⟨(58780774231559 : Int), 499999999999⟩⟩, ⟨⟨(96312560481183 : Int), 999999999999⟩, ⟨(135518729508693 : Int), 999999999999⟩⟩), (⟨⟨(24743195001961 : Int), 199999999999⟩, ⟨(61857987504903 : Int), 499999999999⟩⟩, ⟨⟨(25465000045963 : Int), 249999999999⟩, ⟨(5690107247889 : Int), 39999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(13575360271867 : Int), 999999999999⟩, ⟨(3393840067967 : Int), 249999999999⟩⟩, ⟨⟨(3160213328137 : Int), 249999999999⟩, ⟨(3612388757393 : Int), 249999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5230504745473 : Int), 499999999999⟩, ⟨(10461009490947 : Int), 999999999999⟩⟩, ⟨⟨(8429584730963 : Int), 999999999999⟩, ⟨(12157612446647 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨264, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2174
namespace L2176
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨266, by decide⟩
  hi := CT755Cell11.leafHi ⟨266, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(7423887717243 : Int), 62499999999⟩, ⟨(118782203475889 : Int), 999999999999⟩⟩, ⟨⟨(97724752109429 : Int), 999999999999⟩, ⟨(34157993711507 : Int), 249999999999⟩⟩), (⟨⟨(130054354474769 : Int), 999999999999⟩, ⟨(13005435447477 : Int), 99999999999⟩⟩, ⟨⟨(13622161529259 : Int), 124999999999⟩, ⟨(4630087996623 : Int), 31249999999⟩⟩), (⟨⟨(130054354474769 : Int), 999999999999⟩, ⟨(13005435447477 : Int), 99999999999⟩⟩, ⟨⟨(54505963173993 : Int), 499999999999⟩, ⟨(29627467086877 : Int), 199999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(7024234631139 : Int), 499999999999⟩, ⟨(14048469262279 : Int), 999999999999⟩⟩, ⟨⟨(13234127831503 : Int), 999999999999⟩, ⟨(3704531328031 : Int), 249999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(351524034267 : Int), 31249999999⟩, ⟨(2249753819309 : Int), 199999999999⟩⟩, ⟨⟨(1192973119557 : Int), 124999999999⟩, ⟨(6363681738579 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨266, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2176
namespace L2178
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨1, by decide⟩
  hi := CT755Cell12.leafHi ⟨1, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(14160184540463 : Int), 124999999999⟩, ⟨(22656295264741 : Int), 199999999999⟩⟩, ⟨⟨(94519768404091 : Int), 999999999999⟩, ⟨(8084369355669 : Int), 62499999999⟩⟩), (⟨⟨(261750185441 : Int), 2499999999⟩, ⟨(104700074176401 : Int), 999999999999⟩⟩, ⟨⟨(10597106132979 : Int), 124999999999⟩, ⟨(24279289057051 : Int), 199999999999⟩⟩), (⟨⟨(1186706976321 : Int), 12499999999⟩, ⟨(94936558105681 : Int), 999999999999⟩⟩, ⟨⟨(15414662095347 : Int), 199999999999⟩, ⟨(109934548446169 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(757306933429 : Int), 62499999999⟩, ⟨(2423382186973 : Int), 199999999999⟩⟩, ⟨⟨(2684255535737 : Int), 249999999999⟩, ⟨(2670995445213 : Int), 199999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨1, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2178
namespace L2179
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨2, by decide⟩
  hi := CT755Cell12.leafHi ⟨2, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(7301502270633 : Int), 62499999999⟩, ⟨(116824036330129 : Int), 999999999999⟩⟩, ⟨⟨(45510562667313 : Int), 499999999999⟩, ⟨(13787989582149 : Int), 99999999999⟩⟩), (⟨⟨(110128751002483 : Int), 999999999999⟩, ⟨(27532187750621 : Int), 249999999999⟩⟩, ⟨⟨(86441185794409 : Int), 999999999999⟩, ⟨(129555412828607 : Int), 999999999999⟩⟩), (⟨⟨(6654547307513 : Int), 62499999999⟩, ⟨(106472756920209 : Int), 999999999999⟩⟩, ⟨⟨(16912231664369 : Int), 199999999999⟩, ⟨(24917709714697 : Int), 199999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(12854184332239 : Int), 999999999999⟩, ⟨(160677304153 : Int), 12499999999⟩⟩, ⟨⟨(11667127424801 : Int), 999999999999⟩, ⟨(13940525361257 : Int), 999999999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(12363466102873 : Int), 999999999999⟩, ⟨(6181733051437 : Int), 499999999999⟩⟩, ⟨⟨(10707487118693 : Int), 999999999999⟩, ⟨(13822456646951 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨2, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2179
namespace L2182
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨5, by decide⟩
  hi := CT755Cell12.leafHi ⟨5, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(120702241642829 : Int), 999999999999⟩, ⟨(12070224164283 : Int), 99999999999⟩⟩, ⟨⟨(102099541091487 : Int), 999999999999⟩, ⟨(136798194374473 : Int), 999999999999⟩⟩), (⟨⟨(111558694884501 : Int), 999999999999⟩, ⟨(55779347442251 : Int), 499999999999⟩⟩, ⟨⟨(45848890104077 : Int), 499999999999⟩, ⟨(64191514068379 : Int), 499999999999⟩⟩), (⟨⟨(107855230306801 : Int), 999999999999⟩, ⟨(53927615153401 : Int), 499999999999⟩⟩, ⟨⟨(4477779750723 : Int), 49999999999⟩, ⟨(15433980778359 : Int), 124999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(12854184332239 : Int), 999999999999⟩, ⟨(160677304153 : Int), 12499999999⟩⟩, ⟨⟨(11667127424801 : Int), 999999999999⟩, ⟨(13940525361257 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨5, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2182
namespace L2184
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨7, by decide⟩
  hi := CT755Cell12.leafHi ⟨7, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(15015601647049 : Int), 124999999999⟩, ⟨(120124813176393 : Int), 999999999999⟩⟩, ⟨⟨(101429907334479 : Int), 999999999999⟩, ⟨(33271195034 : Int), 244140624⟩⟩), (⟨⟨(59374964590109 : Int), 499999999999⟩, ⟨(118749929180219 : Int), 999999999999⟩⟩, ⟨⟨(24560603321149 : Int), 249999999999⟩, ⟨(34050990801143 : Int), 249999999999⟩⟩), (⟨⟨(50335838992187 : Int), 499999999999⟩, ⟨(6442987391 : Int), 63999999⟩⟩, ⟨⟨(82795226693717 : Int), 999999999999⟩, ⟨(57910542937179 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(12857453912779 : Int), 999999999999⟩, ⟨(642872695639 : Int), 49999999999⟩⟩, ⟨⟨(2345543098083 : Int), 199999999999⟩, ⟨(6947822169831 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨7, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2184
namespace L2185
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨8, by decide⟩
  hi := CT755Cell12.leafHi ⟨8, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(123627048754811 : Int), 999999999999⟩, ⟨(30906762188703 : Int), 249999999999⟩⟩, ⟨⟨(24443044047397 : Int), 249999999999⟩, ⟨(144941008451029 : Int), 999999999999⟩⟩), (⟨⟨(6232532583417 : Int), 49999999999⟩, ⟨(124650651668341 : Int), 999999999999⟩⟩, ⟨⟨(20046369806381 : Int), 199999999999⟩, ⟨(36253574274071 : Int), 249999999999⟩⟩), (⟨⟨(11267298344013 : Int), 99999999999⟩, ⟨(112672983440131 : Int), 999999999999⟩⟩, ⟨⟨(90775649170239 : Int), 999999999999⟩, ⟨(2046229854933 : Int), 15624999999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(6765410632007 : Int), 499999999999⟩, ⟨(2706164252803 : Int), 199999999999⟩⟩, ⟨⟨(12552407113043 : Int), 999999999999⟩, ⟨(3610776611633 : Int), 249999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨8, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2185
namespace L2188
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨11, by decide⟩
  hi := CT755Cell12.leafHi ⟨11, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(63749038993829 : Int), 499999999999⟩, ⟨(127498077987659 : Int), 999999999999⟩⟩, ⟨⟨(54437474057933 : Int), 499999999999⟩, ⟨(71864047780969 : Int), 499999999999⟩⟩), (⟨⟨(15754850446069 : Int), 124999999999⟩, ⟨(126038803568553 : Int), 999999999999⟩⟩, ⟨⟨(52766040211457 : Int), 499999999999⟩, ⟨(143647276380709 : Int), 999999999999⟩⟩), (⟨⟨(22785549593561 : Int), 199999999999⟩, ⟨(56963873983903 : Int), 499999999999⟩⟩, ⟨⟨(47776048345969 : Int), 499999999999⟩, ⟨(1013485135491 : Int), 7812499999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(6765410632007 : Int), 499999999999⟩, ⟨(2706164252803 : Int), 199999999999⟩⟩, ⟨⟨(12552407113043 : Int), 999999999999⟩, ⟨(3610776611633 : Int), 249999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨11, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2188
namespace L2190
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨13, by decide⟩
  hi := CT755Cell12.leafHi ⟨13, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(56619464732929 : Int), 499999999999⟩, ⟨(113238929465859 : Int), 999999999999⟩⟩, ⟨⟨(23446993822873 : Int), 249999999999⟩, ⟨(129807264757679 : Int), 999999999999⟩⟩), (⟨⟨(52330375183549 : Int), 499999999999⟩, ⟨(104660750367099 : Int), 999999999999⟩⟩, ⟨⟨(84072296731843 : Int), 999999999999⟩, ⟨(121817873307003 : Int), 999999999999⟩⟩), (⟨⟨(94900901329539 : Int), 999999999999⟩, ⟨(4745045066477 : Int), 49999999999⟩⟩, ⟨⟨(955647901047 : Int), 12499999999⟩, ⟨(22061259725913 : Int), 199999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(757306933429 : Int), 62499999999⟩, ⟨(2423382186973 : Int), 199999999999⟩⟩, ⟨⟨(2684255535737 : Int), 249999999999⟩, ⟨(2670995445213 : Int), 199999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨13, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2190
namespace L2191
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨14, by decide⟩
  hi := CT755Cell12.leafHi ⟨14, by decide⟩
  cq := ![⟨(140995383 : Int), 24999999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(111282564135477 : Int), 999999999999⟩, ⟨(55641282067739 : Int), 499999999999⟩⟩, ⟨⟨(23090735537759 : Int), 249999999999⟩, ⟨(127423330196387 : Int), 999999999999⟩⟩), (⟨⟨(26771277999857 : Int), 249999999999⟩, ⟨(107085111999429 : Int), 999999999999⟩⟩, ⟨⟨(86520377667983 : Int), 999999999999⟩, ⟨(497170661597 : Int), 3999999999⟩⟩), (⟨⟨(51765079490601 : Int), 499999999999⟩, ⟨(103530158981203 : Int), 999999999999⟩⟩, ⟨⟨(84514005862849 : Int), 999999999999⟩, ⟨(3736220837013 : Int), 31249999999⟩⟩),
    (⟨⟨(474965906987 : Int), 199999999999⟩, ⟨(296853691867 : Int), 124999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(12854184332239 : Int), 999999999999⟩, ⟨(160677304153 : Int), 12499999999⟩⟩, ⟨⟨(11667127424801 : Int), 999999999999⟩, ⟨(13940525361257 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨14, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2191
namespace L2192
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨15, by decide⟩
  hi := CT755Cell12.leafHi ⟨15, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(121956111188939 : Int), 999999999999⟩, ⟨(6097805559447 : Int), 49999999999⟩⟩, ⟨⟨(202387138353 : Int), 1953124999⟩, ⟨(137873212427169 : Int), 999999999999⟩⟩), (⟨⟨(56358790078177 : Int), 499999999999⟩, ⟨(22543516031271 : Int), 199999999999⟩⟩, ⟨⟨(93116543329709 : Int), 999999999999⟩, ⟨(129382437413023 : Int), 999999999999⟩⟩), (⟨⟨(21795128707763 : Int), 199999999999⟩, ⟨(851372215147 : Int), 7812499999⟩⟩, ⟨⟨(9090988399407 : Int), 99999999999⟩, ⟨(31111467702423 : Int), 249999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(12854184332239 : Int), 999999999999⟩, ⟨(160677304153 : Int), 12499999999⟩⟩, ⟨⟨(11667127424801 : Int), 999999999999⟩, ⟨(13940525361257 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨15, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2192
namespace L2195
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨18, by decide⟩
  hi := CT755Cell12.leafHi ⟨18, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(130559607 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(60377881606751 : Int), 499999999999⟩, ⟨(120755763213503 : Int), 999999999999⟩⟩, ⟨⟨(101635824019903 : Int), 999999999999⟩, ⟨(68618634448571 : Int), 499999999999⟩⟩), (⟨⟨(111608162040133 : Int), 999999999999⟩, ⟨(55804081020067 : Int), 499999999999⟩⟩, ⟨⟨(91248278861683 : Int), 999999999999⟩, ⟨(128788645744623 : Int), 999999999999⟩⟩), (⟨⟨(107903055278837 : Int), 999999999999⟩, ⟨(53951527639419 : Int), 499999999999⟩⟩, ⟨⟨(22285059803857 : Int), 249999999999⟩, ⟨(123855385145871 : Int), 999999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2285253657693 : Int), 999999999999⟩, ⟨(1142626828847 : Int), 499999999999⟩⟩, ⟨⟨(440289860887 : Int), 199999999999⟩, ⟨(1183045806383 : Int), 499999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(12854184332239 : Int), 999999999999⟩, ⟨(160677304153 : Int), 12499999999⟩⟩, ⟨⟨(11667127424801 : Int), 999999999999⟩, ⟨(13940525361257 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨18, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2195
namespace L2197
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨20, by decide⟩
  hi := CT755Cell12.leafHi ⟨20, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(120724239727331 : Int), 999999999999⟩, ⟨(30181059931833 : Int), 249999999999⟩⟩, ⟨⟨(4075824765781 : Int), 39999999999⟩, ⟨(4280904059317 : Int), 31249999999⟩⟩), (⟨⟨(14917811877161 : Int), 124999999999⟩, ⟨(119342495017289 : Int), 999999999999⟩⟩, ⟨⟨(19738358741479 : Int), 199999999999⟩, ⟨(427853382003 : Int), 3124999999⟩⟩), (⟨⟨(101174032786149 : Int), 999999999999⟩, ⟨(2023480655723 : Int), 19999999999⟩⟩, ⟨⟨(831852221219 : Int), 9999999999⟩, ⟨(58207792951107 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(12857453912779 : Int), 999999999999⟩, ⟨(642872695639 : Int), 49999999999⟩⟩, ⟨⟨(2345543098083 : Int), 199999999999⟩, ⟨(6947822169831 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨20, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2197
namespace L2198
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨21, by decide⟩
  hi := CT755Cell12.leafHi ⟨21, by decide⟩
  cq := ![⟨(73458461 : Int), 12499999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 12499999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(124129738005839 : Int), 999999999999⟩, ⟨(1551621725073 : Int), 12499999999⟩⟩, ⟨⟨(97965515154621 : Int), 999999999999⟩, ⟨(36416978831383 : Int), 249999999999⟩⟩), (⟨⟨(125157503068243 : Int), 999999999999⟩, ⟨(31289375767061 : Int), 249999999999⟩⟩, ⟨⟨(100447877326031 : Int), 999999999999⟩, ⟨(9108509304759 : Int), 62499999999⟩⟩), (⟨⟨(14141391442679 : Int), 124999999999⟩, ⟨(113131131541433 : Int), 999999999999⟩⟩, ⟨⟨(22745757996039 : Int), 249999999999⟩, ⟨(1028149747359 : Int), 7812499999⟩⟩),
    (⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2424185817961 : Int), 999999999999⟩⟩, ⟨⟨(1162212734399 : Int), 499999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(6765410632007 : Int), 499999999999⟩, ⟨(2706164252803 : Int), 199999999999⟩⟩, ⟨⟨(12552407113043 : Int), 999999999999⟩, ⟨(3610776611633 : Int), 249999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨21, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2198
namespace L2201
def p : Pmain where
  lo := CT755Cell12.leafLo ⟨24, by decide⟩
  hi := CT755Cell12.leafHi ⟨24, by decide⟩
  cq := ![⟨(152838461 : Int), 24999999⟩, ⟨(149359869 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(5921539 : Int), 24999999⟩, ⟨(9400131 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(6410981599757 : Int), 49999999999⟩, ⟨(128219631995141 : Int), 999999999999⟩⟩, ⟨⟨(109504516593983 : Int), 999999999999⟩, ⟨(28906268457521 : Int), 199999999999⟩⟩), (⟨⟨(12675209905699 : Int), 99999999999⟩, ⟨(126752099056991 : Int), 999999999999⟩⟩, ⟨⟨(53072499472213 : Int), 499999999999⟩, ⟨(18056088148199 : Int), 124999999999⟩⟩), (⟨⟨(28643125741631 : Int), 249999999999⟩, ⟨(4582900118661 : Int), 39999999999⟩⟩, ⟨⟨(96117216255219 : Int), 999999999999⟩, ⟨(65221157631891 : Int), 499999999999⟩⟩),
    (⟨⟨(309069633133 : Int), 124999999999⟩, ⟨(494511413013 : Int), 199999999999⟩⟩, ⟨⟨(60604645449 : Int), 24999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(611064376723 : Int), 249999999999⟩, ⟨(2444257506893 : Int), 999999999999⟩⟩, ⟨⟨(473218322553 : Int), 199999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(6765410632007 : Int), 499999999999⟩, ⟨(2706164252803 : Int), 199999999999⟩⟩, ⟨⟨(12552407113043 : Int), 999999999999⟩, ⟨(3610776611633 : Int), 249999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell12.leafB ⟨24, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2201
end

end P2LmainB33
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
