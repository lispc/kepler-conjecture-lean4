/-
P2LmainB31 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `main` leaf batch 31: 25 leaves (global indices 2060–2114), cells [11].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT11

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2LmainB31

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

namespace L2060
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨150, by decide⟩
  hi := CT755Cell11.leafHi ⟨150, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(12456684711031 : Int), 124999999999⟩, ⟨(99653477688249 : Int), 999999999999⟩⟩, ⟨⟨(77662449887801 : Int), 999999999999⟩, ⟨(58800882451179 : Int), 499999999999⟩⟩), (⟨⟨(91869729857589 : Int), 999999999999⟩, ⟨(9186972985759 : Int), 99999999999⟩⟩, ⟨⟨(35781098298339 : Int), 499999999999⟩, ⟨(108438676432679 : Int), 999999999999⟩⟩), (⟨⟨(13638794714881 : Int), 124999999999⟩, ⟨(109110357719049 : Int), 999999999999⟩⟩, ⟨⟨(21691473451723 : Int), 249999999999⟩, ⟨(1276002350901 : Int), 9999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12434826588659 : Int), 999999999999⟩, ⟨(621741329433 : Int), 49999999999⟩⟩, ⟨⟨(717960102623 : Int), 62499999999⟩, ⟨(13315042136121 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4921208721951 : Int), 499999999999⟩, ⟨(9842417443903 : Int), 999999999999⟩⟩, ⟨⟨(7542081631983 : Int), 999999999999⟩, ⟨(11698861779531 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨150, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2060
namespace L2061
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨151, by decide⟩
  hi := CT755Cell11.leafHi ⟨151, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(99946193230227 : Int), 999999999999⟩, ⟨(24986548307557 : Int), 249999999999⟩⟩, ⟨⟨(78664795020491 : Int), 999999999999⟩, ⟨(14679031125859 : Int), 124999999999⟩⟩), (⟨⟨(46069790966453 : Int), 499999999999⟩, ⟨(92139581932907 : Int), 999999999999⟩⟩, ⟨⟨(18117952954617 : Int), 249999999999⟩, ⟨(54146194716919 : Int), 499999999999⟩⟩), (⟨⟨(54715425637841 : Int), 499999999999⟩, ⟨(109430851275683 : Int), 999999999999⟩⟩, ⟨⟨(21968696616037 : Int), 249999999999⟩, ⟨(3184753162111 : Int), 24999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1203326977207 : Int), 99999999999⟩, ⟨(12033269772071 : Int), 999999999999⟩⟩, ⟨⟨(2198512940833 : Int), 199999999999⟩, ⟨(6495434628253 : Int), 499999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(159029079489 : Int), 15624999999⟩, ⟨(10177861087297 : Int), 999999999999⟩⟩, ⟨⟨(1698988189721 : Int), 199999999999⟩, ⟨(11619539186401 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨151, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2061
namespace L2062
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨152, by decide⟩
  hi := CT755Cell11.leafHi ⟨152, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(99134102541557 : Int), 999999999999⟩, ⟨(49567051270779 : Int), 499999999999⟩⟩, ⟨⟨(19274696928853 : Int), 249999999999⟩, ⟨(117093627094961 : Int), 999999999999⟩⟩), (⟨⟨(22847730534449 : Int), 249999999999⟩, ⟨(91390922137797 : Int), 999999999999⟩⟩, ⟨⟨(71026320000499 : Int), 999999999999⟩, ⟨(107980846290351 : Int), 999999999999⟩⟩), (⟨⟨(108541695095721 : Int), 999999999999⟩, ⟨(54270847547861 : Int), 499999999999⟩⟩, ⟨⟨(86175921658731 : Int), 999999999999⟩, ⟨(63514387493649 : Int), 499999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1203326977207 : Int), 99999999999⟩, ⟨(12033269772071 : Int), 999999999999⟩⟩, ⟨⟨(2198512940833 : Int), 199999999999⟩, ⟨(6495434628253 : Int), 499999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4739479283953 : Int), 499999999999⟩, ⟨(9478958567907 : Int), 999999999999⟩⟩, ⟨⟨(7544757010813 : Int), 999999999999⟩, ⟨(692532582469 : Int), 62499999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨152, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2062
namespace L2064
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨154, by decide⟩
  hi := CT755Cell11.leafHi ⟨154, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(21450261336197 : Int), 199999999999⟩, ⟨(53625653340493 : Int), 499999999999⟩⟩, ⟨⟨(85870833433351 : Int), 999999999999⟩, ⟨(125027539106469 : Int), 999999999999⟩⟩), (⟨⟨(13177829305017 : Int), 124999999999⟩, ⟨(105422634440137 : Int), 999999999999⟩⟩, ⟨⟨(85086293827707 : Int), 999999999999⟩, ⟨(61213124220347 : Int), 499999999999⟩⟩), (⟨⟨(117429202766073 : Int), 999999999999⟩, ⟨(58714601383037 : Int), 499999999999⟩⟩, ⟨⟨(149799190761 : Int), 1562499999⟩, ⟨(67800984961477 : Int), 499999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2595836160691 : Int), 199999999999⟩, ⟨(101399850027 : Int), 7812499999⟩⟩, ⟨⟨(1190285744677 : Int), 99999999999⟩, ⟨(1397283984233 : Int), 99999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(10869347850601 : Int), 999999999999⟩, ⟨(5434673925301 : Int), 499999999999⟩⟩, ⟨⟨(8995272692189 : Int), 999999999999⟩, ⟨(249295418801 : Int), 19999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨154, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2064
namespace L2068
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨158, by decide⟩
  hi := CT755Cell11.leafHi ⟨158, by decide⟩
  cq := ![⟨(226305383 : Int), 49999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(18798791554787 : Int), 199999999999⟩, ⟨(5874622360871 : Int), 62499999999⟩⟩, ⟨⟨(79498707048673 : Int), 999999999999⟩, ⟨(26633723657243 : Int), 249999999999⟩⟩), (⟨⟨(24403364328227 : Int), 249999999999⟩, ⟨(97613457312909 : Int), 999999999999⟩⟩, ⟨⟨(40558125584733 : Int), 499999999999⟩, ⟨(22340033924209 : Int), 199999999999⟩⟩), (⟨⟨(108730639604761 : Int), 999999999999⟩, ⟨(54365319802381 : Int), 499999999999⟩⟩, ⟨⟨(91300756914789 : Int), 999999999999⟩, ⟨(61864520859107 : Int), 499999999999⟩⟩),
    (⟨⟨(531866269611 : Int), 249999999999⟩, ⟨(425493015689 : Int), 199999999999⟩⟩, ⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6576373011001 : Int), 499999999999⟩, ⟨(13152746022003 : Int), 999999999999⟩⟩, ⟨⟨(6170897631667 : Int), 499999999999⟩, ⟨(6958260298317 : Int), 499999999999⟩⟩),
    (⟨⟨(531866269611 : Int), 249999999999⟩, ⟨(425493015689 : Int), 199999999999⟩⟩, ⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8817124503653 : Int), 999999999999⟩, ⟨(4408562251827 : Int), 499999999999⟩⟩, ⟨⟨(1427848119493 : Int), 199999999999⟩, ⟨(2044647771303 : Int), 199999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨158, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2068
namespace L2071
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨161, by decide⟩
  hi := CT755Cell11.leafHi ⟨161, by decide⟩
  cq := ![⟨(226305383 : Int), 49999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(94074065378863 : Int), 999999999999⟩, ⟨(5879629086179 : Int), 62499999999⟩⟩, ⟨⟨(19822002754221 : Int), 249999999999⟩, ⟨(53416455476753 : Int), 499999999999⟩⟩), (⟨⟨(48848324842311 : Int), 499999999999⟩, ⟨(97696649684623 : Int), 999999999999⟩⟩, ⟨⟨(80880234458007 : Int), 999999999999⟩, ⟨(56008165460979 : Int), 499999999999⟩⟩), (⟨⟨(2176466134869 : Int), 19999999999⟩, ⟨(108823306743451 : Int), 999999999999⟩⟩, ⟨⟨(45523455984279 : Int), 499999999999⟩, ⟨(124078539651899 : Int), 999999999999⟩⟩),
    (⟨⟨(531866269611 : Int), 249999999999⟩, ⟨(425493015689 : Int), 199999999999⟩⟩, ⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12791273990599 : Int), 999999999999⟩, ⟨(63956369953 : Int), 4999999999⟩⟩, ⟨⟨(11904277631443 : Int), 999999999999⟩, ⟨(340515743651 : Int), 24999999999⟩⟩),
    (⟨⟨(531866269611 : Int), 249999999999⟩, ⟨(425493015689 : Int), 199999999999⟩⟩, ⟨⟨(2085842381389 : Int), 999999999999⟩, ⟨(2168288929087 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8817124503653 : Int), 999999999999⟩, ⟨(4408562251827 : Int), 499999999999⟩⟩, ⟨⟨(1427848119493 : Int), 199999999999⟩, ⟨(2044647771303 : Int), 199999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨161, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2071
namespace L2075
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨165, by decide⟩
  hi := CT755Cell11.leafHi ⟨165, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(12148271563823 : Int), 124999999999⟩, ⟨(19437234502117 : Int), 199999999999⟩⟩, ⟨⟨(405478535101 : Int), 4999999999⟩, ⟨(110967520281423 : Int), 999999999999⟩⟩), (⟨⟨(44039751153091 : Int), 499999999999⟩, ⟨(88079502306183 : Int), 999999999999⟩⟩, ⟨⟨(71235880622001 : Int), 999999999999⟩, ⟨(102183397697561 : Int), 999999999999⟩⟩), (⟨⟨(49702463171507 : Int), 499999999999⟩, ⟨(19880985268603 : Int), 199999999999⟩⟩, ⟨⟨(40767826021339 : Int), 499999999999⟩, ⟨(114519064825451 : Int), 999999999999⟩⟩),
    (⟨⟨(2286391160759 : Int), 999999999999⟩, ⟨(57159779019 : Int), 24999999999⟩⟩, ⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5909041521937 : Int), 499999999999⟩, ⟨(94544664351 : Int), 7999999999⟩⟩, ⟨⟨(85718860157 : Int), 7999999999⟩, ⟨(801673060109 : Int), 62499999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨165, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2075
namespace L2078
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨168, by decide⟩
  hi := CT755Cell11.leafHi ⟨168, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(96818051327101 : Int), 999999999999⟩, ⟨(48409025663551 : Int), 499999999999⟩⟩, ⟨⟨(2002786931741 : Int), 24999999999⟩, ⟨(111038828052311 : Int), 999999999999⟩⟩), (⟨⟨(87745875311807 : Int), 999999999999⟩, ⟨(1371029301747 : Int), 15624999999⟩⟩, ⟨⟨(70314672601757 : Int), 999999999999⟩, ⟨(102247367131767 : Int), 999999999999⟩⟩), (⟨⟨(2475710024437 : Int), 24999999999⟩, ⟨(99028400977481 : Int), 999999999999⟩⟩, ⟨⟨(80510333542259 : Int), 999999999999⟩, ⟨(22918407094061 : Int), 199999999999⟩⟩),
    (⟨⟨(2286391160759 : Int), 999999999999⟩, ⟨(57159779019 : Int), 24999999999⟩⟩, ⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5678660412973 : Int), 499999999999⟩, ⟨(11357320825947 : Int), 999999999999⟩⟩, ⟨⟨(10137284265781 : Int), 999999999999⟩, ⟨(6229224277583 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨168, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2078
namespace L2080
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨170, by decide⟩
  hi := CT755Cell11.leafHi ⟨170, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(49586204249507 : Int), 499999999999⟩, ⟨(19834481699803 : Int), 199999999999⟩⟩, ⟨⟨(38981364021229 : Int), 499999999999⟩, ⟨(116585360363849 : Int), 999999999999⟩⟩), (⟨⟨(91426236088149 : Int), 999999999999⟩, ⟨(1828524721763 : Int), 19999999999⟩⟩, ⟨⟨(35927051760511 : Int), 499999999999⟩, ⟨(10749186526283 : Int), 99999999999⟩⟩), (⟨⟨(1696619315597 : Int), 15624999999⟩, ⟨(108583636198209 : Int), 999999999999⟩⟩, ⟨⟨(43554319713909 : Int), 499999999999⟩, ⟨(126463026363773 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12434826588659 : Int), 999999999999⟩, ⟨(621741329433 : Int), 49999999999⟩⟩, ⟨⟨(717960102623 : Int), 62499999999⟩, ⟨(13315042136121 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨170, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2080
namespace L2082
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨172, by decide⟩
  hi := CT755Cell11.leafHi ⟨172, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(99092446068819 : Int), 999999999999⟩, ⟨(4954622303441 : Int), 49999999999⟩⟩, ⟨⟨(38638238955473 : Int), 499999999999⟩, ⟨(1461322800661 : Int), 12499999999⟩⟩), (⟨⟨(45676259687341 : Int), 499999999999⟩, ⟨(91352519374683 : Int), 999999999999⟩⟩, ⟨⟨(14241043224801 : Int), 199999999999⟩, ⟨(107797879334137 : Int), 999999999999⟩⟩), (⟨⟨(21699217104391 : Int), 199999999999⟩, ⟨(27124021380489 : Int), 249999999999⟩⟩, ⟨⟨(86361741812963 : Int), 999999999999⟩, ⟨(15853060971291 : Int), 124999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1203326977207 : Int), 99999999999⟩, ⟨(12033269772071 : Int), 999999999999⟩⟩, ⟨⟨(2198512940833 : Int), 199999999999⟩, ⟨(6495434628253 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨172, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2082
namespace L2084
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨174, by decide⟩
  hi := CT755Cell11.leafHi ⟨174, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(1258733122441 : Int), 12499999999⟩, ⟨(100698649795281 : Int), 999999999999⟩⟩, ⟨⟨(78497521747797 : Int), 999999999999⟩, ⟨(7426350682241 : Int), 62499999999⟩⟩), (⟨⟨(98981702643117 : Int), 999999999999⟩, ⟨(49490851321559 : Int), 499999999999⟩⟩, ⟨⟨(77800613211441 : Int), 999999999999⟩, ⟨(116369323707689 : Int), 999999999999⟩⟩), (⟨⟨(52384968574251 : Int), 499999999999⟩, ⟨(104769937148503 : Int), 999999999999⟩⟩, ⟨⟨(82885904927181 : Int), 999999999999⟩, ⟨(61407259800053 : Int), 499999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(6299623648629 : Int), 499999999999⟩, ⟨(12599247297259 : Int), 999999999999⟩⟩, ⟨⟨(728709142153 : Int), 62499999999⟩, ⟨(13473741476199 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨174, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2084
namespace L2085
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨175, by decide⟩
  hi := CT755Cell11.leafHi ⟨175, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(25245417685767 : Int), 249999999999⟩, ⟨(100981670743069 : Int), 999999999999⟩⟩, ⟨⟨(79418751383291 : Int), 999999999999⟩, ⟨(118689753478731 : Int), 999999999999⟩⟩), (⟨⟨(99259897984889 : Int), 999999999999⟩, ⟨(9925989798489 : Int), 99999999999⟩⟩, ⟨⟨(3147300630513 : Int), 39999999999⟩, ⟨(7265639491699 : Int), 62499999999⟩⟩), (⟨⟨(2626610018707 : Int), 24999999999⟩, ⟨(105064400748281 : Int), 999999999999⟩⟩, ⟨⟨(10483725708543 : Int), 124999999999⟩, ⟨(122649550779221 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(6096007245489 : Int), 499999999999⟩, ⟨(12192014490979 : Int), 999999999999⟩⟩, ⟨⟨(5580028508053 : Int), 499999999999⟩, ⟨(13143194516317 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(1971520108767 : Int), 199999999999⟩, ⟨(2464400135959 : Int), 249999999999⟩⟩, ⟨⟨(8077525446103 : Int), 999999999999⟩, ⟨(1136213710669 : Int), 99999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨175, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2085
namespace L2086
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨176, by decide⟩
  hi := CT755Cell11.leafHi ⟨176, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(100171166290323 : Int), 999999999999⟩, ⟨(25042791572581 : Int), 249999999999⟩⟩, ⟨⟨(779199167609 : Int), 9999999999⟩, ⟨(59154483523867 : Int), 499999999999⟩⟩), (⟨⟨(49231606458083 : Int), 499999999999⟩, ⟨(98463212916167 : Int), 999999999999⟩⟩, ⟨⟨(77214218178203 : Int), 999999999999⟩, ⟨(57939565727311 : Int), 499999999999⟩⟩), (⟨⟨(104221127270977 : Int), 999999999999⟩, ⟨(52110563635489 : Int), 499999999999⟩⟩, ⟨⟨(82318978799783 : Int), 999999999999⟩, ⟨(61130337126151 : Int), 499999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(6096007245489 : Int), 499999999999⟩, ⟨(12192014490979 : Int), 999999999999⟩⟩, ⟨⟨(5580028508053 : Int), 499999999999⟩, ⟨(13143194516317 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(9036467607779 : Int), 999999999999⟩, ⟨(451823380389 : Int), 49999999999⟩⟩, ⟨⟨(6950549554289 : Int), 999999999999⟩, ⟨(2144810989773 : Int), 199999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨176, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2086
namespace L2087
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨177, by decide⟩
  hi := CT755Cell11.leafHi ⟨177, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(53478876442387 : Int), 499999999999⟩, ⟨(4278310115391 : Int), 39999999999⟩⟩, ⟨⟨(85050269552719 : Int), 999999999999⟩, ⟨(25017092919307 : Int), 199999999999⟩⟩), (⟨⟨(52567042919343 : Int), 499999999999⟩, ⟨(105134085838687 : Int), 999999999999⟩⟩, ⟨⟨(42150349724171 : Int), 499999999999⟩, ⟨(122473442357081 : Int), 999999999999⟩⟩), (⟨⟨(117107791406857 : Int), 999999999999⟩, ⟨(58553895703429 : Int), 499999999999⟩⟩, ⟨⟨(94953293239381 : Int), 999999999999⟩, ⟨(33923021054459 : Int), 249999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2595836160691 : Int), 199999999999⟩, ⟨(101399850027 : Int), 7812499999⟩⟩, ⟨⟨(1190285744677 : Int), 99999999999⟩, ⟨(1397283984233 : Int), 99999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨177, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2087
namespace L2089
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨179, by decide⟩
  hi := CT755Cell11.leafHi ⟨179, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(98262488378349 : Int), 999999999999⟩, ⟨(1965249767567 : Int), 19999999999⟩⟩, ⟨⟨(38041846753947 : Int), 499999999999⟩, ⟨(581427227321 : Int), 4999999999⟩⟩), (⟨⟨(90587388136059 : Int), 999999999999⟩, ⟨(4529369406803 : Int), 49999999999⟩⟩, ⟨⟨(35052578195261 : Int), 499999999999⟩, ⟨(53613004080369 : Int), 499999999999⟩⟩), (⟨⟨(107587366803857 : Int), 999999999999⟩, ⟨(53793683401929 : Int), 499999999999⟩⟩, ⟨⟨(85075382286301 : Int), 999999999999⟩, ⟨(126143816021299 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12434826588659 : Int), 999999999999⟩, ⟨(621741329433 : Int), 49999999999⟩⟩, ⟨⟨(717960102623 : Int), 62499999999⟩, ⟨(13315042136121 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨179, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2089
namespace L2092
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨182, by decide⟩
  hi := CT755Cell11.leafHi ⟨182, by decide⟩
  cq := ![⟨(261379227 : Int), 49999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(8768461 : Int), 49999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(102484128031909 : Int), 999999999999⟩, ⟨(10248412803191 : Int), 99999999999⟩⟩, ⟨⟨(5405659339179 : Int), 62499999999⟩, ⟨(29074664504471 : Int), 249999999999⟩⟩), (⟨⟨(92881021632481 : Int), 999999999999⟩, ⟨(46440510816241 : Int), 499999999999⟩⟩, ⟨⟨(4753588763613 : Int), 62499999999⟩, ⟨(107093590792347 : Int), 999999999999⟩⟩), (⟨⟨(27577858102283 : Int), 249999999999⟩, ⟨(110311432409133 : Int), 999999999999⟩⟩, ⟨⟨(91983385369741 : Int), 999999999999⟩, ⟨(126001115297569 : Int), 999999999999⟩⟩),
    (⟨⟨(2286391160759 : Int), 999999999999⟩, ⟨(57159779019 : Int), 24999999999⟩⟩, ⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(1203326977207 : Int), 99999999999⟩, ⟨(12033269772071 : Int), 999999999999⟩⟩, ⟨⟨(2198512940833 : Int), 199999999999⟩, ⟨(6495434628253 : Int), 499999999999⟩⟩),
    (⟨⟨(2286391160759 : Int), 999999999999⟩, ⟨(57159779019 : Int), 24999999999⟩⟩, ⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1126675494111 : Int), 124999999999⟩, ⟨(9013403952889 : Int), 999999999999⟩⟩, ⟨⟨(1846834114117 : Int), 249999999999⟩, ⟨(10387981599659 : Int), 999999999999⟩⟩),
    (⟨⟨(2286391160759 : Int), 999999999999⟩, ⟨(57159779019 : Int), 24999999999⟩⟩, ⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(437723096863 : Int), 49999999999⟩, ⟨(8754461937261 : Int), 999999999999⟩⟩, ⟨⟨(3390068205301 : Int), 499999999999⟩, ⟨(10359100244497 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨182, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2092
namespace L2095
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨185, by decide⟩
  hi := CT755Cell11.leafHi ⟨185, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(106029701956009 : Int), 999999999999⟩, ⟨(10602970195601 : Int), 99999999999⟩⟩, ⟨⟨(41633048864237 : Int), 499999999999⟩, ⟨(62352530748223 : Int), 499999999999⟩⟩), (⟨⟨(6513866156401 : Int), 62499999999⟩, ⟨(104221858502417 : Int), 999999999999⟩⟩, ⟨⟨(82539471070921 : Int), 999999999999⟩, ⟨(7632073382773 : Int), 62499999999⟩⟩), (⟨⟨(113370772103 : Int), 976562499⟩, ⟨(116091670633473 : Int), 999999999999⟩⟩, ⟨⟨(93021903895357 : Int), 999999999999⟩, ⟨(33820738253903 : Int), 249999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2595836160691 : Int), 199999999999⟩, ⟨(101399850027 : Int), 7812499999⟩⟩, ⟨⟨(1190285744677 : Int), 99999999999⟩, ⟨(1397283984233 : Int), 99999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨185, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2095
namespace L2098
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨188, by decide⟩
  hi := CT755Cell11.leafHi ⟨188, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(25106660575159 : Int), 249999999999⟩, ⟨(100426642300637 : Int), 999999999999⟩⟩, ⟨⟨(15843996839549 : Int), 199999999999⟩, ⟨(5893898343047 : Int), 49999999999⟩⟩), (⟨⟨(52243466140129 : Int), 499999999999⟩, ⟨(104486932280259 : Int), 999999999999⟩⟩, ⟨⟨(41825760816097 : Int), 499999999999⟩, ⟨(121809116913707 : Int), 999999999999⟩⟩), (⟨⟨(98714332971267 : Int), 999999999999⟩, ⟨(24678583242817 : Int), 249999999999⟩⟩, ⟨⟨(39291209430353 : Int), 499999999999⟩, ⟨(11538562524823 : Int), 99999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(13098983809967 : Int), 999999999999⟩, ⟨(818686488123 : Int), 62499999999⟩⟩, ⟨⟨(12086050894367 : Int), 999999999999⟩, ⟨(14039021600039 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2922435565743 : Int), 249999999999⟩, ⟨(11689742262973 : Int), 999999999999⟩⟩, ⟨⟨(10108643637511 : Int), 999999999999⟩, ⟨(6540555636933 : Int), 499999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3857317513059 : Int), 499999999999⟩, ⟨(7714635026119 : Int), 999999999999⟩⟩, ⟨⟨(4281318241003 : Int), 999999999999⟩, ⟨(10035013766393 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨188, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2098
namespace L2100
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨190, by decide⟩
  hi := CT755Cell11.leafHi ⟨190, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(21003208340287 : Int), 199999999999⟩, ⟨(26254010425359 : Int), 249999999999⟩⟩, ⟨⟨(83857074731957 : Int), 999999999999⟩, ⟨(122575401474661 : Int), 999999999999⟩⟩), (⟨⟨(114981816411143 : Int), 999999999999⟩, ⟨(14372727051393 : Int), 124999999999⟩⟩, ⟨⟨(93613175990193 : Int), 999999999999⟩, ⟨(4154982124689 : Int), 31249999999⟩⟩), (⟨⟨(51612740754623 : Int), 499999999999⟩, ⟨(103225481509247 : Int), 999999999999⟩⟩, ⟨⟨(20789588346217 : Int), 249999999999⟩, ⟨(59991016677393 : Int), 499999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(6796330003701 : Int), 499999999999⟩, ⟨(13592660007403 : Int), 999999999999⟩⟩, ⟨⟨(12714825301459 : Int), 999999999999⟩, ⟨(14417143604303 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12344846518773 : Int), 999999999999⟩, ⟨(6172423259387 : Int), 499999999999⟩⟩, ⟨⟨(10986001615399 : Int), 999999999999⟩, ⟨(67841403223 : Int), 4999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3857317513059 : Int), 499999999999⟩, ⟨(7714635026119 : Int), 999999999999⟩⟩, ⟨⟨(4281318241003 : Int), 999999999999⟩, ⟨(10035013766393 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨190, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2100
namespace L2104
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨194, by decide⟩
  hi := CT755Cell11.leafHi ⟨194, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(49894786789033 : Int), 499999999999⟩, ⟨(99789573578067 : Int), 999999999999⟩⟩, ⟨⟨(979312330421 : Int), 12499999999⟩, ⟨(117379645128493 : Int), 999999999999⟩⟩), (⟨⟨(20764821322043 : Int), 199999999999⟩, ⟨(12978013326277 : Int), 124999999999⟩⟩, ⟨⟨(82733505712679 : Int), 999999999999⟩, ⟨(3790672307427 : Int), 31249999999⟩⟩), (⟨⟨(98088126492939 : Int), 999999999999⟩, ⟨(4904406324647 : Int), 49999999999⟩⟩, ⟨⟨(38839147866199 : Int), 499999999999⟩, ⟨(114928862736477 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(13238219572431 : Int), 999999999999⟩, ⟨(827388723277 : Int), 62499999999⟩⟩, ⟨⟨(12451711376713 : Int), 999999999999⟩, ⟨(559222029161 : Int), 39999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5230504745473 : Int), 499999999999⟩, ⟨(10461009490947 : Int), 999999999999⟩⟩, ⟨⟨(8429584730963 : Int), 999999999999⟩, ⟨(12157612446647 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3857317513059 : Int), 499999999999⟩, ⟨(7714635026119 : Int), 999999999999⟩⟩, ⟨⟨(4281318241003 : Int), 999999999999⟩, ⟨(10035013766393 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨194, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2104
namespace L2105
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨195, by decide⟩
  hi := CT755Cell11.leafHi ⟨195, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(100018560795733 : Int), 999999999999⟩, ⟨(50009280397867 : Int), 499999999999⟩⟩, ⟨⟨(39089459613501 : Int), 499999999999⟩, ⟨(117879097365893 : Int), 999999999999⟩⟩), (⟨⟨(52031175937097 : Int), 499999999999⟩, ⟨(20812470374839 : Int), 199999999999⟩⟩, ⟨⟨(2579925866801 : Int), 31249999999⟩, ⟨(24365700693813 : Int), 199999999999⟩⟩), (⟨⟨(49156604699281 : Int), 499999999999⟩, ⟨(98313209398563 : Int), 999999999999⟩⟩, ⟨⟨(77503579623723 : Int), 999999999999⟩, ⟨(28857591538017 : Int), 249999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(647320333807 : Int), 49999999999⟩, ⟨(12946406676141 : Int), 999999999999⟩⟩, ⟨⟨(12087449555203 : Int), 999999999999⟩, ⟨(2750363284357 : Int), 199999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5230504745473 : Int), 499999999999⟩, ⟨(10461009490947 : Int), 999999999999⟩⟩, ⟨⟨(8429584730963 : Int), 999999999999⟩, ⟨(12157612446647 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3857317513059 : Int), 499999999999⟩, ⟨(7714635026119 : Int), 999999999999⟩⟩, ⟨⟨(4281318241003 : Int), 999999999999⟩, ⟨(10035013766393 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨195, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2105
namespace L2107
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨197, by decide⟩
  hi := CT755Cell11.leafHi ⟨197, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(6567675639859 : Int), 62499999999⟩, ⟨(21016562047549 : Int), 199999999999⟩⟩, ⟨⟨(16693880275277 : Int), 199999999999⟩, ⟨(12295386553009 : Int), 99999999999⟩⟩), (⟨⟨(23010984224819 : Int), 199999999999⟩, ⟨(449433285641 : Int), 3906249999⟩⟩, ⟨⟨(46612440121731 : Int), 499999999999⟩, ⟨(66679066155233 : Int), 499999999999⟩⟩), (⟨⟨(103291111618689 : Int), 999999999999⟩, ⟨(10329111161869 : Int), 99999999999⟩⟩, ⟨⟨(16556791884481 : Int), 199999999999⟩, ⟨(24070665583817 : Int), 199999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(6796330003701 : Int), 499999999999⟩, ⟨(13592660007403 : Int), 999999999999⟩⟩, ⟨⟨(12714825301459 : Int), 999999999999⟩, ⟨(14417143604303 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(351524034267 : Int), 31249999999⟩, ⟨(2249753819309 : Int), 199999999999⟩⟩, ⟨⟨(1192973119557 : Int), 124999999999⟩, ⟨(6363681738579 : Int), 499999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3857317513059 : Int), 499999999999⟩, ⟨(7714635026119 : Int), 999999999999⟩⟩, ⟨⟨(4281318241003 : Int), 999999999999⟩, ⟨(10035013766393 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨197, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2107
namespace L2111
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨201, by decide⟩
  hi := CT755Cell11.leafHi ⟨201, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(12588971248067 : Int), 124999999999⟩, ⟨(100711769984537 : Int), 999999999999⟩⟩, ⟨⟨(39829707313853 : Int), 499999999999⟩, ⟨(23613639184173 : Int), 199999999999⟩⟩), (⟨⟨(20956717558469 : Int), 199999999999⟩, ⟨(52391793896173 : Int), 499999999999⟩⟩, ⟨⟨(10509081459399 : Int), 124999999999⟩, ⟨(61014321641673 : Int), 499999999999⟩⟩), (⟨⟨(24748649782141 : Int), 249999999999⟩, ⟨(19798919825713 : Int), 199999999999⟩⟩, ⟨⟨(3949378597253 : Int), 49999999999⟩, ⟨(115589034045079 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(6299623648629 : Int), 499999999999⟩, ⟨(12599247297259 : Int), 999999999999⟩⟩, ⟨⟨(728709142153 : Int), 62499999999⟩, ⟨(13473741476199 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2922435565743 : Int), 249999999999⟩, ⟨(11689742262973 : Int), 999999999999⟩⟩, ⟨⟨(10108643637511 : Int), 999999999999⟩, ⟨(6540555636933 : Int), 499999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3857317513059 : Int), 499999999999⟩, ⟨(7714635026119 : Int), 999999999999⟩⟩, ⟨⟨(4281318241003 : Int), 999999999999⟩, ⟨(10035013766393 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨201, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2111
namespace L2112
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨202, by decide⟩
  hi := CT755Cell11.leafHi ⟨202, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(50353580883061 : Int), 499999999999⟩, ⟨(100707161766123 : Int), 999999999999⟩⟩, ⟨⟨(19792135211721 : Int), 249999999999⟩, ⟨(2959751573417 : Int), 24999999999⟩⟩), (⟨⟨(104778793261787 : Int), 999999999999⟩, ⟨(26194698315447 : Int), 249999999999⟩⟩, ⟨⟨(83560283964481 : Int), 999999999999⟩, ⟨(61185925625441 : Int), 499999999999⟩⟩), (⟨⟨(24747517370471 : Int), 249999999999⟩, ⟨(19798013896377 : Int), 199999999999⟩⟩, ⟨⟨(19624960308419 : Int), 249999999999⟩, ⟨(115913082257113 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(6096007245489 : Int), 499999999999⟩, ⟨(12192014490979 : Int), 999999999999⟩⟩, ⟨⟨(5580028508053 : Int), 499999999999⟩, ⟨(13143194516317 : Int), 999999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2922435565743 : Int), 249999999999⟩, ⟨(11689742262973 : Int), 999999999999⟩⟩, ⟨⟨(10108643637511 : Int), 999999999999⟩, ⟨(6540555636933 : Int), 499999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3857317513059 : Int), 499999999999⟩, ⟨(7714635026119 : Int), 999999999999⟩⟩, ⟨⟨(4281318241003 : Int), 999999999999⟩, ⟨(10035013766393 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨202, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2112
namespace L2114
def p : Pmain where
  lo := CT755Cell11.leafLo ⟨204, by decide⟩
  hi := CT755Cell11.leafHi ⟨204, by decide⟩
  cq := ![⟨(126305383 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(8768461 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(105863760637943 : Int), 999999999999⟩, ⟨(13232970079743 : Int), 124999999999⟩⟩, ⟨⟨(8452178552243 : Int), 99999999999⟩, ⟨(30893303688781 : Int), 249999999999⟩⟩), (⟨⟨(115909981875643 : Int), 999999999999⟩, ⟨(28977495468911 : Int), 249999999999⟩⟩, ⟨⟨(94348139690881 : Int), 999999999999⟩, ⟨(67023645703763 : Int), 499999999999⟩⟩), (⟨⟨(52029373270893 : Int), 499999999999⟩, ⟨(104058746541787 : Int), 999999999999⟩⟩, ⟨⟨(41898111671423 : Int), 499999999999⟩, ⟨(30243427402879 : Int), 249999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2595836160691 : Int), 199999999999⟩, ⟨(101399850027 : Int), 7812499999⟩⟩, ⟨⟨(1190285744677 : Int), 99999999999⟩, ⟨(1397283984233 : Int), 99999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(12344846518773 : Int), 999999999999⟩, ⟨(6172423259387 : Int), 499999999999⟩⟩, ⟨⟨(10986001615399 : Int), 999999999999⟩, ⟨(67841403223 : Int), 4999999999⟩⟩),
    (⟨⟨(224771335361 : Int), 99999999999⟩, ⟨(2247713353611 : Int), 999999999999⟩⟩, ⟨⟨(1084144464543 : Int), 499999999999⟩, ⟨(2324425468799 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3857317513059 : Int), 499999999999⟩, ⟨(7714635026119 : Int), 999999999999⟩⟩, ⟨⟨(4281318241003 : Int), 999999999999⟩, ⟨(10035013766393 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell11.leafB ⟨204, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2114
end

end P2LmainB31
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
