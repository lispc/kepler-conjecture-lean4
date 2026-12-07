/-
P2LmainB27 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `main` leaf batch 27: 25 leaves (global indices 1850–1877), cells [10].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT10

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2LmainB27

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

namespace L1850
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨108, by decide⟩
  hi := CT755Cell10.leafHi ⟨108, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(24508677559549 : Int), 199999999999⟩, ⟨(61271693898873 : Int), 499999999999⟩⟩, ⟨⟨(20716294473537 : Int), 199999999999⟩, ⟨(69470573569029 : Int), 499999999999⟩⟩), (⟨⟨(51435881351269 : Int), 499999999999⟩, ⟨(102871762702539 : Int), 999999999999⟩⟩, ⟨⟨(85017500185531 : Int), 999999999999⟩, ⟨(1180560196909 : Int), 9999999999⟩⟩), (⟨⟨(61088537242149 : Int), 499999999999⟩, ⟨(122177074484299 : Int), 999999999999⟩⟩, ⟨⟨(25682885248827 : Int), 249999999999⟩, ⟨(138926979179039 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2825776517349 : Int), 249999999999⟩, ⟨(11303106069397 : Int), 999999999999⟩⟩, ⟨⟨(4870176218133 : Int), 499999999999⟩, ⟨(25349236521 : Int), 1999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9889840014079 : Int), 999999999999⟩, ⟨(7726437511 : Int), 781249999⟩⟩, ⟨⟨(8158559077049 : Int), 999999999999⟩, ⟨(2272054442961 : Int), 199999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2265107828513 : Int), 199999999999⟩, ⟨(5662769571283 : Int), 499999999999⟩⟩, ⟨⟨(10032008260563 : Int), 999999999999⟩, ⟨(12485771261703 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨108, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1850
namespace L1851
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨109, by decide⟩
  hi := CT755Cell10.leafHi ⟨109, by decide⟩
  cq := ![⟨(72944311 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(23882022045911 : Int), 199999999999⟩, ⟨(29852527557389 : Int), 249999999999⟩⟩, ⟨⟨(23101652695321 : Int), 249999999999⟩, ⟨(141345559300551 : Int), 999999999999⟩⟩), (⟨⟨(109212560904921 : Int), 999999999999⟩, ⟨(54606280452461 : Int), 499999999999⟩⟩, ⟨⟨(21673614413709 : Int), 249999999999⟩, ⟨(127823463928797 : Int), 999999999999⟩⟩), (⟨⟨(115599073730737 : Int), 999999999999⟩, ⟨(57799536865369 : Int), 499999999999⟩⟩, ⟨⟨(46203999395563 : Int), 499999999999⟩, ⟨(67429692002537 : Int), 499999999999⟩⟩),
    (⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2863565483109 : Int), 249999999999⟩, ⟨(11454261932437 : Int), 999999999999⟩⟩, ⟨⟨(77357121223 : Int), 7812499999⟩, ⟨(6410076869213 : Int), 499999999999⟩⟩),
    (⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11459890012903 : Int), 999999999999⟩, ⟨(1432486251613 : Int), 124999999999⟩⟩, ⟨⟨(4874367961789 : Int), 499999999999⟩, ⟨(6473413050857 : Int), 499999999999⟩⟩),
    (⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(10274549817789 : Int), 999999999999⟩, ⟨(1027454981779 : Int), 99999999999⟩⟩, ⟨⟨(8097055358411 : Int), 999999999999⟩, ⟨(6032628830769 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨109, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1851
namespace L1852
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨110, by decide⟩
  hi := CT755Cell10.leafHi ⟨110, by decide⟩
  cq := ![⟨(72944311 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(118810380216573 : Int), 999999999999⟩, ⟨(59405190108287 : Int), 499999999999⟩⟩, ⟨⟨(90653948847077 : Int), 999999999999⟩, ⟨(70734847233957 : Int), 499999999999⟩⟩), (⟨⟨(5433202373147 : Int), 49999999999⟩, ⟨(108664047462941 : Int), 999999999999⟩⟩, ⟨⟨(10637711963031 : Int), 124999999999⟩, ⟨(2559175790001 : Int), 19999999999⟩⟩), (⟨⟨(115018484416683 : Int), 999999999999⟩, ⟨(28754621104171 : Int), 249999999999⟩⟩, ⟨⟨(90709561916367 : Int), 999999999999⟩, ⟨(67509775018071 : Int), 499999999999⟩⟩),
    (⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2863565483109 : Int), 249999999999⟩, ⟨(11454261932437 : Int), 999999999999⟩⟩, ⟨⟨(77357121223 : Int), 7812499999⟩, ⟨(6410076869213 : Int), 499999999999⟩⟩),
    (⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(10530868924133 : Int), 999999999999⟩, ⟨(5265434462067 : Int), 499999999999⟩⟩, ⟨⟨(4240619670821 : Int), 499999999999⟩, ⟨(6121008491751 : Int), 499999999999⟩⟩),
    (⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(10274549817789 : Int), 999999999999⟩, ⟨(1027454981779 : Int), 99999999999⟩⟩, ⟨⟨(8097055358411 : Int), 999999999999⟩, ⟨(6032628830769 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨110, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1852
namespace L1853
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨111, by decide⟩
  hi := CT755Cell10.leafHi ⟨111, by decide⟩
  cq := ![⟨(72944311 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(74379439 : Int), 6399999⟩]
  wq := ![⟨(6435689 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 6399999⟩]
  sq := ![(⟨⟨(126282797124567 : Int), 999999999999⟩, ⟨(15785349640571 : Int), 124999999999⟩⟩, ⟨⟨(99108847608327 : Int), 999999999999⟩, ⟨(29713381514031 : Int), 199999999999⟩⟩), (⟨⟨(57749162301657 : Int), 499999999999⟩, ⟨(23099664920663 : Int), 199999999999⟩⟩, ⟨⟨(92943940512177 : Int), 999999999999⟩, ⟨(67158673852329 : Int), 499999999999⟩⟩), (⟨⟨(25730482359907 : Int), 199999999999⟩, ⟨(8040775737471 : Int), 62499999999⟩⟩, ⟨⟨(52352725100707 : Int), 499999999999⟩, ⟨(148794001296403 : Int), 999999999999⟩⟩),
    (⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(151682365287 : Int), 12499999999⟩, ⟨(12134589222961 : Int), 999999999999⟩⟩, ⟨⟨(86451703559 : Int), 7999999999⟩, ⟨(13331049090039 : Int), 999999999999⟩⟩),
    (⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2755008857709 : Int), 249999999999⟩, ⟨(11020035430837 : Int), 999999999999⟩⟩, ⟨⟨(8476138059177 : Int), 999999999999⟩, ⟨(13078128512733 : Int), 999999999999⟩⟩),
    (⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2759291897013 : Int), 249999999999⟩, ⟨(11037167588053 : Int), 999999999999⟩⟩, ⟨⟨(4611362838751 : Int), 499999999999⟩, ⟨(157410424831 : Int), 12499999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨111, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1853
namespace L1854
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨112, by decide⟩
  hi := CT755Cell10.leafHi ⟨112, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(103904356260761 : Int), 999999999999⟩, ⟨(51952178130381 : Int), 499999999999⟩⟩, ⟨⟨(41755209756643 : Int), 499999999999⟩, ⟨(120905915209479 : Int), 999999999999⟩⟩), (⟨⟨(22790342316503 : Int), 249999999999⟩, ⟨(91161369266013 : Int), 999999999999⟩⟩, ⟨⟨(71626929167107 : Int), 999999999999⟩, ⟨(6699572488401 : Int), 62499999999⟩⟩), (⟨⟨(1286038317649 : Int), 12499999999⟩, ⟨(102883065411921 : Int), 999999999999⟩⟩, ⟨⟨(82075816932071 : Int), 999999999999⟩, ⟨(120139130061941 : Int), 999999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(10820489088409 : Int), 999999999999⟩, ⟨(1082048908841 : Int), 99999999999⟩⟩, ⟨⟨(4730049977589 : Int), 499999999999⟩, ⟨(2405597448143 : Int), 199999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1015579453629 : Int), 99999999999⟩, ⟨(10155794536291 : Int), 999999999999⟩⟩, ⟨⟨(530171671943 : Int), 62499999999⟩, ⟨(1158979434173 : Int), 99999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(8342163117701 : Int), 999999999999⟩, ⟨(4171081558851 : Int), 499999999999⟩⟩, ⟨⟨(2948910454689 : Int), 499999999999⟩, ⟨(10217586774067 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨112, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1854
namespace L1855
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨113, by decide⟩
  hi := CT755Cell10.leafHi ⟨113, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(103183624783117 : Int), 999999999999⟩, ⟨(51591812391559 : Int), 499999999999⟩⟩, ⟨⟨(41010615673827 : Int), 499999999999⟩, ⟨(120690672609697 : Int), 999999999999⟩⟩), (⟨⟨(2829032168251 : Int), 31249999999⟩, ⟨(90529029384033 : Int), 999999999999⟩⟩, ⟨⟨(35156328915373 : Int), 499999999999⟩, ⟨(106991310260257 : Int), 999999999999⟩⟩), (⟨⟨(102169418107539 : Int), 999999999999⟩, ⟨(5108470905377 : Int), 49999999999⟩⟩, ⟨⟨(16123120702557 : Int), 199999999999⟩, ⟨(59954783927423 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(10195578950633 : Int), 999999999999⟩, ⟨(5097789475317 : Int), 499999999999⟩⟩, ⟨⟨(4329984073181 : Int), 499999999999⟩, ⟨(5764213128893 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1015579453629 : Int), 99999999999⟩, ⟨(10155794536291 : Int), 999999999999⟩⟩, ⟨⟨(530171671943 : Int), 62499999999⟩, ⟨(1158979434173 : Int), 99999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(8342163117701 : Int), 999999999999⟩, ⟨(4171081558851 : Int), 499999999999⟩⟩, ⟨⟨(2948910454689 : Int), 499999999999⟩, ⟨(10217586774067 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨113, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1855
namespace L1856
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨114, by decide⟩
  hi := CT755Cell10.leafHi ⟨114, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(115268439292321 : Int), 999999999999⟩, ⟨(57634219646161 : Int), 499999999999⟩⟩, ⟨⟨(3786195363753 : Int), 39999999999⟩, ⟨(132718043652549 : Int), 999999999999⟩⟩), (⟨⟨(24191161487927 : Int), 249999999999⟩, ⟨(96764645951709 : Int), 999999999999⟩⟩, ⟨⟨(77540868165099 : Int), 999999999999⟩, ⟨(112757293229847 : Int), 999999999999⟩⟩), (⟨⟨(21841364339231 : Int), 199999999999⟩, ⟨(27301705424039 : Int), 249999999999⟩⟩, ⟨⟨(11099802022329 : Int), 124999999999⟩, ⟨(31590248786333 : Int), 249999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2103994604017 : Int), 199999999999⟩, ⟨(5259986510043 : Int), 499999999999⟩⟩, ⟨⟨(2164503952521 : Int), 249999999999⟩, ⟨(6049347628443 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1360264972841 : Int), 124999999999⟩, ⟨(10882119782729 : Int), 999999999999⟩⟩, ⟨⟨(295458999799 : Int), 31249999999⟩, ⟨(303572414009 : Int), 24999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4615420678699 : Int), 499999999999⟩, ⟨(9230841357399 : Int), 999999999999⟩⟩, ⟨⟨(7259439082469 : Int), 999999999999⟩, ⟨(2712441341979 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨114, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1856
namespace L1857
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨115, by decide⟩
  hi := CT755Cell10.leafHi ⟨115, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(12823040914257 : Int), 124999999999⟩, ⟨(102584327314057 : Int), 999999999999⟩⟩, ⟨⟨(81057237876933 : Int), 999999999999⟩, ⟨(15039953358013 : Int), 124999999999⟩⟩), (⟨⟨(18000646132127 : Int), 199999999999⟩, ⟨(22500807665159 : Int), 249999999999⟩⟩, ⟨⟨(34721312828623 : Int), 499999999999⟩, ⟨(21334371141921 : Int), 199999999999⟩⟩), (⟨⟨(101576011219421 : Int), 999999999999⟩, ⟨(50788005609711 : Int), 499999999999⟩⟩, ⟨⟨(39807250899859 : Int), 499999999999⟩, ⟨(14946207301979 : Int), 124999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(10820489088409 : Int), 999999999999⟩, ⟨(1082048908841 : Int), 99999999999⟩⟩, ⟨⟨(4730049977589 : Int), 499999999999⟩, ⟨(2405597448143 : Int), 199999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1804852793609 : Int), 199999999999⟩, ⟨(4512131984023 : Int), 499999999999⟩⟩, ⟨⟨(6924609894593 : Int), 999999999999⟩, ⟨(5360141279333 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(8342163117701 : Int), 999999999999⟩, ⟨(4171081558851 : Int), 499999999999⟩⟩, ⟨⟨(2948910454689 : Int), 499999999999⟩, ⟨(10217586774067 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨115, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1857
namespace L1858
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨116, by decide⟩
  hi := CT755Cell10.leafHi ⟨116, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(3324080943 : Int), 255999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(25538426693189 : Int), 249999999999⟩, ⟨(102153706772757 : Int), 999999999999⟩⟩, ⟨⟨(20192749658563 : Int), 249999999999⟩, ⟨(59889075369499 : Int), 499999999999⟩⟩), (⟨⟨(22406355518031 : Int), 249999999999⟩, ⟨(717003376577 : Int), 7999999999⟩⟩, ⟨⟨(69265343707629 : Int), 999999999999⟩, ⟨(106149633651167 : Int), 999999999999⟩⟩), (⟨⟨(101149623309301 : Int), 999999999999⟩, ⟨(50574811654651 : Int), 499999999999⟩⟩, ⟨⟨(79347779152047 : Int), 999999999999⟩, ⟨(29058296284 : Int), 244140624⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(10195578950633 : Int), 999999999999⟩, ⟨(5097789475317 : Int), 499999999999⟩⟩, ⟨⟨(4329984073181 : Int), 499999999999⟩, ⟨(5764213128893 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1804852793609 : Int), 199999999999⟩, ⟨(4512131984023 : Int), 499999999999⟩⟩, ⟨⟨(6924609894593 : Int), 999999999999⟩, ⟨(5360141279333 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(8773278907729 : Int), 999999999999⟩, ⟨(877327890773 : Int), 99999999999⟩⟩, ⟨⟨(3557443786019 : Int), 499999999999⟩, ⟨(10164606260101 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨116, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1858
namespace L1860
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨118, by decide⟩
  hi := CT755Cell10.leafHi ⟨118, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(114327880980369 : Int), 999999999999⟩, ⟨(11432788098037 : Int), 99999999999⟩⟩, ⟨⟨(46348281449971 : Int), 499999999999⟩, ⟨(132472925405383 : Int), 999999999999⟩⟩), (⟨⟨(5998442089501 : Int), 62499999999⟩, ⟨(95975073432017 : Int), 999999999999⟩⟩, ⟨⟨(15172214710473 : Int), 199999999999⟩, ⟨(112550108662961 : Int), 999999999999⟩⟩), (⟨⟨(6769732780811 : Int), 62499999999⟩, ⟨(108315724492977 : Int), 999999999999⟩⟩, ⟨⟨(21722444715859 : Int), 249999999999⟩, ⟨(31538427626013 : Int), 249999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2103994604017 : Int), 199999999999⟩, ⟨(5259986510043 : Int), 499999999999⟩⟩, ⟨⟨(2164503952521 : Int), 249999999999⟩, ⟨(6049347628443 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9889840014079 : Int), 999999999999⟩, ⟨(7726437511 : Int), 781249999⟩⟩, ⟨⟨(8158559077049 : Int), 999999999999⟩, ⟨(2272054442961 : Int), 199999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4615420678699 : Int), 499999999999⟩, ⟨(9230841357399 : Int), 999999999999⟩⟩, ⟨⟨(7259439082469 : Int), 999999999999⟩, ⟨(2712441341979 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨118, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1860
namespace L1861
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨119, by decide⟩
  hi := CT755Cell10.leafHi ⟨119, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(3472954834671 : Int), 31249999999⟩, ⟨(111134554709473 : Int), 999999999999⟩⟩, ⟨⟨(91494282213829 : Int), 999999999999⟩, ⟨(31947784374587 : Int), 249999999999⟩⟩), (⟨⟨(19500969053999 : Int), 199999999999⟩, ⟨(24376211317499 : Int), 249999999999⟩⟩, ⟨⟨(982416358929 : Int), 12499999999⟩, ⟨(113302610418239 : Int), 999999999999⟩⟩), (⟨⟨(115802980625297 : Int), 999999999999⟩, ⟨(57901490312649 : Int), 499999999999⟩⟩, ⟨⟨(23780758766791 : Int), 249999999999⟩, ⟨(33328168306833 : Int), 249999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2825776517349 : Int), 249999999999⟩, ⟨(11303106069397 : Int), 999999999999⟩⟩, ⟨⟨(4870176218133 : Int), 499999999999⟩, ⟨(25349236521 : Int), 1999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1015579453629 : Int), 99999999999⟩, ⟨(10155794536291 : Int), 999999999999⟩⟩, ⟨⟨(530171671943 : Int), 62499999999⟩, ⟨(1158979434173 : Int), 99999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(935024935043 : Int), 99999999999⟩, ⟨(9350249350431 : Int), 999999999999⟩⟩, ⟨⟨(7434846855569 : Int), 999999999999⟩, ⟨(1366893021513 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨119, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1861
namespace L1862
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨120, by decide⟩
  hi := CT755Cell10.leafHi ⟨120, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(24600252607213 : Int), 199999999999⟩, ⟨(61500631518033 : Int), 499999999999⟩⟩, ⟨⟨(20838268236321 : Int), 199999999999⟩, ⟨(696469414973 : Int), 4999999999⟩⟩), (⟨⟨(25814034054703 : Int), 249999999999⟩, ⟨(103256136218813 : Int), 999999999999⟩⟩, ⟨⟨(17100532280367 : Int), 199999999999⟩, ⟨(59188162302269 : Int), 499999999999⟩⟩), (⟨⟨(61316790508613 : Int), 499999999999⟩, ⟨(122633581017227 : Int), 999999999999⟩⟩, ⟨⟨(103349707963993 : Int), 999999999999⟩, ⟨(139272496387387 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2825776517349 : Int), 249999999999⟩, ⟨(11303106069397 : Int), 999999999999⟩⟩, ⟨⟨(4870176218133 : Int), 499999999999⟩, ⟨(25349236521 : Int), 1999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1360264972841 : Int), 124999999999⟩, ⟨(10882119782729 : Int), 999999999999⟩⟩, ⟨⟨(295458999799 : Int), 31249999999⟩, ⟨(303572414009 : Int), 24999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(10074127000001 : Int), 999999999999⟩, ⟨(5037063500001 : Int), 499999999999⟩⟩, ⟨⟨(8458162547949 : Int), 999999999999⟩, ⟨(11464534702151 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨120, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1862
namespace L1863
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨121, by decide⟩
  hi := CT755Cell10.leafHi ⟨121, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(109852465270811 : Int), 999999999999⟩, ⟨(27463116317703 : Int), 249999999999⟩⟩, ⟨⟨(5571653569199 : Int), 62499999999⟩, ⟨(127232218550911 : Int), 999999999999⟩⟩), (⟨⟨(24094998303541 : Int), 249999999999⟩, ⟨(19275998642833 : Int), 199999999999⟩⟩, ⟨⟨(38255462118171 : Int), 499999999999⟩, ⟨(56400985488787 : Int), 499999999999⟩⟩), (⟨⟨(28616758623483 : Int), 249999999999⟩, ⟨(114467034493933 : Int), 999999999999⟩⟩, ⟨⟨(9266124376463 : Int), 99999999999⟩, ⟨(132737703293609 : Int), 999999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2825776517349 : Int), 249999999999⟩, ⟨(11303106069397 : Int), 999999999999⟩⟩, ⟨⟨(4870176218133 : Int), 499999999999⟩, ⟨(25349236521 : Int), 1999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1804852793609 : Int), 199999999999⟩, ⟨(4512131984023 : Int), 499999999999⟩⟩, ⟨⟨(6924609894593 : Int), 999999999999⟩, ⟨(5360141279333 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(935024935043 : Int), 99999999999⟩, ⟨(9350249350431 : Int), 999999999999⟩⟩, ⟨⟨(7434846855569 : Int), 999999999999⟩, ⟨(1366893021513 : Int), 124999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨121, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1863
namespace L1864
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨122, by decide⟩
  hi := CT755Cell10.leafHi ⟨122, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(61056434188213 : Int), 499999999999⟩, ⟨(122112868376427 : Int), 999999999999⟩⟩, ⟨⟨(51194468188483 : Int), 499999999999⟩, ⟨(139066929763443 : Int), 999999999999⟩⟩), (⟨⟨(25627588408277 : Int), 249999999999⟩, ⟨(102510353633109 : Int), 999999999999⟩⟩, ⟨⟨(41981208114391 : Int), 499999999999⟩, ⟨(118182307749489 : Int), 999999999999⟩⟩), (⟨⟨(60873920997443 : Int), 499999999999⟩, ⟨(121747841994887 : Int), 999999999999⟩⟩, ⟨⟨(12690570889161 : Int), 124999999999⟩, ⟨(69530274581083 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2825776517349 : Int), 249999999999⟩, ⟨(11303106069397 : Int), 999999999999⟩⟩, ⟨⟨(4870176218133 : Int), 499999999999⟩, ⟨(25349236521 : Int), 1999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9889840014079 : Int), 999999999999⟩, ⟨(7726437511 : Int), 781249999⟩⟩, ⟨⟨(8158559077049 : Int), 999999999999⟩, ⟨(2272054442961 : Int), 199999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(10074127000001 : Int), 999999999999⟩, ⟨(5037063500001 : Int), 499999999999⟩⟩, ⟨⟨(8458162547949 : Int), 999999999999⟩, ⟨(11464534702151 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨122, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1864
namespace L1865
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨123, by decide⟩
  hi := CT755Cell10.leafHi ⟨123, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(112408365754393 : Int), 999999999999⟩, ⟨(56204182877197 : Int), 499999999999⟩⟩, ⟨⟨(92961798289549 : Int), 999999999999⟩, ⟨(128954974475281 : Int), 999999999999⟩⟩), (⟨⟨(26288573396757 : Int), 249999999999⟩, ⟨(105154293587029 : Int), 999999999999⟩⟩, ⟨⟨(17164111698201 : Int), 199999999999⟩, ⟨(30362067884807 : Int), 249999999999⟩⟩), (⟨⟨(27825871943551 : Int), 249999999999⟩, ⟨(22260697554841 : Int), 199999999999⟩⟩, ⟨⟨(2857437866927 : Int), 31249999999⟩, ⟨(25625005592301 : Int), 199999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2863565483109 : Int), 249999999999⟩, ⟨(11454261932437 : Int), 999999999999⟩⟩, ⟨⟨(77357121223 : Int), 7812499999⟩, ⟨(6410076869213 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2783078495453 : Int), 249999999999⟩, ⟨(11132313981813 : Int), 999999999999⟩⟩, ⟨⟨(4875477009833 : Int), 499999999999⟩, ⟨(12360247767973 : Int), 999999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(8342163117701 : Int), 999999999999⟩, ⟨(4171081558851 : Int), 499999999999⟩⟩, ⟨⟨(2948910454689 : Int), 499999999999⟩, ⟨(10217586774067 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨123, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1865
namespace L1866
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨124, by decide⟩
  hi := CT755Cell10.leafHi ⟨124, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(124366361560507 : Int), 999999999999⟩, ⟨(31091590390127 : Int), 249999999999⟩⟩, ⟨⟨(105719250666783 : Int), 999999999999⟩, ⟨(140561103489023 : Int), 999999999999⟩⟩), (⟨⟨(6957296910661 : Int), 62499999999⟩, ⟨(111316750570577 : Int), 999999999999⟩⟩, ⟨⟨(46593601582371 : Int), 499999999999⟩, ⟨(1982527626891 : Int), 15624999999⟩⟩), (⟨⟨(117826311827601 : Int), 999999999999⟩, ⟨(58913155913801 : Int), 499999999999⟩⟩, ⟨⟨(24808655835501 : Int), 249999999999⟩, ⟨(16732532425619 : Int), 124999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2863565483109 : Int), 249999999999⟩, ⟨(11454261932437 : Int), 999999999999⟩⟩, ⟨⟨(77357121223 : Int), 7812499999⟩, ⟨(6410076869213 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11755832256239 : Int), 999999999999⟩, ⟨(146947903203 : Int), 12499999999⟩⟩, ⟨⟨(10555545541523 : Int), 999999999999⟩, ⟨(12844440135503 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4615420678699 : Int), 499999999999⟩, ⟨(9230841357399 : Int), 999999999999⟩⟩, ⟨⟨(7259439082469 : Int), 999999999999⟩, ⟨(2712441341979 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨124, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1866
namespace L1867
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨125, by decide⟩
  hi := CT755Cell10.leafHi ⟨125, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(13950557918847 : Int), 124999999999⟩, ⟨(111604463350777 : Int), 999999999999⟩⟩, ⟨⟨(91220607459313 : Int), 999999999999⟩, ⟨(25760367430907 : Int), 199999999999⟩⟩), (⟨⟨(104402269582427 : Int), 999999999999⟩, ⟨(26100567395607 : Int), 249999999999⟩⟩, ⟨⟨(84177421162971 : Int), 999999999999⟩, ⟨(121300575242971 : Int), 999999999999⟩⟩), (⟨⟨(55253743521417 : Int), 499999999999⟩, ⟨(22101497408567 : Int), 199999999999⟩⟩, ⟨⟨(89674353791833 : Int), 999999999999⟩, ⟨(127993435992091 : Int), 999999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2863565483109 : Int), 249999999999⟩, ⟨(11454261932437 : Int), 999999999999⟩⟩, ⟨⟨(77357121223 : Int), 7812499999⟩, ⟨(6410076869213 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(5075416895011 : Int), 499999999999⟩, ⟨(10150833790023 : Int), 999999999999⟩⟩, ⟨⟨(8483788832603 : Int), 999999999999⟩, ⟨(5790167966241 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(8342163117701 : Int), 999999999999⟩, ⟨(4171081558851 : Int), 499999999999⟩⟩, ⟨⟨(2948910454689 : Int), 499999999999⟩, ⟨(10217586774067 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨125, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1867
namespace L1868
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨126, by decide⟩
  hi := CT755Cell10.leafHi ⟨126, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(3872172657363 : Int), 31249999999⟩, ⟨(123909525035617 : Int), 999999999999⟩⟩, ⟨⟨(104455633174329 : Int), 999999999999⟩, ⟨(140698832572463 : Int), 999999999999⟩⟩), (⟨⟨(27726962336591 : Int), 249999999999⟩, ⟨(22181569869273 : Int), 199999999999⟩⟩, ⟨⟨(92031852363851 : Int), 999999999999⟩, ⟨(63504409775523 : Int), 499999999999⟩⟩), (⟨⟨(117393498949901 : Int), 999999999999⟩, ⟨(58696749474951 : Int), 499999999999⟩⟩, ⟨⟨(9799904625423 : Int), 99999999999⟩, ⟨(26801980616859 : Int), 199999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2863565483109 : Int), 249999999999⟩, ⟨(11454261932437 : Int), 999999999999⟩⟩, ⟨⟨(77357121223 : Int), 7812499999⟩, ⟨(6410076869213 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(10873307793523 : Int), 999999999999⟩, ⟨(2718326948381 : Int), 249999999999⟩⟩, ⟨⟨(1181351404421 : Int), 124999999999⟩, ⟨(6065060010809 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4615420678699 : Int), 499999999999⟩, ⟨(9230841357399 : Int), 999999999999⟩⟩, ⟨⟨(7259439082469 : Int), 999999999999⟩, ⟨(2712441341979 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨126, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1868
namespace L1869
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨127, by decide⟩
  hi := CT755Cell10.leafHi ⟨127, by decide⟩
  cq := ![⟨(72944311 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(74379439 : Int), 6399999⟩]
  wq := ![⟨(6435689 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 6399999⟩]
  sq := ![(⟨⟨(125743889725677 : Int), 999999999999⟩, ⟨(62871944862839 : Int), 499999999999⟩⟩, ⟨⟨(97505152552183 : Int), 999999999999⟩, ⟨(148713808479449 : Int), 999999999999⟩⟩), (⟨⟨(115005439561919 : Int), 999999999999⟩, ⟨(359391998631 : Int), 3124999999⟩⟩, ⟨⟨(91496734359881 : Int), 999999999999⟩, ⟨(134465050697711 : Int), 999999999999⟩⟩), (⟨⟨(32025848038323 : Int), 249999999999⟩, ⟨(128103392153293 : Int), 999999999999⟩⟩, ⟨⟨(103124513149957 : Int), 999999999999⟩, ⟨(18618829913367 : Int), 124999999999⟩⟩),
    (⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(151682365287 : Int), 12499999999⟩, ⟨(12134589222961 : Int), 999999999999⟩⟩, ⟨⟨(86451703559 : Int), 7999999999⟩, ⟨(13331049090039 : Int), 999999999999⟩⟩),
    (⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2755008857709 : Int), 249999999999⟩, ⟨(11020035430837 : Int), 999999999999⟩⟩, ⟨⟨(8476138059177 : Int), 999999999999⟩, ⟨(13078128512733 : Int), 999999999999⟩⟩),
    (⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(973255745723 : Int), 99999999999⟩, ⟨(9732557457231 : Int), 999999999999⟩⟩, ⟨⟨(3715813705073 : Int), 499999999999⟩, ⟨(11585174291021 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨127, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1869
namespace L1870
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨128, by decide⟩
  hi := CT755Cell10.leafHi ⟨128, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(10350495213473 : Int), 99999999999⟩, ⟨(103504952134731 : Int), 999999999999⟩⟩, ⟨⟨(10327687307783 : Int), 124999999999⟩, ⟨(120831445512647 : Int), 999999999999⟩⟩), (⟨⟨(90810948664511 : Int), 999999999999⟩, ⟨(1418921072883 : Int), 15624999999⟩⟩, ⟨⟨(17718730239911 : Int), 249999999999⟩, ⟨(53549048482819 : Int), 499999999999⟩⟩), (⟨⟨(51243793543219 : Int), 499999999999⟩, ⟨(102487587086439 : Int), 999999999999⟩⟩, ⟨⟨(81217831983409 : Int), 999999999999⟩, ⟨(60023068027041 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4732580544009 : Int), 499999999999⟩, ⟨(9465161088019 : Int), 999999999999⟩⟩, ⟨⟨(7698649471651 : Int), 999999999999⟩, ⟨(10950312559783 : Int), 999999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1015579453629 : Int), 99999999999⟩, ⟨(10155794536291 : Int), 999999999999⟩⟩, ⟨⟨(530171671943 : Int), 62499999999⟩, ⟨(1158979434173 : Int), 99999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(9894707680269 : Int), 999999999999⟩, ⟨(989470768027 : Int), 99999999999⟩⟩, ⟨⟨(8100010325901 : Int), 999999999999⟩, ⟨(11410535170459 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨128, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1870
namespace L1872
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨130, by decide⟩
  hi := CT755Cell10.leafHi ⟨130, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(114333682082829 : Int), 999999999999⟩, ⟨(11433368208283 : Int), 99999999999⟩⟩, ⟨⟨(92918541277577 : Int), 999999999999⟩, ⟨(132327345639827 : Int), 999999999999⟩⟩), (⟨⟨(2399498582401 : Int), 24999999999⟩, ⟨(95979943296041 : Int), 999999999999⟩⟩, ⟨⟨(38063171000229 : Int), 499999999999⟩, ⟨(877962308517 : Int), 7812499999⟩⟩), (⟨⟨(54160610266527 : Int), 499999999999⟩, ⟨(21664244106611 : Int), 199999999999⟩⟩, ⟨⟨(10896998656749 : Int), 124999999999⟩, ⟨(125965552962423 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(9052553281279 : Int), 999999999999⟩, ⟨(7072307251 : Int), 781249999⟩⟩, ⟨⟨(1625618090291 : Int), 249999999999⟩, ⟨(5513966245207 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1360264972841 : Int), 124999999999⟩, ⟨(10882119782729 : Int), 999999999999⟩⟩, ⟨⟨(295458999799 : Int), 31249999999⟩, ⟨(303572414009 : Int), 24999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2653975275993 : Int), 249999999999⟩, ⟨(10615901103973 : Int), 999999999999⟩⟩, ⟨⟨(9088728044993 : Int), 999999999999⟩, ⟨(11949465888599 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨130, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1872
namespace L1873
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨131, by decide⟩
  hi := CT755Cell10.leafHi ⟨131, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15810391343 : Int), 1279999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(102419898974807 : Int), 999999999999⟩, ⟨(12802487371851 : Int), 124999999999⟩⟩, ⟨⟨(16244749532499 : Int), 199999999999⟩, ⟨(119926536795151 : Int), 999999999999⟩⟩), (⟨⟨(89858968060957 : Int), 999999999999⟩, ⟨(44929484030479 : Int), 499999999999⟩⟩, ⟨⟨(17423961672717 : Int), 249999999999⟩, ⟨(106262680353939 : Int), 999999999999⟩⟩), (⟨⟨(101413199069947 : Int), 999999999999⟩, ⟨(25353299767487 : Int), 249999999999⟩⟩, ⟨⟨(1247118048379 : Int), 15624999999⟩, ⟨(29789628077443 : Int), 249999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4732580544009 : Int), 499999999999⟩, ⟨(9465161088019 : Int), 999999999999⟩⟩, ⟨⟨(7698649471651 : Int), 999999999999⟩, ⟨(10950312559783 : Int), 999999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1804852793609 : Int), 199999999999⟩, ⟨(4512131984023 : Int), 499999999999⟩⟩, ⟨⟨(6924609894593 : Int), 999999999999⟩, ⟨(5360141279333 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(102216949487 : Int), 9999999999⟩, ⟨(10221694948701 : Int), 999999999999⟩⟩, ⟨⟨(4467819418771 : Int), 499999999999⟩, ⟨(56815590689 : Int), 4999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨131, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1873
namespace L1874
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨132, by decide⟩
  hi := CT755Cell10.leafHi ⟨132, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(16215398029 : Int), 1279999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(25464002190907 : Int), 249999999999⟩, ⟨(101856008763629 : Int), 999999999999⟩⟩, ⟨⟨(626252670679 : Int), 7812499999⟩, ⟨(14960162013191 : Int), 124999999999⟩⟩), (⟨⟨(89364234195923 : Int), 999999999999⟩, ⟨(22341058548981 : Int), 249999999999⟩⟩, ⟨⟨(4296582438431 : Int), 62499999999⟩, ⟨(21209444896449 : Int), 199999999999⟩⟩), (⟨⟨(20170970283337 : Int), 199999999999⟩, ⟨(50427425708343 : Int), 499999999999⟩⟩, ⟨⟨(3937879914857 : Int), 49999999999⟩, ⟨(59457217432011 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4732580544009 : Int), 499999999999⟩, ⟨(9465161088019 : Int), 999999999999⟩⟩, ⟨⟨(7698649471651 : Int), 999999999999⟩, ⟨(10950312559783 : Int), 999999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1804852793609 : Int), 199999999999⟩, ⟨(4512131984023 : Int), 499999999999⟩⟩, ⟨⟨(6924609894593 : Int), 999999999999⟩, ⟨(5360141279333 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4773028391143 : Int), 499999999999⟩, ⟨(9546056782287 : Int), 999999999999⟩⟩, ⟨⟨(2025371851367 : Int), 249999999999⟩, ⟨(5399544008533 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨132, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1874
namespace L1875
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨133, by decide⟩
  hi := CT755Cell10.leafHi ⟨133, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15810391343 : Int), 1279999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(50665072325637 : Int), 499999999999⟩, ⟨(4053205786051 : Int), 39999999999⟩⟩, ⟨⟨(3172430440887 : Int), 39999999999⟩, ⟨(119354093420293 : Int), 999999999999⟩⟩), (⟨⟨(8890286285159 : Int), 99999999999⟩, ⟨(88902862851591 : Int), 999999999999⟩⟩, ⟨⟨(13601372522327 : Int), 199999999999⟩, ⟨(845978900319 : Int), 7999999999⟩⟩), (⟨⟨(100334156098259 : Int), 999999999999⟩, ⟨(5016707804913 : Int), 49999999999⟩⟩, ⟨⟨(19479104628557 : Int), 249999999999⟩, ⟨(118587172518007 : Int), 999999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4301200906811 : Int), 499999999999⟩, ⟨(8602401813623 : Int), 999999999999⟩⟩, ⟨⟨(6505071662637 : Int), 999999999999⟩, ⟨(10280402549997 : Int), 999999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(1804852793609 : Int), 199999999999⟩, ⟨(4512131984023 : Int), 499999999999⟩⟩, ⟨⟨(6924609894593 : Int), 999999999999⟩, ⟨(5360141279333 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(102216949487 : Int), 9999999999⟩, ⟨(10221694948701 : Int), 999999999999⟩⟩, ⟨⟨(4467819418771 : Int), 499999999999⟩, ⟨(56815590689 : Int), 4999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨133, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1875
namespace L1877
def p : Pmain where
  lo := CT755Cell10.leafLo ⟨135, by decide⟩
  hi := CT755Cell10.leafHi ⟨135, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(44407 : Int), 9999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(16215398029 : Int), 1279999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(827899162093 : Int), 7999999999⟩, ⟨(51743697630813 : Int), 499999999999⟩⟩, ⟨⟨(42804074054569 : Int), 499999999999⟩, ⟨(118703525362121 : Int), 999999999999⟩⟩), (⟨⟨(23083909336383 : Int), 249999999999⟩, ⟨(92335637345533 : Int), 999999999999⟩⟩, ⟨⟨(77197147825683 : Int), 999999999999⟩, ⟨(105320179526961 : Int), 999999999999⟩⟩), (⟨⟨(102470202782361 : Int), 999999999999⟩, ⟨(51235101391181 : Int), 499999999999⟩⟩, ⟨⟨(3368437090763 : Int), 39999999999⟩, ⟨(117935595326429 : Int), 999999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2232668357501 : Int), 249999999999⟩, ⟨(1786134686001 : Int), 199999999999⟩⟩, ⟨⟨(1851850753143 : Int), 249999999999⟩, ⟨(5114788276071 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2107296846673 : Int), 999999999999⟩, ⟨(1053648423337 : Int), 499999999999⟩⟩, ⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9332567551423 : Int), 999999999999⟩, ⟨(145821367991 : Int), 15624999999⟩⟩, ⟨⟨(970899610439 : Int), 124999999999⟩, ⟨(10670721005469 : Int), 999999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4773028391143 : Int), 499999999999⟩, ⟨(9546056782287 : Int), 999999999999⟩⟩, ⟨⟨(2025371851367 : Int), 249999999999⟩, ⟨(5399544008533 : Int), 499999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell10.leafB ⟨135, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1877
end

end P2LmainB27
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
