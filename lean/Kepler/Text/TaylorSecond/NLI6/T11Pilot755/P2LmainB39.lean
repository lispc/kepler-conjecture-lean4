/-
P2LmainB39 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `main` leaf batch 39: 25 leaves (global indices 2365–2413), cells [14].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT14

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2LmainB39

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

namespace L2365
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨21, by decide⟩
  hi := CT755Cell14.leafHi ⟨21, by decide⟩
  cq := ![⟨(132257771 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(93978062540879 : Int), 999999999999⟩, ⟨(1174725781761 : Int), 12499999999⟩⟩, ⟨⟨(39403863716771 : Int), 499999999999⟩, ⟨(107019131815931 : Int), 999999999999⟩⟩), (⟨⟨(4233278123833 : Int), 49999999999⟩, ⟨(84665562476661 : Int), 999999999999⟩⟩, ⟨⟨(68900570622399 : Int), 999999999999⟩, ⟨(19584919000993 : Int), 199999999999⟩⟩), (⟨⟨(1805460894367 : Int), 19999999999⟩, ⟨(90273044718351 : Int), 999999999999⟩⟩, ⟨⟨(4631158983641 : Int), 62499999999⟩, ⟨(103960814835747 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2875011300471 : Int), 249999999999⟩, ⟨(2300009040377 : Int), 199999999999⟩⟩, ⟨⟨(10326255568153 : Int), 999999999999⟩, ⟨(12564653804701 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11600461277243 : Int), 999999999999⟩, ⟨(2900115319311 : Int), 249999999999⟩⟩, ⟨⟨(10612185798017 : Int), 999999999999⟩, ⟨(12510911888349 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8261507826209 : Int), 999999999999⟩, ⟨(826150782621 : Int), 99999999999⟩⟩, ⟨⟨(5919661406213 : Int), 999999999999⟩, ⟨(10072866124437 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨21, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2365
namespace L2367
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨23, by decide⟩
  hi := CT755Cell14.leafHi ⟨23, by decide⟩
  cq := ![⟨(132257771 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(46824228000281 : Int), 499999999999⟩, ⟨(93648456000563 : Int), 999999999999⟩⟩, ⟨⟨(77963976391199 : Int), 999999999999⟩, ⟨(107059259327959 : Int), 999999999999⟩⟩), (⟨⟨(42184308699221 : Int), 499999999999⟩, ⟨(84368617398443 : Int), 999999999999⟩⟩, ⟨⟨(68121741767387 : Int), 999999999999⟩, ⟨(4897845317593 : Int), 49999999999⟩⟩), (⟨⟨(89956432679869 : Int), 999999999999⟩, ⟨(8995643267987 : Int), 99999999999⟩⟩, ⟨⟨(73272631769339 : Int), 999999999999⟩, ⟨(103997312439173 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2875011300471 : Int), 249999999999⟩, ⟨(2300009040377 : Int), 199999999999⟩⟩, ⟨⟨(10326255568153 : Int), 999999999999⟩, ⟨(12564653804701 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2223807078811 : Int), 199999999999⟩, ⟨(1389879424257 : Int), 124999999999⟩⟩, ⟨⟨(5011646350277 : Int), 499999999999⟩, ⟨(1514510541951 : Int), 124999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8261507826209 : Int), 999999999999⟩, ⟨(826150782621 : Int), 99999999999⟩⟩, ⟨⟨(5919661406213 : Int), 999999999999⟩, ⟨(10072866124437 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨23, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2367
namespace L2369
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨25, by decide⟩
  hi := CT755Cell14.leafHi ⟨25, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(96325727225687 : Int), 999999999999⟩, ⟨(12040715903211 : Int), 124999999999⟩⟩, ⟨⟨(4734864717813 : Int), 62499999999⟩, ⟨(113216791218183 : Int), 999999999999⟩⟩), (⟨⟨(94183518247149 : Int), 999999999999⟩, ⟨(1883670364943 : Int), 19999999999⟩⟩, ⟨⟨(37427791171251 : Int), 499999999999⟩, ⟨(22034256974981 : Int), 199999999999⟩⟩), (⟨⟨(94183518247149 : Int), 999999999999⟩, ⟨(1883670364943 : Int), 19999999999⟩⟩, ⟨⟨(74926149545301 : Int), 999999999999⟩, ⟨(110123305131737 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(6318032266677 : Int), 499999999999⟩, ⟨(2527212906671 : Int), 199999999999⟩⟩, ⟨⟨(11724937886947 : Int), 999999999999⟩, ⟨(6742886721009 : Int), 499999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(5988291139603 : Int), 499999999999⟩, ⟨(11976582279207 : Int), 999999999999⟩⟩, ⟨⟨(655232434583 : Int), 62499999999⟩, ⟨(13302957681991 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨25, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2369
namespace L2370
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨26, by decide⟩
  hi := CT755Cell14.leafHi ⟨26, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(48227956776091 : Int), 499999999999⟩, ⟨(96455913552183 : Int), 999999999999⟩⟩, ⟨⟨(76270833677701 : Int), 999999999999⟩, ⟨(110443331797 : Int), 976562499⟩⟩), (⟨⟨(9431080933137 : Int), 99999999999⟩, ⟨(94310809331371 : Int), 999999999999⟩⟩, ⟨⟨(7532906565021 : Int), 99999999999⟩, ⟨(4402651815757 : Int), 39999999999⟩⟩), (⟨⟨(9431080933137 : Int), 99999999999⟩, ⟨(94310809331371 : Int), 999999999999⟩⟩, ⟨⟨(37697569096917 : Int), 499999999999⟩, ⟨(110021046396629 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(6150433679317 : Int), 499999999999⟩, ⟨(2460173471727 : Int), 199999999999⟩⟩, ⟨⟨(1412832319559 : Int), 124999999999⟩, ⟨(2644787969613 : Int), 199999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3047075717951 : Int), 249999999999⟩, ⟨(2437660574361 : Int), 199999999999⟩⟩, ⟨⟨(11042171457051 : Int), 999999999999⟩, ⟨(6617777257183 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨26, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2370
namespace L2371
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨27, by decide⟩
  hi := CT755Cell14.leafHi ⟨27, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(9636759424203 : Int), 99999999999⟩, ⟨(96367594242031 : Int), 999999999999⟩⟩, ⟨⟨(75650800387683 : Int), 999999999999⟩, ⟨(11335952911289 : Int), 99999999999⟩⟩), (⟨⟨(94224454173731 : Int), 999999999999⟩, ⟨(23556113543433 : Int), 249999999999⟩⟩, ⟨⟨(74731611652209 : Int), 999999999999⟩, ⟨(55162672498119 : Int), 499999999999⟩⟩), (⟨⟨(94224454173731 : Int), 999999999999⟩, ⟨(23556113543433 : Int), 249999999999⟩⟩, ⟨⟨(9350851655719 : Int), 124999999999⟩, ⟨(55137183961213 : Int), 499999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(6150433679317 : Int), 499999999999⟩, ⟨(2460173471727 : Int), 199999999999⟩⟩, ⟨⟨(1412832319559 : Int), 124999999999⟩, ⟨(2644787969613 : Int), 199999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11747998504031 : Int), 999999999999⟩, ⟨(367124953251 : Int), 31249999999⟩⟩, ⟨⟨(10485742155103 : Int), 999999999999⟩, ⟨(3221802185483 : Int), 249999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨27, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2371
namespace L2377
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨33, by decide⟩
  hi := CT755Cell14.leafHi ⟨33, by decide⟩
  cq := ![⟨(132257771 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(93819944370929 : Int), 999999999999⟩, ⟨(9381994437093 : Int), 99999999999⟩⟩, ⟨⟨(19642236134427 : Int), 249999999999⟩, ⟨(106917187008259 : Int), 999999999999⟩⟩), (⟨⟨(165084204289 : Int), 1953124999⟩, ⟨(84523112595969 : Int), 999999999999⟩⟩, ⟨⟨(34345403049037 : Int), 499999999999⟩, ⟨(3913031823723 : Int), 39999999999⟩⟩), (⟨⟨(90121160244029 : Int), 999999999999⟩, ⟨(9012116024403 : Int), 99999999999⟩⟩, ⟨⟨(738657029659 : Int), 9999999999⟩, ⟨(103862914328521 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11042964787311 : Int), 999999999999⟩, ⟨(690185299207 : Int), 62499999999⟩⟩, ⟨⟨(1948277965367 : Int), 199999999999⟩, ⟨(12206533776189 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(6005852434349 : Int), 499999999999⟩, ⟨(12011704868699 : Int), 999999999999⟩⟩, ⟨⟨(5557498909573 : Int), 499999999999⟩, ⟨(6422984726469 : Int), 499999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8261507826209 : Int), 999999999999⟩, ⟨(826150782621 : Int), 99999999999⟩⟩, ⟨⟨(5919661406213 : Int), 999999999999⟩, ⟨(10072866124437 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨33, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2377
namespace L2380
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨36, by decide⟩
  hi := CT755Cell14.leafHi ⟨36, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(96312744940941 : Int), 999999999999⟩, ⟨(48156372470471 : Int), 499999999999⟩⟩, ⟨⟨(75656749642223 : Int), 999999999999⟩, ⟨(56631144058927 : Int), 499999999999⟩⟩), (⟨⟨(47085412339141 : Int), 499999999999⟩, ⟨(94170824678283 : Int), 999999999999⟩⟩, ⟨⟨(14946468763769 : Int), 199999999999⟩, ⟨(22046646210721 : Int), 199999999999⟩⟩), (⟨⟨(47085412339141 : Int), 499999999999⟩, ⟨(94170824678283 : Int), 999999999999⟩⟩, ⟨⟨(74785262365951 : Int), 999999999999⟩, ⟨(22039467302121 : Int), 199999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(59524185613 : Int), 4999999999⟩, ⟨(11904837122601 : Int), 999999999999⟩⟩, ⟨⟨(337729393531 : Int), 31249999999⟩, ⟨(6454682082379 : Int), 499999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(12730366675531 : Int), 999999999999⟩, ⟨(3182591668883 : Int), 249999999999⟩⟩, ⟨⟨(11516878276551 : Int), 999999999999⟩, ⟨(6918923076427 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨36, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2380
namespace L2386
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨42, by decide⟩
  hi := CT755Cell14.leafHi ⟨42, by decide⟩
  cq := ![⟨(132257771 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(46809303878801 : Int), 499999999999⟩, ⟨(93618607757603 : Int), 999999999999⟩⟩, ⟨⟨(38922519923659 : Int), 499999999999⟩, ⟨(107093590882523 : Int), 999999999999⟩⟩), (⟨⟨(21085431721449 : Int), 249999999999⟩, ⟨(84341726885797 : Int), 999999999999⟩⟩, ⟨⟨(13603005762369 : Int), 199999999999⟩, ⟨(48992370946609 : Int), 499999999999⟩⟩), (⟨⟨(17985552236503 : Int), 199999999999⟩, ⟨(22481940295629 : Int), 249999999999⟩⟩, ⟨⟨(36581099789363 : Int), 499999999999⟩, ⟨(10402546330299 : Int), 99999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11042964787311 : Int), 999999999999⟩, ⟨(690185299207 : Int), 62499999999⟩⟩, ⟨⟨(1948277965367 : Int), 199999999999⟩, ⟨(12206533776189 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11600461277243 : Int), 999999999999⟩, ⟨(2900115319311 : Int), 249999999999⟩⟩, ⟨⟨(10612185798017 : Int), 999999999999⟩, ⟨(12510911888349 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8261507826209 : Int), 999999999999⟩, ⟨(826150782621 : Int), 99999999999⟩⟩, ⟨⟨(5919661406213 : Int), 999999999999⟩, ⟨(10072866124437 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨42, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2386
namespace L2388
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨44, by decide⟩
  hi := CT755Cell14.leafHi ⟨44, by decide⟩
  cq := ![⟨(132257771 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(93247031594553 : Int), 999999999999⟩, ⟨(46623515797277 : Int), 499999999999⟩⟩, ⟨⟨(76928560718953 : Int), 999999999999⟩, ⟨(21421497938381 : Int), 199999999999⟩⟩), (⟨⟨(16801394210053 : Int), 199999999999⟩, ⟨(42003485525133 : Int), 499999999999⟩⟩, ⟨⟨(67166584162197 : Int), 999999999999⟩, ⟨(1531169668019 : Int), 15624999999⟩⟩), (⟨⟨(44785417071813 : Int), 499999999999⟩, ⟨(89570834143627 : Int), 999999999999⟩⟩, ⟨⟨(14453387814957 : Int), 199999999999⟩, ⟨(104035369827437 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11042964787311 : Int), 999999999999⟩, ⟨(690185299207 : Int), 62499999999⟩⟩, ⟨⟨(1948277965367 : Int), 199999999999⟩, ⟨(12206533776189 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2223807078811 : Int), 199999999999⟩, ⟨(1389879424257 : Int), 124999999999⟩⟩, ⟨⟨(5011646350277 : Int), 499999999999⟩, ⟨(1514510541951 : Int), 124999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8261507826209 : Int), 999999999999⟩, ⟨(826150782621 : Int), 99999999999⟩⟩, ⟨⟨(5919661406213 : Int), 999999999999⟩, ⟨(10072866124437 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨44, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2388
namespace L2390
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨46, by decide⟩
  hi := CT755Cell14.leafHi ⟨46, by decide⟩
  cq := ![⟨(132257771 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(46536704406951 : Int), 499999999999⟩, ⟨(93073408813903 : Int), 999999999999⟩⟩, ⟨⟨(76654774284893 : Int), 999999999999⟩, ⟨(107001702957531 : Int), 999999999999⟩⟩), (⟨⟨(20962638236507 : Int), 249999999999⟩, ⟨(83850552946029 : Int), 999999999999⟩⟩, ⟨⟨(33465893984499 : Int), 499999999999⟩, ⟨(97887518192987 : Int), 999999999999⟩⟩), (⟨⟨(4470202815839 : Int), 49999999999⟩, ⟨(89404056316781 : Int), 999999999999⟩⟩, ⟨⟨(7201529526887 : Int), 99999999999⟩, ⟨(103922893623713 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(42031550283 : Int), 3999999999⟩, ⟨(10507887570751 : Int), 999999999999⟩⟩, ⟨⟨(565721316783 : Int), 62499999999⟩, ⟨(11785627123061 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11600461277243 : Int), 999999999999⟩, ⟨(2900115319311 : Int), 249999999999⟩⟩, ⟨⟨(10612185798017 : Int), 999999999999⟩, ⟨(12510911888349 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8261507826209 : Int), 999999999999⟩, ⟨(826150782621 : Int), 99999999999⟩⟩, ⟨⟨(5919661406213 : Int), 999999999999⟩, ⟨(10072866124437 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨46, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2390
namespace L2392
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨48, by decide⟩
  hi := CT755Cell14.leafHi ⟨48, by decide⟩
  cq := ![⟨(132257771 : Int), 24999999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(46329344700027 : Int), 499999999999⟩, ⟨(18531737880011 : Int), 199999999999⟩⟩, ⟨⟨(9457290816151 : Int), 124999999999⟩, ⟨(106991042005727 : Int), 999999999999⟩⟩), (⟨⟨(83476929022591 : Int), 999999999999⟩, ⟨(652163507989 : Int), 7812499999⟩⟩, ⟨⟨(66009036797089 : Int), 999999999999⟩, ⟨(97875443392131 : Int), 999999999999⟩⟩), (⟨⟨(44502843459431 : Int), 499999999999⟩, ⟨(89005686918863 : Int), 999999999999⟩⟩, ⟨⟨(17761482980157 : Int), 249999999999⟩, ⟨(25976552125579 : Int), 249999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(42031550283 : Int), 3999999999⟩, ⟨(10507887570751 : Int), 999999999999⟩⟩, ⟨⟨(565721316783 : Int), 62499999999⟩, ⟨(11785627123061 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2223807078811 : Int), 199999999999⟩, ⟨(1389879424257 : Int), 124999999999⟩⟩, ⟨⟨(5011646350277 : Int), 499999999999⟩, ⟨(1514510541951 : Int), 124999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8261507826209 : Int), 999999999999⟩, ⟨(826150782621 : Int), 99999999999⟩⟩, ⟨⟨(5919661406213 : Int), 999999999999⟩, ⟨(10072866124437 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨48, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2392
namespace L2394
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨50, by decide⟩
  hi := CT755Cell14.leafHi ⟨50, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(19283259726489 : Int), 199999999999⟩, ⟨(48208149316223 : Int), 499999999999⟩⟩, ⟨⟨(18930025868221 : Int), 249999999999⟩, ⟨(2834902028071 : Int), 24999999999⟩⟩), (⟨⟨(23568018854131 : Int), 249999999999⟩, ⟨(3770883016661 : Int), 39999999999⟩⟩, ⟨⟨(18696284531743 : Int), 249999999999⟩, ⟨(110370428657351 : Int), 999999999999⟩⟩), (⟨⟨(23568018854131 : Int), 249999999999⟩, ⟨(3770883016661 : Int), 39999999999⟩⟩, ⟨⟨(18712947976447 : Int), 249999999999⟩, ⟨(27581308950957 : Int), 249999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(59524185613 : Int), 4999999999⟩, ⟨(11904837122601 : Int), 999999999999⟩⟩, ⟨⟨(337729393531 : Int), 31249999999⟩, ⟨(6454682082379 : Int), 499999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3047075717951 : Int), 249999999999⟩, ⟨(2437660574361 : Int), 199999999999⟩⟩, ⟨⟨(11042171457051 : Int), 999999999999⟩, ⟨(6617777257183 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨50, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2394
namespace L2395
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨51, by decide⟩
  hi := CT755Cell14.leafHi ⟨51, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(96286902694097 : Int), 999999999999⟩, ⟨(48143451347049 : Int), 499999999999⟩⟩, ⟨⟨(74973013649937 : Int), 999999999999⟩, ⟨(113672259083259 : Int), 999999999999⟩⟩), (⟨⟨(47072778571417 : Int), 499999999999⟩, ⟨(18829111428567 : Int), 199999999999⟩⟩, ⟨⟨(74063445132411 : Int), 999999999999⟩, ⟨(3457523775591 : Int), 31249999999⟩⟩), (⟨⟨(47072778571417 : Int), 499999999999⟩, ⟨(18829111428567 : Int), 199999999999⟩⟩, ⟨⟨(37070098021771 : Int), 499999999999⟩, ⟨(442357379323 : Int), 3999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(59524185613 : Int), 4999999999⟩, ⟨(11904837122601 : Int), 999999999999⟩⟩, ⟨⟨(337729393531 : Int), 31249999999⟩, ⟨(6454682082379 : Int), 499999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(11747998504031 : Int), 999999999999⟩, ⟨(367124953251 : Int), 31249999999⟩⟩, ⟨⟨(10485742155103 : Int), 999999999999⟩, ⟨(3221802185483 : Int), 249999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨51, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2395
namespace L2396
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨52, by decide⟩
  hi := CT755Cell14.leafHi ⟨52, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(19242102157441 : Int), 199999999999⟩, ⟨(48105255393603 : Int), 499999999999⟩⟩, ⟨⟨(9365662310817 : Int), 124999999999⟩, ⟨(22714862463659 : Int), 199999999999⟩⟩), (⟨⟨(47035432066159 : Int), 499999999999⟩, ⟨(94070864132319 : Int), 999999999999⟩⟩, ⟨⟨(18500736406943 : Int), 249999999999⟩, ⟨(110554145085633 : Int), 999999999999⟩⟩), (⟨⟨(47035432066159 : Int), 499999999999⟩, ⟨(94070864132319 : Int), 999999999999⟩⟩, ⟨⟨(9258800681419 : Int), 124999999999⟩, ⟨(110508958883317 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(5720829361069 : Int), 499999999999⟩, ⟨(11441658722139 : Int), 999999999999⟩⟩, ⟨⟨(127854732753 : Int), 12499999999⟩, ⟨(12538077182279 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(3047075717951 : Int), 249999999999⟩, ⟨(2437660574361 : Int), 199999999999⟩⟩, ⟨⟨(11042171457051 : Int), 999999999999⟩, ⟨(6617777257183 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨52, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2396
namespace L2398
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨54, by decide⟩
  hi := CT755Cell14.leafHi ⟨54, by decide⟩
  cq := ![⟨(132257771 : Int), 24999999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(50099489743893 : Int), 499999999999⟩, ⟨(100198979487787 : Int), 999999999999⟩⟩, ⟨⟨(10599939002041 : Int), 124999999999⟩, ⟨(22705694213197 : Int), 199999999999⟩⟩), (⟨⟨(48124353234561 : Int), 499999999999⟩, ⟨(96248706469123 : Int), 999999999999⟩⟩, ⟨⟨(7970938345603 : Int), 99999999999⟩, ⟨(2206720751071 : Int), 19999999999⟩⟩), (⟨⟨(48124353234561 : Int), 499999999999⟩, ⟨(96248706469123 : Int), 999999999999⟩⟩, ⟨⟨(9971568858993 : Int), 124999999999⟩, ⟨(55145188188413 : Int), 499999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(5720829361069 : Int), 499999999999⟩, ⟨(11441658722139 : Int), 999999999999⟩⟩, ⟨⟨(127854732753 : Int), 12499999999⟩, ⟨(12538077182279 : Int), 999999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(5990506701389 : Int), 499999999999⟩, ⟨(11981013402779 : Int), 999999999999⟩⟩, ⟨⟨(2765361421603 : Int), 249999999999⟩, ⟨(6417432968907 : Int), 499999999999⟩⟩),
    (⟨⟨(57501689323 : Int), 24999999999⟩, ⟨(2300067572921 : Int), 999999999999⟩⟩, ⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8261507826209 : Int), 999999999999⟩, ⟨(826150782621 : Int), 99999999999⟩⟩, ⟨⟨(5919661406213 : Int), 999999999999⟩, ⟨(10072866124437 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨54, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2398
namespace L2401
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨57, by decide⟩
  hi := CT755Cell14.leafHi ⟨57, by decide⟩
  cq := ![⟨(54608253 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(10832558539289 : Int), 124999999999⟩, ⟨(86660468314313 : Int), 999999999999⟩⟩, ⟨⟨(33903316479681 : Int), 499999999999⟩, ⟨(51044916650991 : Int), 499999999999⟩⟩), (⟨⟨(3436590567867 : Int), 39999999999⟩, ⟨(21478691049169 : Int), 249999999999⟩⟩, ⟨⟨(68229075267463 : Int), 999999999999⟩, ⟨(10053599704627 : Int), 99999999999⟩⟩), (⟨⟨(102037860232943 : Int), 999999999999⟩, ⟨(6377366264559 : Int), 62499999999⟩⟩, ⟨⟨(646207670141 : Int), 7812499999⟩, ⟨(59122220448657 : Int), 499999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(13061139645037 : Int), 999999999999⟩, ⟨(6530569822519 : Int), 499999999999⟩⟩, ⟨⟨(6134396255981 : Int), 499999999999⟩, ⟨(3452023572783 : Int), 249999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11184679643781 : Int), 999999999999⟩, ⟨(5592339821891 : Int), 499999999999⟩⟩, ⟨⟨(196263099977 : Int), 19999999999⟩, ⟨(1240548694879 : Int), 99999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨57, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2401
namespace L2402
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨58, by decide⟩
  hi := CT755Cell14.leafHi ⟨58, by decide⟩
  cq := ![⟨(54608253 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(17274500898747 : Int), 199999999999⟩, ⟨(10796563061717 : Int), 124999999999⟩⟩, ⟨⟨(2091301855873 : Int), 31249999999⟩, ⟨(25546416786173 : Int), 249999999999⟩⟩), (⟨⟨(42814639137081 : Int), 499999999999⟩, ⟨(85629278274163 : Int), 999999999999⟩⟩, ⟨⟨(67367013963403 : Int), 999999999999⟩, ⟨(50315087263073 : Int), 499999999999⟩⟩), (⟨⟨(101698798921047 : Int), 999999999999⟩, ⟨(12712349865131 : Int), 124999999999⟩⟩, ⟨⟨(81705472067247 : Int), 999999999999⟩, ⟨(118361764257869 : Int), 999999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(13061139645037 : Int), 999999999999⟩, ⟨(6530569822519 : Int), 499999999999⟩⟩, ⟨⟨(6134396255981 : Int), 499999999999⟩, ⟨(3452023572783 : Int), 249999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2147334601007 : Int), 199999999999⟩, ⟨(2684168251259 : Int), 249999999999⟩⟩, ⟨⟨(9212377207387 : Int), 999999999999⟩, ⟨(3017494828319 : Int), 249999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨58, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2402
namespace L2403
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨59, by decide⟩
  hi := CT755Cell14.leafHi ⟨59, by decide⟩
  cq := ![⟨(54608253 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(1738425544793 : Int), 19999999999⟩, ⟨(86921277239651 : Int), 999999999999⟩⟩, ⟨⟨(16941976319169 : Int), 249999999999⟩, ⟨(51278962275859 : Int), 499999999999⟩⟩), (⟨⟨(17234665777787 : Int), 199999999999⟩, ⟨(10771666111117 : Int), 124999999999⟩⟩, ⟨⟨(34093145646173 : Int), 499999999999⟩, ⟨(25251627303251 : Int), 249999999999⟩⟩), (⟨⟨(51172474086339 : Int), 499999999999⟩, ⟨(102344948172679 : Int), 999999999999⟩⟩, ⟨⟨(41340780733097 : Int), 499999999999⟩, ⟨(118797037953177 : Int), 999999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6387934749 : Int), 499999999⟩, ⟨(12775869498001 : Int), 999999999999⟩⟩, ⟨⟨(11910292795259 : Int), 999999999999⟩, ⟨(543456505551 : Int), 39999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(11184679643781 : Int), 999999999999⟩, ⟨(5592339821891 : Int), 499999999999⟩⟩, ⟨⟨(196263099977 : Int), 19999999999⟩, ⟨(1240548694879 : Int), 99999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨59, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2403
namespace L2404
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨60, by decide⟩
  hi := CT755Cell14.leafHi ⟨60, by decide⟩
  cq := ![⟨(54608253 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![(⟨⟨(54126196977 : Int), 624999999⟩, ⟨(86601915163201 : Int), 999999999999⟩⟩, ⟨⟨(33413803756751 : Int), 499999999999⟩, ⟨(513172833797 : Int), 4999999999⟩⟩), (⟨⟨(21464178722301 : Int), 249999999999⟩, ⟨(17171342977841 : Int), 199999999999⟩⟩, ⟨⟨(67268634408449 : Int), 999999999999⟩, ⟨(101082549472967 : Int), 999999999999⟩⟩), (⟨⟨(50984458584263 : Int), 499999999999⟩, ⟨(101968917168527 : Int), 999999999999⟩⟩, ⟨⟨(10200567900487 : Int), 124999999999⟩, ⟨(118894990077493 : Int), 999999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6387934749 : Int), 499999999⟩, ⟨(12775869498001 : Int), 999999999999⟩⟩, ⟨⟨(11910292795259 : Int), 999999999999⟩, ⟨(543456505551 : Int), 39999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2147334601007 : Int), 199999999999⟩, ⟨(2684168251259 : Int), 249999999999⟩⟩, ⟨⟨(9212377207387 : Int), 999999999999⟩, ⟨(3017494828319 : Int), 249999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨60, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2404
namespace L2406
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨62, by decide⟩
  hi := CT755Cell14.leafHi ⟨62, by decide⟩
  cq := ![⟨(54608253 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(3686776909119 : Int), 39999999999⟩, ⟨(11521177840997 : Int), 124999999999⟩⟩, ⟨⟨(7230055265119 : Int), 99999999999⟩, ⟨(108457526517753 : Int), 999999999999⟩⟩), (⟨⟨(4871412825173 : Int), 49999999999⟩, ⟨(97428256503461 : Int), 999999999999⟩⟩, ⟨⟨(7825849442679 : Int), 99999999999⟩, ⟨(113402550150603 : Int), 999999999999⟩⟩), (⟨⟨(27131086575593 : Int), 249999999999⟩, ⟨(108524346302373 : Int), 999999999999⟩⟩, ⟨⟨(88250163204577 : Int), 999999999999⟩, ⟨(62783310232657 : Int), 499999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6796330003701 : Int), 499999999999⟩, ⟨(13592660007403 : Int), 999999999999⟩⟩, ⟨⟨(12714825301459 : Int), 999999999999⟩, ⟨(14417143604303 : Int), 999999999999⟩⟩),
    (⟨⟨(209013402441 : Int), 99999999999⟩, ⟨(2090134024411 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(272067330821 : Int), 124999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(1181011613021 : Int), 99999999999⟩, ⟨(11810116130211 : Int), 999999999999⟩⟩, ⟨⟨(5161891942041 : Int), 499999999999⟩, ⟨(13129248734519 : Int), 999999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨62, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2406
namespace L2408
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨64, by decide⟩
  hi := CT755Cell14.leafHi ⟨64, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(24312287231423 : Int), 249999999999⟩, ⟨(97249148925693 : Int), 999999999999⟩⟩, ⟨⟨(38715594498901 : Int), 499999999999⟩, ⟨(113662680348167 : Int), 999999999999⟩⟩), (⟨⟨(22294982638883 : Int), 249999999999⟩, ⟨(89179930555533 : Int), 999999999999⟩⟩, ⟨⟨(14230431077373 : Int), 199999999999⟩, ⟨(26033020872037 : Int), 249999999999⟩⟩), (⟨⟨(50323424838003 : Int), 499999999999⟩, ⟨(100646849676007 : Int), 999999999999⟩⟩, ⟨⟨(40778670968633 : Int), 499999999999⟩, ⟨(11665323259789 : Int), 99999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(1238479851661 : Int), 99999999999⟩, ⟨(12384798516611 : Int), 999999999999⟩⟩, ⟨⟨(5603360571467 : Int), 499999999999⟩, ⟨(2692031722091 : Int), 199999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2995333980663 : Int), 249999999999⟩, ⟨(11981335922653 : Int), 999999999999⟩⟩, ⟨⟨(10567976690423 : Int), 999999999999⟩, ⟨(3311180771771 : Int), 249999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨64, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2408
namespace L2409
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨65, by decide⟩
  hi := CT755Cell14.leafHi ⟨65, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(51491488662823 : Int), 499999999999⟩, ⟨(102982977325647 : Int), 999999999999⟩⟩, ⟨⟨(20959832836617 : Int), 249999999999⟩, ⟨(58148441627 : Int), 488281249⟩⟩), (⟨⟨(9443799629877 : Int), 99999999999⟩, ⟨(94437996298771 : Int), 999999999999⟩⟩, ⟨⟨(77067491641039 : Int), 999999999999⟩, ⟨(109076450354839 : Int), 999999999999⟩⟩), (⟨⟨(280401487367 : Int), 2499999999⟩, ⟨(112160594946801 : Int), 999999999999⟩⟩, ⟨⟨(93301061601141 : Int), 999999999999⟩, ⟨(64138346606653 : Int), 499999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(258504568893 : Int), 19999999999⟩, ⟨(12925228444651 : Int), 999999999999⟩⟩, ⟨⟨(11908873327921 : Int), 999999999999⟩, ⟨(13867292336729 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2995333980663 : Int), 249999999999⟩, ⟨(11981335922653 : Int), 999999999999⟩⟩, ⟨⟨(10567976690423 : Int), 999999999999⟩, ⟨(3311180771771 : Int), 249999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨65, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2409
namespace L2410
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨66, by decide⟩
  hi := CT755Cell14.leafHi ⟨66, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(103089478833133 : Int), 999999999999⟩, ⟨(51544739416567 : Int), 499999999999⟩⟩, ⟨⟨(3326462093679 : Int), 39999999999⟩, ⟨(3742053755993 : Int), 31249999999⟩⟩), (⟨⟨(3149901540589 : Int), 31249999999⟩, ⟨(100796849298849 : Int), 999999999999⟩⟩, ⟨⟨(82154958020131 : Int), 999999999999⟩, ⟨(11649280033487 : Int), 99999999999⟩⟩), (⟨⟨(21338245925883 : Int), 199999999999⟩, ⟨(13336403703677 : Int), 124999999999⟩⟩, ⟨⟨(43769718044341 : Int), 499999999999⟩, ⟨(122893791905649 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(13098983809967 : Int), 999999999999⟩, ⟨(818686488123 : Int), 62499999999⟩⟩, ⟨⟨(12086050894367 : Int), 999999999999⟩, ⟨(14039021600039 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(12730366675531 : Int), 999999999999⟩, ⟨(3182591668883 : Int), 249999999999⟩⟩, ⟨⟨(11516878276551 : Int), 999999999999⟩, ⟨(6918923076427 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨66, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2410
namespace L2411
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨67, by decide⟩
  hi := CT755Cell14.leafHi ⟨67, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(27230218044883 : Int), 249999999999⟩, ⟨(108920872179533 : Int), 999999999999⟩⟩, ⟨⟨(22407041240797 : Int), 249999999999⟩, ⟨(125276912629709 : Int), 999999999999⟩⟩), (⟨⟨(26624639252349 : Int), 249999999999⟩, ⟨(106498557009397 : Int), 999999999999⟩⟩, ⟨⟨(2213163613899 : Int), 24999999999⟩, ⟨(60924002246957 : Int), 499999999999⟩⟩), (⟨⟨(118627661998449 : Int), 999999999999⟩, ⟨(2372553239969 : Int), 19999999999⟩⟩, ⟨⟨(6229807946019 : Int), 62499999999⟩, ⟨(33735695653029 : Int), 249999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6796330003701 : Int), 499999999999⟩, ⟨(13592660007403 : Int), 999999999999⟩⟩, ⟨⟨(12714825301459 : Int), 999999999999⟩, ⟨(14417143604303 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(12730366675531 : Int), 999999999999⟩, ⟨(3182591668883 : Int), 249999999999⟩⟩, ⟨⟨(11516878276551 : Int), 999999999999⟩, ⟨(6918923076427 : Int), 499999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨67, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2411
namespace L2413
def p : Pmain where
  lo := CT755Cell14.leafLo ⟨69, by decide⟩
  hi := CT755Cell14.leafHi ⟨69, by decide⟩
  cq := ![⟨(63824759 : Int), 12499999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(4608253 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![(⟨⟨(102085341611123 : Int), 999999999999⟩, ⟨(25521335402781 : Int), 249999999999⟩⟩, ⟨⟨(82145338827931 : Int), 999999999999⟩, ⟨(5936113470227 : Int), 49999999999⟩⟩), (⟨⟨(93614841632949 : Int), 999999999999⟩, ⟨(1872296832659 : Int), 19999999999⟩⟩, ⟨⟨(9437617961533 : Int), 124999999999⟩, ⟨(108752400660869 : Int), 999999999999⟩⟩), (⟨⟨(111182963901351 : Int), 999999999999⟩, ⟨(13897870487669 : Int), 124999999999⟩⟩, ⟨⟨(45738715403869 : Int), 499999999999⟩, ⟨(127887382397929 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(258504568893 : Int), 19999999999⟩, ⟨(12925228444651 : Int), 999999999999⟩⟩, ⟨⟨(11908873327921 : Int), 999999999999⟩, ⟨(13867292336729 : Int), 999999999999⟩⟩),
    (⟨⟨(2259641723813 : Int), 999999999999⟩, ⟨(1129820861907 : Int), 499999999999⟩⟩, ⟨⟨(2176538646567 : Int), 999999999999⟩, ⟨(46795901359 : Int), 19999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2995333980663 : Int), 249999999999⟩, ⟨(11981335922653 : Int), 999999999999⟩⟩, ⟨⟨(10567976690423 : Int), 999999999999⟩, ⟨(3311180771771 : Int), 249999999999⟩⟩),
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell14.leafB ⟨69, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L2413
end

end P2LmainB39
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
