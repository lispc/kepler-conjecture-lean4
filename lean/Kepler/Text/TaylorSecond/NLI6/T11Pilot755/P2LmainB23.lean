/-
P2LmainB23 — lane `t11-222-srccompact-w1` (2026-12-07).

Branch `main` leaf batch 23: 25 leaves (global indices 1673–1713), cells [8, 9].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT8
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT9

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2LmainB23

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

namespace L1673
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨123, by decide⟩
  hi := CT755Cell8.leafHi ⟨123, by decide⟩
  cq := ![⟨(124762933 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(74379439 : Int), 6399999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 6399999⟩]
  sq := ![(⟨⟨(14133980071283 : Int), 124999999999⟩, ⟨(22614368114053 : Int), 199999999999⟩⟩, ⟨⟨(45629785383547 : Int), 499999999999⟩, ⟨(65654727558837 : Int), 499999999999⟩⟩), (⟨⟨(59184181258927 : Int), 499999999999⟩, ⟨(23673672503571 : Int), 199999999999⟩⟩, ⟨⟨(12074655397697 : Int), 124999999999⟩, ⟨(68357719205727 : Int), 499999999999⟩⟩), (⟨⟨(31141256581451 : Int), 249999999999⟩, ⟨(24913005265161 : Int), 199999999999⟩⟩, ⟨⟨(102119991996823 : Int), 999999999999⟩, ⟨(17942790509729 : Int), 124999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(11779143227171 : Int), 999999999999⟩, ⟨(2944785806793 : Int), 249999999999⟩⟩, ⟨⟨(1035106152771 : Int), 99999999999⟩, ⟨(13051894712341 : Int), 999999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5340685376027 : Int), 499999999999⟩, ⟨(2136274150411 : Int), 199999999999⟩⟩, ⟨⟨(333342464559 : Int), 39999999999⟩, ⟨(2519802477273 : Int), 199999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(4922499999 : Int), 499999999⟩, ⟨(9844999998001 : Int), 999999999999⟩⟩, ⟨⟨(7878093248243 : Int), 999999999999⟩, ⟨(11479708040419 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨123, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1673
namespace L1674
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨124, by decide⟩
  hi := CT755Cell8.leafHi ⟨124, by decide⟩
  cq := ![⟨(124762933 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(74379439 : Int), 6399999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 6399999⟩]
  sq := ![(⟨⟨(28107692821951 : Int), 249999999999⟩, ⟨(22486154257561 : Int), 199999999999⟩⟩, ⟨⟨(4534700531591 : Int), 49999999999⟩, ⟨(26119688436317 : Int), 199999999999⟩⟩), (⟨⟨(24771759112903 : Int), 199999999999⟩, ⟨(30964698891129 : Int), 249999999999⟩⟩, ⟨⟨(101517988499377 : Int), 999999999999⟩, ⟨(71372439513487 : Int), 499999999999⟩⟩), (⟨⟨(58848632103441 : Int), 499999999999⟩, ⟨(117697264206883 : Int), 999999999999⟩⟩, ⟨⟨(96049861068973 : Int), 999999999999⟩, ⟨(135940119877101 : Int), 999999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(11779143227171 : Int), 999999999999⟩, ⟨(2944785806793 : Int), 249999999999⟩⟩, ⟨⟨(1035106152771 : Int), 99999999999⟩, ⟨(13051894712341 : Int), 999999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2289218017699 : Int), 199999999999⟩, ⟨(715380630531 : Int), 62499999999⟩⟩, ⟨⟨(9464435484797 : Int), 999999999999⟩, ⟨(13132037830513 : Int), 999999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(4428089502409 : Int), 499999999999⟩, ⟨(8856179004819 : Int), 999999999999⟩⟩, ⟨⟨(3189640395413 : Int), 499999999999⟩, ⟨(2694538338503 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨124, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1674
namespace L1675
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨125, by decide⟩
  hi := CT755Cell8.leafHi ⟨125, by decide⟩
  cq := ![⟨(124762933 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(74379439 : Int), 6399999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 6399999⟩]
  sq := ![(⟨⟨(7477634462787 : Int), 62499999999⟩, ⟨(119642151404593 : Int), 999999999999⟩⟩, ⟨⟨(3968172126853 : Int), 39999999999⟩, ⟨(13706565951299 : Int), 99999999999⟩⟩), (⟨⟨(131803176318933 : Int), 999999999999⟩, ⟨(65901588159467 : Int), 499999999999⟩⟩, ⟨⟨(5547705483227 : Int), 49999999999⟩, ⟨(748888177969 : Int), 4999999999⟩⟩), (⟨⟨(131803176318933 : Int), 999999999999⟩, ⟨(65901588159467 : Int), 499999999999⟩⟩, ⟨⟨(4438283071391 : Int), 39999999999⟩, ⟨(149775437528647 : Int), 999999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6196903870723 : Int), 499999999999⟩, ⟨(12393807741447 : Int), 999999999999⟩⟩, ⟨⟨(11160425575747 : Int), 999999999999⟩, ⟨(1689387100549 : Int), 124999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2289218017699 : Int), 199999999999⟩, ⟨(715380630531 : Int), 62499999999⟩⟩, ⟨⟨(9464435484797 : Int), 999999999999⟩, ⟨(13132037830513 : Int), 999999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(4922499999 : Int), 499999999⟩, ⟨(9844999998001 : Int), 999999999999⟩⟩, ⟨⟨(7878093248243 : Int), 999999999999⟩, ⟨(11479708040419 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨125, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1675
namespace L1677
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨127, by decide⟩
  hi := CT755Cell8.leafHi ⟨127, by decide⟩
  cq := ![⟨(124762933 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(74379439 : Int), 6399999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 6399999⟩]
  sq := ![(⟨⟨(111961249387991 : Int), 999999999999⟩, ⟨(13995156173499 : Int), 124999999999⟩⟩, ⟨⟨(44566241533423 : Int), 499999999999⟩, ⟨(130866509051699 : Int), 999999999999⟩⟩), (⟨⟨(58602874458713 : Int), 499999999999⟩, ⟨(117205748917427 : Int), 999999999999⟩⟩, ⟨⟨(94367604742683 : Int), 999999999999⟩, ⟨(6813429814293 : Int), 49999999999⟩⟩), (⟨⟨(61670774558669 : Int), 499999999999⟩, ⟨(123341549117339 : Int), 999999999999⟩⟩, ⟨⟨(2494871834431 : Int), 24999999999⟩, ⟨(2235372303923 : Int), 15624999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(11779143227171 : Int), 999999999999⟩, ⟨(2944785806793 : Int), 249999999999⟩⟩, ⟨⟨(1035106152771 : Int), 99999999999⟩, ⟨(13051894712341 : Int), 999999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5340685376027 : Int), 499999999999⟩, ⟨(2136274150411 : Int), 199999999999⟩⟩, ⟨⟨(333342464559 : Int), 39999999999⟩, ⟨(2519802477273 : Int), 199999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2073469203427 : Int), 249999999999⟩, ⟨(8293876813709 : Int), 999999999999⟩⟩, ⟨⟨(5594630105427 : Int), 999999999999⟩, ⟨(10309068783619 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨127, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1677
namespace L1679
def p : Pmain where
  lo := CT755Cell8.leafLo ⟨129, by decide⟩
  hi := CT755Cell8.leafHi ⟨129, by decide⟩
  cq := ![⟨(124762933 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(74379439 : Int), 6399999⟩]
  wq := ![⟨(8254311 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 6399999⟩]
  sq := ![(⟨⟨(118508336564523 : Int), 999999999999⟩, ⟨(29627084141131 : Int), 249999999999⟩⟩, ⟨⟨(97169964890109 : Int), 999999999999⟩, ⟨(13655200325823 : Int), 99999999999⟩⟩), (⟨⟨(65277057442139 : Int), 499999999999⟩, ⟨(130554114884279 : Int), 999999999999⟩⟩, ⟨⟨(21742897530109 : Int), 199999999999⟩, ⟨(74615537928293 : Int), 499999999999⟩⟩), (⟨⟨(65277057442139 : Int), 499999999999⟩, ⟨(130554114884279 : Int), 999999999999⟩⟩, ⟨⟨(27189403653201 : Int), 249999999999⟩, ⟨(3729991210627 : Int), 24999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6196903870723 : Int), 499999999999⟩, ⟨(12393807741447 : Int), 999999999999⟩⟩, ⟨⟨(11160425575747 : Int), 999999999999⟩, ⟨(1689387100549 : Int), 124999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2289218017699 : Int), 199999999999⟩, ⟨(715380630531 : Int), 62499999999⟩⟩, ⟨⟨(9464435484797 : Int), 999999999999⟩, ⟨(13132037830513 : Int), 999999999999⟩⟩),
    (⟨⟨(1116973289743 : Int), 499999999999⟩, ⟨(2233946579487 : Int), 999999999999⟩⟩, ⟨⟨(2158783194301 : Int), 999999999999⟩, ⟨(576665509633 : Int), 249999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2073469203427 : Int), 249999999999⟩, ⟨(8293876813709 : Int), 999999999999⟩⟩, ⟨⟨(5594630105427 : Int), 999999999999⟩, ⟨(10309068783619 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell8.leafB ⟨129, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1679
namespace L1681
def p : Pmain where
  lo := CT755Cell9.leafLo ⟨1, by decide⟩
  hi := CT755Cell9.leafHi ⟨1, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(28638656763411 : Int), 249999999999⟩, ⟨(22910925410729 : Int), 199999999999⟩⟩, ⟨⟨(5902178883411 : Int), 62499999999⟩, ⟨(13163427354767 : Int), 99999999999⟩⟩), (⟨⟨(27132636669503 : Int), 249999999999⟩, ⟨(108530546678013 : Int), 999999999999⟩⟩, ⟨⟨(22136595783119 : Int), 249999999999⟩, ⟨(62684322518899 : Int), 499999999999⟩⟩), (⟨⟨(9616542044839 : Int), 99999999999⟩, ⟨(96165420448391 : Int), 999999999999⟩⟩, ⟨⟨(387017507899 : Int), 4999999999⟩, ⟨(55911255850717 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2103994604017 : Int), 199999999999⟩, ⟨(5259986510043 : Int), 499999999999⟩⟩, ⟨⟨(2164503952521 : Int), 249999999999⟩, ⟨(6049347628443 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(12458589929363 : Int), 999999999999⟩, ⟨(3114647482341 : Int), 249999999999⟩⟩, ⟨⟨(285794690537 : Int), 24999999999⟩, ⟨(13406981682447 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4279889740647 : Int), 499999999999⟩, ⟨(1711955896259 : Int), 199999999999⟩⟩, ⟨⟨(1546083412763 : Int), 249999999999⟩, ⟨(10406424305651 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell9.leafB ⟨1, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1681
namespace L1683
def p : Pmain where
  lo := CT755Cell9.leafLo ⟨3, by decide⟩
  hi := CT755Cell9.leafHi ⟨3, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(28590251773359 : Int), 249999999999⟩, ⟨(114361007093437 : Int), 999999999999⟩⟩, ⟨⟨(93424794562303 : Int), 999999999999⟩, ⟨(132017755047727 : Int), 999999999999⟩⟩), (⟨⟨(54173554302117 : Int), 499999999999⟩, ⟨(21669421720847 : Int), 199999999999⟩⟩, ⟨⟨(87581398830461 : Int), 999999999999⟩, ⟨(125728638204251 : Int), 999999999999⟩⟩), (⟨⟨(48001440940887 : Int), 499999999999⟩, ⟨(3840115275271 : Int), 39999999999⟩⟩, ⟨⟨(76550581432077 : Int), 999999999999⟩, ⟨(112129902976961 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2103994604017 : Int), 199999999999⟩, ⟨(5259986510043 : Int), 499999999999⟩⟩, ⟨⟨(2164503952521 : Int), 249999999999⟩, ⟨(6049347628443 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5828518661747 : Int), 499999999999⟩, ⟨(2331407464699 : Int), 199999999999⟩⟩, ⟨⟨(10455208736291 : Int), 999999999999⟩, ⟨(509841777187 : Int), 39999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4279889740647 : Int), 499999999999⟩, ⟨(1711955896259 : Int), 199999999999⟩⟩, ⟨⟨(1546083412763 : Int), 249999999999⟩, ⟨(10406424305651 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell9.leafB ⟨3, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1683
namespace L1684
def p : Pmain where
  lo := CT755Cell9.leafLo ⟨4, by decide⟩
  hi := CT755Cell9.leafHi ⟨4, by decide⟩
  cq := ![⟨(72944311 : Int), 12499999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(59315794587189 : Int), 499999999999⟩, ⟨(118631589174379 : Int), 999999999999⟩⟩, ⟨⟨(91355773436727 : Int), 999999999999⟩, ⟨(70358067341021 : Int), 499999999999⟩⟩), (⟨⟨(28711349896169 : Int), 249999999999⟩, ⟨(114845399584677 : Int), 999999999999⟩⟩, ⟨⟨(18269567828497 : Int), 199999999999⟩, ⟨(13429260551321 : Int), 99999999999⟩⟩), (⟨⟨(108500525064817 : Int), 999999999999⟩, ⟨(54250262532409 : Int), 499999999999⟩⟩, ⟨⟨(85759830820867 : Int), 999999999999⟩, ⟨(63619924741111 : Int), 499999999999⟩⟩),
    (⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2863565483109 : Int), 249999999999⟩, ⟨(11454261932437 : Int), 999999999999⟩⟩, ⟨⟨(77357121223 : Int), 7812499999⟩, ⟨(6410076869213 : Int), 499999999999⟩⟩),
    (⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(12200432186057 : Int), 999999999999⟩, ⟨(6100216093029 : Int), 499999999999⟩⟩, ⟨⟨(335700896153 : Int), 31249999999⟩, ⟨(210967195349 : Int), 15624999999⟩⟩),
    (⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(1162913162263 : Int), 124999999999⟩, ⟨(1860661059621 : Int), 199999999999⟩⟩, ⟨⟨(1645139658811 : Int), 249999999999⟩, ⟨(11392946369907 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell9.leafB ⟨4, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1684
namespace L1685
def p : Pmain where
  lo := CT755Cell9.leafLo ⟨5, by decide⟩
  hi := CT755Cell9.leafHi ⟨5, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(28079185305923 : Int), 249999999999⟩, ⟨(112316741223693 : Int), 999999999999⟩⟩, ⟨⟨(5798475557027 : Int), 62499999999⟩, ⟨(128929388074043 : Int), 999999999999⟩⟩), (⟨⟨(55606381917091 : Int), 499999999999⟩, ⟨(111212763834183 : Int), 999999999999⟩⟩, ⟨⟨(91202823795307 : Int), 999999999999⟩, ⟨(64067547578781 : Int), 499999999999⟩⟩), (⟨⟨(26267145470249 : Int), 249999999999⟩, ⟨(105068581880997 : Int), 999999999999⟩⟩, ⟨⟨(1713887154069 : Int), 19999999999⟩, ⟨(121389006317543 : Int), 999999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2863565483109 : Int), 249999999999⟩, ⟨(11454261932437 : Int), 999999999999⟩⟩, ⟨⟨(77357121223 : Int), 7812499999⟩, ⟨(6410076869213 : Int), 499999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(137998710943 : Int), 12499999999⟩, ⟨(11039896875441 : Int), 999999999999⟩⟩, ⟨⟨(4827963691871 : Int), 499999999999⟩, ⟨(2453745809171 : Int), 199999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8843536724717 : Int), 999999999999⟩, ⟨(4421768362359 : Int), 499999999999⟩⟩, ⟨⟨(6584194237293 : Int), 999999999999⟩, ⟨(2658296797863 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell9.leafB ⟨5, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1685
namespace L1686
def p : Pmain where
  lo := CT755Cell9.leafLo ⟨6, by decide⟩
  hi := CT755Cell9.leafHi ⟨6, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(124313472093329 : Int), 999999999999⟩, ⟨(12431347209333 : Int), 99999999999⟩⟩, ⟨⟨(105581936299589 : Int), 999999999999⟩, ⟨(70285370837443 : Int), 499999999999⟩⟩), (⟨⟨(2944405091427 : Int), 24999999999⟩, ⟨(117776203657081 : Int), 999999999999⟩⟩, ⟨⟨(99063575554167 : Int), 999999999999⟩, ⟨(33474688473319 : Int), 249999999999⟩⟩), (⟨⟨(111269410730833 : Int), 999999999999⟩, ⟨(55634705365417 : Int), 499999999999⟩⟩, ⟨⟨(46552275682173 : Int), 499999999999⟩, ⟨(31714848695069 : Int), 249999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2863565483109 : Int), 249999999999⟩, ⟨(11454261932437 : Int), 999999999999⟩⟩, ⟨⟨(77357121223 : Int), 7812499999⟩, ⟨(6410076869213 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5828518661747 : Int), 499999999999⟩, ⟨(2331407464699 : Int), 199999999999⟩⟩, ⟨⟨(10455208736291 : Int), 999999999999⟩, ⟨(509841777187 : Int), 39999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4857074365007 : Int), 499999999999⟩, ⟨(1942829746003 : Int), 199999999999⟩⟩, ⟨⟨(314468631521 : Int), 39999999999⟩, ⟨(704125110859 : Int), 62499999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell9.leafB ⟨6, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1686
namespace L1688
def p : Pmain where
  lo := CT755Cell9.leafLo ⟨8, by decide⟩
  hi := CT755Cell9.leafHi ⟨8, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(15142156090243 : Int), 124999999999⟩, ⟨(24227449744389 : Int), 199999999999⟩⟩, ⟨⟨(102163408844909 : Int), 999999999999⟩, ⟨(68758824795499 : Int), 499999999999⟩⟩), (⟨⟨(120775138715369 : Int), 999999999999⟩, ⟨(12077513871537 : Int), 99999999999⟩⟩, ⟨⟨(101308523494673 : Int), 999999999999⟩, ⟨(8594568445291 : Int), 62499999999⟩⟩), (⟨⟨(50845674046199 : Int), 499999999999⟩, ⟨(101691348092399 : Int), 999999999999⟩⟩, ⟨⟨(2095616985653 : Int), 24999999999⟩, ⟨(116857535798111 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2825776517349 : Int), 249999999999⟩, ⟨(11303106069397 : Int), 999999999999⟩⟩, ⟨⟨(4870176218133 : Int), 499999999999⟩, ⟨(25349236521 : Int), 1999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(813631769299 : Int), 62499999999⟩, ⟨(2603621661757 : Int), 199999999999⟩⟩, ⟨⟨(485287221651 : Int), 39999999999⟩, ⟨(13847472086717 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4279889740647 : Int), 499999999999⟩, ⟨(1711955896259 : Int), 199999999999⟩⟩, ⟨⟨(1546083412763 : Int), 249999999999⟩, ⟨(10406424305651 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell9.leafB ⟨8, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1688
namespace L1690
def p : Pmain where
  lo := CT755Cell9.leafLo ⟨10, by decide⟩
  hi := CT755Cell9.leafHi ⟨10, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(15164530117809 : Int), 124999999999⟩, ⟨(121316240942473 : Int), 999999999999⟩⟩, ⟨⟨(102001822740967 : Int), 999999999999⟩, ⟨(137952487438047 : Int), 999999999999⟩⟩), (⟨⟨(24190719176537 : Int), 199999999999⟩, ⟨(60476797941343 : Int), 499999999999⟩⟩, ⟨⟨(50566714805661 : Int), 499999999999⟩, ⟨(8622185711363 : Int), 62499999999⟩⟩), (⟨⟨(101841607078759 : Int), 999999999999⟩, ⟨(2546040176969 : Int), 24999999999⟩⟩, ⟨⟨(20919586972431 : Int), 249999999999⟩, ⟨(5861177347431 : Int), 49999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(2825776517349 : Int), 249999999999⟩, ⟨(11303106069397 : Int), 999999999999⟩⟩, ⟨⟨(4870176218133 : Int), 499999999999⟩, ⟨(25349236521 : Int), 1999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2455866656559 : Int), 199999999999⟩, ⟨(3069833320699 : Int), 249999999999⟩⟩, ⟨⟨(11249122470321 : Int), 999999999999⟩, ⟨(2645912284167 : Int), 199999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4279889740647 : Int), 499999999999⟩, ⟨(1711955896259 : Int), 199999999999⟩⟩, ⟨⟨(1546083412763 : Int), 249999999999⟩, ⟨(10406424305651 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell9.leafB ⟨10, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1690
namespace L1691
def p : Pmain where
  lo := CT755Cell9.leafLo ⟨11, by decide⟩
  hi := CT755Cell9.leafHi ⟨11, by decide⟩
  cq := ![⟨(72944311 : Int), 12499999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(74379439 : Int), 6399999⟩]
  wq := ![⟨(6435689 : Int), 12499999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 6399999⟩]
  sq := ![(⟨⟨(125082667409821 : Int), 999999999999⟩, ⟨(62541333704911 : Int), 499999999999⟩⟩, ⟨⟨(97648651995269 : Int), 999999999999⟩, ⟨(36874862827049 : Int), 249999999999⟩⟩), (⟨⟨(15928720303763 : Int), 124999999999⟩, ⟨(25485952486021 : Int), 199999999999⟩⟩, ⟨⟨(103240734187597 : Int), 999999999999⟩, ⟨(147709307460267 : Int), 999999999999⟩⟩), (⟨⟨(14300085652697 : Int), 124999999999⟩, ⟨(114400685221577 : Int), 999999999999⟩⟩, ⟨⟨(45811800905987 : Int), 499999999999⟩, ⟨(6667111284007 : Int), 49999999999⟩⟩),
    (⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(151682365287 : Int), 12499999999⟩, ⟨(12134589222961 : Int), 999999999999⟩⟩, ⟨⟨(86451703559 : Int), 7999999999⟩, ⟨(13331049090039 : Int), 999999999999⟩⟩),
    (⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(6213880708217 : Int), 499999999999⟩, ⟨(2485552283287 : Int), 199999999999⟩⟩, ⟨⟨(2112886629103 : Int), 199999999999⟩, ⟨(14046040721911 : Int), 999999999999⟩⟩),
    (⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(1162913162263 : Int), 124999999999⟩, ⟨(1860661059621 : Int), 199999999999⟩⟩, ⟨⟨(1645139658811 : Int), 249999999999⟩, ⟨(11392946369907 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell9.leafB ⟨11, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1691
namespace L1694
def p : Pmain where
  lo := CT755Cell9.leafLo ⟨14, by decide⟩
  hi := CT755Cell9.leafHi ⟨14, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(61575488363589 : Int), 499999999999⟩, ⟨(123150976727179 : Int), 999999999999⟩⟩, ⟨⟨(3256603719149 : Int), 31249999999⟩, ⟨(139543280480771 : Int), 999999999999⟩⟩), (⟨⟨(58337420198107 : Int), 499999999999⟩, ⟨(23334968079243 : Int), 199999999999⟩⟩, ⟨⟨(97748845420137 : Int), 999999999999⟩, ⟨(132933065796267 : Int), 999999999999⟩⟩), (⟨⟨(27557223647233 : Int), 249999999999⟩, ⟨(110228894588933 : Int), 999999999999⟩⟩, ⟨⟨(574157370513 : Int), 6249999999⟩, ⟨(62971436461437 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2863565483109 : Int), 249999999999⟩, ⟨(11454261932437 : Int), 999999999999⟩⟩, ⟨⟨(77357121223 : Int), 7812499999⟩, ⟨(6410076869213 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(12458589929363 : Int), 999999999999⟩, ⟨(3114647482341 : Int), 249999999999⟩⟩, ⟨⟨(285794690537 : Int), 24999999999⟩, ⟨(13406981682447 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8134287887623 : Int), 999999999999⟩, ⟨(1016785985953 : Int), 124999999999⟩⟩, ⟨⟨(55763973869 : Int), 9999999999⟩, ⟨(10061663434087 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell9.leafB ⟨14, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1694
namespace L1696
def p : Pmain where
  lo := CT755Cell9.leafLo ⟨16, by decide⟩
  hi := CT755Cell9.leafHi ⟨16, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(30758971160249 : Int), 249999999999⟩, ⟨(123035884640997 : Int), 999999999999⟩⟩, ⟨⟨(3230794335923 : Int), 31249999999⟩, ⟨(139953967463479 : Int), 999999999999⟩⟩), (⟨⟨(58282900326877 : Int), 499999999999⟩, ⟨(23313160130751 : Int), 199999999999⟩⟩, ⟨⟨(60591681271 : Int), 624999999⟩, ⟨(66664291520331 : Int), 499999999999⟩⟩), (⟨⟨(110125878975309 : Int), 999999999999⟩, ⟨(11012587897531 : Int), 99999999999⟩⟩, ⟨⟨(4555728046807 : Int), 49999999999⟩, ⟨(126307383891773 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(2863565483109 : Int), 249999999999⟩, ⟨(11454261932437 : Int), 999999999999⟩⟩, ⟨⟨(77357121223 : Int), 7812499999⟩, ⟨(6410076869213 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5828518661747 : Int), 499999999999⟩, ⟨(2331407464699 : Int), 199999999999⟩⟩, ⟨⟨(10455208736291 : Int), 999999999999⟩, ⟨(509841777187 : Int), 39999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8134287887623 : Int), 999999999999⟩, ⟨(1016785985953 : Int), 124999999999⟩⟩, ⟨⟨(55763973869 : Int), 9999999999⟩, ⟨(10061663434087 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell9.leafB ⟨16, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1696
namespace L1699
def p : Pmain where
  lo := CT755Cell9.leafLo ⟨19, by decide⟩
  hi := CT755Cell9.leafHi ⟨19, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(6478944036961 : Int), 49999999999⟩, ⟨(129578880739221 : Int), 999999999999⟩⟩, ⟨⟨(13924915333279 : Int), 124999999999⟩, ⟨(36376128484869 : Int), 249999999999⟩⟩), (⟨⟨(64595768275141 : Int), 499999999999⟩, ⟨(129191536550283 : Int), 999999999999⟩⟩, ⟨⟨(11048333278011 : Int), 99999999999⟩, ⟨(145514052277591 : Int), 999999999999⟩⟩), (⟨⟨(23196465290889 : Int), 199999999999⟩, ⟨(57991163227223 : Int), 499999999999⟩⟩, ⟨⟨(1965020880451 : Int), 19999999999⟩, ⟨(3283532058627 : Int), 24999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(151682365287 : Int), 12499999999⟩, ⟨(12134589222961 : Int), 999999999999⟩⟩, ⟨⟨(86451703559 : Int), 7999999999⟩, ⟨(13331049090039 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(813631769299 : Int), 62499999999⟩, ⟨(2603621661757 : Int), 199999999999⟩⟩, ⟨⟨(485287221651 : Int), 39999999999⟩, ⟨(13847472086717 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8134287887623 : Int), 999999999999⟩, ⟨(1016785985953 : Int), 124999999999⟩⟩, ⟨⟨(55763973869 : Int), 9999999999⟩, ⟨(10061663434087 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell9.leafB ⟨19, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1699
namespace L1701
def p : Pmain where
  lo := CT755Cell9.leafLo ⟨21, by decide⟩
  hi := CT755Cell9.leafHi ⟨21, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(32461580265911 : Int), 249999999999⟩, ⟨(25969264212729 : Int), 199999999999⟩⟩, ⟨⟨(55715173884629 : Int), 499999999999⟩, ⟨(145956883303077 : Int), 999999999999⟩⟩), (⟨⟨(129458177427643 : Int), 999999999999⟩, ⟨(32364544356911 : Int), 249999999999⟩⟩, ⟨⟨(110510894603143 : Int), 999999999999⟩, ⟨(145966371400359 : Int), 999999999999⟩⟩), (⟨⟨(116221704591047 : Int), 999999999999⟩, ⟨(14527713073881 : Int), 124999999999⟩⟩, ⟨⟨(4914012897671 : Int), 49999999999⟩, ⟨(131742021134893 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(151682365287 : Int), 12499999999⟩, ⟨(12134589222961 : Int), 999999999999⟩⟩, ⟨⟨(86451703559 : Int), 7999999999⟩, ⟨(13331049090039 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2455866656559 : Int), 199999999999⟩, ⟨(3069833320699 : Int), 249999999999⟩⟩, ⟨⟨(11249122470321 : Int), 999999999999⟩, ⟨(2645912284167 : Int), 199999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8134287887623 : Int), 999999999999⟩, ⟨(1016785985953 : Int), 124999999999⟩⟩, ⟨⟨(55763973869 : Int), 9999999999⟩, ⟨(10061663434087 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell9.leafB ⟨21, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1701
namespace L1703
def p : Pmain where
  lo := CT755Cell9.leafLo ⟨23, by decide⟩
  hi := CT755Cell9.leafHi ⟨23, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(112909805707277 : Int), 999999999999⟩, ⟨(56454902853639 : Int), 499999999999⟩⟩, ⟨⟨(45548586182719 : Int), 499999999999⟩, ⟨(16392907020231 : Int), 124999999999⟩⟩), (⟨⟨(6685763843579 : Int), 62499999999⟩, ⟨(21394444299453 : Int), 199999999999⟩⟩, ⟨⟨(10674528635257 : Int), 124999999999⟩, ⟨(62437161215667 : Int), 499999999999⟩⟩), (⟨⟨(5924039919783 : Int), 62499999999⟩, ⟨(94784638716529 : Int), 999999999999⟩⟩, ⟨⟨(74593100641121 : Int), 999999999999⟩, ⟨(55686903330113 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9052553281279 : Int), 999999999999⟩, ⟨(7072307251 : Int), 781249999⟩⟩, ⟨⟨(1625618090291 : Int), 249999999999⟩, ⟨(5513966245207 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(12458589929363 : Int), 999999999999⟩, ⟨(3114647482341 : Int), 249999999999⟩⟩, ⟨⟨(285794690537 : Int), 24999999999⟩, ⟨(13406981682447 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4279889740647 : Int), 499999999999⟩, ⟨(1711955896259 : Int), 199999999999⟩⟩, ⟨⟨(1546083412763 : Int), 249999999999⟩, ⟨(10406424305651 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell9.leafB ⟨23, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1703
namespace L1705
def p : Pmain where
  lo := CT755Cell9.leafLo ⟨25, by decide⟩
  hi := CT755Cell9.leafHi ⟨25, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(112610470250559 : Int), 999999999999⟩, ⟨(351907719533 : Int), 3124999999⟩⟩, ⟨⟨(44936505270367 : Int), 499999999999⟩, ⟨(32868181799091 : Int), 249999999999⟩⟩), (⟨⟨(106688627184287 : Int), 999999999999⟩, ⟨(3334019599509 : Int), 31249999999⟩⟩, ⟨⟨(26320411199 : Int), 312499999⟩, ⟨(125183954695189 : Int), 999999999999⟩⟩), (⟨⟨(23633338733373 : Int), 249999999999⟩, ⟨(94533354933493 : Int), 999999999999⟩⟩, ⟨⟨(36779072005961 : Int), 499999999999⟩, ⟨(111634716103391 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(9052553281279 : Int), 999999999999⟩, ⟨(7072307251 : Int), 781249999⟩⟩, ⟨⟨(1625618090291 : Int), 249999999999⟩, ⟨(5513966245207 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5828518661747 : Int), 499999999999⟩, ⟨(2331407464699 : Int), 199999999999⟩⟩, ⟨⟨(10455208736291 : Int), 999999999999⟩, ⟨(509841777187 : Int), 39999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4279889740647 : Int), 499999999999⟩, ⟨(1711955896259 : Int), 199999999999⟩⟩, ⟨⟨(1546083412763 : Int), 249999999999⟩, ⟨(10406424305651 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell9.leafB ⟨25, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1705
namespace L1706
def p : Pmain where
  lo := CT755Cell9.leafLo ⟨26, by decide⟩
  hi := CT755Cell9.leafHi ⟨26, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(111745663266219 : Int), 999999999999⟩, ⟨(5587283163311 : Int), 49999999999⟩⟩, ⟨⟨(1831927547639 : Int), 19999999999⟩, ⟨(128780006864877 : Int), 999999999999⟩⟩), (⟨⟨(110647299084017 : Int), 999999999999⟩, ⟨(55323649542009 : Int), 499999999999⟩⟩, ⟨⟨(9009322348919 : Int), 99999999999⟩, ⟨(63970424163247 : Int), 499999999999⟩⟩), (⟨⟨(10453435741471 : Int), 99999999999⟩, ⟨(104534357414711 : Int), 999999999999⟩⟩, ⟨⟨(1058132488229 : Int), 12499999999⟩, ⟨(121198761706877 : Int), 999999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(50902867243 : Int), 4999999999⟩, ⟨(10180573448601 : Int), 999999999999⟩⟩, ⟨⟨(8164870658413 : Int), 999999999999⟩, ⟨(1482307315767 : Int), 124999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5957232504191 : Int), 499999999999⟩, ⟨(11914465008383 : Int), 999999999999⟩⟩, ⟨⟨(10744441635757 : Int), 999999999999⟩, ⟨(2595888493813 : Int), 199999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8843536724717 : Int), 999999999999⟩, ⟨(4421768362359 : Int), 499999999999⟩⟩, ⟨⟨(6584194237293 : Int), 999999999999⟩, ⟨(2658296797863 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell9.leafB ⟨26, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1706
namespace L1707
def p : Pmain where
  lo := CT755Cell9.leafLo ⟨27, by decide⟩
  hi := CT755Cell9.leafHi ⟨27, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(4937419170867 : Int), 39999999999⟩, ⟨(30858869817919 : Int), 249999999999⟩⟩, ⟨⟨(104056096915037 : Int), 999999999999⟩, ⟨(140160492938863 : Int), 999999999999⟩⟩), (⟨⟨(23388876362967 : Int), 199999999999⟩, ⟨(29236095453709 : Int), 249999999999⟩⟩, ⟨⟨(48824710791451 : Int), 499999999999⟩, ⟨(133478714934751 : Int), 999999999999⟩⟩), (⟨⟨(3452610769613 : Int), 31249999999⟩, ⟨(110483544627617 : Int), 999999999999⟩⟩, ⟨⟨(91754423183989 : Int), 999999999999⟩, ⟨(126468783077639 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(50902867243 : Int), 4999999999⟩, ⟨(10180573448601 : Int), 999999999999⟩⟩, ⟨⟨(8164870658413 : Int), 999999999999⟩, ⟨(1482307315767 : Int), 124999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(12458589929363 : Int), 999999999999⟩, ⟨(3114647482341 : Int), 249999999999⟩⟩, ⟨⟨(285794690537 : Int), 24999999999⟩, ⟨(13406981682447 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4857074365007 : Int), 499999999999⟩, ⟨(1942829746003 : Int), 199999999999⟩⟩, ⟨⟨(314468631521 : Int), 39999999999⟩, ⟨(704125110859 : Int), 62499999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell9.leafB ⟨27, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1707
namespace L1708
def p : Pmain where
  lo := CT755Cell9.leafLo ⟨28, by decide⟩
  hi := CT755Cell9.leafHi ⟨28, by decide⟩
  cq := ![⟨(139452933 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(111254324648379 : Int), 999999999999⟩, ⟨(5562716232419 : Int), 49999999999⟩⟩, ⟨⟨(112769982997 : Int), 1249999999⟩, ⟨(128903550394247 : Int), 999999999999⟩⟩), (⟨⟨(55080394952029 : Int), 499999999999⟩, ⟨(110160789904059 : Int), 999999999999⟩⟩, ⟨⟨(8872140405909 : Int), 99999999999⟩, ⟨(128059797463357 : Int), 999999999999⟩⟩), (⟨⟨(52037363226433 : Int), 499999999999⟩, ⟨(104074726452867 : Int), 999999999999⟩⟩, ⟨⟨(20838930241727 : Int), 249999999999⟩, ⟨(121305074727173 : Int), 999999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(50902867243 : Int), 4999999999⟩, ⟨(10180573448601 : Int), 999999999999⟩⟩, ⟨⟨(8164870658413 : Int), 999999999999⟩, ⟨(1482307315767 : Int), 124999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(137998710943 : Int), 12499999999⟩, ⟨(11039896875441 : Int), 999999999999⟩⟩, ⟨⟨(4827963691871 : Int), 499999999999⟩, ⟨(2453745809171 : Int), 199999999999⟩⟩),
    (⟨⟨(1180901913793 : Int), 499999999999⟩, ⟨(2361803827587 : Int), 999999999999⟩⟩, ⟨⟨(2306662038531 : Int), 999999999999⟩, ⟨(2415687247969 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(8843536724717 : Int), 999999999999⟩, ⟨(4421768362359 : Int), 499999999999⟩⟩, ⟨⟨(6584194237293 : Int), 999999999999⟩, ⟨(2658296797863 : Int), 249999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell9.leafB ⟨28, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1708
namespace L1709
def p : Pmain where
  lo := CT755Cell9.leafLo ⟨29, by decide⟩
  hi := CT755Cell9.leafHi ⟨29, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(15409569355347 : Int), 124999999999⟩, ⟨(123276554842777 : Int), 999999999999⟩⟩, ⟨⟨(103125586987917 : Int), 999999999999⟩, ⟨(28113577684959 : Int), 199999999999⟩⟩), (⟨⟨(11679381473961 : Int), 99999999999⟩, ⟨(116793814739611 : Int), 999999999999⟩⟩, ⟨⟨(96759040640539 : Int), 999999999999⟩, ⟨(66931454446291 : Int), 499999999999⟩⟩), (⟨⟨(110341295945663 : Int), 999999999999⟩, ⟨(1724082749151 : Int), 15624999999⟩⟩, ⟨⟨(45461015879423 : Int), 499999999999⟩, ⟨(126821083904769 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩),
    (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(50902867243 : Int), 4999999999⟩, ⟨(10180573448601 : Int), 999999999999⟩⟩, ⟨⟨(8164870658413 : Int), 999999999999⟩, ⟨(1482307315767 : Int), 124999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2338589318371 : Int), 999999999999⟩, ⟨(584647329593 : Int), 249999999999⟩⟩, ⟨⟨(8886353873 : Int), 3906249999⟩, ⟨(120029163123 : Int), 49999999999⟩⟩), (⟨⟨(5828518661747 : Int), 499999999999⟩, ⟨(2331407464699 : Int), 199999999999⟩⟩, ⟨⟨(10455208736291 : Int), 999999999999⟩, ⟨(509841777187 : Int), 39999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(88375562233 : Int), 39999999999⟩, ⟨(1104694527913 : Int), 499999999999⟩⟩, ⟨⟨(535467085823 : Int), 249999999999⟩, ⟨(2274906591489 : Int), 999999999999⟩⟩), (⟨⟨(4857074365007 : Int), 499999999999⟩, ⟨(1942829746003 : Int), 199999999999⟩⟩, ⟨⟨(314468631521 : Int), 39999999999⟩, ⟨(704125110859 : Int), 62499999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell9.leafB ⟨29, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1709
namespace L1711
def p : Pmain where
  lo := CT755Cell9.leafLo ⟨31, by decide⟩
  hi := CT755Cell9.leafHi ⟨31, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(145098877 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(60126176370617 : Int), 499999999999⟩, ⟨(24050470548247 : Int), 199999999999⟩⟩, ⟨⟨(99994367574777 : Int), 999999999999⟩, ⟨(68779326714001 : Int), 499999999999⟩⟩), (⟨⟨(119892887913519 : Int), 999999999999⟩, ⟨(1498661098919 : Int), 12499999999⟩⟩, ⟨⟨(49583319930813 : Int), 499999999999⟩, ⟨(8595644491871 : Int), 62499999999⟩⟩), (⟨⟨(5047425127513 : Int), 49999999999⟩, ⟨(100948502550261 : Int), 999999999999⟩⟩, ⟨⟨(81998599449993 : Int), 999999999999⟩, ⟨(116865007690581 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(125464844799 : Int), 12499999999⟩, ⟨(10037187583921 : Int), 999999999999⟩⟩, ⟨⟨(500143166799 : Int), 62499999999⟩, ⟨(11724061294701 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(813631769299 : Int), 62499999999⟩, ⟨(2603621661757 : Int), 199999999999⟩⟩, ⟨⟨(485287221651 : Int), 39999999999⟩, ⟨(13847472086717 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4279889740647 : Int), 499999999999⟩, ⟨(1711955896259 : Int), 199999999999⟩⟩, ⟨⟨(1546083412763 : Int), 249999999999⟩, ⟨(10406424305651 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell9.leafB ⟨31, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1711
namespace L1713
def p : Pmain where
  lo := CT755Cell9.leafLo ⟨33, by decide⟩
  hi := CT755Cell9.leafHi ⟨33, by decide⟩
  cq := ![⟨(152324311 : Int), 24999999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(152418879 : Int), 12799999⟩]
  wq := ![⟨(6435689 : Int), 24999999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(3660001 : Int), 12799999⟩]
  sq := ![(⟨⟨(3760511576093 : Int), 31249999999⟩, ⟨(120336370434977 : Int), 999999999999⟩⟩, ⟨⟨(99600769703499 : Int), 999999999999⟩, ⟨(862440459299 : Int), 6249999999⟩⟩), (⟨⟨(14997081807129 : Int), 124999999999⟩, ⟨(119976654457033 : Int), 999999999999⟩⟩, ⟨⟨(98771954540309 : Int), 999999999999⟩, ⟨(27591952613537 : Int), 199999999999⟩⟩), (⟨⟨(50509516532639 : Int), 499999999999⟩, ⟨(101019033065279 : Int), 999999999999⟩⟩, ⟨⟨(40833938027673 : Int), 499999999999⟩, ⟨(58608975642593 : Int), 499999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩),
    (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(125464844799 : Int), 12499999999⟩, ⟨(10037187583921 : Int), 999999999999⟩⟩, ⟨⟨(500143166799 : Int), 62499999999⟩, ⟨(11724061294701 : Int), 999999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2461016050333 : Int), 999999999999⟩, ⟨(1230508025167 : Int), 499999999999⟩⟩, ⟨⟨(2400583262459 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(2455866656559 : Int), 199999999999⟩, ⟨(3069833320699 : Int), 249999999999⟩⟩, ⟨⟨(11249122470321 : Int), 999999999999⟩, ⟨(2645912284167 : Int), 199999999999⟩⟩),
    (⟨⟨(2468394709117 : Int), 999999999999⟩, ⟨(1234197354559 : Int), 499999999999⟩⟩, ⟨⟨(75490226499 : Int), 31249999999⟩, ⟨(2520000000001 : Int), 999999999999⟩⟩), (⟨⟨(518037160829 : Int), 249999999999⟩, ⟨(2072148643317 : Int), 999999999999⟩⟩, ⟨⟨(1999999999999 : Int), 999999999999⟩, ⟨(2141868343293 : Int), 999999999999⟩⟩), (⟨⟨(4279889740647 : Int), 499999999999⟩, ⟨(1711955896259 : Int), 199999999999⟩⟩, ⟨⟨(1546083412763 : Int), 249999999999⟩, ⟨(10406424305651 : Int), 999999999999⟩⟩)]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell9.leafB ⟨33, by decide⟩).mem x) :
    0 < Fmain.Fcert x :=
  p2_leaf_target_pos_main (certmain p) ctxC leafCheck leafShape x hx
end L1713
end

end P2LmainB23
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
