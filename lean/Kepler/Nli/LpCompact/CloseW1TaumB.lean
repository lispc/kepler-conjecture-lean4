/-
Wave W1 Taum Closure Part B: `6944699408_a_reduced`, `4240815464_a_reduced`, `3862621143_front`, `8082208587`.
-/
import Kepler.Nli.LpCompact.CloseW1TaumBase
import Kepler.Nli.LpCompact.W1.Cert_nliLp_6944699408_a_reduced_s1_clean_y4
import Kepler.Nli.LpCompact.W1.Cert_nliLp_6944699408_a_reduced_s2_clean_y6
import Kepler.Nli.LpCompact.W1.Cert_nliLp_6944699408_a_reduced_s3_clean_y5
import Kepler.Nli.LpCompact.W1.Cert_nliLp_6944699408_a_reduced_s4_dirty_y1
import Kepler.Nli.LpCompact.W1.Cert_nliLp_6944699408_a_reduced_s5_dirty_y3
import Kepler.Nli.LpCompact.W1.Cert_nliLp_6944699408_a_reduced_s6_dirty_y2
import Kepler.Nli.LpCompact.W1.Cert_nliLp_6944699408_a_reduced_s7_euler_0d
import Kepler.Nli.LpCompact.W1.Cert_nliLp_4240815464_a_reduced_s1_clean_y4
import Kepler.Nli.LpCompact.W1.Cert_nliLp_4240815464_a_reduced_s2_clean_y6
import Kepler.Nli.LpCompact.W1.Cert_nliLp_4240815464_a_reduced_s3_clean_y5
import Kepler.Nli.LpCompact.W1.Cert_nliLp_4240815464_a_reduced_s4_dirty_y1
import Kepler.Nli.LpCompact.W1.Cert_nliLp_4240815464_a_reduced_s5_dirty_y3
import Kepler.Nli.LpCompact.W1.Cert_nliLp_4240815464_a_reduced_s6_dirty_y2
import Kepler.Nli.LpCompact.W1.Cert_nliLp_4240815464_a_reduced_s7_euler_0d
import Kepler.Nli.LpCompact.W1.Cert_nliLp_3862621143_front_s1_clean_y5
import Kepler.Nli.LpCompact.W1.Cert_nliLp_3862621143_front_s2_clean_y4
import Kepler.Nli.LpCompact.W1.Cert_nliLp_3862621143_front_s3_dirty_y2
import Kepler.Nli.LpCompact.W1.Cert_nliLp_3862621143_front_s4_dirty_y1
import Kepler.Nli.LpCompact.W1.Cert_nliLp_3862621143_front_s5_euler_0d
import Kepler.Nli.LpCompact.W1.Cert_nliLp_8082208587_s1_clean_y4
import Kepler.Nli.LpCompact.W1.Cert_nliLp_8082208587_s2_clean_y5
import Kepler.Nli.LpCompact.W1.Cert_nliLp_8082208587_s3_dirty_y2
import Kepler.Nli.LpCompact.W1.Cert_nliLp_8082208587_s4_euler_1d

namespace Kepler.Nli.LpCompact.CloseW1

open OxI
open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Assembly (lpIneqStatement_051 lpIneqStatement_117 lpIneqStatement_059
  lpIneqStatement_116 lpIneqStatement_107 lpIneqStatement_097 lpIneqStatement_069)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ vec6 deltaXY)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open Kepler.Nli.LpCompact.W1
open Filter
open scoped BigOperators Topology

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-! ## 4. Shared 7-Stage Pipeline (`6944699408_a_reduced` & `4240815464_a_reduced`) -/

private theorem taum_7stage_y5s8 {aDih c0 : QR} {aR cR : ℝ}
    (haR : (qrToQ aDih : ℝ) = aR) (hcR : (qrToQ c0 : ℝ) = cR) {t1 t2 t3 t4 t5 t6 t7 : LpTreeL2Plus}
    (h1 : CheckLpTreeOK [mkCleanDerivAdapter 0 false aDih] none [] box_nliLp_6944699408_a_reduced_s1_clean_y4 t1)
    (h2 : CheckLpTreeOK [mkCleanDerivAdapter 2 false aDih] none [] box_nliLp_6944699408_a_reduced_s2_clean_y6 t2)
    (h3 : CheckLpTreeOK [mkCleanDerivAdapter 1 true aDih] none [] box_nliLp_6944699408_a_reduced_s3_clean_y5 t3)
    (h4 : CheckLpTreeOK [mkDirtyDerivAdapter 0 false aDih] none [] box_nliLp_6944699408_a_reduced_s4_dirty_y1 t4)
    (ht4 : treeTagsOk (fun s => decide (s = 0 ∨ s = 1)) t4 = true)
    (h5 : CheckLpTreeOK [mkDirtyDerivAdapter 2 false aDih] none [] box_nliLp_6944699408_a_reduced_s5_dirty_y3 t5)
    (ht5 : treeTagsOk (fun s => decide (s = 0 ∨ s = 1)) t5 = true)
    (h6 : CheckLpTreeOK [mkDirtyDerivAdapter 1 true aDih] none [] box_nliLp_6944699408_a_reduced_s6_dirty_y2 t6)
    (ht6 : treeTagsOk (fun s => decide (s = 0)) t6 = true)
    (h7 : CheckLpTreeOK [mkEulerTaumAdapter aDih c0 (vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩)] none []
      box_nliLp_6944699408_a_reduced_s7_euler_0d t7)
    (ht7 : treeTagsOk (fun s => decide (s = 25)) t7 = true)
    {y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (hy5 : 63 / 25 ≤ y5 ∧ y5 ≤ sqrt8) (hy6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < taumCombo aR y1 y2 y3 y4 y5 y6 + cR := by
  have hy5' : 63 / 25 ≤ y5 ∧ y5 ≤ 2828427124747 / 1000000000000 := ⟨hy5.1, le_trans hy5.2 sqrt8_le_hi⟩
  have hy5_23 : 2 ≤ y5 ∧ y5 ≤ 3 := ⟨by linarith [hy5'.1], by linarith [hy5'.2]⟩
  have hs8_mem : 1414213562373 / 500000000000 ≤ sqrt8 ∧ sqrt8 ≤ 2828427124747 / 1000000000000 := ⟨lo5_le_sqrt8, sqrt8_le_hi⟩
  have hs8_23 : 2 ≤ sqrt8 ∧ sqrt8 ≤ 3 := ⟨by linarith [lo5_le_sqrt8], by linarith [sqrt8_le_hi]⟩
  have hs1 : taumCombo aR y1 y2 y3 2 y5 y6 ≤ taumCombo aR y1 y2 y3 y4 y5 y6 :=
    tc_mono_y4 aR y1 y2 y3 2 y4 y5 y6 (by linarith) (by linarith) (by linarith) (by norm_num) hy4.1
      (fun q hq => deltaY_pos_y5_wide hy1 hy2 hy3 ⟨hq.1, le_trans hq.2 hy4.2⟩ hy5_23 hy6)
      (fun q hq => upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1]) (by linarith [hq.2, hy4.2, hy2.1, hy3.1]) (by linarith [hq.1, hy2.1, hy3.2]) (by linarith [hq.1, hy2.2, hy3.1]))
      (fun q hq => by
        have hp := cleanDeriv_pos_of_treeOK 0 false aDih none _ [] _ (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_6944699408_a_reduced_s1_clean_y4, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi; norm_num at hi; dsimp only; simp only [fin6_val]; linarith [hi.1])) h1 (vec6 y1 y2 y3 q y5 y6) (fun i => by fin_cases i <;> (dsimp [box_nliLp_6944699408_a_reduced_s1_clean_y4, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, hy2.1, hy2.2, hy3.1, hy3.2, hq.1, hq.2, hy4.2, hy5'.1, hy5'.2, hy6.1, hy6.2])) (fun _ h => by cases h) trivial
        simp only [cleanDerivTarget, Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, vec6, haR] at hp; exact hp)
  have hs2 : taumCombo aR y1 y2 y3 2 y5 2 ≤ taumCombo aR y1 y2 y3 2 y5 y6 :=
    tc_mono_y6 aR y1 y2 y3 2 y5 2 y6 (by linarith) (by linarith) (by linarith) (by norm_num) hy6.1
      (fun q hq => deltaY_pos_y5_wide hy1 hy2 hy3 (by norm_num) hy5_23 ⟨hq.1, le_trans hq.2 hy6.2⟩)
      (fun q hq => upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1]) (by linarith [hq.2, hy6.2, hy1.1, hy2.1]) (by linarith [hq.1, hy1.1, hy2.2]) (by linarith [hq.1, hy1.2, hy2.1]))
      (fun q hq => by
        have hp := cleanDeriv_pos_of_treeOK 2 false aDih none _ [] _ (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_6944699408_a_reduced_s2_clean_y6, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi; norm_num at hi; dsimp only; simp only [fin6_val]; linarith [hi.1])) h2 (vec6 y1 y2 y3 2 y5 q) (fun i => by fin_cases i <;> (dsimp [box_nliLp_6944699408_a_reduced_s2_clean_y6, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, hy2.1, hy2.2, hy3.1, hy3.2, hy5'.1, hy5'.2, hq.1, hq.2, hy6.2])) (fun _ h => by cases h) trivial
        simp only [cleanDerivTarget, Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, vec6, haR] at hp; exact hp)
  have hs3 : taumCombo aR y1 y2 y3 2 sqrt8 2 ≤ taumCombo aR y1 y2 y3 2 y5 2 :=
    tc_anti_y5 aR y1 y2 y3 2 y5 sqrt8 2 (by linarith) (by linarith) (by linarith) (by linarith [hy5.1]) hy5.2
      (fun q hq => deltaY_pos_y5_wide hy1 hy2 hy3 (by norm_num) ⟨by linarith [hy5.1, hq.1], by linarith [hq.2, sqrt8_le_hi]⟩ (by norm_num))
      (fun q hq => upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1, hy5.1]) (by linarith [hq.2, sqrt8_le_hi, hy1.1, hy3.1]) (by linarith [hq.1, hy5.1, hy1.1, hy3.2]) (by linarith [hq.1, hy5.1, hy1.2, hy3.1]))
      (fun q hq => by
        have hp := cleanDeriv_pos_of_treeOK 1 true aDih none _ [] _ (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_6944699408_a_reduced_s3_clean_y5, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi; norm_num at hi; dsimp only; simp only [fin6_val]; linarith [hi.1])) h3 (vec6 y1 y2 y3 2 q 2) (fun i => by fin_cases i <;> (dsimp [box_nliLp_6944699408_a_reduced_s3_clean_y5, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, hy2.1, hy2.2, hy3.1, hy3.2, hy5.1, hq.1, hq.2, sqrt8_le_hi])) (fun _ h => by cases h) trivial
        simp only [cleanDerivTarget, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, vec6, haR] at hp; linarith)
  have hs4 : taumCombo aR 2 y2 y3 2 sqrt8 2 ≤ taumCombo aR y1 y2 y3 2 sqrt8 2 := by
    have hcnd : LpDeltaTagCond box_nliLp_6944699408_a_reduced_s4_dirty_y1 (fun k => k = 0) (fun _ => False) :=
      ⟨fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_6944699408_a_reduced_s4_dirty_y1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi; norm_num at hi; dsimp only; simp only [fin6_val]; linarith [hi.1]),
       fun x hx => by have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5; dsimp [box_nliLp_6944699408_a_reduced_s4_dirty_y1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'; exact deltaY_pos_y5_wide h0 h1' h2' ⟨by linarith [h3'.1], by linarith [h3'.2]⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'.1], by linarith [h5'.2]⟩,
       fun k hk x hx => by
         subst hk; have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5
         dsimp [box_nliLp_6944699408_a_reduced_s4_dirty_y1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'
         dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; refine t_lt_one_of_d4_pos (by first | linarith [b0.1] | linarith [h0.1] | linarith [h1'.1] | linarith [h2'.1] | linarith [h0] | linarith [h1'] | linarith [h2']) (deltaY_pos_y5_wide h0 h1' h2' ⟨by linarith [h3'.1], by linarith [h3'.2]⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'.1], by linarith [h5'.2]⟩) ?_
         exact deltaX4_gt_of_corners (S := 10000) (by norm_num) (cI := 0) (a1 := 40000) (b1 := 63504) (a2 := 40000) (b2 := 63504) (a3 := 40000) (b3 := 63504) (a4 := 40000) (b4 := 40000) (a5 := 79999) (b5 := 80001) (a6 := 40000) (b6 := 40000) (by norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [h0.1, h0.2]) (by push_cast; constructor <;> nlinarith [h1'.1, h1'.2]) (by push_cast; constructor <;> nlinarith [h2'.1, h2'.2]) (by push_cast; constructor <;> nlinarith [h3'.1, h3'.2]) (by push_cast; constructor <;> nlinarith [h4'.1, h4'.2]) (by push_cast; constructor <;> nlinarith [h5'.1, h5'.2]),
       fun _ h => False.elim h⟩
    have hev := dirtyDeriv_pos_of_treeL2Plus_tagged 0 false aDih _ (fun k => k = 0) (fun _ => False) none _ [] _ hcnd
      (fun t ht => by simp only [decide_eq_true_eq] at ht; rcases ht with rfl | rfl <;> decide) ht4 h4
    refine tc_mono_y1 aR 2 y1 y2 y3 2 sqrt8 2 (by norm_num) (by linarith) (by linarith) hy1.1
      (fun q hq => deltaY_pos_y5_wide ⟨hq.1, le_trans hq.2 hy1.2⟩ hy2 hy3 (by norm_num) hs8_23 (by norm_num))
      (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by linarith) (by norm_num) (by linarith [hq.1, hy2.1]) (by linarith [hq.2, hy1.2, hy2.1]) (by linarith [hq.1, hy2.2]))
      (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by linarith) (by linarith [lo5_le_sqrt8]) (by linarith [hq.1, hy3.1, sqrt8_le_hi]) (by linarith [hq.2, hy1.2, hy3.1, lo5_le_sqrt8]) (by linarith [hq.1, hy3.2, lo5_le_sqrt8]))
      (fun q hq => by
        have hp := hev (vec6 q y2 y3 2 sqrt8 2) (fun i => by fin_cases i <;> (dsimp [box_nliLp_6944699408_a_reduced_s4_dirty_y1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hq.1, hq.2, hy1.2, hy2.1, hy2.2, hy3.1, hy3.2, hs8_mem.1, hs8_mem.2])) (fun _ h => by cases h) trivial
        simp only [dirtyDerivTarget, Bool.false_eq_true, ↓reduceIte, vec6, haR] at hp; exact hp)
  have hs5 : taumCombo aR 2 y2 2 2 sqrt8 2 ≤ taumCombo aR 2 y2 y3 2 sqrt8 2 := by
    have hcnd : LpDeltaTagCond box_nliLp_6944699408_a_reduced_s5_dirty_y3 (fun k => k = 2) (fun _ => False) :=
      ⟨fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_6944699408_a_reduced_s5_dirty_y3, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi; norm_num at hi; dsimp only; simp only [fin6_val]; linarith [hi.1]),
       fun x hx => by have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5; dsimp [box_nliLp_6944699408_a_reduced_s5_dirty_y3, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'; exact deltaY_pos_y5_wide ⟨by linarith [h0.1], by linarith [h0.2]⟩ h1' h2' ⟨by linarith [h3'.1], by linarith [h3'.2]⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'.1], by linarith [h5'.2]⟩,
       fun k hk x hx => by
         subst hk; have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5
         dsimp [box_nliLp_6944699408_a_reduced_s5_dirty_y3, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'
         dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; refine t_lt_one_of_d4_pos (by first | linarith [b0.1] | linarith [h0.1] | linarith [h1'.1] | linarith [h2'.1] | linarith [h0] | linarith [h1'] | linarith [h2']) (deltaY_pos_y5_wide ⟨by linarith [h0.1], by linarith [h0.2]⟩ h1' h2' ⟨by linarith [h3'.1], by linarith [h3'.2]⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'.1], by linarith [h5'.2]⟩) ?_
         exact deltaX4_gt_of_corners (S := 10000) (by norm_num) (cI := 0) (a1 := 40000) (b1 := 63504) (a2 := 40000) (b2 := 40000) (a3 := 40000) (b3 := 63504) (a4 := 40000) (b4 := 40000) (a5 := 40000) (b5 := 40000) (a6 := 79999) (b6 := 80001) (by norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [h2'.1, h2'.2]) (by push_cast; constructor <;> nlinarith [h0.1, h0.2]) (by push_cast; constructor <;> nlinarith [h1'.1, h1'.2]) (by push_cast; constructor <;> nlinarith [h5'.1, h5'.2]) (by push_cast; constructor <;> nlinarith [h3'.1, h3'.2]) (by push_cast; constructor <;> nlinarith [h4'.1, h4'.2]),
       fun _ h => False.elim h⟩
    have hev := dirtyDeriv_pos_of_treeL2Plus_tagged 2 false aDih _ (fun k => k = 2) (fun _ => False) none _ [] _ hcnd
      (fun t ht => by simp only [decide_eq_true_eq] at ht; rcases ht with rfl | rfl <;> decide) ht5 h5
    refine tc_mono_y3 aR 2 y2 2 y3 2 sqrt8 2 (by norm_num) (by linarith) (by norm_num) hy3.1
      (fun q hq => deltaY_pos_y5_wide (by norm_num) hy2 ⟨hq.1, le_trans hq.2 hy3.2⟩ (by norm_num) hs8_23 (by norm_num))
      (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by norm_num) (by linarith [lo5_le_sqrt8]) (by linarith [hq.1, sqrt8_le_hi]) (by linarith [hq.2, hy3.2, lo5_le_sqrt8]) (by linarith [hq.1, lo5_le_sqrt8]))
      (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by linarith) (by norm_num) (by linarith [hq.1, hy2.1]) (by linarith [hq.2, hy3.2, hy2.1]) (by linarith [hq.1, hy2.2]))
      (fun q hq => by
        have hp := hev (vec6 2 y2 q 2 sqrt8 2) (fun i => by fin_cases i <;> (dsimp [box_nliLp_6944699408_a_reduced_s5_dirty_y3, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hq.1, hq.2, hy3.2, hy2.1, hy2.2, hs8_mem.1, hs8_mem.2])) (fun _ h => by cases h) trivial
        simp only [dirtyDerivTarget, Bool.false_eq_true, ↓reduceIte, vec6, haR] at hp; exact hp)
  have hs6 : taumCombo aR 2 (63 / 25) 2 2 sqrt8 2 ≤ taumCombo aR 2 y2 2 2 sqrt8 2 := by
    have hcnd : LpDeltaTagCond box_nliLp_6944699408_a_reduced_s6_dirty_y2 (fun _ => False) (fun _ => False) :=
      ⟨fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_6944699408_a_reduced_s6_dirty_y2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi; norm_num at hi; dsimp only; simp only [fin6_val]; linarith [hi.1]),
       fun x hx => by have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5; dsimp [box_nliLp_6944699408_a_reduced_s6_dirty_y2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'; exact deltaY_pos_y5_wide ⟨by linarith [h0.1], by linarith [h0.2]⟩ h1' ⟨by linarith [h2'.1], by linarith [h2'.2]⟩ ⟨by linarith [h3'.1], by linarith [h3'.2]⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'.1], by linarith [h5'.2]⟩,
       fun _ h => False.elim h, fun _ h => False.elim h⟩
    have hev := dirtyDeriv_pos_of_treeL2Plus_tagged 1 true aDih _ (fun _ => False) (fun _ => False) none _ [] _ hcnd
      (fun t ht => by simp only [decide_eq_true_eq] at ht; subst ht; decide) ht6 h6
    refine tc_anti_y2 aR 2 y2 (63 / 25) 2 2 sqrt8 2 (by norm_num) (by linarith [hy2.1]) (by norm_num) hy2.2
      (fun q hq => deltaY_pos_y5_wide (by norm_num) ⟨le_trans hy2.1 hq.1, hq.2⟩ (by norm_num) (by norm_num) hs8_23 (by norm_num))
      (fun q hq => upsX_pos_tri (by linarith [hq.1, hy2.1]) (by norm_num) (by norm_num) (by linarith [hq.1, hy2.1]) (by linarith [hq.2]) (by linarith [hq.1, hy2.1]))
      (fun q hq => upsX_pos_tri (by linarith [hq.1, hy2.1]) (by norm_num) (by norm_num) (by linarith [hq.1, hy2.1]) (by linarith [hq.2]) (by linarith [hq.1, hy2.1]))
      (fun q hq => by
        have hp := hev (vec6 2 q 2 2 sqrt8 2) (fun i => by fin_cases i <;> (dsimp [box_nliLp_6944699408_a_reduced_s6_dirty_y2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hq.1, hq.2, hy2.1, hs8_mem.1, hs8_mem.2])) (fun _ h => by cases h) trivial
        simp only [dirtyDerivTarget, ↓reduceIte, vec6, haR] at hp; norm_num at hp; linarith)
  have hs7 : 0 < taumCombo aR 2 (63 / 25) 2 2 sqrt8 2 + cR := by
    have hmem : ∀ x, (tBox box_nliLp_6944699408_a_reduced_s7_euler_0d).mem x →
        x 0 = 2 ∧ x 1 = 63 / 25 ∧ x 2 = 2 ∧ x 3 = 2 ∧ (1414213562373 / 500000000000 ≤ x 4 ∧ x 4 ≤ 2828427124747 / 1000000000000) ∧ x 5 = 2 := fun x hx => by
      have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5
      dsimp [box_nliLp_6944699408_a_reduced_s7_euler_0d, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'
      exact ⟨by linarith [h0.1, h0.2], by linarith [h1'.1, h1'.2], by linarith [h2'.1, h2'.2], by linarith [h3'.1, h3'.2], h4', by linarith [h5'.1, h5'.2]⟩
    have hcnd : LpDeltaTagCond box_nliLp_6944699408_a_reduced_s7_euler_0d (fun k => k = 0 ∨ k = 2) (fun k => k = 1) :=
      ⟨fun x hx i => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; fin_cases i <;> (dsimp only; simp only [fin6_val]; first | linarith [h0] | linarith [h1'] | linarith [h2'] | linarith [h3'] | linarith [h4'.1] | linarith [h5']),
       fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; exact deltaY_pos_y5_wide ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'], by linarith [h3']⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'], by linarith [h5']⟩,
       fun k hk x hx => by
         have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx
         have hD : 0 < deltaXY x := deltaY_pos_y5_wide ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'], by linarith [h3']⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'], by linarith [h5']⟩
         rcases hk with rfl | rfl
         · dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; exact t_lt_one_of_d4_pos (by linarith [h0]) hD (deltaX4_gt_of_corners (S := 10000) (by norm_num) (cI := 0) (a1 := 40000) (b1 := 40000) (a2 := 63504) (b2 := 63504) (a3 := 40000) (b3 := 40000) (a4 := 40000) (b4 := 40000) (a5 := 79999) (b5 := 80001) (a6 := 40000) (b6 := 40000) (by norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [h0]) (by push_cast; constructor <;> nlinarith [h1']) (by push_cast; constructor <;> nlinarith [h2']) (by push_cast; constructor <;> nlinarith [h3']) (by push_cast; constructor <;> nlinarith [h4'.1, h4'.2]) (by push_cast; constructor <;> nlinarith [h5']))
         · dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; exact t_lt_one_of_d4_pos (by linarith [h2']) hD (deltaX4_gt_of_corners (S := 10000) (by norm_num) (cI := 0) (a1 := 40000) (b1 := 40000) (a2 := 40000) (b2 := 40000) (a3 := 63504) (b3 := 63504) (a4 := 40000) (b4 := 40000) (a5 := 40000) (b5 := 40000) (a6 := 79999) (b6 := 80001) (by norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [h2']) (by push_cast; constructor <;> nlinarith [h0]) (by push_cast; constructor <;> nlinarith [h1']) (by push_cast; constructor <;> nlinarith [h5']) (by push_cast; constructor <;> nlinarith [h3']) (by push_cast; constructor <;> nlinarith [h4'.1, h4'.2])),
       fun k hk x hx => by
         subst hk; have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx
         dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; refine neg_one_lt_t_of_d4_neg (by linarith [h1']) (deltaY_pos_y5_wide ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'], by linarith [h3']⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'], by linarith [h5']⟩) ?_
         exact deltaX4_lt_of_corners (S := 10000) (by norm_num) (cI := 0) (m := 63504) (a1 := 63504) (b1 := 63504) (a2 := 40000) (b2 := 40000) (a3 := 40000) (b3 := 40000) (a4 := 79999) (b4 := 80001) (a5 := 40000) (b5 := 40000) (a6 := 40000) (b6 := 40000) (by norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [h1']) (by push_cast; constructor <;> nlinarith [h2']) (by push_cast; constructor <;> nlinarith [h0]) (by push_cast; constructor <;> nlinarith [h4'.1, h4'.2]) (by push_cast; constructor <;> nlinarith [h5']) (by push_cast; constructor <;> nlinarith [h3'])⟩
    have hp := eulerTaum_pos_of_treeL2Plus_tagged aDih c0 (vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩)
      (fun s => decide (s = 25)) (fun k => k = 0 ∨ k = 2) (fun k => k = 1) none _ [] _ hcnd
      (fun s hs => by simp only [decide_eq_true_eq] at hs; subst hs; decide)
      (fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; exact (eulerAux_y5_wide ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'], by linarith [h3']⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'], by linarith [h5']⟩).1)
      (fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; exact (eulerAux_y5_wide ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'], by linarith [h3']⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'], by linarith [h5']⟩).2.1)
      (fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; exact (eulerAux_y5_wide ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'], by linarith [h3']⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'], by linarith [h5']⟩).2.2.1)
      (fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; exact (eulerAux_y5_wide ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'], by linarith [h3']⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'], by linarith [h5']⟩).2.2.2)
      ht7 h7 (vec6 2 (63 / 25) 2 2 sqrt8 2)
      (fun i => by fin_cases i <;> (dsimp [box_nliLp_6944699408_a_reduced_s7_euler_0d, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> exact hs8_mem)) (fun _ h => by cases h) trivial
    simp only [eulerTaumTarget, Fin.sum_univ_six, vec6] at hp; rw [haR, hcR] at hp; dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp; norm_num at hp; unfold taumCombo; linarith
  linarith

private theorem tags_6944_s4 : treeTagsOk (fun s => decide (s = 0 ∨ s = 1)) tree_nliLp_6944699408_a_reduced_s4_dirty_y1 = true := by decide +kernel
private theorem tags_6944_s5 : treeTagsOk (fun s => decide (s = 0 ∨ s = 1)) tree_nliLp_6944699408_a_reduced_s5_dirty_y3 = true := by decide +kernel
private theorem tags_6944_s6 : treeTagsOk (fun s => decide (s = 0)) tree_nliLp_6944699408_a_reduced_s6_dirty_y2 = true := by decide +kernel
private theorem tags_6944_s7 : treeTagsOk (fun s => decide (s = 25)) tree_nliLp_6944699408_a_reduced_s7_euler_0d = true := by decide +kernel

theorem lpW1_6944699408_a_reduced : lpIneqStatement_116 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hh0 : (2 : ℝ) * h0 = 63 / 25 := by unfold h0; norm_num
  have hf1 : (0.972 : ℝ) = 243 / 250 := (by norm_num); have hf2 : (1.707 : ℝ) / (2 : ℝ) = 1707 / 2000 := by norm_num
  simp only [hh0, hf1, hf2] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have h := taum_7stage_y5s8 (aDih := ⟨243, 249⟩) (c0 := ⟨-1707, 1999⟩) (aR := 243 / 250) (cR := -(1707 / 2000))
    (by dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
    (by dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
    (lpCert cert_nliLp_6944699408_a_reduced_s1_clean_y4) (lpCert cert_nliLp_6944699408_a_reduced_s2_clean_y6)
    (lpCert cert_nliLp_6944699408_a_reduced_s3_clean_y5) (lpCert cert_nliLp_6944699408_a_reduced_s4_dirty_y1) tags_6944_s4
    (lpCert cert_nliLp_6944699408_a_reduced_s5_dirty_y3) tags_6944_s5 (lpCert cert_nliLp_6944699408_a_reduced_s6_dirty_y2) tags_6944_s6
    (lpCert cert_nliLp_6944699408_a_reduced_s7_euler_0d) tags_6944_s7 hy1 hy2 hy3 hy4 hy5 hy6
  unfold taumCombo at h; linarith

private theorem tags_4240_s4 : treeTagsOk (fun s => decide (s = 0 ∨ s = 1)) tree_nliLp_4240815464_a_reduced_s4_dirty_y1 = true := by decide +kernel
private theorem tags_4240_s5 : treeTagsOk (fun s => decide (s = 0 ∨ s = 1)) tree_nliLp_4240815464_a_reduced_s5_dirty_y3 = true := by decide +kernel
private theorem tags_4240_s6 : treeTagsOk (fun s => decide (s = 0)) tree_nliLp_4240815464_a_reduced_s6_dirty_y2 = true := by decide +kernel
private theorem tags_4240_s7 : treeTagsOk (fun s => decide (s = 25)) tree_nliLp_4240815464_a_reduced_s7_euler_0d = true := by decide +kernel

theorem lpW1_4240815464_a_reduced : lpIneqStatement_107 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hh0 : (2 : ℝ) * h0 = 63 / 25 := by unfold h0; norm_num
  have hf1 : (0.7573 : ℝ) = 7573 / 10000 := (by norm_num); have hf2 : (1.433 : ℝ) / (2 : ℝ) = 1433 / 2000 := by norm_num
  simp only [hh0, hf1, hf2] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have h := taum_7stage_y5s8 (aDih := ⟨7573, 9999⟩) (c0 := ⟨-1433, 1999⟩) (aR := 7573 / 10000) (cR := -(1433 / 2000))
    (by dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
    (by dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
    (lpCert cert_nliLp_4240815464_a_reduced_s1_clean_y4) (lpCert cert_nliLp_4240815464_a_reduced_s2_clean_y6)
    (lpCert cert_nliLp_4240815464_a_reduced_s3_clean_y5) (lpCert cert_nliLp_4240815464_a_reduced_s4_dirty_y1) tags_4240_s4
    (lpCert cert_nliLp_4240815464_a_reduced_s5_dirty_y3) tags_4240_s5 (lpCert cert_nliLp_4240815464_a_reduced_s6_dirty_y2) tags_4240_s6
    (lpCert cert_nliLp_4240815464_a_reduced_s7_euler_0d) tags_4240_s7 hy1 hy2 hy3 hy4 hy5 hy6
  unfold taumCombo at h; linarith

/-! ## 5. `nliLp_3862621143_front` (`lpIneqStatement_097`) -/

private theorem tags_3862f_s3 : treeTagsOk (fun s => decide (s = 0 ∨ s = 1)) tree_nliLp_3862621143_front_s3_dirty_y2 = true := by decide +kernel
private theorem tags_3862f_s4 : treeTagsOk (fun s => decide (s = 0 ∨ s = 2)) tree_nliLp_3862621143_front_s4_dirty_y1 = true := by decide +kernel
private theorem tags_3862f_s5 : treeTagsOk (fun s => decide (s = 22)) tree_nliLp_3862621143_front_s5_euler_0d = true := by decide +kernel

theorem lpW1_3862621143_front : lpIneqStatement_097 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hh0 : (2 : ℝ) * h0 = 63 / 25 := by unfold h0; norm_num
  have htd : tameTableD 2 1 = 103 / 1000 := by norm_num [tameTableD]
  have hf1 : (2.9 : ℝ) = 29 / 10 := (by norm_num); have hf2 : (0.453 : ℝ) = 453 / 1000 := (by norm_num); have hf3 : (0.777 : ℝ) = 777 / 1000 := by norm_num
  simp only [hh0, hf1, htd, hf2, hf3] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  set a : ℝ := -(453 / 1000)
  have hy4_23 : 2 ≤ y4 ∧ y4 ≤ 3 := ⟨by linarith [hy4.1], by linarith [hy4.2]⟩
  have hclean5 : ∀ a1 a2 a3 a5 a6 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (2 ≤ a5 ∧ a5 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) → taumCombo a a1 a2 a3 y4 2 a6 ≤ taumCombo a a1 a2 a3 y4 a5 a6 := fun a1 a2 a3 a5 a6 b1 b2 b3 b5 b6 =>
    tc_mono_y5 a a1 a2 a3 y4 2 a5 a6 (by linarith) (by linarith) (by linarith) (by norm_num) b5.1
      (fun q hq => deltaY_pos_252_30_4 b1 b2 b3 hy4_23 ⟨hq.1, le_trans hq.2 b5.2⟩ b6)
      (fun q hq => upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1]) (by linarith [hq.2, b5.2, b1.1, b3.1]) (by linarith [hq.1, b1.1, b3.2]) (by linarith [hq.1, b1.2, b3.1]))
      (fun q hq => by
        have hp := cleanDeriv_pos_of_treeOK 1 false ⟨-453, 999⟩ none _ [] _ (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_3862621143_front_s1_clean_y5, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi; norm_num at hi; dsimp only; simp only [fin6_val]; linarith [hi.1])) (lpCert cert_nliLp_3862621143_front_s1_clean_y5)
          (vec6 a1 a2 a3 y4 q a6) (fun i => by fin_cases i <;> (dsimp [box_nliLp_3862621143_front_s1_clean_y5, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, hy4.1, hy4.2, hq.1, hq.2, b5.2, b6.1, b6.2])) (fun _ h => by cases h) trivial
        simp only [cleanDerivTarget, Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp; norm_num at hp; exact hp)
  have hs1a := hclean5 y1 y2 y3 y5 y6 hy1 hy2 hy3 hy5 hy6
  have hs1b : taumCombo a y1 y2 y3 y4 2 2 ≤ taumCombo a y1 y2 y3 y4 2 y6 := by
    unfold taumCombo; rw [taumCombo_wing a y1 y2 y3 y4 2 2, taumCombo_wing a y1 y2 y3 y4 2 y6]; exact hclean5 y1 y3 y2 y6 2 hy1 hy3 hy2 hy6 (by norm_num)
  have hs2 : taumCombo a y1 y2 y3 (29 / 10) 2 2 ≤ taumCombo a y1 y2 y3 y4 2 2 := by
    have hm : ∀ a2 a3, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → a2 ≤ a3 → taumCombo a y1 a2 a3 (29 / 10) 2 2 ≤ taumCombo a y1 a2 a3 y4 2 2 := fun a2 a3 b2 b3 h23 =>
      tc_anti_y4 a y1 a2 a3 y4 (29 / 10) 2 2 (by linarith) (by linarith) (by linarith) (by linarith [hy4.1]) hy4.2
        (fun q hq => deltaY_pos_252_30_4 hy1 b2 b3 ⟨by linarith [hq.1, hy4.1], by linarith [hq.2]⟩ (by norm_num) (by norm_num))
        (fun q hq => upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1, hy4.1]) (by linarith [hq.2, b2.1, b3.1]) (by linarith [hq.1, hy4.1, b2.1, b3.2]) (by linarith [hq.1, hy4.1, b2.2, b3.1]))
        (fun q hq => by
          have hp := cleanDeriv_pos_of_treeOK 0 true ⟨-453, 999⟩ none _ [(1, 2)] _ (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_3862621143_front_s2_clean_y4, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi; norm_num at hi; dsimp only; simp only [fin6_val]; linarith [hi.1])) (lpCert cert_nliLp_3862621143_front_s2_clean_y4)
            (vec6 y1 a2 a3 q 2 2) (fun i => by fin_cases i <;> (dsimp [box_nliLp_3862621143_front_s2_clean_y4, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, b2.1, b2.2, b3.1, b3.2, hy4.1, hq.1, hq.2])) (fun p hp => by simp at hp; subst hp; exact h23) trivial
          simp only [cleanDerivTarget, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp; norm_num at hp; linarith)
    by_cases h23 : y2 ≤ y3
    · exact hm y2 y3 hy2 hy3 h23
    · unfold taumCombo; rw [taumCombo_wing a y1 y2 y3 (29 / 10) 2 2, taumCombo_wing a y1 y2 y3 y4 2 2]; exact hm y3 y2 hy3 hy2 (le_of_not_ge h23)
  have hs3 : taumCombo a y1 2 2 (29 / 10) 2 2 ≤ taumCombo a y1 y2 y3 (29 / 10) 2 2 := by
    have hcnd : LpDeltaTagCond box_nliLp_3862621143_front_s3_dirty_y2 (fun k => k = 1) (fun _ => False) :=
      ⟨fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_3862621143_front_s3_dirty_y2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi; norm_num at hi; dsimp only; simp only [fin6_val]; linarith [hi.1]),
       fun x hx => by have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5; dsimp [box_nliLp_3862621143_front_s3_dirty_y2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'; exact deltaY_pos_252_30_4 h0 h1' h2' ⟨by linarith [h3'.1], by linarith [h3'.2]⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'.1], by linarith [h5'.2]⟩,
       fun k hk x hx => by
         subst hk; have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5
         dsimp [box_nliLp_3862621143_front_s3_dirty_y2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'
         dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; refine t_lt_one_of_d4_pos (by first | linarith [h0.1] | linarith [h1'.1] | linarith [h2'.1] | linarith [h0] | linarith [h1'] | linarith [h2']) (deltaY_pos_252_30_4 h0 h1' h2' ⟨by linarith [h3'.1], by linarith [h3'.2]⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'.1], by linarith [h5'.2]⟩) ?_
         exact deltaX4_gt_of_corners (S := 10000) (by norm_num) (cI := 0) (a1 := 40000) (b1 := 63504) (a2 := 40000) (b2 := 63504) (a3 := 40000) (b3 := 63504) (a4 := 40000) (b4 := 40000) (a5 := 40000) (b5 := 40000) (a6 := 84100) (b6 := 84100) (by norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [h1'.1, h1'.2]) (by push_cast; constructor <;> nlinarith [h2'.1, h2'.2]) (by push_cast; constructor <;> nlinarith [h0.1, h0.2]) (by push_cast; constructor <;> nlinarith [h4'.1, h4'.2]) (by push_cast; constructor <;> nlinarith [h5'.1, h5'.2]) (by push_cast; constructor <;> nlinarith [h3'.1, h3'.2]),
       fun _ h => False.elim h⟩
    have hev := dirtyDeriv_pos_of_treeL2Plus_tagged 1 false ⟨-453, 999⟩ _ (fun k => k = 1) (fun _ => False) none _ [] _ hcnd
      (fun t ht => by simp only [decide_eq_true_eq] at ht; rcases ht with rfl | rfl <;> decide) tags_3862f_s3 (lpCert cert_nliLp_3862621143_front_s3_dirty_y2)
    have hstep : ∀ a2 a3, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → taumCombo a y1 2 a3 (29 / 10) 2 2 ≤ taumCombo a y1 a2 a3 (29 / 10) 2 2 := fun a2 a3 b2 b3 =>
      tc_mono_y2 a y1 2 a2 a3 (29 / 10) 2 2 (by linarith) (by norm_num) (by linarith) b2.1
        (fun q hq => deltaY_pos_252_30_4 hy1 ⟨hq.1, le_trans hq.2 b2.2⟩ b3 (by norm_num) (by norm_num) (by norm_num))
        (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by linarith) (by norm_num) (by linarith [hq.1, b3.1]) (by linarith [hq.2, b2.2, b3.1]) (by linarith [hq.1, b3.2]))
        (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by linarith) (by norm_num) (by linarith [hq.1, hy1.1]) (by linarith [hq.2, b2.2, hy1.1]) (by linarith [hq.1, hy1.2]))
        (fun q hq => by
          have hp := hev (vec6 y1 q a3 (29 / 10) 2 2) (fun i => by fin_cases i <;> (dsimp [box_nliLp_3862621143_front_s3_dirty_y2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, hq.1, hq.2, b2.2, b3.1, b3.2])) (fun _ h => by cases h) trivial
          simp only [dirtyDerivTarget, Bool.false_eq_true, ↓reduceIte, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp; norm_num at hp; exact hp)
    have := hstep y2 y3 hy2 hy3
    have : taumCombo a y1 2 2 (29 / 10) 2 2 ≤ taumCombo a y1 2 y3 (29 / 10) 2 2 := by unfold taumCombo; rw [taumCombo_wing a y1 2 2 (29 / 10) 2 2, taumCombo_wing a y1 2 y3 (29 / 10) 2 2]; exact hstep y3 2 hy3 (by norm_num)
    linarith
  have hs4 : taumCombo a (63 / 25) 2 2 (29 / 10) 2 2 ≤ taumCombo a y1 2 2 (29 / 10) 2 2 := by
    have hcnd : LpDeltaTagCond box_nliLp_3862621143_front_s4_dirty_y1 (fun _ => False) (fun k => k = 0) :=
      ⟨fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_3862621143_front_s4_dirty_y1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi; norm_num at hi; dsimp only; simp only [fin6_val]; linarith [hi.1]),
       fun x hx => by have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5; dsimp [box_nliLp_3862621143_front_s4_dirty_y1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'; exact deltaY_pos_252_30_4 h0 ⟨by linarith [h1'.1], by linarith [h1'.2]⟩ ⟨by linarith [h2'.1], by linarith [h2'.2]⟩ ⟨by linarith [h3'.1], by linarith [h3'.2]⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'.1], by linarith [h5'.2]⟩,
       fun _ h => False.elim h,
       fun k hk x hx => by
         subst hk; have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5
         dsimp [box_nliLp_3862621143_front_s4_dirty_y1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'
         dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; refine neg_one_lt_t_of_d4_neg (by first | linarith [h0.1] | linarith [h1'.1] | linarith [h2'.1] | linarith [h0] | linarith [h1'] | linarith [h2']) (deltaY_pos_252_30_4 h0 ⟨by linarith [h1'.1], by linarith [h1'.2]⟩ ⟨by linarith [h2'.1], by linarith [h2'.2]⟩ ⟨by linarith [h3'.1], by linarith [h3'.2]⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'.1], by linarith [h5'.2]⟩) ?_
         exact deltaX4_lt_of_corners (S := 10000) (by norm_num) (cI := 0) (m := 51752) (a1 := 40000) (b1 := 63504) (a2 := 40000) (b2 := 40000) (a3 := 40000) (b3 := 40000) (a4 := 84100) (b4 := 84100) (a5 := 40000) (b5 := 40000) (a6 := 40000) (b6 := 40000) (by norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [h0.1, h0.2]) (by push_cast; constructor <;> nlinarith [h1'.1, h1'.2]) (by push_cast; constructor <;> nlinarith [h2'.1, h2'.2]) (by push_cast; constructor <;> nlinarith [h3'.1, h3'.2]) (by push_cast; constructor <;> nlinarith [h4'.1, h4'.2]) (by push_cast; constructor <;> nlinarith [h5'.1, h5'.2])⟩
    have hev := dirtyDeriv_pos_of_treeL2Plus_tagged 0 true ⟨-453, 999⟩ _ (fun _ => False) (fun k => k = 0) none _ [] _ hcnd
      (fun t ht => by simp only [decide_eq_true_eq] at ht; rcases ht with rfl | rfl <;> decide) tags_3862f_s4 (lpCert cert_nliLp_3862621143_front_s4_dirty_y1)
    refine tc_anti_y1 a y1 (63 / 25) 2 2 (29 / 10) 2 2 (by linarith [hy1.1]) (by norm_num) (by norm_num) hy1.2
      (fun q hq => deltaY_pos_252_30_4 ⟨le_trans hy1.1 hq.1, hq.2⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (fun q hq => upsX_pos_tri (by linarith [hq.1, hy1.1]) (by norm_num) (by norm_num) (by linarith [hq.1, hy1.1]) (by linarith [hq.2]) (by linarith [hq.1, hy1.1]))
      (fun q hq => upsX_pos_tri (by linarith [hq.1, hy1.1]) (by norm_num) (by norm_num) (by linarith [hq.1, hy1.1]) (by linarith [hq.2]) (by linarith [hq.1, hy1.1]))
      (fun q hq => by
        have hp := hev (vec6 q 2 2 (29 / 10) 2 2) (fun i => by fin_cases i <;> (dsimp [box_nliLp_3862621143_front_s4_dirty_y1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hq.1, hq.2, hy1.1])) (fun _ h => by cases h) trivial
        simp only [dirtyDerivTarget, ↓reduceIte, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp; norm_num at hp; linarith)
  have hs5 : 0 < taumCombo a (63 / 25) 2 2 (29 / 10) 2 2 + 22 / 25 := by
    have hmem : ∀ x, (tBox box_nliLp_3862621143_front_s5_euler_0d).mem x → x 0 = 63 / 25 ∧ x 1 = 2 ∧ x 2 = 2 ∧ x 3 = 29 / 10 ∧ x 4 = 2 ∧ x 5 = 2 := fun x hx => by
      have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5
      dsimp [box_nliLp_3862621143_front_s5_euler_0d, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'
      exact ⟨by linarith [h0.1, h0.2], by linarith [h1'.1, h1'.2], by linarith [h2'.1, h2'.2], by linarith [h3'.1, h3'.2], by linarith [h4'.1, h4'.2], by linarith [h5'.1, h5'.2]⟩
    have hcnd : LpDeltaTagCond box_nliLp_3862621143_front_s5_euler_0d (fun k => k = 1 ∨ k = 2) (fun k => k = 0) :=
      ⟨fun x hx i => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; fin_cases i <;> (dsimp only; simp only [fin6_val]; first | linarith [h0] | linarith [h1'] | linarith [h2'] | linarith [h3'] | linarith [h4'] | linarith [h5']),
       fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; exact deltaY_pos_252_30_4 ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'], by linarith [h3']⟩ ⟨by linarith [h4'], by linarith [h4']⟩ ⟨by linarith [h5'], by linarith [h5']⟩,
       fun k hk x hx => by
         have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx
         have hD : 0 < deltaXY x := deltaY_pos_252_30_4 ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'], by linarith [h3']⟩ ⟨by linarith [h4'], by linarith [h4']⟩ ⟨by linarith [h5'], by linarith [h5']⟩
         rcases hk with rfl | rfl <;> (dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; refine t_lt_one_of_d4_pos (by first | linarith [h0] | linarith [h1'] | linarith [h2']) hD ?_; unfold deltaX4; rw [h0, h1', h2', h3', h4', h5']; norm_num),
       fun k hk x hx => by
         subst hk; have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx
         dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; refine neg_one_lt_t_of_d4_neg (by linarith [h0]) (deltaY_pos_252_30_4 ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'], by linarith [h3']⟩ ⟨by linarith [h4'], by linarith [h4']⟩ ⟨by linarith [h5'], by linarith [h5']⟩) ?_
         unfold deltaX4; rw [h0, h1', h2', h3', h4', h5']; norm_num⟩
    have hp := eulerTaum_pos_of_treeL2Plus_tagged ⟨-453, 999⟩ ⟨22, 24⟩ (vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩)
      (fun s => decide (s = 22)) (fun k => k = 1 ∨ k = 2) (fun k => k = 0) none _ [] _ hcnd (fun s hs => by simp only [decide_eq_true_eq] at hs; subst hs; decide)
      (fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; exact (eulerAux_y4_wide ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'], by linarith [h3']⟩ ⟨by linarith [h4'], by linarith [h4']⟩ ⟨by linarith [h5'], by linarith [h5']⟩).1)
      (fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; exact (eulerAux_y4_wide ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'], by linarith [h3']⟩ ⟨by linarith [h4'], by linarith [h4']⟩ ⟨by linarith [h5'], by linarith [h5']⟩).2.1)
      (fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; exact (eulerAux_y4_wide ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'], by linarith [h3']⟩ ⟨by linarith [h4'], by linarith [h4']⟩ ⟨by linarith [h5'], by linarith [h5']⟩).2.2.1)
      (fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; exact (eulerAux_y4_wide ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'], by linarith [h3']⟩ ⟨by linarith [h4'], by linarith [h4']⟩ ⟨by linarith [h5'], by linarith [h5']⟩).2.2.2)
      tags_3862f_s5 (lpCert cert_nliLp_3862621143_front_s5_euler_0d) (vec6 (63 / 25) 2 2 (29 / 10) 2 2)
      (fun i => by fin_cases i <;> (dsimp [box_nliLp_3862621143_front_s5_euler_0d, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)) (fun _ h => by cases h) trivial
    simp only [eulerTaumTarget, Fin.sum_univ_six, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp; norm_num at hp; unfold taumCombo; linarith
  have htot : 0 < taumCombo a y1 y2 y3 y4 y5 y6 + 22 / 25 := by linarith
  unfold taumCombo at htot; linarith

/-! ## 6. `nliLp_8082208587` (`lpIneqStatement_069`) -/

private theorem tags_8082_s3 : treeTagsOk (fun s => decide (s = 0)) tree_nliLp_8082208587_s3_dirty_y2 = true := by decide +kernel

theorem lpW1_8082208587 : lpIneqStatement_069 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hf1 : (2.0 : ℝ) = 2 := (by norm_num); have hf2 : (2.52 : ℝ) = 63 / 25 := (by norm_num); have hf3 : (0.2759 : ℝ) = 2759 / 10000 := by norm_num
  simp only [hf1, hf2, hf3] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hy5' : 63 / 25 ≤ y5 ∧ y5 ≤ 2828427124747 / 1000000000000 := ⟨hy5.1, le_trans hy5.2 sqrt8_le_hi⟩
  have hy6' : 63 / 25 ≤ y6 ∧ y6 ≤ 2828427124747 / 1000000000000 := ⟨hy6.1, le_trans hy6.2 sqrt8_le_hi⟩
  have hs1 : taum y1 y2 y3 2 y5 y6 ≤ taum y1 y2 y3 y4 y5 y6 := by
    have hm : ∀ a2 a3 a5 a6, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → a2 ≤ a3 →
        (63 / 25 ≤ a5 ∧ a5 ≤ 2828427124747 / 1000000000000) → (63 / 25 ≤ a6 ∧ a6 ≤ 2828427124747 / 1000000000000) →
        taum y1 a2 a3 2 a5 a6 ≤ taum y1 a2 a3 y4 a5 a6 := fun a2 a3 a5 a6 b2 b3 h23 b5 b6 => by
      simpa [taumCombo] using tc_mono_y4 0 y1 a2 a3 2 y4 a5 a6 (by linarith) (by linarith) (by linarith) (by norm_num) hy4.1
        (fun q hq => deltaY_pos_252_s8_56 hy1 b2 b3 ⟨hq.1, le_trans hq.2 hy4.2⟩ ⟨by linarith [b5.1], b5.2⟩ ⟨by linarith [b6.1], b6.2⟩)
        (fun q hq => upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1]) (by linarith [hq.2, hy4.2, b2.1, b3.1]) (by linarith [hq.1, b2.1, b3.2]) (by linarith [hq.1, b2.2, b3.1]))
        (fun q hq => by
          have hp := cleanDeriv_pos_of_treeOK 0 false ⟨0, 0⟩ none _ [(1, 2)] _ (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_8082208587_s1_clean_y4, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi; norm_num at hi; dsimp only; simp only [fin6_val]; linarith [hi.1])) (lpCert cert_nliLp_8082208587_s1_clean_y4)
            (vec6 y1 a2 a3 q a5 a6) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8082208587_s1_clean_y4, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, b2.1, b2.2, b3.1, b3.2, hq.1, hq.2, hy4.2, b5.1, b5.2, b6.1, b6.2])) (fun p hp => by simp at hp; subst hp; exact h23) trivial
          simp only [cleanDerivTarget, Bool.false_eq_true, ↓reduceIte, Fin.val_zero, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp; norm_num at hp; simpa using hp)
    by_cases h23 : y2 ≤ y3
    · exact hm y2 y3 y5 y6 hy2 hy3 h23 hy5' hy6'
    · rw [taum_swap23 y1 y2 y3 2 y5 y6, taum_swap23 y1 y2 y3 y4 y5 y6]; exact hm y3 y2 y6 y5 hy3 hy2 (le_of_not_ge h23) hy6' hy5'
  have hs2 : taum y1 y2 y3 2 (63 / 25) (63 / 25) ≤ taum y1 y2 y3 2 y5 y6 := by
    have hstep : ∀ a2 a3 a5 a6, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
        (63 / 25 ≤ a5 ∧ a5 ≤ 2828427124747 / 1000000000000) → (63 / 25 ≤ a6 ∧ a6 ≤ 2828427124747 / 1000000000000) →
        taum y1 a2 a3 2 (63 / 25) a6 ≤ taum y1 a2 a3 2 a5 a6 := fun a2 a3 a5 a6 b2 b3 b5 b6 => by
      simpa [taumCombo] using tc_mono_y5 0 y1 a2 a3 2 (63 / 25) a5 a6 (by linarith) (by linarith) (by linarith) (by norm_num) b5.1
        (fun q hq => deltaY_pos_252_s8_56 hy1 b2 b3 (by norm_num) ⟨by linarith [hq.1], le_trans hq.2 b5.2⟩ ⟨by linarith [b6.1], b6.2⟩)
        (fun q hq => upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1]) (by linarith [hq.2, b5.2, hy1.1, b3.1]) (by linarith [hq.1, hy1.1, b3.2]) (by linarith [hq.1, hy1.2, b3.1]))
        (fun q hq => by
          have hp := cleanDeriv_pos_of_treeOK 1 false ⟨0, 0⟩ none _ [] _ (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_8082208587_s2_clean_y5, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi; norm_num at hi; dsimp only; simp only [fin6_val]; linarith [hi.1])) (lpCert cert_nliLp_8082208587_s2_clean_y5)
            (vec6 y1 a2 a3 2 q a6) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8082208587_s2_clean_y5, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, b2.1, b2.2, b3.1, b3.2, hq.1, hq.2, b5.2, b6.1, b6.2])) (fun _ h => by cases h) trivial
          simp only [cleanDerivTarget, Bool.false_eq_true, ↓reduceIte, Fin.val_one, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp; norm_num at hp; simpa using hp)
    have := hstep y2 y3 y5 y6 hy2 hy3 hy5' hy6'
    have : taum y1 y2 y3 2 (63 / 25) (63 / 25) ≤ taum y1 y2 y3 2 (63 / 25) y6 := by rw [taum_swap23 y1 y2 y3 2 (63 / 25) (63 / 25), taum_swap23 y1 y2 y3 2 (63 / 25) y6]; exact hstep y3 y2 y6 (63 / 25) hy3 hy2 hy6' (by norm_num)
    linarith
  have hs3 : taum y1 2 2 2 (63 / 25) (63 / 25) ≤ taum y1 y2 y3 2 (63 / 25) (63 / 25) := by
    have hcnd : LpDeltaTagCond box_nliLp_8082208587_s3_dirty_y2 (fun _ => False) (fun _ => False) :=
      ⟨fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_8082208587_s3_dirty_y2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi; norm_num at hi; dsimp only; simp only [fin6_val]; linarith [hi.1]),
       fun x hx => by have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5; dsimp [box_nliLp_8082208587_s3_dirty_y2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'; exact deltaY_pos_252_30_4 h0 h1' h2' ⟨by linarith [h3'.1], by linarith [h3'.2]⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'.1], by linarith [h5'.2]⟩,
       fun _ h => False.elim h, fun _ h => False.elim h⟩
    have hev := dirtyDeriv_pos_of_treeL2Plus_tagged 1 false ⟨0, 0⟩ _ (fun _ => False) (fun _ => False) none _ [] _ hcnd
      (fun t ht => by simp only [decide_eq_true_eq] at ht; subst ht; decide) tags_8082_s3 (lpCert cert_nliLp_8082208587_s3_dirty_y2)
    have hstep : ∀ a2 a3, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → taum y1 2 a3 2 (63 / 25) (63 / 25) ≤ taum y1 a2 a3 2 (63 / 25) (63 / 25) := fun a2 a3 b2 b3 => by
      simpa [taumCombo] using tc_mono_y2 0 y1 2 a2 a3 2 (63 / 25) (63 / 25) (by linarith) (by norm_num) (by linarith) b2.1
        (fun q hq => deltaY_pos_252_30_4 hy1 ⟨hq.1, le_trans hq.2 b2.2⟩ b3 (by norm_num) (by norm_num) (by norm_num))
        (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by linarith) (by norm_num) (by linarith [hq.1, b3.1]) (by linarith [hq.2, b2.2, b3.1]) (by linarith [hq.1, b3.2]))
        (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by linarith) (by norm_num) (by linarith [hq.1, hy1.1]) (by linarith [hq.2, b2.2, hy1.1]) (by linarith [hq.1, hy1.2]))
        (fun q hq => by
          have hp := hev (vec6 y1 q a3 2 (63 / 25) (63 / 25)) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8082208587_s3_dirty_y2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, hq.1, hq.2, b2.2, b3.1, b3.2])) (fun _ h => by cases h) trivial
          simp only [dirtyDerivTarget, Bool.false_eq_true, ↓reduceIte, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp; norm_num at hp; exact hp)
    have := hstep y2 y3 hy2 hy3
    have : taum y1 2 2 2 (63 / 25) (63 / 25) ≤ taum y1 2 y3 2 (63 / 25) (63 / 25) := by rw [taum_swap23 y1 2 2 2 (63 / 25) (63 / 25), taum_swap23 y1 2 y3 2 (63 / 25) (63 / 25)]; exact hstep y3 2 hy3 (by norm_num)
    linarith
  have hs4 : 0 < taum y1 2 2 2 (63 / 25) (63 / 25) - 2759 / 10000 := by
    have hp := eulerTaum_pos_on_sub252
      (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_8082208587_s4_euler_1d, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith [hi.1], by linarith [hi.2]⟩))
      (lpCert cert_nliLp_8082208587_s4_euler_1d) (x := vec6 y1 2 2 2 (63 / 25) (63 / 25))
      (fun i => by fin_cases i <;> (dsimp [box_nliLp_8082208587_s4_euler_1d, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> exact hy1)) (fun _ h => by cases h)
    simp only [Fin.sum_univ_six, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp; norm_num at hp; linarith
  linarith

end Kepler.Nli.LpCompact.CloseW1
