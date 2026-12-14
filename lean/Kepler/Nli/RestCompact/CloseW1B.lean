/-
Kepler.Nli.RestCompact.CloseW1B — Unconditional True-Standard-Three Closure
of the final 2 W1 `Rest` debts:
1. `nliRestGLFVCVK4y4subcrit` (`bank_GLFVCVK4y4subcrit`)
2. `nliRestGLFVCVK4` (`bank_GLFVCVK4` — Parts A, B/D L0, C, E1 ball, E2 outer + `SH_D1_M0_MSSSSS`)

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
import Kepler.Text.TaylorSecond.HminusTight18
import Kepler.Nli.Banks.Rest.NliBanks3
import Kepler.Nli.Banks.Rest.NliBanks8
import Kepler.Text.TaylorCert.QitnpeaTermMergeTree
import Kepler.Nli.RestCompact.CloseW0A1
import Kepler.Nli.RestCompact.CloseW0B
import Kepler.Nli.RestCompact.CloseW3
import Kepler.Nli.RestCompact.CloseW1BPartC
import Kepler.Nli.RestCompact.CloseW1BPartE
import Kepler.Nli.RestCompact.Shards.nliRestGLFVCVK4y4subcrit
import Kepler.Nli.RestCompact.Shards.nliRestGLFVCVK4

namespace Kepler.Nli.RestCompact.CloseW1B

open Kepler.Text
open Kepler.Text.TaylorSecond (two_hminus_bounds_tight18)
open Kepler.Text.TaylorSecond.Wt0Jet (QR QR.toQ)
open Kepler.OxIslandBridge
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.RestCompact.SharedW0
open Kepler.Nli.RestCompact.CombinatorsW0
open Kepler.Nli.RestCompact.CloseW0B
open Kepler.Nli.RestCompact.CloseW3

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 1600000

/-! ## 0. Shared Arithmetic, Symmetry & Helpers -/

private theorem two_le_two_hminus : (2 : ℝ) ≤ 2 * hminus := by
  linarith [nb17_two_hminus_bounds.1]

private theorem two_hminus_le_sqrt8 : 2 * hminus ≤ Real.sqrt 8 := by
  linarith [nb17_two_hminus_bounds.2, Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]

private theorem two_hplus_le_sqrt8 : 2 * hplus ≤ Real.sqrt 8 := by
  linarith [two_hplus_eq, Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]

private theorem two_h0_le_sqrt8 : 2 * h0 ≤ Real.sqrt 8 := by
  linarith [two_h0_eq, Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]

private theorem two_hminus_ge_t18 : (246350884418000923 : ℝ) / 100000000000000000 ≤ 2 * hminus := by
  have h := two_hminus_bounds_tight18.1
  linarith

private theorem deltaX_p426153 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x4 x2 x6 x1 x5 x3 = deltaX x1 x2 x3 x4 x5 x6 := by
  unfold deltaX; ring

private theorem rhoX_p426153 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rhoX x4 x2 x6 x1 x5 x3 = rhoX x1 x2 x3 x4 x5 x6 := by
  unfold rhoX; ring

private theorem rad2X_p426153 (y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX rad2X y4 y2 y6 y1 y5 y3 = yOfX rad2X y1 y2 y3 y4 y5 y6 := by
  unfold yOfX rad2X
  rw [rhoX_p426153, deltaX_p426153]

private theorem dihY_sym26_loc (a b c d e g : ℝ) :
    dihY a b c d e g = dihY a g e d c b := by
  show dihXf (a * a) (b * b) (c * c) (d * d) (e * e) (g * g) =
       dihXf (a * a) (g * g) (e * e) (d * d) (c * c) (b * b)
  unfold dihXf
  have h1 : deltaX (a * a) (b * b) (c * c) (d * d) (e * e) (g * g) =
      deltaX (a * a) (g * g) (e * e) (d * d) (c * c) (b * b) := by unfold deltaX; ring
  have h2 : deltaX4 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g) =
      deltaX4 (a * a) (g * g) (e * e) (d * d) (c * c) (b * b) := by unfold deltaX4; ring
  rw [h1, h2]

private theorem dihY_sym23_loc (a b c d e g : ℝ) :
    dihY a b c d e g = dihY a c b d g e := by
  show dihXf (a * a) (b * b) (c * c) (d * d) (e * e) (g * g) =
       dihXf (a * a) (c * c) (b * b) (d * d) (g * g) (e * e)
  unfold dihXf
  have h1 : deltaX (a * a) (b * b) (c * c) (d * d) (e * e) (g * g) =
      deltaX (a * a) (c * c) (b * b) (d * d) (g * g) (e * e) := by unfold deltaX; ring
  have h2 : deltaX4 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g) =
      deltaX4 (a * a) (c * c) (b * b) (d * d) (g * g) (e * e) := by unfold deltaX4; ring
  rw [h1, h2]

private theorem gamma4fgcy_p426153 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcy y4 y2 y6 y1 y5 y3 f = gamma4fgcy y1 y2 y3 y4 y5 y6 f := by
  unfold gamma4fgcy volY volXf vol4f
  rw [deltaX_p426153]
  have hd1 : dihY y4 y2 y6 y1 y5 y3 = dihY y4 y3 y5 y1 y6 y2 := dihY_sym26_loc _ _ _ _ _ _
  have hd2 : dihY y2 y6 y4 y5 y3 y1 = dihY y2 y3 y1 y5 y6 y4 := by
    rw [dihY_sym26_loc, dihY_sym23_loc]
  have hd3 : dihY y6 y4 y2 y3 y1 y5 = dihY y6 y1 y5 y3 y4 y2 := by
    rw [dihY_sym23_loc, dihY_sym26_loc]
  have hd4 : dihY y1 y6 y5 y4 y3 y2 = dihY y1 y2 y3 y4 y5 y6 := dihY_sym26_loc _ _ _ _ _ _
  have hd5 : dihY y5 y4 y3 y2 y1 y6 = dihY y5 y1 y6 y2 y4 y3 := by
    rw [dihY_sym23_loc, dihY_sym26_loc]
  have hd6 : dihY y3 y4 y5 y6 y1 y2 = dihY y3 y1 y2 y6 y4 y5 := by
    rw [dihY_sym26_loc, dihY_sym23_loc]
  rw [hd1, hd2, hd3, hd4, hd5, hd6]
  ring

private theorem glfv_V4_goal (p : Fin 6 → Fin 6) (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3)
    (x : Fin 6 → ℝ)
    (h : gamma4fgcy (permAct p x 0) (permAct p x 1) (permAct p x 2) (permAct p x 3)
          (permAct p x 4) (permAct p x 5) lmfun > 0 ∨
        norm2hh (permAct p x 0) (permAct p x 1) (permAct p x 2) (permAct p x 3)
          (permAct p x 4) (permAct p x 5) < (hplus - hminus) ^ 2 ∨
        yOfX rad2X (permAct p x 0) (permAct p x 1) (permAct p x 2) (permAct p x 3)
          (permAct p x 4) (permAct p x 5) > 2) :
    gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun > 0 ∨
      norm2hh (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) < (hplus - hminus) ^ 2 ∨
      yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have hinv := v4_perm_invariants p hp x
  have hnorm : norm2hh (permAct p x 0) (permAct p x 1) (permAct p x 2) (permAct p x 3)
      (permAct p x 4) (permAct p x 5) = norm2hh (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    rcases hp with rfl | rfl | rfl <;>
      simp only [norm2hh, permAct, cOxIdx1, cOxIdx2, cOxIdx3, vec6] <;> ring
  rw [hinv.2.2.2.1, hnorm, hinv.2.1] at h
  exact h

private theorem gamma4_rad2_V4_goal (p : Fin 6 → Fin 6) (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3)
    (x : Fin 6 → ℝ)
    (h : gamma4fgcy (permAct p x 0) (permAct p x 1) (permAct p x 2) (permAct p x 3)
          (permAct p x 4) (permAct p x 5) lmfun > 0 ∨
        yOfX rad2X (permAct p x 0) (permAct p x 1) (permAct p x 2) (permAct p x 3)
          (permAct p x 4) (permAct p x 5) > 2) :
    gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun > 0 ∨
      yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have hinv := v4_perm_invariants p hp x
  rw [hinv.2.2.2.1, hinv.2.1] at h
  exact h

private theorem eval_partA_rad2 (b : CBox6) (t : RestTree)
    (hok : checkRestTreeAny [] [.rad2Gt2] [] .id b t)
    (hb : BoxOK b) (x : Fin 6 → ℝ) (hx : (tBox b).mem x) (hdom : RestCornerDom x) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := restSpec_tree_sound_any [] [.rad2Gt2] [] .id b t hok
    (fun _ => restBoxDom_of_rat hb.1 hb.2.2.1) (tBox_pos_of_ge2 hb.2.2.1)
    (tBox_del_of_wide8001 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)
    (fun _ hs => by cases hs) trivial x hx (fun _ => hdom)
  rcases h with ⟨_, hF, _⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
  · cases hF
  · simp only [List.mem_singleton] at hcg; subst hcg; exact hcgp
  · cases ho

/-! ## 1. `nliRestGLFVCVK4y4subcrit` -/

private noncomputable def cfgSubcrit (b0 : Bool) : RestFormulaCfg :=
  ⟨⟨1, 1⟩, vec6 b0 false true true true true, ⟨0, 0⟩, ⟨-57, 9999⟩, false⟩

private theorem cfgSubcrit_eq (b0 : Bool) (y1 y2 y3 y4 y5 y6 : ℝ) :
    restGamma4F (cfgSubcrit b0) (vec6 y1 y2 y3 y4 y5 y6) =
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 - 0.0057 := by
  unfold restGamma4F cfgSubcrit; simp [vec6, qrToQ_toR]; ring

theorem nliRestGLFVCVK4y4subcrit : bank_GLFVCVK4y4subcrit := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  by_cases h2m : y2 ≤ 2 * hplus
  · have hq := CloseW0B.nliRestQITNPEA1_1_0 y1 y3 y2 y4 y6 y5
      h1l h1h h3l h3h (by simp [bank_QITNPEA1lo]; exact h2l) (by simp [bank_QITNPEA1hi]; exact h2m)
      (by simp [bank_QITNPEA1lo]; exact h4l) (by simp [bank_QITNPEA1hi]; exact h4h)
      h6l h6h h5l h5h
    have hinv := v4_perm_invariants cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 y4 y5 y6)
    simp only [permAct, cOxIdx1, vec6] at hinv
    simp only [bankGenMid, show (1 : ℕ) = 1 from rfl, ↓reduceIte, show (0 : ℕ) ≠ 1 from by decide] at hq
    rw [show (1 : ℝ) + 1 + 0 = 2 by norm_num, hinv.2.2.2.1, hinv.2.1] at hq
    rcases hq with hF | hR
    · exact Or.inl hF
    · exact Or.inr (Or.inr hR)
  · push Not at h2m
    have h2L : 2 * hplus ≤ y2 := le_of_lt h2m
    have h2_ge_2h0 : 2 * h0 ≤ y2 := le_trans (le_of_lt two_h0_lt_two_hplus) h2L
    by_cases h1m : y1 ≤ 2 * h0
    · let cfg := cfgSubcrit true
      have hlm_box : ∀ b : CBox6, (qrToQ (b.hi 0) : ℝ) ≤ 63 / 25 → (6627 / 2500 : ℝ) ≤ (qrToQ (b.lo 1) : ℝ) →
          (∀ i : Fin 6, i ≠ 0 → i ≠ 1 → (qrToQ (b.hi i) : ℝ) ≤ 15397 / 6250) → BoxLmOK cfg b := by
        intro b h0h h1lo hwh x hx i
        by_cases hi0 : i = 0
        · subst hi0; have hxi := (hx 0).2; simp only [tBox, tQR_toQ_eq_qrToQ, cfg, cfgSubcrit, vec6, ↓reduceIte] at hxi ⊢; linarith [two_h0_rat]
        · by_cases hi1 : i = 1
          · subst hi1; have hxi := (hx 1).1; simp only [tBox, tQR_toQ_eq_qrToQ, cfg, cfgSubcrit, vec6, Bool.false_eq_true, ↓reduceIte] at hxi ⊢; linarith [two_h0_rat]
          · have hxi := (hx i).2; have hw := hwh i hi0 hi1
            rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd rfl hi0
            · exact absurd rfl hi1
            all_goals
              simp only [tBox, tQR_toQ_eq_qrToQ, cfg, cfgSubcrit, vec6, ↓reduceIte] at hxi ⊢
              linarith [two_h0_rat]
      have hdom_sub : ∀ b3 b4 b5 : ℝ, 2 ≤ b3 → b3 ≤ 2 * hminus → 2 ≤ b4 → b4 ≤ 2 * hminus → 2 ≤ b5 → b5 ≤ 2 * hminus →
          RestCornerDom (vec6 y1 y2 b3 b4 b5 y6) := fun b3 b4 b5 hb3l hb3h hb4l hb4h hb5l hb5h =>
        restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1])
          (by simp only [vec6]; linarith [two_hplus_eq])
          (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [vec6] <;> constructor <;> linarith [two_le_two_hminus, two_hminus_le_sqrt8, two_hplus_le_sqrt8, two_hplus_eq, Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1])
      have hres := CloseW3.close_seq354_id_rad2_eta cfg rfl rfl y1 y2 y3 y4 y5 y6 2
        (by linarith [nb17_two_hminus_bounds.1]) (by linarith [two_hplus_eq])
        (by linarith [two_hplus_eq]) h2h h3l h3h le_rfl h4l (le_trans h4h two_hminus_le_sqrt8)
        h5l h5h h6l (le_trans h6h two_hminus_le_sqrt8)
        (fun b3 b4 b5 _ hb3h _ hb4h _ hb5h i => by
          rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [cfg, cfgSubcrit, vec6, Bool.false_eq_true, ↓reduceIte] <;>
            linarith [two_hminus_lt_two_h0, h1m, h2_ge_2h0])
        (fun _ _ _ h => by simp [cfg, cfgSubcrit, vec6] at h)
        (by
          have h := CloseW3.eval_rad2_eta_tree cfg ∅ .id (Or.inl rfl) (by intro h; cases h) (by intro h; cases h)
            [RestDagSpec.gamma4 cfg]
            Shards.nliRestGLFVCVK4y4subcrit.m1_3D_F_box Shards.nliRestGLFVCVK4y4subcrit.m1_3D_F_tree
            Shards.nliRestGLFVCVK4y4subcrit.m1_3D_F_ok_any
            (by intro s hs; simp at hs; subst hs; exact Or.inr rfl)
            ⟨by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_3D_F_box, vec6, qrToQ_toR],
             by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_3D_F_box, vec6, qrToQ_toR],
             fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_3D_F_box, vec6, qrToQ_toR],
             fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_3D_F_box, vec6, qrToQ_toR]⟩
            (hlm_box _ (by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_3D_F_box, vec6, qrToQ_toR])
              (by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_3D_F_box, vec6, qrToQ_toR])
              (fun i h0 h1 => by fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_3D_F_box, vec6, qrToQ_toR]))
            (vec6 y1 y2 2 2 2 y6)
            (fun i => by
              fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4y4subcrit.m1_3D_F_box, vec6, qrToQ_toR] <;>
                constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat, sqrt8_le_rat])
            (hdom_sub 2 2 2 le_rfl two_le_two_hminus le_rfl two_le_two_hminus le_rfl two_le_two_hminus)
          rcases h with hF | ⟨_, hk, _⟩ | hR | hE
          · exact Or.inl hF
          · cases hk
          · exact Or.inr (Or.inl hR)
          · exact Or.inr (Or.inr hE))
        (fun b4 hb4l hb4h => by
          have h := CloseW3.eval_rad2_eta_tree cfg {3} .id (Or.inl rfl) (by intro h; cases h) (by intro h; cases h)
            [RestDagSpec.deriv 3 cfg]
            Shards.nliRestGLFVCVK4y4subcrit.m1_d4F_box Shards.nliRestGLFVCVK4y4subcrit.m1_d4F_tree
            Shards.nliRestGLFVCVK4y4subcrit.m1_d4F_ok_any
            (by intro s hs; simp at hs; subst hs; exact Or.inl ⟨3, by simp, rfl⟩)
            ⟨by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_d4F_box, vec6, qrToQ_toR],
             by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_d4F_box, vec6, qrToQ_toR],
             fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_d4F_box, vec6, qrToQ_toR],
             fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_d4F_box, vec6, qrToQ_toR]⟩
            (hlm_box _ (by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_d4F_box, vec6, qrToQ_toR])
              (by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_d4F_box, vec6, qrToQ_toR])
              (fun i h0 h1 => by fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_d4F_box, vec6, qrToQ_toR]))
            (vec6 y1 y2 2 b4 2 y6)
            (fun i => by
              fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4y4subcrit.m1_d4F_box, vec6, qrToQ_toR] <;>
                constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat, sqrt8_le_rat])
            (hdom_sub 2 b4 2 le_rfl two_le_two_hminus (le_of_lt hb4l) (le_trans hb4h h4h) le_rfl two_le_two_hminus)
          rcases h with hF | ⟨k, hk, hD⟩ | hR | hE
          · exact Or.inl hF
          · simp at hk; subst hk; exact Or.inr (Or.inl hD)
          · exact Or.inr (Or.inr (Or.inl hR))
          · exact Or.inr (Or.inr (Or.inr hE)))
        (fun b5 hb5l hb5h => by
          have h := CloseW3.eval_rad2_eta_tree cfg {4} .id (Or.inl rfl) (by intro h; cases h) (by intro h; cases h)
            [RestDagSpec.deriv 4 cfg, RestDagSpec.gamma4 cfg]
            Shards.nliRestGLFVCVK4y4subcrit.m1_d5F_box Shards.nliRestGLFVCVK4y4subcrit.m1_d5F_tree
            Shards.nliRestGLFVCVK4y4subcrit.m1_d5F_ok_any
            (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨4, by simp, rfl⟩; exact Or.inr rfl)
            ⟨by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_d5F_box, vec6, qrToQ_toR],
             by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_d5F_box, vec6, qrToQ_toR],
             fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_d5F_box, vec6, qrToQ_toR],
             fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_d5F_box, vec6, qrToQ_toR]⟩
            (hlm_box _ (by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_d5F_box, vec6, qrToQ_toR])
              (by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_d5F_box, vec6, qrToQ_toR])
              (fun i h0 h1 => by fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_d5F_box, vec6, qrToQ_toR]))
            (vec6 y1 y2 2 y4 b5 y6)
            (fun i => by
              fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4y4subcrit.m1_d5F_box, vec6, qrToQ_toR] <;>
                constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat, sqrt8_le_rat])
            (hdom_sub 2 y4 b5 le_rfl two_le_two_hminus h4l h4h (le_of_lt hb5l) (le_trans hb5h h5h))
          rcases h with hF | ⟨k, hk, hD⟩ | hR | hE
          · exact Or.inl hF
          · simp at hk; subst hk; exact Or.inr (Or.inl hD)
          · exact Or.inr (Or.inr (Or.inl hR))
          · exact Or.inr (Or.inr (Or.inr hE)))
        (fun b3 hb3l hb3h => by
          have h := CloseW3.eval_rad2_eta_tree cfg {2} .id (Or.inl rfl) (by intro h; cases h) (by intro h; cases h)
            [RestDagSpec.deriv 2 cfg]
            Shards.nliRestGLFVCVK4y4subcrit.m1_d3F_box Shards.nliRestGLFVCVK4y4subcrit.m1_d3F_tree
            Shards.nliRestGLFVCVK4y4subcrit.m1_d3F_ok_any
            (by intro s hs; simp at hs; subst hs; exact Or.inl ⟨2, by simp, rfl⟩)
            ⟨by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_d3F_box, vec6, qrToQ_toR],
             by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_d3F_box, vec6, qrToQ_toR],
             fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_d3F_box, vec6, qrToQ_toR],
             fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_d3F_box, vec6, qrToQ_toR]⟩
            (hlm_box _ (by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_d3F_box, vec6, qrToQ_toR])
              (by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_d3F_box, vec6, qrToQ_toR])
              (fun i h0 h1 => by fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | norm_num [Shards.nliRestGLFVCVK4y4subcrit.m1_d3F_box, vec6, qrToQ_toR]))
            (vec6 y1 y2 b3 y4 y5 y6)
            (fun i => by
              fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4y4subcrit.m1_d3F_box, vec6, qrToQ_toR] <;>
                constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat, sqrt8_le_rat])
            (hdom_sub b3 y4 y5 (le_of_lt hb3l) (le_trans hb3h h3h) h4l h4h h5l h5h)
          rcases h with hF | ⟨k, hk, hD⟩ | hR | hE
          · exact Or.inl hF
          · simp at hk; subst hk; exact Or.inr (Or.inl hD)
          · exact Or.inr (Or.inr (Or.inl hR))
          · exact Or.inr (Or.inr (Or.inr hE)))
      rcases hres with hF | hR | hE
      · rw [cfgSubcrit_eq] at hF; exact Or.inl (by linarith)
      · exact Or.inr (Or.inr hR)
      · exact Or.inr (Or.inl hE)
    · push Not at h1m
      let cfg := cfgSubcrit false
      have hlm_box : ∀ b : CBox6, (63 / 25 : ℝ) ≤ (qrToQ (b.lo 0) : ℝ) → (6627 / 2500 : ℝ) ≤ (qrToQ (b.lo 1) : ℝ) →
          (∀ i : Fin 6, i ≠ 0 → i ≠ 1 → (qrToQ (b.hi i) : ℝ) ≤ 15397 / 6250) → BoxLmOK cfg b := by
        intro b h0l h1lo hwh x hx i
        by_cases hi0 : i = 0
        · subst hi0; have hxi := (hx 0).1; simp only [tBox, tQR_toQ_eq_qrToQ, cfg, cfgSubcrit, vec6, Bool.false_eq_true, ↓reduceIte] at hxi ⊢; linarith [two_h0_rat]
        · by_cases hi1 : i = 1
          · subst hi1; have hxi := (hx 1).1; simp only [tBox, tQR_toQ_eq_qrToQ, cfg, cfgSubcrit, vec6, Bool.false_eq_true, ↓reduceIte] at hxi ⊢; linarith [two_h0_rat]
          · have hxi := (hx i).2; have hw := hwh i hi0 hi1
            rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd rfl hi0
            · exact absurd rfl hi1
            all_goals
              simp only [tBox, tQR_toQ_eq_qrToQ, cfg, cfgSubcrit, vec6, ↓reduceIte] at hxi ⊢
              linarith [two_h0_rat]
      have hdom_sub : ∀ b3 b4 b5 : ℝ, 2 ≤ b3 → b3 ≤ 2 * hminus → 2 ≤ b4 → b4 ≤ 2 * hminus → 2 ≤ b5 → b5 ≤ 2 * hminus →
          RestCornerDom (vec6 y1 y2 b3 b4 b5 y6) := fun b3 b4 b5 hb3l hb3h hb4l hb4h hb5l hb5h =>
        restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1])
          (by simp only [vec6]; linarith [two_hplus_eq])
          (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [vec6] <;> constructor <;> linarith [two_le_two_hminus, two_hminus_le_sqrt8, two_hplus_le_sqrt8, two_hplus_eq, Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1])
      have hres := CloseW3.close_seq354_id_rad2_eta cfg rfl rfl y1 y2 y3 y4 y5 y6 2
        (by linarith [nb17_two_hminus_bounds.1]) (by linarith [two_hplus_eq])
        (by linarith [two_hplus_eq]) h2h h3l h3h le_rfl h4l (le_trans h4h two_hminus_le_sqrt8)
        h5l h5h h6l (le_trans h6h two_hminus_le_sqrt8)
        (fun b3 b4 b5 _ hb3h _ hb4h _ hb5h i => by
          rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [cfg, cfgSubcrit, vec6, Bool.false_eq_true, ↓reduceIte] <;>
            linarith [two_hminus_lt_two_h0, h1m, h2_ge_2h0])
        (fun _ _ _ h => by simp [cfg, cfgSubcrit, vec6] at h)
        (by
          have h := CloseW3.eval_rad2_eta_tree cfg ∅ .id (Or.inl rfl) (by intro h; cases h) (by intro h; cases h)
            [RestDagSpec.gamma4 cfg]
            Shards.nliRestGLFVCVK4y4subcrit.m0_3D_F_box Shards.nliRestGLFVCVK4y4subcrit.m0_3D_F_tree
            Shards.nliRestGLFVCVK4y4subcrit.m0_3D_F_ok_any
            (by intro s hs; simp at hs; subst hs; exact Or.inr rfl)
            ⟨by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_3D_F_box, vec6, qrToQ_toR],
             by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_3D_F_box, vec6, qrToQ_toR],
             fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_3D_F_box, vec6, qrToQ_toR],
             fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_3D_F_box, vec6, qrToQ_toR]⟩
            (hlm_box _ (by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_3D_F_box, vec6, qrToQ_toR])
              (by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_3D_F_box, vec6, qrToQ_toR])
              (fun i h0 h1 => by fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_3D_F_box, vec6, qrToQ_toR]))
            (vec6 y1 y2 2 2 2 y6)
            (fun i => by
              fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4y4subcrit.m0_3D_F_box, vec6, qrToQ_toR] <;>
                constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat, sqrt8_le_rat])
            (hdom_sub 2 2 2 le_rfl two_le_two_hminus le_rfl two_le_two_hminus le_rfl two_le_two_hminus)
          rcases h with hF | ⟨_, hk, _⟩ | hR | hE
          · exact Or.inl hF
          · cases hk
          · exact Or.inr (Or.inl hR)
          · exact Or.inr (Or.inr hE))
        (fun b4 hb4l hb4h => by
          have h := CloseW3.eval_rad2_eta_tree cfg {3} .id (Or.inl rfl) (by intro h; cases h) (by intro h; cases h)
            [RestDagSpec.deriv 3 cfg]
            Shards.nliRestGLFVCVK4y4subcrit.m0_d4F_box Shards.nliRestGLFVCVK4y4subcrit.m0_d4F_tree
            Shards.nliRestGLFVCVK4y4subcrit.m0_d4F_ok_any
            (by intro s hs; simp at hs; subst hs; exact Or.inl ⟨3, by simp, rfl⟩)
            ⟨by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_d4F_box, vec6, qrToQ_toR],
             by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_d4F_box, vec6, qrToQ_toR],
             fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_d4F_box, vec6, qrToQ_toR],
             fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_d4F_box, vec6, qrToQ_toR]⟩
            (hlm_box _ (by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_d4F_box, vec6, qrToQ_toR])
              (by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_d4F_box, vec6, qrToQ_toR])
              (fun i h0 h1 => by fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_d4F_box, vec6, qrToQ_toR]))
            (vec6 y1 y2 2 b4 2 y6)
            (fun i => by
              fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4y4subcrit.m0_d4F_box, vec6, qrToQ_toR] <;>
                constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat, sqrt8_le_rat])
            (hdom_sub 2 b4 2 le_rfl two_le_two_hminus (le_of_lt hb4l) (le_trans hb4h h4h) le_rfl two_le_two_hminus)
          rcases h with hF | ⟨k, hk, hD⟩ | hR | hE
          · exact Or.inl hF
          · simp at hk; subst hk; exact Or.inr (Or.inl hD)
          · exact Or.inr (Or.inr (Or.inl hR))
          · exact Or.inr (Or.inr (Or.inr hE)))
        (fun b5 hb5l hb5h => by
          have h := CloseW3.eval_rad2_eta_tree cfg {4} .id (Or.inl rfl) (by intro h; cases h) (by intro h; cases h)
            [RestDagSpec.deriv 4 cfg]
            Shards.nliRestGLFVCVK4y4subcrit.m0_d5F_box Shards.nliRestGLFVCVK4y4subcrit.m0_d5F_tree
            Shards.nliRestGLFVCVK4y4subcrit.m0_d5F_ok_any
            (by intro s hs; simp at hs; subst hs; exact Or.inl ⟨4, by simp, rfl⟩)
            ⟨by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_d5F_box, vec6, qrToQ_toR],
             by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_d5F_box, vec6, qrToQ_toR],
             fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_d5F_box, vec6, qrToQ_toR],
             fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_d5F_box, vec6, qrToQ_toR]⟩
            (hlm_box _ (by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_d5F_box, vec6, qrToQ_toR])
              (by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_d5F_box, vec6, qrToQ_toR])
              (fun i h0 h1 => by fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_d5F_box, vec6, qrToQ_toR]))
            (vec6 y1 y2 2 y4 b5 y6)
            (fun i => by
              fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4y4subcrit.m0_d5F_box, vec6, qrToQ_toR] <;>
                constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat, sqrt8_le_rat])
            (hdom_sub 2 y4 b5 le_rfl two_le_two_hminus h4l h4h (le_of_lt hb5l) (le_trans hb5h h5h))
          rcases h with hF | ⟨k, hk, hD⟩ | hR | hE
          · exact Or.inl hF
          · simp at hk; subst hk; exact Or.inr (Or.inl hD)
          · exact Or.inr (Or.inr (Or.inl hR))
          · exact Or.inr (Or.inr (Or.inr hE)))
        (fun b3 hb3l hb3h => by
          have h := CloseW3.eval_rad2_eta_tree cfg {2} .id (Or.inl rfl) (by intro h; cases h) (by intro h; cases h)
            [RestDagSpec.deriv 2 cfg]
            Shards.nliRestGLFVCVK4y4subcrit.m0_d3F_box Shards.nliRestGLFVCVK4y4subcrit.m0_d3F_tree
            Shards.nliRestGLFVCVK4y4subcrit.m0_d3F_ok_any
            (by intro s hs; simp at hs; subst hs; exact Or.inl ⟨2, by simp, rfl⟩)
            ⟨by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_d3F_box, vec6, qrToQ_toR],
             by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_d3F_box, vec6, qrToQ_toR],
             fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_d3F_box, vec6, qrToQ_toR],
             fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_d3F_box, vec6, qrToQ_toR]⟩
            (hlm_box _ (by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_d3F_box, vec6, qrToQ_toR])
              (by norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_d3F_box, vec6, qrToQ_toR])
              (fun i h0 h1 => by fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | norm_num [Shards.nliRestGLFVCVK4y4subcrit.m0_d3F_box, vec6, qrToQ_toR]))
            (vec6 y1 y2 b3 y4 y5 y6)
            (fun i => by
              fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4y4subcrit.m0_d3F_box, vec6, qrToQ_toR] <;>
                constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat, sqrt8_le_rat])
            (hdom_sub b3 y4 y5 (le_of_lt hb3l) (le_trans hb3h h3h) h4l h4h h5l h5h)
          rcases h with hF | ⟨k, hk, hD⟩ | hR | hE
          · exact Or.inl hF
          · simp at hk; subst hk; exact Or.inr (Or.inl hD)
          · exact Or.inr (Or.inr (Or.inl hR))
          · exact Or.inr (Or.inr (Or.inr hE)))
      rcases hres with hF | hR | hE
      · rw [cfgSubcrit_eq] at hF; exact Or.inl (by linarith)
      · exact Or.inr (Or.inr hR)
      · exact Or.inr (Or.inl hE)

/-! ## 2. `nliRestGLFVCVK4` Sub-Cases -/

private noncomputable def cfgG (b0 b1 b2 b3 b4 b5 : Bool) : RestFormulaCfg :=
  ⟨⟨1, 0⟩, vec6 b0 b1 b2 b3 b4 b5, ⟨0, 0⟩, ⟨0, 0⟩, false⟩

private theorem cfgG_eq (b0 b1 b2 b3 b4 b5 : Bool) (x : Fin 6 → ℝ) :
    restGamma4F (cfgG b0 b1 b2 b3 b4 b5) x = gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun := by
  unfold restGamma4F cfgG; simp [qrToQ_toR]

/-! ### 2D. Master Theorem `nliRestGLFVCVK4` (All 32 Subboxes) -/

private theorem glfv_i4_0_wt1 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 * hminus ≤ y3) (h3h : y3 ≤ Real.sqrt 8)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  by_cases h3m : y3 ≤ 2 * hplus
  · have hq := CloseW0B.nliRestQITNPEA1_1_0 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h
      (by simp [bank_QITNPEA1lo]; exact h3l) (by simp [bank_QITNPEA1hi]; exact h3m)
      (by simp [bank_QITNPEA1lo]; exact h4l) (by simp [bank_QITNPEA1hi]; exact h4h) h5l h5h h6l h6h
    simp only [bankGenMid, show (1 : ℕ) = 1 from rfl, ↓reduceIte, show (0 : ℕ) ≠ 1 from by decide] at hq
    rcases hq with hF | hR
    · exact Or.inl (by linarith)
    · exact Or.inr hR
  · have hq := CloseW0B.nliRestQITNPEA1_2_0 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h
      (by simp [bank_QITNPEA1lo]; exact le_of_not_ge h3m) (by simp [bank_QITNPEA1hi]; exact h3h)
      (by simp [bank_QITNPEA1lo]; exact h4l) (by simp [bank_QITNPEA1hi]; exact h4h) h5l h5h h6l h6h
    simp only [bankGenMid, show (2 : ℕ) ≠ 1 from by decide, show (0 : ℕ) ≠ 1 from by decide, ↓reduceIte] at hq
    rcases hq with hF | hR
    · exact Or.inl (by linarith)
    · exact Or.inr hR

private theorem glfv_i4_1_wt0 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 * hminus ≤ y4) (h4h : y4 ≤ Real.sqrt 8) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  by_cases h4m : y4 ≤ 2 * hplus
  · have ha := CloseW0A1.nliRestGLFVCVK4a8328676778 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4m h5l h5h h6l h6h
    have hb := CloseW0A1.nliRestGLFVCVK4a8328676778 y4 y2 y6 y1 y5 y3 h4l h4m h2l h2h h6l h6h h1l h1h h5l h5h h3l h3h
    rw [gamma4fgcy_p426153, rad2X_p426153] at hb
    rcases ha with haF | haR
    · rcases hb with hbF | hbR
      · unfold betaBumpForceY at haF hbF
        exact Or.inl (by linarith)
      · exact Or.inr hbR
    · exact Or.inr haR
  · have hq := CloseW0A1.nliRestQITNPEA9939613598 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h (le_of_not_ge h4m) h4h h5l h5h h6l h6h
    have hd := Kepler.NliBanks8.nliRestGCKBQEA y1 y2 y3 y4 y5 y6 h1l h1h h2l (le_trans h2h two_hminus_le_sqrt8)
      h3l (le_trans h3h two_hminus_le_sqrt8) (le_trans two_le_two_hminus h4l) h4h
      h5l (le_trans h5h two_hminus_le_sqrt8) h6l (le_trans h6h two_hminus_le_sqrt8)
    rcases hq with hF | hR
    · exact Or.inl (by linarith)
    · exact Or.inr hR

private theorem glfv_i4_1_wt1 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 * hminus ≤ y3) (h3h : y3 ≤ Real.sqrt 8)
    (h4l : 2 * hminus ≤ y4) (h4h : y4 ≤ Real.sqrt 8) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  by_cases h3m : y3 ≤ 2 * hplus
  · by_cases h4m : y4 ≤ 2 * hplus
    · have hq := CloseW0B.nliRestQITNPEA1_1_1 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h
        (by simp [bank_QITNPEA1lo]; exact h3l) (by simp [bank_QITNPEA1hi]; exact h3m)
        (by simp [bank_QITNPEA1lo]; exact h4l) (by simp [bank_QITNPEA1hi]; exact h4m) h5l h5h h6l h6h
      simp only [bankGenMid, show (1 : ℕ) = 1 from rfl, ↓reduceIte] at hq
      rcases hq with hF | hR; exact Or.inl (by linarith); exact Or.inr hR
    · have hq := Kepler.Text.QitnpeaTermMerge.merge_bank_QITNPEA1_1_2 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h
        (by simp [bank_QITNPEA1lo]; exact h3l) (by simp [bank_QITNPEA1hi]; exact h3m)
        (by simp [bank_QITNPEA1lo]; exact le_of_not_ge h4m) (by simp [bank_QITNPEA1hi]; exact h4h) h5l h5h h6l h6h
      simp only [bankGenMid, show (1 : ℕ) = 1 from rfl, show (2 : ℕ) ≠ 1 from by decide, ↓reduceIte] at hq
      rcases hq with hF | hR; exact Or.inl (by linarith); exact Or.inr hR
  · by_cases h4m : y4 ≤ 2 * hplus
    · have hq := Kepler.NliBanks3.nliRestQITNPEA1_2_1 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h
        (by simp [bank_QITNPEA1lo]; exact le_of_not_ge h3m) (by simp [bank_QITNPEA1hi]; exact h3h)
        (by simp [bank_QITNPEA1lo]; exact h4l) (by simp [bank_QITNPEA1hi]; exact h4m) h5l h5h h6l h6h
      simp only [bankGenMid, show (1 : ℕ) = 1 from rfl, show (2 : ℕ) ≠ 1 from by decide, ↓reduceIte] at hq
      rcases hq with hF | hR; exact Or.inl (by linarith); exact Or.inr hR
    · have hq := Kepler.NliBanks3.nliRestQITNPEA1_2_2 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h
        (by simp [bank_QITNPEA1lo]; exact le_of_not_ge h3m) (by simp [bank_QITNPEA1hi]; exact h3h)
        (by simp [bank_QITNPEA1lo]; exact le_of_not_ge h4m) (by simp [bank_QITNPEA1hi]; exact h4h) h5l h5h h6l h6h
      simp only [bankGenMid, show (2 : ℕ) ≠ 1 from by decide, ↓reduceIte] at hq
      rcases hq with hF | hR; exact Or.inl (by linarith); exact Or.inr hR

theorem nliRestGLFVCVK4 : bank_GLFVCVK4 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have lift : ∀ {P Q R : Prop}, (P ∨ R) → P ∨ Q ∨ R := fun h => h.elim Or.inl (fun r => Or.inr (Or.inr r))
  have hpartA : ∀ (b : CBox6) (t : RestTree) (hok : checkRestTreeAny [] [.rad2Gt2] [] .id b t)
      (hb : BoxOK b) (x : Fin 6 → ℝ) (hx : (tBox b).mem x) (hdom : RestCornerDom x),
      gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun > 0 ∨
        yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := fun b t hok hb x hx hdom =>
    Or.inr (eval_partA_rad2 b t hok hb x hx hdom)
  have hpA_0_0101 : ∀ a2 a3 a4 a5 a6, 2 * hminus ≤ a2 → a2 ≤ Real.sqrt 8 → 2 ≤ a3 → a3 ≤ 2 * hminus →
      2 ≤ a4 → a4 ≤ 2 * hminus → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 * hminus ≤ a6 → a6 ≤ Real.sqrt 8 →
      gamma4fgcy y1 a2 a3 a4 a5 a6 lmfun > 0 ∨ yOfX rad2X y1 a2 a3 a4 a5 a6 > 2 := fun a2 a3 a4 a5 a6 ha2l ha2h ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h =>
    hpartA Shards.nliRestGLFVCVK4.partA_i4_0_0101_box Shards.nliRestGLFVCVK4.partA_i4_0_0101_tree Shards.nliRestGLFVCVK4.partA_i4_0_0101_ok_any
      ⟨by norm_num [Shards.nliRestGLFVCVK4.partA_i4_0_0101_box, vec6, qrToQ_toR],
       by norm_num [Shards.nliRestGLFVCVK4.partA_i4_0_0101_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partA_i4_0_0101_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partA_i4_0_0101_box, vec6, qrToQ_toR]⟩
      (vec6 y1 a2 a3 a4 a5 a6)
      (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partA_i4_0_0101_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_hplus_rat, sqrt8_le_rat])
      (restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by simp only [vec6]; linarith [two_hplus_eq]) (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] <;> constructor <;> linarith [two_le_two_hminus, two_hplus_le_sqrt8, two_hminus_le_sqrt8]))
  have hpA_0_0111 : ∀ a2 a3 a4 a5 a6, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 * hminus ≤ a3 → a3 ≤ Real.sqrt 8 →
      2 ≤ a4 → a4 ≤ 2 * hminus → 2 * hminus ≤ a5 → a5 ≤ Real.sqrt 8 → 2 * hminus ≤ a6 → a6 ≤ Real.sqrt 8 →
      gamma4fgcy y1 a2 a3 a4 a5 a6 lmfun > 0 ∨ yOfX rad2X y1 a2 a3 a4 a5 a6 > 2 := fun a2 a3 a4 a5 a6 ha2l ha2h ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h =>
    hpartA Shards.nliRestGLFVCVK4.partA_i4_0_0111_box Shards.nliRestGLFVCVK4.partA_i4_0_0111_tree Shards.nliRestGLFVCVK4.partA_i4_0_0111_ok_any
      ⟨by norm_num [Shards.nliRestGLFVCVK4.partA_i4_0_0111_box, vec6, qrToQ_toR],
       by norm_num [Shards.nliRestGLFVCVK4.partA_i4_0_0111_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partA_i4_0_0111_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partA_i4_0_0111_box, vec6, qrToQ_toR]⟩
      (vec6 y1 a2 a3 a4 a5 a6)
      (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partA_i4_0_0111_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_hplus_rat, sqrt8_le_rat])
      (restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by simp only [vec6]; linarith [two_hplus_eq]) (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] <;> constructor <;> linarith [two_le_two_hminus, two_hplus_le_sqrt8, two_hminus_le_sqrt8]))
  have hpA_0_1111 : ∀ a2 a3 a4 a5 a6, 2 * hminus ≤ a2 → a2 ≤ Real.sqrt 8 → 2 * hminus ≤ a3 → a3 ≤ Real.sqrt 8 →
      2 ≤ a4 → a4 ≤ 2 * hminus → 2 * hminus ≤ a5 → a5 ≤ Real.sqrt 8 → 2 * hminus ≤ a6 → a6 ≤ Real.sqrt 8 →
      gamma4fgcy y1 a2 a3 a4 a5 a6 lmfun > 0 ∨ yOfX rad2X y1 a2 a3 a4 a5 a6 > 2 := fun a2 a3 a4 a5 a6 ha2l ha2h ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h =>
    hpartA Shards.nliRestGLFVCVK4.partA_i4_0_1111_box Shards.nliRestGLFVCVK4.partA_i4_0_1111_tree Shards.nliRestGLFVCVK4.partA_i4_0_1111_ok_any
      ⟨by norm_num [Shards.nliRestGLFVCVK4.partA_i4_0_1111_box, vec6, qrToQ_toR],
       by norm_num [Shards.nliRestGLFVCVK4.partA_i4_0_1111_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partA_i4_0_1111_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partA_i4_0_1111_box, vec6, qrToQ_toR]⟩
      (vec6 y1 a2 a3 a4 a5 a6)
      (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partA_i4_0_1111_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_hplus_rat, sqrt8_le_rat])
      (restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by simp only [vec6]; linarith [two_hplus_eq]) (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] <;> constructor <;> linarith [two_le_two_hminus, two_hplus_le_sqrt8, two_hminus_le_sqrt8]))
  have hpA_1_0011 : ∀ a2 a3 a4 a5 a6, 2 * hminus ≤ a2 → a2 ≤ Real.sqrt 8 → 2 * hminus ≤ a3 → a3 ≤ Real.sqrt 8 →
      2 * hminus ≤ a4 → a4 ≤ Real.sqrt 8 → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
      gamma4fgcy y1 a2 a3 a4 a5 a6 lmfun > 0 ∨ yOfX rad2X y1 a2 a3 a4 a5 a6 > 2 := fun a2 a3 a4 a5 a6 ha2l ha2h ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h =>
    hpartA Shards.nliRestGLFVCVK4.partA_i4_1_0011_box Shards.nliRestGLFVCVK4.partA_i4_1_0011_tree Shards.nliRestGLFVCVK4.partA_i4_1_0011_ok_any
      ⟨by norm_num [Shards.nliRestGLFVCVK4.partA_i4_1_0011_box, vec6, qrToQ_toR],
       by norm_num [Shards.nliRestGLFVCVK4.partA_i4_1_0011_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partA_i4_1_0011_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partA_i4_1_0011_box, vec6, qrToQ_toR]⟩
      (vec6 y1 a2 a3 a4 a5 a6)
      (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partA_i4_1_0011_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_hplus_rat, sqrt8_le_rat])
      (restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by simp only [vec6]; linarith [two_hplus_eq]) (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] <;> constructor <;> linarith [two_le_two_hminus, two_hplus_le_sqrt8, two_hminus_le_sqrt8]))
  have hpA_1_0101 : ∀ a2 a3 a4 a5 a6, 2 * hminus ≤ a2 → a2 ≤ Real.sqrt 8 → 2 ≤ a3 → a3 ≤ 2 * hminus →
      2 * hminus ≤ a4 → a4 ≤ Real.sqrt 8 → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 * hminus ≤ a6 → a6 ≤ Real.sqrt 8 →
      gamma4fgcy y1 a2 a3 a4 a5 a6 lmfun > 0 ∨ yOfX rad2X y1 a2 a3 a4 a5 a6 > 2 := fun a2 a3 a4 a5 a6 ha2l ha2h ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h =>
    hpartA Shards.nliRestGLFVCVK4.partA_i4_1_0101_box Shards.nliRestGLFVCVK4.partA_i4_1_0101_tree Shards.nliRestGLFVCVK4.partA_i4_1_0101_ok_any
      ⟨by norm_num [Shards.nliRestGLFVCVK4.partA_i4_1_0101_box, vec6, qrToQ_toR],
       by norm_num [Shards.nliRestGLFVCVK4.partA_i4_1_0101_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partA_i4_1_0101_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partA_i4_1_0101_box, vec6, qrToQ_toR]⟩
      (vec6 y1 a2 a3 a4 a5 a6)
      (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partA_i4_1_0101_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_hplus_rat, sqrt8_le_rat])
      (restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by simp only [vec6]; linarith [two_hplus_eq]) (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] <;> constructor <;> linarith [two_le_two_hminus, two_hplus_le_sqrt8, two_hminus_le_sqrt8]))
  have hpA_1_0110 : ∀ a2 a3 a4 a5 a6, 2 * hminus ≤ a2 → a2 ≤ Real.sqrt 8 → 2 ≤ a3 → a3 ≤ 2 * hminus →
      2 * hminus ≤ a4 → a4 ≤ Real.sqrt 8 → 2 * hminus ≤ a5 → a5 ≤ Real.sqrt 8 → 2 ≤ a6 → a6 ≤ 2 * hminus →
      gamma4fgcy y1 a2 a3 a4 a5 a6 lmfun > 0 ∨ yOfX rad2X y1 a2 a3 a4 a5 a6 > 2 := fun a2 a3 a4 a5 a6 ha2l ha2h ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h =>
    hpartA Shards.nliRestGLFVCVK4.partA_i4_1_0110_box Shards.nliRestGLFVCVK4.partA_i4_1_0110_tree Shards.nliRestGLFVCVK4.partA_i4_1_0110_ok_any
      ⟨by norm_num [Shards.nliRestGLFVCVK4.partA_i4_1_0110_box, vec6, qrToQ_toR],
       by norm_num [Shards.nliRestGLFVCVK4.partA_i4_1_0110_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partA_i4_1_0110_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partA_i4_1_0110_box, vec6, qrToQ_toR]⟩
      (vec6 y1 a2 a3 a4 a5 a6)
      (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partA_i4_1_0110_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_hplus_rat, sqrt8_le_rat])
      (restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by simp only [vec6]; linarith [two_hplus_eq]) (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] <;> constructor <;> linarith [two_le_two_hminus, two_hplus_le_sqrt8, two_hminus_le_sqrt8]))
  have hpA_1_0111 : ∀ a2 a3 a4 a5 a6, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 * hminus ≤ a3 → a3 ≤ Real.sqrt 8 →
      2 * hminus ≤ a4 → a4 ≤ Real.sqrt 8 → 2 * hminus ≤ a5 → a5 ≤ Real.sqrt 8 → 2 * hminus ≤ a6 → a6 ≤ Real.sqrt 8 →
      gamma4fgcy y1 a2 a3 a4 a5 a6 lmfun > 0 ∨ yOfX rad2X y1 a2 a3 a4 a5 a6 > 2 := fun a2 a3 a4 a5 a6 ha2l ha2h ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h =>
    hpartA Shards.nliRestGLFVCVK4.partA_i4_1_0111_box Shards.nliRestGLFVCVK4.partA_i4_1_0111_tree Shards.nliRestGLFVCVK4.partA_i4_1_0111_ok_any
      ⟨by norm_num [Shards.nliRestGLFVCVK4.partA_i4_1_0111_box, vec6, qrToQ_toR],
       by norm_num [Shards.nliRestGLFVCVK4.partA_i4_1_0111_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partA_i4_1_0111_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partA_i4_1_0111_box, vec6, qrToQ_toR]⟩
      (vec6 y1 a2 a3 a4 a5 a6)
      (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partA_i4_1_0111_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_hplus_rat, sqrt8_le_rat])
      (restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by simp only [vec6]; linarith [two_hplus_eq]) (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] <;> constructor <;> linarith [two_le_two_hminus, two_hplus_le_sqrt8, two_hminus_le_sqrt8]))
  have hpA_1_1111 : ∀ a2 a3 a4 a5 a6, 2 * hminus ≤ a2 → a2 ≤ Real.sqrt 8 → 2 * hminus ≤ a3 → a3 ≤ Real.sqrt 8 →
      2 * hminus ≤ a4 → a4 ≤ Real.sqrt 8 → 2 * hminus ≤ a5 → a5 ≤ Real.sqrt 8 → 2 * hminus ≤ a6 → a6 ≤ Real.sqrt 8 →
      gamma4fgcy y1 a2 a3 a4 a5 a6 lmfun > 0 ∨ yOfX rad2X y1 a2 a3 a4 a5 a6 > 2 := fun a2 a3 a4 a5 a6 ha2l ha2h ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h =>
    hpartA Shards.nliRestGLFVCVK4.partA_i4_1_1111_box Shards.nliRestGLFVCVK4.partA_i4_1_1111_tree Shards.nliRestGLFVCVK4.partA_i4_1_1111_ok_any
      ⟨by norm_num [Shards.nliRestGLFVCVK4.partA_i4_1_1111_box, vec6, qrToQ_toR],
       by norm_num [Shards.nliRestGLFVCVK4.partA_i4_1_1111_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partA_i4_1_1111_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partA_i4_1_1111_box, vec6, qrToQ_toR]⟩
      (vec6 y1 a2 a3 a4 a5 a6)
      (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partA_i4_1_1111_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_hplus_rat, sqrt8_le_rat])
      (restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by simp only [vec6]; linarith [two_hplus_eq]) (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] <;> constructor <;> linarith [two_le_two_hminus, two_hplus_le_sqrt8, two_hminus_le_sqrt8]))
  -- Split all 5 non-y1 coords at 2*hminus (32 subboxes)
  by_cases h4s : y4 ≤ 2 * hminus
  · -- b4 = 0 (y4 ∈ S)
    by_cases h2s : y2 ≤ 2 * hminus <;> by_cases h3s : y3 ≤ 2 * hminus <;>
      by_cases h5s : y5 ≤ 2 * hminus <;> by_cases h6s : y6 ≤ 2 * hminus
    · -- 0000: M × S^5 (Part E1 inner + Part E2 outer)
      by_cases hin : y2 ≤ 103 / 50 ∧ y3 ≤ 103 / 50 ∧ y4 ≤ 103 / 50 ∧ y5 ≤ 103 / 50 ∧ y6 ≤ 103 / 50
      · rcases CloseW1BPartE.partE1_inner y1 y2 y3 y4 y5 y6 h1l h1h h2l hin.1 h3l hin.2.1 h4l hin.2.2.1 h5l hin.2.2.2.1 h6l hin.2.2.2.2 with hF | hN
        · exact Or.inl hF
        · exact Or.inr (Or.inl hN)
      · have hout : 103 / 50 ≤ y2 ∨ 103 / 50 ≤ y3 ∨ 103 / 50 ≤ y4 ∨ 103 / 50 ≤ y5 ∨ 103 / 50 ≤ y6 := by
          by_contra h; push Not at h; exact hin ⟨le_of_lt h.1, le_of_lt h.2.1, le_of_lt h.2.2.1, le_of_lt h.2.2.2.1, le_of_lt h.2.2.2.2⟩
        exact lift (CloseW1BPartE.partE2_outer y1 y2 y3 y4 y5 y6 h1l h1h h2l h2s h3l h3s h4l h4s h5l h5s h6l h6s hout)
    · -- 0001: cOxIdx2 -> 0100
      exact lift (gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx2, vec6] using glfv_i4_0_wt1 y1 y5 y6 y4 y2 y3 h1l h1h h5l h5s (le_of_not_ge h6s) h6h h4l h4s h2l h2s h3l h3s))
    · -- 0010: cOxIdx3 -> 0100
      exact lift (gamma4_rad2_V4_goal cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx3, vec6] using glfv_i4_0_wt1 y1 y6 y5 y4 y3 y2 h1l h1h h6l h6s (le_of_not_ge h5s) h5h h4l h4s h3l h3s h2l h2s))
    · -- 0011: cOxIdx2 -> 1100 (Part C 0011)
      exact lift (gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx2, vec6] using CloseW1BPartC.partC_0011 y1 y5 y6 y4 y2 y3 h1l h1h (le_of_not_ge h5s) h5h (le_of_not_ge h6s) h6h h4l h4s h2l h2s h3l h3s))
    · -- 0100: wt1
      exact lift (glfv_i4_0_wt1 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2s (le_of_not_ge h3s) h3h h4l h4s h5l h5s h6l h6s)
    · -- 0101: cOxIdx1 -> 1010 (Part C 0110)
      exact lift (gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx1, vec6] using CloseW1BPartC.partC_0110 y1 y3 y2 y4 y6 y5 h1l h1h (le_of_not_ge h3s) h3h h2l h2s h4l h4s (le_of_not_ge h6s) h6h h5l h5s))
    · -- 0110: cOxIdx1 -> 1001 (Part A 0101)
      exact lift (gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx1, vec6] using hpA_0_0101 y3 y2 y4 y6 y5 (le_of_not_ge h3s) h3h h2l h2s h4l h4s h6l h6s (le_of_not_ge h5s) h5h))
    · -- 0111: Part A 0111
      exact lift (hpA_0_0111 y2 y3 y4 y5 y6 h2l h2s (le_of_not_ge h3s) h3h h4l h4s (le_of_not_ge h5s) h5h (le_of_not_ge h6s) h6h)
    · -- 1000: cOxIdx1 -> 0100
      exact lift (gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx1, vec6] using glfv_i4_0_wt1 y1 y3 y2 y4 y6 y5 h1l h1h h3l h3s (le_of_not_ge h2s) h2h h4l h4s h6l h6s h5l h5s))
    · -- 1001: Part A 0101
      exact lift (hpA_0_0101 y2 y3 y4 y5 y6 (le_of_not_ge h2s) h2h h3l h3s h4l h4s h5l h5s (le_of_not_ge h6s) h6h)
    · -- 1010: Part C 0110
      exact lift (CloseW1BPartC.partC_0110 y1 y2 y3 y4 y5 y6 h1l h1h (le_of_not_ge h2s) h2h h3l h3s h4l h4s (le_of_not_ge h5s) h5h h6l h6s)
    · -- 1011: cOxIdx1 -> 0111
      exact lift (gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx1, vec6] using hpA_0_0111 y3 y2 y4 y6 y5 h3l h3s (le_of_not_ge h2s) h2h h4l h4s (le_of_not_ge h6s) h6h (le_of_not_ge h5s) h5h))
    · -- 1100: Part C 0011
      exact lift (CloseW1BPartC.partC_0011 y1 y2 y3 y4 y5 y6 h1l h1h (le_of_not_ge h2s) h2h (le_of_not_ge h3s) h3h h4l h4s h5l h5s h6l h6s)
    · -- 1101: cOxIdx2 -> 0111
      exact lift (gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx2, vec6] using hpA_0_0111 y5 y6 y4 y2 y3 h5l h5s (le_of_not_ge h6s) h6h h4l h4s (le_of_not_ge h2s) h2h (le_of_not_ge h3s) h3h))
    · -- 1110: cOxIdx3 -> 0111
      exact lift (gamma4_rad2_V4_goal cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx3, vec6] using hpA_0_0111 y6 y5 y4 y3 y2 h6l h6s (le_of_not_ge h5s) h5h h4l h4s (le_of_not_ge h3s) h3h (le_of_not_ge h2s) h2h))
    · -- 1111: Part A 1111
      exact lift (hpA_0_1111 y2 y3 y4 y5 y6 (le_of_not_ge h2s) h2h (le_of_not_ge h3s) h3h h4l h4s (le_of_not_ge h5s) h5h (le_of_not_ge h6s) h6h)
  · -- b4 = 1 (y4 ∈ ML)
    have h4g : 2 * hminus ≤ y4 := le_of_not_ge h4s
    by_cases h2s : y2 ≤ 2 * hminus <;> by_cases h3s : y3 ≤ 2 * hminus <;>
      by_cases h5s : y5 ≤ 2 * hminus <;> by_cases h6s : y6 ≤ 2 * hminus
    · exact lift (glfv_i4_1_wt0 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2s h3l h3s h4g h4h h5l h5s h6l h6s)
    · exact lift (gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx2, vec6] using glfv_i4_1_wt1 y1 y5 y6 y4 y2 y3 h1l h1h h5l h5s (le_of_not_ge h6s) h6h h4g h4h h2l h2s h3l h3s))
    · exact lift (gamma4_rad2_V4_goal cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx3, vec6] using glfv_i4_1_wt1 y1 y6 y5 y4 y3 y2 h1l h1h h6l h6s (le_of_not_ge h5s) h5h h4g h4h h3l h3s h2l h2s))
    · exact lift (gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx2, vec6] using hpA_1_0011 y5 y6 y4 y2 y3 (le_of_not_ge h5s) h5h (le_of_not_ge h6s) h6h h4g h4h h2l h2s h3l h3s))
    · exact lift (glfv_i4_1_wt1 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2s (le_of_not_ge h3s) h3h h4g h4h h5l h5s h6l h6s)
    · exact lift (gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx1, vec6] using hpA_1_0110 y3 y2 y4 y6 y5 (le_of_not_ge h3s) h3h h2l h2s h4g h4h (le_of_not_ge h6s) h6h h5l h5s))
    · exact lift (gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx1, vec6] using hpA_1_0101 y3 y2 y4 y6 y5 (le_of_not_ge h3s) h3h h2l h2s h4g h4h h6l h6s (le_of_not_ge h5s) h5h))
    · exact lift (hpA_1_0111 y2 y3 y4 y5 y6 h2l h2s (le_of_not_ge h3s) h3h h4g h4h (le_of_not_ge h5s) h5h (le_of_not_ge h6s) h6h)
    · exact lift (gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx1, vec6] using glfv_i4_1_wt1 y1 y3 y2 y4 y6 y5 h1l h1h h3l h3s (le_of_not_ge h2s) h2h h4g h4h h6l h6s h5l h5s))
    · exact lift (hpA_1_0101 y2 y3 y4 y5 y6 (le_of_not_ge h2s) h2h h3l h3s h4g h4h h5l h5s (le_of_not_ge h6s) h6h)
    · exact lift (hpA_1_0110 y2 y3 y4 y5 y6 (le_of_not_ge h2s) h2h h3l h3s h4g h4h (le_of_not_ge h5s) h5h h6l h6s)
    · exact lift (gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx1, vec6] using hpA_1_0111 y3 y2 y4 y6 y5 h3l h3s (le_of_not_ge h2s) h2h h4g h4h (le_of_not_ge h6s) h6h (le_of_not_ge h5s) h5h))
    · exact lift (hpA_1_0011 y2 y3 y4 y5 y6 (le_of_not_ge h2s) h2h (le_of_not_ge h3s) h3h h4g h4h h5l h5s h6l h6s)
    · exact lift (gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx2, vec6] using hpA_1_0111 y5 y6 y4 y2 y3 h5l h5s (le_of_not_ge h6s) h6h h4g h4h (le_of_not_ge h2s) h2h (le_of_not_ge h3s) h3h))
    · exact lift (gamma4_rad2_V4_goal cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1 y2 y3 y4 y5 y6) (by
        simpa [permAct, cOxIdx3, vec6] using hpA_1_0111 y6 y5 y4 y3 y2 h6l h6s (le_of_not_ge h5s) h5h h4g h4h (le_of_not_ge h3s) h3h (le_of_not_ge h2s) h2h))
    · exact lift (hpA_1_1111 y2 y3 y4 y5 y6 (le_of_not_ge h2s) h2h (le_of_not_ge h3s) h3h h4g h4h (le_of_not_ge h5s) h5h (le_of_not_ge h6s) h6h)

end Kepler.Nli.RestCompact.CloseW1B
