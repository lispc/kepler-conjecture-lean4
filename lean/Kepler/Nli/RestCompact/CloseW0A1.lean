/-
Kepler.Nli.RestCompact.CloseW0A1 — Unconditional True-Standard-Three Closure
of W0 Group A1 (4 active `Rest` debts):
1. `nliRestGLFVCVK4a8328676778`
2. `nliRestQITNPEA9939613598`
3. `nliRestQITNPEA5400790175b`
4. `nliRestQITNPEA3848804089`

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
import Kepler.Nli.RestCompact.CombinatorsW0
import Kepler.Nli.Banks.Rest.NliBanks8
import Kepler.Nli.RestCompact.Shards.nliRestGLFVCVK4a8328676778
import Kepler.Nli.RestCompact.Shards.nliRestQITNPEA9939613598
import Kepler.Nli.RestCompact.Shards.nliRestQITNPEA5400790175b
import Kepler.Nli.RestCompact.Shards.nliRestQITNPEA3848804089

namespace Kepler.Nli.RestCompact.CloseW0A1

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QR.toQ)
open Kepler.OxIslandBridge
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.RestCompact.SharedW0
open Kepler.Nli.RestCompact.CombinatorsW0

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 400000

/-! ## Local Helpers -/

theorem two_le_two_hminus : (2 : ℝ) ≤ 2 * hminus := by
  linarith [nb17_two_hminus_bounds.1]

private theorem two_hminus_le_two_hplus : 2 * hminus ≤ 2 * hplus := by
  linarith [two_hminus_lt_two_h0, two_h0_lt_two_hplus]

theorem eval_gamma4_id_rad2 (cfg : RestFormulaCfg) (box : CBox6) (tree : RestTree)
    (hok : checkRestTreeAny [mkRestGamma4Nodes cfg] [.rad2Gt2] [] .id box tree)
    (h0l : (2.4635 : ℝ) ≤ (qrToQ (box.lo 0) : ℝ))
    (h0h : (qrToQ (box.hi 0) : ℝ) ≤ 2.6508)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (box.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, (qrToQ (box.hi i) : ℝ) ≤ 22627417 / 8000000)
    (hlm : ∀ x : Fin 6 → ℝ, (tBox box).mem x → ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (x : Fin 6 → ℝ) (hx : (tBox box).mem x) (hdom : RestCornerDom x) :
    0 < restGamma4F cfg x ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := gamma4_tree_sound_any cfg [.rad2Gt2] [] .id box tree hok
    (fun _ => restBoxDom_of_rat h0l hlo) (tBox_pos_of_ge2 hlo) (tBox_del_of_wide8001 h0l h0h hlo hhi)
    hlm trivial x hx (fun _ => hdom)
  rcases h with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
  · simp only [List.mem_singleton] at hF; subst hF; exact Or.inl hFp
  · simp only [List.mem_singleton] at hcg; subst hcg; exact Or.inr hcgp
  · cases ho

theorem eval_gamma4_sym_norad2 (cfg : RestFormulaCfg) (sym : SymGroupKind)
    (box : CBox6) (tree : RestTree)
    (hok : checkRestTreeAny [mkRestGamma4Nodes cfg] [] [] sym box tree)
    (h0l : (2.4635 : ℝ) ≤ (qrToQ (box.lo 0) : ℝ))
    (h0h : (qrToQ (box.hi 0) : ℝ) ≤ 2.6508)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (box.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, (qrToQ (box.hi i) : ℝ) ≤ 22627417 / 8000000)
    (hlm : ∀ x : Fin 6 → ℝ, (tBox box).mem x → ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (x : Fin 6 → ℝ) (hx : (tBox box).mem x) :
    0 < restGamma4F cfg x := by
  have hsym : SymInvariant sym (RestTreeGoal [restGamma4F cfg] [] []) := by
    have hp : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
        ∀ z : Fin 6 → ℝ, RestTreeGoal [restGamma4F cfg] [] [] (permAct p z) →
          RestTreeGoal [restGamma4F cfg] [] [] z := fun p hp z hz => by
      rcases hz with ⟨F, hF, hFp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
      · simp only [List.mem_singleton] at hF; subst hF
        exact Or.inl ⟨restGamma4F cfg, List.mem_singleton.mpr rfl, by rwa [restGamma4F_perm_V4 cfg p hp z] at hFp⟩
      · cases hc
      · cases ho
    cases sym with
    | id => trivial
    | v4 => exact ⟨hp cOxIdx1 (Or.inl rfl), hp cOxIdx2 (Or.inr (Or.inl rfl)), hp cOxIdx3 (Or.inr (Or.inr rfl))⟩
    | z2_12_45 => exact hp cOxIdx1 (Or.inl rfl)
    | z2_14_25 => exact hp cOxIdx2 (Or.inr (Or.inl rfl))
    | z2_15_24 => exact hp cOxIdx3 (Or.inr (Or.inr rfl))
  have h := gamma4_tree_sound_any cfg [] [] sym box tree hok
    (fun h => absurd rfl h) (tBox_pos_of_ge2 hlo) (tBox_del_of_wide8001 h0l h0h hlo hhi)
    hlm hsym x hx (fun h => absurd rfl h)
  rcases h with ⟨F, hF, hFp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
  · simp only [List.mem_singleton] at hF; subst hF; exact hFp
  · cases hc
  · cases ho

theorem eval_deriv_v4_rad2 (axis : Fin 6) (hax : axis = 0 ∨ axis = 3)
    (cfg : RestFormulaCfg)
    (hlm_v4 : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (box : CBox6) (tree : RestTree)
    (hok : checkRestTreeAny [mkRestDerivNodes axis cfg] [.rad2Gt2] [] .v4 box tree)
    (h0l : (2.4635 : ℝ) ≤ (qrToQ (box.lo 0) : ℝ))
    (h0h : (qrToQ (box.hi 0) : ℝ) ≤ 2.6508)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (box.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, (qrToQ (box.hi i) : ℝ) ≤ 22627417 / 8000000)
    (x : Fin 6 → ℝ) (hx : (tBox box).mem x) (hdom : RestCornerDom x) :
    0 < restDerivTarget axis cfg x ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have hsym_p : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ z : Fin 6 → ℝ, RestTreeGoal [restDerivTarget axis cfg] [.rad2Gt2] [] (permAct p z) →
        RestTreeGoal [restDerivTarget axis cfg] [.rad2Gt2] [] z := fun p hp z hz => by
    rcases hz with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
    · simp only [List.mem_singleton] at hF; subst hF
      have hlm_p : ∀ i : Fin 6, cfg.lmMask (p i) = cfg.lmMask i := fun i => by
        rcases hp with rfl | rfl | rfl <;> fin_cases i <;>
          simp [cOxIdx1, cOxIdx2, cOxIdx3, vec6, hlm_v4.1, hlm_v4.2.1, hlm_v4.2.2.1, hlm_v4.2.2.2]
      have hfix : p axis = axis := by rcases hp with rfl | rfl | rfl <;> rcases hax with rfl | rfl <;> rfl
      have hEq := restDerivTarget_perm_V4_all axis cfg p hp hlm_p z
      rw [hfix] at hEq
      exact Or.inl ⟨restDerivTarget axis cfg, List.mem_singleton.mpr rfl, by rwa [hEq] at hFp⟩
    · simp only [List.mem_singleton] at hcg; subst hcg
      exact Or.inr (Or.inl ⟨.rad2Gt2, List.mem_singleton.mpr rfl, by
        dsimp only [cornerGuardProp] at hcgp ⊢; rwa [(v4_perm_invariants p hp z).2.1] at hcgp⟩)
    · cases ho
  have h := restDeriv_tree_sound_any axis cfg [.rad2Gt2] [] .v4 box tree hok
    (fun _ => restBoxDom_of_rat h0l hlo) (tBox_pos_of_ge2 hlo) (tBox_del_of_wide8001 h0l h0h hlo hhi)
    ⟨hsym_p cOxIdx1 (Or.inl rfl), hsym_p cOxIdx2 (Or.inr (Or.inl rfl)), hsym_p cOxIdx3 (Or.inr (Or.inr rfl))⟩
    x hx (fun _ => hdom)
  rcases h with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
  · simp only [List.mem_singleton] at hF; subst hF; exact Or.inl hFp
  · simp only [List.mem_singleton] at hcg; subst hcg; exact Or.inr hcgp
  · cases ho

theorem eval_deriv_v4_norad2 (axis : Fin 6) (hax : axis = 0 ∨ axis = 3)
    (cfg : RestFormulaCfg)
    (hlm_v4 : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (box : CBox6) (tree : RestTree)
    (hok : checkRestTreeAny [mkRestDerivNodes axis cfg] [] [] .v4 box tree)
    (h0l : (2.4635 : ℝ) ≤ (qrToQ (box.lo 0) : ℝ))
    (h0h : (qrToQ (box.hi 0) : ℝ) ≤ 2.6508)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (box.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, (qrToQ (box.hi i) : ℝ) ≤ 22627417 / 8000000)
    (x : Fin 6 → ℝ) (hx : (tBox box).mem x) :
    0 < restDerivTarget axis cfg x := by
  have hsym_p : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ z : Fin 6 → ℝ, RestTreeGoal [restDerivTarget axis cfg] [] [] (permAct p z) →
        RestTreeGoal [restDerivTarget axis cfg] [] [] z := fun p hp z hz => by
    rcases hz with ⟨F, hF, hFp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
    · simp only [List.mem_singleton] at hF; subst hF
      have hlm_p : ∀ i : Fin 6, cfg.lmMask (p i) = cfg.lmMask i := fun i => by
        rcases hp with rfl | rfl | rfl <;> fin_cases i <;>
          simp [cOxIdx1, cOxIdx2, cOxIdx3, vec6, hlm_v4.1, hlm_v4.2.1, hlm_v4.2.2.1, hlm_v4.2.2.2]
      have hfix : p axis = axis := by rcases hp with rfl | rfl | rfl <;> rcases hax with rfl | rfl <;> rfl
      have hEq := restDerivTarget_perm_V4_all axis cfg p hp hlm_p z
      rw [hfix] at hEq
      exact Or.inl ⟨restDerivTarget axis cfg, List.mem_singleton.mpr rfl, by rwa [hEq] at hFp⟩
    · cases hc
    · cases ho
  have h := restDeriv_tree_sound_any axis cfg [] [] .v4 box tree hok
    (fun h => absurd rfl h) (tBox_pos_of_ge2 hlo) (tBox_del_of_wide8001 h0l h0h hlo hhi)
    ⟨hsym_p cOxIdx1 (Or.inl rfl), hsym_p cOxIdx2 (Or.inr (Or.inl rfl)), hsym_p cOxIdx3 (Or.inr (Or.inr rfl))⟩
    x hx (fun h => absurd rfl h)
  rcases h with ⟨F, hF, hFp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
  · simp only [List.mem_singleton] at hF; subst hF; exact hFp
  · cases hc
  · cases ho

/-! ## 1. `nliRestGLFVCVK4a8328676778` -/

theorem nliRestGLFVCVK4a8328676778 : bank_GLFVCVK4a8328676778 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have h2d : ∀ a1 a4 : ℝ, 2 * hminus ≤ a1 → a1 ≤ 2 * hplus → 2 * hminus ≤ a4 → a4 ≤ 2 * hplus →
      gamma4fgcy a1 2 2 a4 2 2 lmfun / 2 + betaBumpForceY a1 2 2 a4 2 2 > 0 ∨
        yOfX rad2X a1 2 2 a4 2 2 > 2 := by
    intro a1 a4 ha1l ha1h ha4l ha4h
    open Kepler.Nli.RestCompact.Shards.nliRestGLFVCVK4a8328676778 in
    have hdom : RestCornerDom (vec6 a1 2 2 a4 2 2) :=
      restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by simp only [vec6]; linarith [two_hplus_eq])
        (fun i => by fin_cases i <;> simp only [vec6] <;>
          first
          | exact ⟨by linarith [nb17_two_hminus_bounds.1], le_trans ha1h two_hplus_le_sqrt8⟩
          | exact ⟨by linarith [nb17_two_hminus_bounds.1], le_trans ha4h two_hplus_le_sqrt8⟩
          | exact ⟨le_rfl, by linarith [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]⟩)
    have hcfg_eq : ∀ b0 b3 : Bool,
        restGamma4F ⟨⟨1, 1⟩, vec6 b0 true true b3 true true, ⟨0, 0⟩, ⟨0, 0⟩, true⟩ (vec6 a1 2 2 a4 2 2) =
          gamma4fgcy a1 2 2 a4 2 2 lmfun / 2 + betaBumpForceY a1 2 2 a4 2 2 := fun b0 b3 => by
      unfold restGamma4F; simp only [vec6, qrToQ_toR, ↓reduceIte]; ring
    by_cases h1m : a1 ≤ 2 * h0
    · by_cases h4m : a4 ≤ 2 * h0
      · have hr := eval_gamma4_id_rad2 ⟨⟨1, 1⟩, vec6 true true true true true true, ⟨0, 0⟩, ⟨0, 0⟩, true⟩
          t_2D_m1m1_box t_2D_m1m1_tree t_2D_m1m1_ok_any
          (by simp [t_2D_m1m1_box, vec6, qrToQ_toR]; norm_num)
          (by simp [t_2D_m1m1_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [t_2D_m1m1_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [t_2D_m1m1_box, vec6, qrToQ_toR] <;> norm_num)
          (fun x hx i => by
            have hxi := hx i; fin_cases i <;> simp [tBox, t_2D_m1m1_box, vec6, qrToQ_toR] at hxi ⊢ <;>
              linarith [two_h0_rat])
          (vec6 a1 2 2 a4 2 2)
          (fun i => by fin_cases i <;> simp [tBox, t_2D_m1m1_box, vec6, qrToQ_toR] <;>
            constructor <;> linarith [two_hminus_lo_rat, two_h0_rat])
          hdom
        rwa [hcfg_eq true true] at hr
      · have hr := eval_gamma4_id_rad2 ⟨⟨1, 1⟩, vec6 true true true false true true, ⟨0, 0⟩, ⟨0, 0⟩, true⟩
          t_2D_m1m0_box t_2D_m1m0_tree t_2D_m1m0_ok_any
          (by simp [t_2D_m1m0_box, vec6, qrToQ_toR]; norm_num)
          (by simp [t_2D_m1m0_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [t_2D_m1m0_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [t_2D_m1m0_box, vec6, qrToQ_toR] <;> norm_num)
          (fun x hx i => by
            have hxi := hx i; fin_cases i <;> simp [tBox, t_2D_m1m0_box, vec6, qrToQ_toR] at hxi ⊢ <;>
              linarith [two_h0_rat])
          (vec6 a1 2 2 a4 2 2)
          (fun i => by fin_cases i <;> simp [tBox, t_2D_m1m0_box, vec6, qrToQ_toR] <;>
            constructor <;> linarith [two_hminus_lo_rat, two_h0_rat, two_hplus_rat])
          hdom
        rwa [hcfg_eq true false] at hr
    · by_cases h4m : a4 ≤ 2 * h0
      · have hr := eval_gamma4_id_rad2 ⟨⟨1, 1⟩, vec6 false true true true true true, ⟨0, 0⟩, ⟨0, 0⟩, true⟩
          t_2D_m0m1_box t_2D_m0m1_tree t_2D_m0m1_ok_any
          (by simp [t_2D_m0m1_box, vec6, qrToQ_toR]; norm_num)
          (by simp [t_2D_m0m1_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [t_2D_m0m1_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [t_2D_m0m1_box, vec6, qrToQ_toR] <;> norm_num)
          (fun x hx i => by
            have hxi := hx i; fin_cases i <;> simp [tBox, t_2D_m0m1_box, vec6, qrToQ_toR] at hxi ⊢ <;>
              linarith [two_h0_rat])
          (vec6 a1 2 2 a4 2 2)
          (fun i => by fin_cases i <;> simp [tBox, t_2D_m0m1_box, vec6, qrToQ_toR] <;>
            constructor <;> linarith [two_hminus_lo_rat, two_h0_rat, two_hplus_rat])
          hdom
        rwa [hcfg_eq false true] at hr
      · have hr := eval_gamma4_id_rad2 ⟨⟨1, 1⟩, vec6 false true true false true true, ⟨0, 0⟩, ⟨0, 0⟩, true⟩
          t_2D_m0m0_box t_2D_m0m0_tree t_2D_m0m0_ok_any
          (by simp [t_2D_m0m0_box, vec6, qrToQ_toR]; norm_num)
          (by simp [t_2D_m0m0_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [t_2D_m0m0_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [t_2D_m0m0_box, vec6, qrToQ_toR] <;> norm_num)
          (fun x hx i => by
            have hxi := hx i; fin_cases i <;> simp [tBox, t_2D_m0m0_box, vec6, qrToQ_toR] at hxi ⊢ <;>
              linarith [two_h0_rat])
          (vec6 a1 2 2 a4 2 2)
          (fun i => by fin_cases i <;> simp [tBox, t_2D_m0m0_box, vec6, qrToQ_toR] <;>
            constructor <;> linarith [two_hminus_lo_rat, two_h0_rat, two_hplus_rat])
          hdom
        rwa [hcfg_eq false false] at hr
  have hsh := sh_DFERM_MSSMSS (fun a1 a4 => betaBumpForceY a1 2 2 a4 2 2) h2d
    y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  simpa only [betaBumpForceY] using hsh

/-! ## 2. `nliRestQITNPEA9939613598` -/

private noncomputable def cfg9939 (b0 : Bool) : RestFormulaCfg :=
  ⟨⟨1, 0⟩, vec6 b0 true true false true true, ⟨-609451, 99999999⟩, ⟨-457511, 99999999⟩, false⟩

private theorem cfg9939_eq (b0 : Bool) (y1 y2 y3 y4 y5 y6 : ℝ) :
    restGamma4F (cfg9939 b0) (vec6 y1 y2 y3 y4 y5 y6) =
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun - 0.00457511 - 0.00609451 * dihY y1 y2 y3 y4 y5 y6 := by
  unfold restGamma4F cfg9939; simp only [vec6, qrToQ_toR, Bool.false_eq_true, ↓reduceIte]; norm_num; ring

theorem nliRestQITNPEA9939613598 : bank_QITNPEA9939613598 := by
  open Kepler.Nli.RestCompact.Shards.nliRestQITNPEA9939613598 in
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hdom_gen : ∀ a1 a2 a3 a4 a5 a6 : ℝ, 2 * hminus ≤ a1 → a1 ≤ 2 * hplus →
      2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
      2 * hplus ≤ a4 → a4 ≤ Real.sqrt 8 → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
      RestCornerDom (vec6 a1 a2 a3 a4 a5 a6) := fun a1 a2 a3 a4 a5 a6 ha1l ha1h ha2l ha2h ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h =>
    restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by simp only [vec6]; linarith [two_hplus_eq])
      (fun i => by fin_cases i <;> simp only [vec6] <;>
        first
        | exact ⟨by linarith [nb17_two_hminus_bounds.1], le_trans ha1h two_hplus_le_sqrt8⟩
        | exact ⟨by linarith [two_hplus_eq], ha4h⟩
        | exact ⟨by assumption, le_trans (by assumption) two_hminus_le_sqrt8⟩)
  -- Step 1: m1 band (y1 ∈ [2*hminus, 2*h0]) via 7-tree V4 cascade
  have hm1 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, 2 * hminus ≤ a1 → a1 ≤ 2 * h0 →
      2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
      2 * hplus ≤ a4 → a4 ≤ Real.sqrt 8 → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
      gamma4fgcy a1 a2 a3 a4 a5 a6 lmfun - 0.00457511 - 0.00609451 * dihY a1 a2 a3 a4 a5 a6 > 0 ∨
        yOfX rad2X a1 a2 a3 a4 a5 a6 > 2 := by
    intro a1 a2 a3 a4 a5 a6 ha1l ha1h ha2l ha2h ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h
    have ha1_hplus : a1 ≤ 2 * hplus := le_trans ha1h (le_of_lt two_h0_lt_two_hplus)
    have hrun : ∀ (S : Finset (Fin 6)) (specs : List RestDagSpec) (box : CBox6) (tree : RestTree),
        checkRestTreeAny (specs.map RestDagSpec.mkFn) [.rad2Gt2] [] .v4 box tree →
        (∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5) →
        (∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → i ∉ S → (qrToQ (box.hi i) : ℝ) ≤ 2) →
        (∀ s ∈ specs, ∃ k ∈ S, s = .deriv k (cfg9939 true)) →
        (2.4635 : ℝ) ≤ (qrToQ (box.lo 0) : ℝ) → (qrToQ (box.hi 0) : ℝ) ≤ 2.6508 →
        (∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (box.lo i) : ℝ)) →
        (∀ i : Fin 6, (qrToQ (box.hi i) : ℝ) ≤ 22627417 / 8000000) →
        ∀ (x : Fin 6 → ℝ), (tBox box).mem x → RestCornerDom x → (∀ k ∈ S, 2 < x k) →
        0 < restGamma4F (cfg9939 true) x + 0 ∨ (∃ k ∈ S, 0 < restDerivTarget k (cfg9939 true) x) ∨
          (true = true ∧ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) :=
      fun S specs box tree hok hS hpin hs h0l' h0h' hlo' hhi' x hx hd hgt => by
      have hev := fermat_v4_rad2_face_eval (cfg9939 true) S specs box tree hok hS hpin
        ⟨rfl, rfl, rfl, rfl⟩ (fun s hsm => Or.inl (hs s hsm)) h0l' h0h' hlo' hhi'
        (fun s hsm => by obtain ⟨_, _, rfl⟩ := hs s hsm; trivial) x hx hd hgt
      rcases hev with ⟨hm, _⟩ | hD | hR
      · obtain ⟨_, _, hc⟩ := hs _ hm; cases hc
      · exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr ⟨rfl, hR⟩)
    have hbase : 0 < restGamma4F (cfg9939 true) (vec6 a1 2 2 a4 2 2) + 0 ∨
        (true = true ∧ yOfX rad2X a1 2 2 a4 2 2 > 2) := by
      have hev := gamma4_tree_sound_any (cfg9939 true) [.rad2Gt2] [] .v4 m1_p2356_fbase_box m1_p2356_fbase_tree
        m1_p2356_fbase_ok_any
        (fun _ => restBoxDom_of_rat (by simp [m1_p2356_fbase_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_p2356_fbase_box, vec6, qrToQ_toR] <;> norm_num))
        (tBox_pos_of_ge2 (fun i => by fin_cases i <;> simp [m1_p2356_fbase_box, vec6, qrToQ_toR] <;> norm_num))
        (tBox_del_of_wide8001 (by simp [m1_p2356_fbase_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m1_p2356_fbase_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_p2356_fbase_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m1_p2356_fbase_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by
          have hxi := hx i; fin_cases i <;> simp [tBox, m1_p2356_fbase_box, cfg9939, vec6, qrToQ_toR] at hxi ⊢ <;>
            linarith [two_h0_rat])
        (by
          have hp : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
              ∀ z : Fin 6 → ℝ, RestTreeGoal [restGamma4F (cfg9939 true)] [.rad2Gt2] [] (permAct p z) →
                RestTreeGoal [restGamma4F (cfg9939 true)] [.rad2Gt2] [] z := fun p hp z hz => by
            rcases hz with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
            · simp only [List.mem_singleton] at hF; subst hF
              exact Or.inl ⟨restGamma4F (cfg9939 true), List.mem_singleton.mpr rfl,
                by rwa [restGamma4F_perm_V4 (cfg9939 true) p hp z] at hFp⟩
            · simp only [List.mem_singleton] at hcg; subst hcg
              exact Or.inr (Or.inl ⟨.rad2Gt2, List.mem_singleton.mpr rfl,
                by dsimp only [cornerGuardProp] at hcgp ⊢; rwa [(v4_perm_invariants p hp z).2.1] at hcgp⟩)
            · cases ho
          exact ⟨hp cOxIdx1 (Or.inl rfl), hp cOxIdx2 (Or.inr (Or.inl rfl)), hp cOxIdx3 (Or.inr (Or.inr rfl))⟩)
        (vec6 a1 2 2 a4 2 2)
        (fun i => by fin_cases i <;> simp [tBox, m1_p2356_fbase_box, vec6, qrToQ_toR] <;>
          constructor <;> linarith [two_hminus_lo_rat, two_h0_rat, two_hplus_rat, sqrt8_le_rat])
        (fun _ => hdom_gen a1 2 2 a4 2 2 ha1l ha1_hplus le_rfl two_le_two_hminus le_rfl two_le_two_hminus
          ha4l ha4h le_rfl two_le_two_hminus le_rfl two_le_two_hminus)
      rcases hev with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
      · simp only [List.mem_singleton] at hF; subst hF; exact Or.inl (by linarith)
      · simp only [List.mem_singleton] at hcg; subst hcg; exact Or.inr ⟨rfl, hcgp⟩
      · cases ho
    have hcas := v4_fermat_cascade_4 (cfg9939 true) true (fun _ _ => 0) a1 a4
      (by linarith [nb17_two_hminus_bounds.1]) (by linarith [two_h0_eq])
      (by linarith [two_hplus_eq]) ha4h
      (by simp [cfg9939, vec6]; exact ha1h) (by simp [cfg9939, vec6]; linarith [two_h0_lt_two_hplus])
      ⟨rfl, rfl, rfl, rfl⟩ hbase
      (fun b6 hb6l hb6h => by
        have r := hrun {5} [.deriv 5 (cfg9939 true)] m1_p235_f6_box m1_p235_f6_tree m1_p235_f6_ok_any
          (by intro k hk; simp at hk; simp [hk])
          (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [m1_p235_f6_box, vec6, qrToQ_toR] at hni ⊢)
          (by intro s hs; simp at hs; subst hs; exact ⟨5, by decide, rfl⟩)
          (by simp [m1_p235_f6_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m1_p235_f6_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_p235_f6_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m1_p235_f6_box, vec6, qrToQ_toR] <;> norm_num)
          (vec6 a1 2 2 a4 2 b6)
          (fun i => by fin_cases i <;> simp [tBox, m1_p235_f6_box, vec6, qrToQ_toR] <;>
            constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat, sqrt8_le_rat])
          (hdom_gen a1 2 2 a4 2 b6 ha1l ha1_hplus le_rfl two_le_two_hminus le_rfl two_le_two_hminus
            ha4l ha4h le_rfl two_le_two_hminus (le_of_lt hb6l) hb6h)
          (by intro k hk; simp at hk; subst hk; exact hb6l)
        rcases r with hF | ⟨k, hk, hD⟩ | hR
        · exact Or.inl hF
        · simp at hk; subst hk; exact Or.inr (Or.inl hD)
        · exact Or.inr (Or.inr hR))
      (fun b5 b6 hb5l hb5h hb6l hb6h => hrun {4, 5} [.deriv 4 (cfg9939 true)] m1_p23_f56_box m1_p23_f56_tree m1_p23_f56_ok_any
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
        (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [m1_p23_f56_box, vec6, qrToQ_toR] at hni ⊢)
        (by intro s hs; simp at hs; subst hs; exact ⟨4, by decide, rfl⟩)
        (by simp [m1_p23_f56_box, vec6, qrToQ_toR]; norm_num)
        (by simp [m1_p23_f56_box, vec6, qrToQ_toR]; norm_num)
        (fun i => by fin_cases i <;> simp [m1_p23_f56_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [m1_p23_f56_box, vec6, qrToQ_toR] <;> norm_num)
        (vec6 a1 2 2 a4 b5 b6)
        (fun i => by fin_cases i <;> simp [tBox, m1_p23_f56_box, vec6, qrToQ_toR] <;>
          constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat, sqrt8_le_rat])
        (hdom_gen a1 2 2 a4 b5 b6 ha1l ha1_hplus le_rfl two_le_two_hminus le_rfl two_le_two_hminus
          ha4l ha4h (le_of_lt hb5l) hb5h (le_of_lt hb6l) hb6h)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption))
      (fun b3 b6 hb3l hb3h hb6l hb6h => hrun {2, 5} [.deriv 2 (cfg9939 true)] m1_p25_f36_box m1_p25_f36_tree m1_p25_f36_ok_any
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
        (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [m1_p25_f36_box, vec6, qrToQ_toR] at hni ⊢)
        (by intro s hs; simp at hs; subst hs; exact ⟨2, by decide, rfl⟩)
        (by simp [m1_p25_f36_box, vec6, qrToQ_toR]; norm_num)
        (by simp [m1_p25_f36_box, vec6, qrToQ_toR]; norm_num)
        (fun i => by fin_cases i <;> simp [m1_p25_f36_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [m1_p25_f36_box, vec6, qrToQ_toR] <;> norm_num)
        (vec6 a1 2 b3 a4 2 b6)
        (fun i => by fin_cases i <;> simp [tBox, m1_p25_f36_box, vec6, qrToQ_toR] <;>
          constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat, sqrt8_le_rat])
        (hdom_gen a1 2 b3 a4 2 b6 ha1l ha1_hplus le_rfl two_le_two_hminus (le_of_lt hb3l) hb3h
          ha4l ha4h le_rfl two_le_two_hminus (le_of_lt hb6l) hb6h)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption))
      (fun b3 b5 hb3l hb3h hb5l hb5h => hrun {2, 4} [.deriv 2 (cfg9939 true)] m1_p26_f35_box m1_p26_f35_tree m1_p26_f35_ok_any
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
        (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [m1_p26_f35_box, vec6, qrToQ_toR] at hni ⊢)
        (by intro s hs; simp at hs; subst hs; exact ⟨2, by decide, rfl⟩)
        (by simp [m1_p26_f35_box, vec6, qrToQ_toR]; norm_num)
        (by simp [m1_p26_f35_box, vec6, qrToQ_toR]; norm_num)
        (fun i => by fin_cases i <;> simp [m1_p26_f35_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [m1_p26_f35_box, vec6, qrToQ_toR] <;> norm_num)
        (vec6 a1 2 b3 a4 b5 2)
        (fun i => by fin_cases i <;> simp [tBox, m1_p26_f35_box, vec6, qrToQ_toR] <;>
          constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat, sqrt8_le_rat])
        (hdom_gen a1 2 b3 a4 b5 2 ha1l ha1_hplus le_rfl two_le_two_hminus (le_of_lt hb3l) hb3h
          ha4l ha4h (le_of_lt hb5l) hb5h le_rfl two_le_two_hminus)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption))
      (fun b3 b5 b6 hb3l hb3h hb5l hb5h hb6l hb6h =>
        hrun {2, 4, 5} [.deriv 2 (cfg9939 true), .deriv 4 (cfg9939 true)] m1_p2_f356_box m1_p2_f356_tree m1_p2_f356_ok_any
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simp)
        (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [m1_p2_f356_box, vec6, qrToQ_toR] at hni ⊢)
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact ⟨2, by decide, rfl⟩; exact ⟨4, by decide, rfl⟩)
        (by simp [m1_p2_f356_box, vec6, qrToQ_toR]; norm_num)
        (by simp [m1_p2_f356_box, vec6, qrToQ_toR]; norm_num)
        (fun i => by fin_cases i <;> simp [m1_p2_f356_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [m1_p2_f356_box, vec6, qrToQ_toR] <;> norm_num)
        (vec6 a1 2 b3 a4 b5 b6)
        (fun i => by fin_cases i <;> simp [tBox, m1_p2_f356_box, vec6, qrToQ_toR] <;>
          constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat, sqrt8_le_rat])
        (hdom_gen a1 2 b3 a4 b5 b6 ha1l ha1_hplus le_rfl two_le_two_hminus (le_of_lt hb3l) hb3h
          ha4l ha4h (le_of_lt hb5l) hb5h (le_of_lt hb6l) hb6h)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> assumption))
      (fun b2 b3 b5 b6 hb2l hb2h hb3l hb3h hb5l hb5h hb6l hb6h =>
        hrun {1, 2, 4, 5} [.deriv 1 (cfg9939 true), .deriv 2 (cfg9939 true)] m1_pnone_f2356_box m1_pnone_f2356_tree m1_pnone_f2356_ok_any
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> simp)
        (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp at hni)
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact ⟨1, by decide, rfl⟩; exact ⟨2, by decide, rfl⟩)
        (by simp [m1_pnone_f2356_box, vec6, qrToQ_toR]; norm_num)
        (by simp [m1_pnone_f2356_box, vec6, qrToQ_toR]; norm_num)
        (fun i => by fin_cases i <;> simp [m1_pnone_f2356_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [m1_pnone_f2356_box, vec6, qrToQ_toR] <;> norm_num)
        (vec6 a1 b2 b3 a4 b5 b6)
        (fun i => by fin_cases i <;> simp [tBox, m1_pnone_f2356_box, vec6, qrToQ_toR] <;>
          constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat, sqrt8_le_rat])
        (hdom_gen a1 b2 b3 a4 b5 b6 ha1l ha1_hplus (le_of_lt hb2l) hb2h (le_of_lt hb3l) hb3h
          ha4l ha4h (le_of_lt hb5l) hb5h (le_of_lt hb6l) hb6h)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> assumption))
      a2 a3 a5 a6 ha2l ha2h ha3l ha3h ha5l ha5h ha6l ha6h
    rcases hcas with hF | ⟨_, hR⟩
    · rw [add_zero, cfg9939_eq] at hF; exact Or.inl hF
    · exact Or.inr hR
  -- Step 2: split y1 ≤ 2*h0 vs y1 ≥ 2*h0 (pinned down to 2*h0 via m0_y1pin_d1)
  by_cases hy1 : y1 ≤ 2 * h0
  · exact hm1 y1 y2 y3 y4 y5 y6 h1l hy1 h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  · have hpin := pin_axis_down_left 0 (cfg9939 false) (c_const := 0)
      (G := fun y => yOfX rad2X (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) > 2)
      (a := vec6 (2 * h0) y2 y3 y4 y5 y6) (b := vec6 (2 * hplus) y2 y3 y4 y5 y6)
      (fun y hy i => by
        have hdom := hdom_gen (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
          (by have h0 := (hy 0).1; simp only [vec6] at h0; linarith [two_hminus_lt_two_h0]) (by simpa only [vec6] using (hy 0).2)
          (by have := (hy 1).1; simpa [vec6] using le_trans h2l this)
          (by have := (hy 1).2; simpa [vec6] using le_trans this h2h)
          (by have := (hy 2).1; simpa [vec6] using le_trans h3l this)
          (by have := (hy 2).2; simpa [vec6] using le_trans this h3h)
          (by have := (hy 3).1; simpa [vec6] using le_trans h4l this)
          (by have := (hy 3).2; simpa [vec6] using le_trans this h4h)
          (by have := (hy 4).1; simpa [vec6] using le_trans h5l this)
          (by have := (hy 4).2; simpa [vec6] using le_trans this h5h)
          (by have := (hy 5).1; simpa [vec6] using le_trans h6l this)
          (by have := (hy 5).2; simpa [vec6] using le_trans this h6h)
        have hi := (hdom.2.2.1 i).1; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] at hi <;> linarith)
      (fun y hy =>
        (hdom_gen (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
          (by have h0 := (hy 0).1; simp only [vec6] at h0; linarith [two_hminus_lt_two_h0]) (by simpa only [vec6] using (hy 0).2)
          (by have := (hy 1).1; simpa [vec6] using le_trans h2l this)
          (by have := (hy 1).2; simpa [vec6] using le_trans this h2h)
          (by have := (hy 2).1; simpa [vec6] using le_trans h3l this)
          (by have := (hy 2).2; simpa [vec6] using le_trans this h3h)
          (by have := (hy 3).1; simpa [vec6] using le_trans h4l this)
          (by have := (hy 3).2; simpa [vec6] using le_trans this h4h)
          (by have := (hy 4).1; simpa [vec6] using le_trans h5l this)
          (by have := (hy 4).2; simpa [vec6] using le_trans this h5h)
          (by have := (hy 5).1; simpa [vec6] using le_trans h6l this)
          (by have := (hy 5).2; simpa [vec6] using le_trans this h6h)).2.2.2)
      (fun y hy i => by
        fin_cases i <;> simp [cfg9939, vec6]
        · exact (hy 0).1
        · have := (hy 1).2; simp [vec6] at this; linarith [two_hminus_lt_two_h0]
        · have := (hy 2).2; simp [vec6] at this; linarith [two_hminus_lt_two_h0]
        · have := (hy 3).1; simp [vec6] at this; linarith [two_h0_lt_two_hplus]
        · have := (hy 4).2; simp [vec6] at this; linarith [two_hminus_lt_two_h0]
        · have := (hy 5).2; simp [vec6] at this; linarith [two_hminus_lt_two_h0])
      (fun _ _ hlt _ => by simpa [vec6] using hlt)
      (fun y z hzy hyb _ hGz =>
        have hdom_of : ∀ w : Fin 6 → ℝ, (∀ i : Fin 6, vec6 (2 * h0) y2 y3 y4 y5 y6 i ≤ w i ∧ w i ≤ vec6 (2 * hplus) y2 y3 y4 y5 y6 i) → RestCornerDom w :=
          fun w hw => by
            have heq : w = vec6 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) := by funext i; fin_cases i <;> rfl
            rw [heq]
            exact hdom_gen (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
              (by have h0 := (hw 0).1; simp only [vec6] at h0; linarith [two_hminus_lt_two_h0]) (by simpa only [vec6] using (hw 0).2)
              (by have := (hw 1).1; simpa [vec6] using le_trans h2l this)
              (by have := (hw 1).2; simpa [vec6] using le_trans this h2h)
              (by have := (hw 2).1; simpa [vec6] using le_trans h3l this)
              (by have := (hw 2).2; simpa [vec6] using le_trans this h3h)
              (by have := (hw 3).1; simpa [vec6] using le_trans h4l this)
              (by have := (hw 3).2; simpa [vec6] using le_trans this h4h)
              (by have := (hw 4).1; simpa [vec6] using le_trans h5l this)
              (by have := (hw 4).2; simpa [vec6] using le_trans this h5h)
              (by have := (hw 5).1; simpa [vec6] using le_trans h6l this)
              (by have := (hw 5).2; simpa [vec6] using le_trans this h6h)
        rad2Gt2_downward
          (hdom_of y (fun i => ⟨le_trans (hzy i).1 (hzy i).2, hyb i⟩))
          (hdom_of z (fun i => ⟨(hzy i).1, le_trans (hzy i).2 (hyb i)⟩))
          (fun i => (hzy i).2) hGz)
      (fun y hy hy0 => by
        have hvec : y = vec6 (2 * h0) y2 y3 y4 y5 y6 := by
          funext i; fin_cases i
          · exact hy0
          · exact le_antisymm (hy 1).2 (hy 1).1
          · exact le_antisymm (hy 2).2 (hy 2).1
          · exact le_antisymm (hy 3).2 (hy 3).1
          · exact le_antisymm (hy 4).2 (hy 4).1
          · exact le_antisymm (hy 5).2 (hy 5).1
        rw [hvec, add_zero, cfg9939_eq]
        exact hm1 (2 * h0) y2 y3 y4 y5 y6 (le_of_lt two_hminus_lt_two_h0) le_rfl h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h)
      (fun y hy _ => by
        have hvec : y = vec6 (y 0) y2 y3 y4 y5 y6 := by
          funext i; fin_cases i
          · rfl
          · exact le_antisymm (hy 1).2 (hy 1).1
          · exact le_antisymm (hy 2).2 (hy 2).1
          · exact le_antisymm (hy 3).2 (hy 3).1
          · exact le_antisymm (hy 4).2 (hy 4).1
          · exact le_antisymm (hy 5).2 (hy 5).1
        have hdom_y : RestCornerDom y := by
          rw [hvec]
          exact hdom_gen (y 0) y2 y3 y4 y5 y6 (by have h0 := (hy 0).1; simp only [vec6] at h0; linarith [two_hminus_lt_two_h0]) (by simpa only [vec6] using (hy 0).2)
            h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
        have hd1 := eval_deriv_v4_rad2 0 (Or.inl rfl) (cfg9939 false) ⟨rfl, rfl, rfl, rfl⟩
          m0_y1pin_d1_box m0_y1pin_d1_tree m0_y1pin_d1_ok_any
          (by simp [m0_y1pin_d1_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m0_y1pin_d1_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m0_y1pin_d1_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m0_y1pin_d1_box, vec6, qrToQ_toR] <;> norm_num)
          y (by
            have h0l := (hy 0).1; have h0h := (hy 0).2; simp only [vec6] at h0l h0h
            rw [hvec]; intro i; fin_cases i <;> simp [tBox, m0_y1pin_d1_box, vec6, qrToQ_toR] <;>
              constructor <;> linarith [h0l, h0h, two_h0_rat, two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
          hdom_y
        rcases hd1 with hD | hR
        · exact Or.inr (Or.inr hD)
        · exact Or.inr (Or.inl hR))
      (vec6 y1 y2 y3 y4 y5 y6)
      (fun i => by fin_cases i <;> simp [vec6]; exact ⟨le_of_not_ge hy1, h1h⟩)
    rcases hpin with hF | hR
    · rw [add_zero, cfg9939_eq] at hF; exact Or.inl hF
    · exact Or.inr hR

/-! ## 3. `nliRestQITNPEA5400790175b` -/

theorem nliRestQITNPEA5400790175b : bank_QITNPEA5400790175b := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  rcases sh_GAMMA3F_0090 y1 y2 y6 h1l h1h h2l h2h h6l h6h with hg3 | heta
  · by_cases hy4 : y4 ≤ 2 * hplus
    · -- y4 ∈ [2*hminus, 2*hplus]: SH_DFERM_MSSMSS with c = -0.0017 + 3 2D trees + s4Swap14
      have h2d : ∀ a1 a4 : ℝ, 2 * hminus ≤ a1 → a1 ≤ 2 * hplus → 2 * hminus ≤ a4 → a4 ≤ 2 * hplus →
          gamma4fgcy a1 2 2 a4 2 2 lmfun / 2 + (-0.0017) > 0 ∨ yOfX rad2X a1 2 2 a4 2 2 > 2 := by
        open Kepler.Nli.RestCompact.Shards.nliRestQITNPEA5400790175b in
        have hdom_2d : ∀ a1 a4 : ℝ, 2 * hminus ≤ a1 → a1 ≤ 2 * hplus → 2 * hminus ≤ a4 → a4 ≤ 2 * hplus →
            RestCornerDom (vec6 a1 2 2 a4 2 2) := fun a1 a4 ha1l ha1h ha4l ha4h =>
          restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by simp only [vec6]; linarith [two_hplus_eq])
            (fun i => by fin_cases i <;> simp only [vec6] <;>
              first
              | exact ⟨by linarith [nb17_two_hminus_bounds.1], le_trans ha1h two_hplus_le_sqrt8⟩
              | exact ⟨by linarith [nb17_two_hminus_bounds.1], le_trans ha4h two_hplus_le_sqrt8⟩
              | exact ⟨le_rfl, by linarith [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]⟩)
        have hcfg_eq : ∀ b0 b3 : Bool, ∀ a1 a4 : ℝ,
            restGamma4F ⟨⟨1, 1⟩, vec6 b0 true true b3 true true, ⟨0, 0⟩, ⟨-17, 9999⟩, false⟩ (vec6 a1 2 2 a4 2 2) =
              gamma4fgcy a1 2 2 a4 2 2 lmfun / 2 + (-0.0017) := fun b0 b3 a1 a4 => by
          unfold restGamma4F; simp only [vec6, qrToQ_toR, Bool.false_eq_true, ↓reduceIte]; norm_num; ring
        have hm1m0 : ∀ a1 a4 : ℝ, 2 * hminus ≤ a1 → a1 ≤ 2 * h0 → 2 * h0 ≤ a4 → a4 ≤ 2 * hplus →
            gamma4fgcy a1 2 2 a4 2 2 lmfun / 2 + (-0.0017) > 0 ∨ yOfX rad2X a1 2 2 a4 2 2 > 2 := by
          intro a1 a4 ha1l ha1h ha4l ha4h
          have hr := eval_gamma4_id_rad2 ⟨⟨1, 1⟩, vec6 true true true false true true, ⟨0, 0⟩, ⟨-17, 9999⟩, false⟩
            t_2D_m1m0_box t_2D_m1m0_tree t_2D_m1m0_ok_any
            (by simp [t_2D_m1m0_box, vec6, qrToQ_toR]; norm_num)
            (by simp [t_2D_m1m0_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [t_2D_m1m0_box, vec6, qrToQ_toR] <;> norm_num)
            (fun i => by fin_cases i <;> simp [t_2D_m1m0_box, vec6, qrToQ_toR] <;> norm_num)
            (fun x hx i => by
              have hxi := hx i; fin_cases i <;> simp [tBox, t_2D_m1m0_box, vec6, qrToQ_toR] at hxi ⊢ <;>
                linarith [two_h0_rat])
            (vec6 a1 2 2 a4 2 2)
            (fun i => by fin_cases i <;> simp [tBox, t_2D_m1m0_box, vec6, qrToQ_toR] <;>
              constructor <;> linarith [two_hminus_lo_rat, two_h0_rat, two_hplus_rat])
            (hdom_2d a1 a4 ha1l (le_trans ha1h (le_of_lt two_h0_lt_two_hplus))
              (le_trans (le_of_lt two_hminus_lt_two_h0) ha4l) ha4h)
          rwa [hcfg_eq true false] at hr
        intro a1 a4 ha1l ha1h ha4l ha4h
        by_cases h1m : a1 ≤ 2 * h0
        · by_cases h4m : a4 ≤ 2 * h0
          · have hr := eval_gamma4_id_rad2 ⟨⟨1, 1⟩, vec6 true true true true true true, ⟨0, 0⟩, ⟨-17, 9999⟩, false⟩
              t_2D_m1m1_box t_2D_m1m1_tree t_2D_m1m1_ok_any
              (by simp [t_2D_m1m1_box, vec6, qrToQ_toR]; norm_num)
              (by simp [t_2D_m1m1_box, vec6, qrToQ_toR]; norm_num)
              (fun i => by fin_cases i <;> simp [t_2D_m1m1_box, vec6, qrToQ_toR] <;> norm_num)
              (fun i => by fin_cases i <;> simp [t_2D_m1m1_box, vec6, qrToQ_toR] <;> norm_num)
              (fun x hx i => by
                have hxi := hx i; fin_cases i <;> simp [tBox, t_2D_m1m1_box, vec6, qrToQ_toR] at hxi ⊢ <;>
                  linarith [two_h0_rat])
              (vec6 a1 2 2 a4 2 2)
              (fun i => by fin_cases i <;> simp [tBox, t_2D_m1m1_box, vec6, qrToQ_toR] <;>
                constructor <;> linarith [two_hminus_lo_rat, two_h0_rat])
              (hdom_2d a1 a4 ha1l ha1h ha4l ha4h)
            rwa [hcfg_eq true true] at hr
          · exact hm1m0 a1 a4 ha1l h1m (le_of_not_ge h4m) ha4h
        · by_cases h4m : a4 ≤ 2 * h0
          · have hr := hm1m0 a4 a1 ha4l h4m (le_of_not_ge h1m) ha1h
            rwa [gamma4fgcy_s4Swap14, rad2X_s4Swap14] at hr
          · have hr := eval_gamma4_id_rad2 ⟨⟨1, 1⟩, vec6 false true true false true true, ⟨0, 0⟩, ⟨-17, 9999⟩, false⟩
              t_2D_m0m0_box t_2D_m0m0_tree t_2D_m0m0_ok_any
              (by simp [t_2D_m0m0_box, vec6, qrToQ_toR]; norm_num)
              (by simp [t_2D_m0m0_box, vec6, qrToQ_toR]; norm_num)
              (fun i => by fin_cases i <;> simp [t_2D_m0m0_box, vec6, qrToQ_toR] <;> norm_num)
              (fun i => by fin_cases i <;> simp [t_2D_m0m0_box, vec6, qrToQ_toR] <;> norm_num)
              (fun x hx i => by
                have hxi := hx i; fin_cases i <;> simp [tBox, t_2D_m0m0_box, vec6, qrToQ_toR] at hxi ⊢ <;>
                  linarith [two_h0_rat])
              (vec6 a1 2 2 a4 2 2)
              (fun i => by fin_cases i <;> simp [tBox, t_2D_m0m0_box, vec6, qrToQ_toR] <;>
                constructor <;> linarith [two_h0_rat, two_hplus_rat])
              (hdom_2d a1 a4 ha1l ha1h ha4l ha4h)
            rwa [hcfg_eq false false] at hr
      rcases sh_DFERM_MSSMSS (fun _ _ => -0.0017) h2d y1 y2 y3 y4 y5 y6
          h1l h1h h2l h2h h3l h3h h4l hy4 h5l h5h h6l h6h with hg4 | hrad
      · left; unfold betaBumpLb; linarith
      · exact Or.inr (Or.inl hrad)
    · -- y4 ∈ [2*hplus, √8]: QITNPEA9939613598 + nliRestGCKBQEA + SH_GAMMA3F_0090
      have hdih := Kepler.NliBanks8.nliRestGCKBQEA y1 y2 y3 y4 y5 y6 h1l h1h
        h2l (le_trans h2h two_hminus_le_sqrt8) h3l (le_trans h3h two_hminus_le_sqrt8)
        (by linarith [two_le_two_hminus]) h4h
        h5l (le_trans h5h two_hminus_le_sqrt8) h6l (le_trans h6h two_hminus_le_sqrt8)
      rcases nliRestQITNPEA9939613598 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h
          (le_of_not_ge hy4) h4h h5l h5h h6l h6h with hg4 | hrad
      · left; unfold betaBumpLb; linarith
      · exact Or.inr (Or.inl hrad)
  · exact Or.inr (Or.inr heta)

/-! ## 4. `nliRestQITNPEA3848804089` -/

private noncomputable def cfg3848 (b0 : Bool) : RestFormulaCfg :=
  ⟨⟨1, 0⟩, vec6 b0 true true true true true, ⟨59741, 499999⟩, ⟨-161517, 999999⟩, false⟩

private theorem cfg3848_eq (b0 : Bool) (y1 y2 y3 y4 y5 y6 : ℝ) :
    restGamma4F (cfg3848 b0) (vec6 y1 y2 y3 y4 y5 y6) =
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun - 0.161517 + 0.119482 * dihY y1 y2 y3 y4 y5 y6 := by
  unfold restGamma4F cfg3848; simp only [vec6, qrToQ_toR, Bool.false_eq_true, ↓reduceIte]; norm_num; ring

/-- Reusable single-leaf `.id` evaluator for a pure `.k2t`/`.dualChol` `d4` leaf (ignores `symGrp` by `rfl`). -/
theorem eval_d4_leaf_id (cfg : RestFormulaCfg) (box : CBox6) (tree : RestTree)
    (hok : checkRestTreeAny [mkRestDerivNodes 4 cfg] [] [] .id box tree)
    (h0l : (2.4635 : ℝ) ≤ (qrToQ (box.lo 0) : ℝ))
    (h0h : (qrToQ (box.hi 0) : ℝ) ≤ 2.6508)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (box.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, (qrToQ (box.hi i) : ℝ) ≤ 22627417 / 8000000)
    (x : Fin 6 → ℝ) (hx : (tBox box).mem x) :
    0 < restDerivTarget 4 cfg x := by
  have h := restDeriv_tree_sound_any 4 cfg [] [] .id box tree hok
    (fun h => absurd rfl h) (tBox_pos_of_ge2 hlo) (tBox_del_of_wide8001 h0l h0h hlo hhi)
    trivial x hx (fun h => absurd rfl h)
  rcases h with ⟨F, hF, hFp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
  · simp only [List.mem_singleton] at hF; subst hF; exact hFp
  · cases hc
  · cases ho

theorem nliRestQITNPEA3848804089 : bank_QITNPEA3848804089 := by
  open Kepler.Nli.RestCompact.Shards.nliRestQITNPEA3848804089 in
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  -- Helper for `m1_y4eq2_p23_f56`: direct 1-DAG `V4` no-MC evaluation (no sub-shard dependence!)
  have hp23_f56 : ∀ a1 a5 a6 : ℝ, 2 * hminus ≤ a1 → a1 ≤ 2 * h0 →
      2 < a5 → a5 ≤ 2 * hminus → 2 < a6 → a6 ≤ 2 * hminus →
      ∃ k ∈ ({4, 5} : Finset (Fin 6)), 0 < restDerivTarget k (cfg3848 true) (vec6 a1 2 2 2 a5 a6) := by
    intro a1 a5 a6 ha1l ha1h ha5l ha5h ha6l ha6h
    have r := fermat_v4_norad2_face_eval_noMC (cfg3848 true) {4, 5} []
      [.deriv 4 (cfg3848 true)] m1_y4eq2_p23_f56_box m1_y4eq2_p23_f56_tree m1_y4eq2_p23_f56_ok_any
      (by decide +kernel) (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
      (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [m1_y4eq2_p23_f56_box, Kepler.Nli.RestCompact.Shards.nliRestQITNPEA3848804089_S02.m1_y4eq2_p23_f56_p0_b0, vec6, qrToQ_toR] at hni ⊢)
      ⟨rfl, rfl, rfl, rfl⟩
      (by intro s hs; simp at hs; subst hs; exact Or.inl ⟨4, by decide, rfl⟩)
      (by intro _ _ _ ⟨_, h, _⟩; cases h)
      (fun i => by fin_cases i <;> simp [m1_y4eq2_p23_f56_box, Kepler.Nli.RestCompact.Shards.nliRestQITNPEA3848804089_S02.m1_y4eq2_p23_f56_p0_b0, vec6, qrToQ_toR] <;> norm_num)
      (tBox_del_of_wide8001
        (by simp [m1_y4eq2_p23_f56_box, Kepler.Nli.RestCompact.Shards.nliRestQITNPEA3848804089_S02.m1_y4eq2_p23_f56_p0_b0, vec6, qrToQ_toR]; norm_num)
        (by simp [m1_y4eq2_p23_f56_box, Kepler.Nli.RestCompact.Shards.nliRestQITNPEA3848804089_S02.m1_y4eq2_p23_f56_p0_b0, vec6, qrToQ_toR]; norm_num)
        (fun i => by fin_cases i <;> simp [m1_y4eq2_p23_f56_box, Kepler.Nli.RestCompact.Shards.nliRestQITNPEA3848804089_S02.m1_y4eq2_p23_f56_p0_b0, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [m1_y4eq2_p23_f56_box, Kepler.Nli.RestCompact.Shards.nliRestQITNPEA3848804089_S02.m1_y4eq2_p23_f56_p0_b0, vec6, qrToQ_toR] <;> norm_num))
      (fun s hs => by simp at hs; subst hs; trivial)
      (vec6 a1 2 2 2 a5 a6)
      (fun i => by fin_cases i <;> simp [tBox, m1_y4eq2_p23_f56_box, Kepler.Nli.RestCompact.Shards.nliRestQITNPEA3848804089_S02.m1_y4eq2_p23_f56_p0_b0, vec6, qrToQ_toR] <;>
        constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
      (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption)
    rcases r with ⟨hmem, _⟩ | hD | ⟨_, ho, _⟩
    · simp at hmem
    · exact hD
    · cases ho
  -- Step 1: m1 on y4 = 2 via v4_fermat_cascade_4 (useRad2 = false)
  have hm1_y4eq2 : ∀ a1 a2 a3 a5 a6 : ℝ, 2 * hminus ≤ a1 → a1 ≤ 2 * h0 →
      2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
      2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
      0 < restGamma4F (cfg3848 true) (vec6 a1 a2 a3 2 a5 a6) := by
    intro a1 a2 a3 a5 a6 ha1l ha1h ha2l ha2h ha3l ha3h ha5l ha5h ha6l ha6h
    have hbase : 0 < restGamma4F (cfg3848 true) (vec6 a1 2 2 2 2 2) + 0 ∨
        (false = true ∧ yOfX rad2X a1 2 2 2 2 2 > 2) := Or.inl (by
      rw [add_zero]
      exact eval_gamma4_sym_norad2 (cfg3848 true) .v4 m1_y4eq2_p2356_fbase_box m1_y4eq2_p2356_fbase_tree
        m1_y4eq2_p2356_fbase_ok_any
        (by simp [m1_y4eq2_p2356_fbase_box, vec6, qrToQ_toR]; norm_num)
        (by simp [m1_y4eq2_p2356_fbase_box, vec6, qrToQ_toR]; norm_num)
        (fun i => by fin_cases i <;> simp [m1_y4eq2_p2356_fbase_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [m1_y4eq2_p2356_fbase_box, vec6, qrToQ_toR] <;> norm_num)
        (fun x hx i => by
          have hxi := hx i; fin_cases i <;> simp [tBox, m1_y4eq2_p2356_fbase_box, cfg3848, vec6, qrToQ_toR] at hxi ⊢ <;>
            linarith [two_h0_rat])
        (vec6 a1 2 2 2 2 2)
        (fun i => by fin_cases i <;> simp [tBox, m1_y4eq2_p2356_fbase_box, vec6, qrToQ_toR] <;>
          constructor <;> linarith [two_hminus_lo_rat, two_h0_rat]))
    have hcas := v4_fermat_cascade_4 (cfg3848 true) false (fun _ _ => 0) a1 2
      (by linarith [nb17_two_hminus_bounds.1]) (by linarith [two_h0_eq])
      le_rfl (by linarith [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1])
      (by simp [cfg3848, vec6]; exact ha1h) (by simp [cfg3848, vec6]; linarith [two_h0_eq])
      ⟨rfl, rfl, rfl, rfl⟩ hbase
      (fun b6 hb6l hb6h => by
        have r := fermat_v4_norad2_face_eval (cfg3848 true) {5}
          [.deriv 5 (cfg3848 true), .gamma4 (cfg3848 true)] m1_y4eq2_p235_f6_box m1_y4eq2_p235_f6_tree m1_y4eq2_p235_f6_ok_any
          (by decide) (by intro k hk; simp at hk; simp [hk])
          (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [m1_y4eq2_p235_f6_box, vec6, qrToQ_toR] at hni ⊢)
          ⟨rfl, rfl, rfl, rfl⟩
          (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨5, by decide, rfl⟩; exact Or.inr rfl)
          (by simp [m1_y4eq2_p235_f6_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m1_y4eq2_p235_f6_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4eq2_p235_f6_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4eq2_p235_f6_box, vec6, qrToQ_toR] <;> norm_num)
          (fun s hs => by
            simp at hs; rcases hs with rfl | rfl
            · trivial
            · intro x hx i; have hxi := hx i
              fin_cases i <;> simp [tBox, m1_y4eq2_p235_f6_box, cfg3848, vec6, qrToQ_toR] at hxi ⊢ <;>
                linarith [two_h0_rat])
          (vec6 a1 2 2 2 2 b6)
          (fun i => by fin_cases i <;> simp [tBox, m1_y4eq2_p235_f6_box, vec6, qrToQ_toR] <;>
            constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
          (by intro k hk; simp at hk; subst hk; exact hb6l)
        rcases r with ⟨_, hF⟩ | ⟨k, hk, hD⟩
        · exact Or.inl (by linarith)
        · simp at hk; subst hk; exact Or.inr (Or.inl hD))
      (fun b5 b6 hb5l hb5h hb6l hb6h =>
        Or.inr (Or.inl (hp23_f56 a1 b5 b6 ha1l ha1h hb5l hb5h hb6l hb6h)))
      (fun b3 b6 hb3l hb3h hb6l hb6h => by
        have r := fermat_v4_norad2_face_eval (cfg3848 true) {2, 5}
          [.deriv 2 (cfg3848 true), .gamma4 (cfg3848 true)] m1_y4eq2_p25_f36_box m1_y4eq2_p25_f36_tree m1_y4eq2_p25_f36_ok_any
          (by decide) (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
          (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [m1_y4eq2_p25_f36_box, vec6, qrToQ_toR] at hni ⊢)
          ⟨rfl, rfl, rfl, rfl⟩
          (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inr rfl)
          (by simp [m1_y4eq2_p25_f36_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m1_y4eq2_p25_f36_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4eq2_p25_f36_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4eq2_p25_f36_box, vec6, qrToQ_toR] <;> norm_num)
          (fun s hs => by
            simp at hs; rcases hs with rfl | rfl
            · trivial
            · intro x hx i; have hxi := hx i
              fin_cases i <;> simp [tBox, m1_y4eq2_p25_f36_box, cfg3848, vec6, qrToQ_toR] at hxi ⊢ <;>
                linarith [two_h0_rat])
          (vec6 a1 2 b3 2 2 b6)
          (fun i => by fin_cases i <;> simp [tBox, m1_y4eq2_p25_f36_box, vec6, qrToQ_toR] <;>
            constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
          (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption)
        rcases r with ⟨_, hF⟩ | hD
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl hD))
      (fun b3 b5 hb3l hb3h hb5l hb5h => by
        have r := fermat_v4_norad2_face_eval (cfg3848 true) {2, 4}
          [.deriv 2 (cfg3848 true), .gamma4 (cfg3848 true)] m1_y4eq2_p26_f35_box m1_y4eq2_p26_f35_tree m1_y4eq2_p26_f35_ok_any
          (by decide) (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
          (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [m1_y4eq2_p26_f35_box, vec6, qrToQ_toR] at hni ⊢)
          ⟨rfl, rfl, rfl, rfl⟩
          (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inr rfl)
          (by simp [m1_y4eq2_p26_f35_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m1_y4eq2_p26_f35_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4eq2_p26_f35_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4eq2_p26_f35_box, vec6, qrToQ_toR] <;> norm_num)
          (fun s hs => by
            simp at hs; rcases hs with rfl | rfl
            · trivial
            · intro x hx i; have hxi := hx i
              fin_cases i <;> simp [tBox, m1_y4eq2_p26_f35_box, cfg3848, vec6, qrToQ_toR] at hxi ⊢ <;>
                linarith [two_h0_rat])
          (vec6 a1 2 b3 2 b5 2)
          (fun i => by fin_cases i <;> simp [tBox, m1_y4eq2_p26_f35_box, vec6, qrToQ_toR] <;>
            constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
          (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption)
        rcases r with ⟨_, hF⟩ | hD
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl hD))
      (fun b3 b5 b6 hb3l hb3h hb5l hb5h hb6l hb6h => by
        have r := fermat_v4_norad2_face_eval (cfg3848 true) {2, 4, 5}
          [.deriv 4 (cfg3848 true), .deriv 5 (cfg3848 true), .deriv 2 (cfg3848 true)]
          m1_y4eq2_p2_f356_box m1_y4eq2_p2_f356_tree m1_y4eq2_p2_f356_ok_any
          (by decide) (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simp)
          (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [m1_y4eq2_p2_f356_box, vec6, qrToQ_toR] at hni ⊢)
          ⟨rfl, rfl, rfl, rfl⟩
          (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl; exact Or.inl ⟨4, by decide, rfl⟩; exact Or.inl ⟨5, by decide, rfl⟩; exact Or.inl ⟨2, by decide, rfl⟩)
          (by simp [m1_y4eq2_p2_f356_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m1_y4eq2_p2_f356_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4eq2_p2_f356_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4eq2_p2_f356_box, vec6, qrToQ_toR] <;> norm_num)
          (fun s hs => by simp at hs; rcases hs with rfl | rfl | rfl <;> trivial)
          (vec6 a1 2 b3 2 b5 b6)
          (fun i => by fin_cases i <;> simp [tBox, m1_y4eq2_p2_f356_box, vec6, qrToQ_toR] <;>
            constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
          (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> assumption)
        rcases r with ⟨hm, _⟩ | hD
        · simp at hm
        · exact Or.inr (Or.inl hD))
      (fun b2 b3 b5 b6 hb2l hb2h hb3l hb3h hb5l hb5h hb6l hb6h => by
        have r := fermat_v4_norad2_face_eval (cfg3848 true) {1, 2, 4, 5}
          [.deriv 1 (cfg3848 true), .deriv 2 (cfg3848 true)]
          m1_y4eq2_pnone_f2356_box m1_y4eq2_pnone_f2356_tree m1_y4eq2_pnone_f2356_ok_any
          (by decide) (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> simp)
          (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp at hni)
          ⟨rfl, rfl, rfl, rfl⟩
          (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨1, by decide, rfl⟩; exact Or.inl ⟨2, by decide, rfl⟩)
          (by simp [m1_y4eq2_pnone_f2356_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m1_y4eq2_pnone_f2356_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4eq2_pnone_f2356_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4eq2_pnone_f2356_box, vec6, qrToQ_toR] <;> norm_num)
          (fun s hs => by simp at hs; rcases hs with rfl | rfl <;> trivial)
          (vec6 a1 b2 b3 2 b5 b6)
          (fun i => by fin_cases i <;> simp [tBox, m1_y4eq2_pnone_f2356_box, vec6, qrToQ_toR] <;>
            constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
          (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> assumption)
        rcases r with ⟨hm, _⟩ | hD
        · simp at hm
        · exact Or.inr (Or.inl hD))
      a2 a3 a5 a6 ha2l ha2h ha3l ha3h ha5l ha5h ha6l ha6h
    rcases hcas with hF | ⟨hf, _⟩
    · simpa only [add_zero] using hF
    · cases hf
  -- Step 2: m1 for all y4 ∈ [2, 2*hminus] via m1_y4pin_d4
  have hm1 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, 2 * hminus ≤ a1 → a1 ≤ 2 * h0 →
      2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
      2 ≤ a4 → a4 ≤ 2 * hminus → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
      0 < restGamma4F (cfg3848 true) (vec6 a1 a2 a3 a4 a5 a6) := by
    intro a1 a2 a3 a4 a5 a6 ha1l ha1h ha2l ha2h ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h
    have hpin := pin_axis_down_left 3 (cfg3848 true) (c_const := 0) (G := fun _ => False)
      (a := vec6 a1 a2 a3 2 a5 a6) (b := vec6 a1 a2 a3 (2 * hminus) a5 a6)
      (fun y hy i => by
        have h1 := (hy i).1; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] at h1 <;> linarith [nb17_two_hminus_bounds.1])
      (fun y hy => dX_box_pos_wide8001 (by have := (hy 0).1; simp [vec6] at this; linarith [nb17_two_hminus_bounds.1])
        (by have := (hy 0).2; simp [vec6] at this; linarith [two_h0_eq])
        (fun i => by
          have h1 := (hy i).1; have h2 := (hy i).2
          rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] at h1 h2 <;>
            exact ⟨by linarith [nb17_two_hminus_bounds.1], by linarith [two_h0_eq, two_hminus_hi_rat]⟩))
      (fun y hy i => by
        have h2 := (hy i).2
        fin_cases i <;> simp [cfg3848, vec6] at h2 ⊢ <;> linarith [two_hminus_lt_two_h0])
      (fun _ _ _ h => by simp [cfg3848, vec6] at h)
      (fun _ _ _ _ _ h => False.elim h)
      (fun y hy hy3 => by
        have hvec : y = vec6 a1 a2 a3 2 a5 a6 := by
          funext i; fin_cases i
          · exact le_antisymm (hy 0).2 (hy 0).1
          · exact le_antisymm (hy 1).2 (hy 1).1
          · exact le_antisymm (hy 2).2 (hy 2).1
          · exact hy3
          · exact le_antisymm (hy 4).2 (hy 4).1
          · exact le_antisymm (hy 5).2 (hy 5).1
        rw [hvec, add_zero]
        exact Or.inl (hm1_y4eq2 a1 a2 a3 a5 a6 ha1l ha1h ha2l ha2h ha3l ha3h ha5l ha5h ha6l ha6h))
      (fun y hy _ => by
        have hvec : y = vec6 a1 a2 a3 (y 3) a5 a6 := by
          funext i; fin_cases i
          · exact le_antisymm (hy 0).2 (hy 0).1
          · exact le_antisymm (hy 1).2 (hy 1).1
          · exact le_antisymm (hy 2).2 (hy 2).1
          · rfl
          · exact le_antisymm (hy 4).2 (hy 4).1
          · exact le_antisymm (hy 5).2 (hy 5).1
        have hd4 := eval_deriv_v4_norad2 3 (Or.inr rfl) (cfg3848 true) ⟨rfl, rfl, rfl, rfl⟩
          m1_y4pin_d4_box m1_y4pin_d4_tree m1_y4pin_d4_ok_any
          (by simp [m1_y4pin_d4_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m1_y4pin_d4_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4pin_d4_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4pin_d4_box, vec6, qrToQ_toR] <;> norm_num)
          y (by
            have h3l := (hy 3).1; have h3h := (hy 3).2; simp only [vec6] at h3l h3h
            rw [hvec]; intro i; fin_cases i <;> simp [tBox, m1_y4pin_d4_box, vec6, qrToQ_toR] <;>
              constructor <;> linarith [h3l, h3h, two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        exact Or.inr (Or.inr hd4))
      (vec6 a1 a2 a3 a4 a5 a6)
      (fun i => by fin_cases i <;> simp [vec6]; exact ⟨ha4l, ha4h⟩)
    rcases hpin with hF | hf
    · simpa only [add_zero] using hF
    · exact False.elim hf
  -- Step 3: m0 (y1 ∈ [2*h0, 2*hplus]) via m0_y1pin_d1
  by_cases hy1 : y1 ≤ 2 * h0
  · have h := hm1 y1 y2 y3 y4 y5 y6 h1l hy1 h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
    rwa [cfg3848_eq] at h
  · have hpin := pin_axis_down_left 0 (cfg3848 false) (c_const := 0) (G := fun _ => False)
      (a := vec6 (2 * h0) y2 y3 y4 y5 y6) (b := vec6 (2 * hplus) y2 y3 y4 y5 y6)
      (fun y hy i => by
        have := (hy i).1; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] at this <;> linarith [two_h0_eq])
      (fun y hy => dX_box_pos_wide8001 (by have := (hy 0).1; simp [vec6] at this; linarith [two_h0_eq])
        (by have := (hy 0).2; simp [vec6] at this; linarith [two_hplus_eq])
        (fun i => by
          have h1 := (hy i).1; have h2 := (hy i).2
          rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] at h1 h2 <;>
            exact ⟨by linarith [two_h0_eq], by linarith [two_hplus_eq, two_hminus_hi_rat]⟩))
      (fun y hy i => by
        have h1 := (hy i).1; have h2 := (hy i).2
        fin_cases i <;> simp [cfg3848, vec6] at h1 h2 ⊢ <;> linarith [two_hminus_lt_two_h0])
      (fun _ _ hlt _ => by simpa [vec6] using hlt)
      (fun _ _ _ _ _ h => False.elim h)
      (fun y hy hy0 => by
        have hvec : y = vec6 (2 * h0) y2 y3 y4 y5 y6 := by
          funext i; fin_cases i
          · exact hy0
          · exact le_antisymm (hy 1).2 (hy 1).1
          · exact le_antisymm (hy 2).2 (hy 2).1
          · exact le_antisymm (hy 3).2 (hy 3).1
          · exact le_antisymm (hy 4).2 (hy 4).1
          · exact le_antisymm (hy 5).2 (hy 5).1
        rw [hvec, add_zero, cfg3848_eq]
        have h := hm1 (2 * h0) y2 y3 y4 y5 y6 (le_of_lt two_hminus_lt_two_h0) le_rfl h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
        rw [cfg3848_eq] at h; exact Or.inl h)
      (fun y hy _ => by
        have hvec : y = vec6 (y 0) y2 y3 y4 y5 y6 := by
          funext i; fin_cases i
          · rfl
          · exact le_antisymm (hy 1).2 (hy 1).1
          · exact le_antisymm (hy 2).2 (hy 2).1
          · exact le_antisymm (hy 3).2 (hy 3).1
          · exact le_antisymm (hy 4).2 (hy 4).1
          · exact le_antisymm (hy 5).2 (hy 5).1
        have hd1 := eval_deriv_v4_norad2 0 (Or.inl rfl) (cfg3848 false) ⟨rfl, rfl, rfl, rfl⟩
          m0_y1pin_d1_box m0_y1pin_d1_tree m0_y1pin_d1_ok_any
          (by simp [m0_y1pin_d1_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m0_y1pin_d1_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m0_y1pin_d1_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m0_y1pin_d1_box, vec6, qrToQ_toR] <;> norm_num)
          y (by
            have h0l := (hy 0).1; have h0h := (hy 0).2; simp only [vec6] at h0l h0h
            rw [hvec]; intro i; fin_cases i <;> simp [tBox, m0_y1pin_d1_box, vec6, qrToQ_toR] <;>
              constructor <;> linarith [h0l, h0h, two_h0_rat, two_hplus_rat, two_hminus_hi_rat])
        exact Or.inr (Or.inr hd1))
      (vec6 y1 y2 y3 y4 y5 y6)
      (fun i => by fin_cases i <;> simp [vec6]; exact ⟨le_of_not_ge hy1, h1h⟩)
    rcases hpin with hF | hf
    · rw [add_zero, cfg3848_eq] at hF; exact hF
    · exact False.elim hf


end Kepler.Nli.RestCompact.CloseW0A1
