/-
Wave W1 Taum Closure Part A: `8282573160`, `7043724150_a_reduced_v2`, `1642527039`.
-/
import Kepler.Nli.LpCompact.CloseW1TaumBase
import Kepler.Nli.LpCompact.W1.Cert_nliLp_8282573160_mu_6d_y4_c067
import Kepler.Nli.LpCompact.W1.Cert_nliLp_8282573160_fermat_5d_252
import Kepler.Nli.LpCompact.W1.Cert_nliLp_8282573160_fermat_4d_252_lo
import Kepler.Nli.LpCompact.W1.Cert_nliLp_8282573160_fermat_4d_252_hi
import Kepler.Nli.LpCompact.W1.Cert_nliLp_8282573160_fermat_5d_s8
import Kepler.Nli.LpCompact.W1.Cert_nliLp_8282573160_fermat_4d_s8_lo
import Kepler.Nli.LpCompact.W1.Cert_nliLp_8282573160_fermat_4d_s8_hi
import Kepler.Nli.LpCompact.W1.Cert_nliLp_8282573160_face_3d_252_LL
import Kepler.Nli.LpCompact.W1.Cert_nliLp_8282573160_face_3d_252_LH
import Kepler.Nli.LpCompact.W1.Cert_nliLp_8282573160_face_3d_252_HH
import Kepler.Nli.LpCompact.W1.Cert_nliLp_8282573160_face_3d_s8_LL
import Kepler.Nli.LpCompact.W1.Cert_nliLp_8282573160_face_3d_s8_LH
import Kepler.Nli.LpCompact.W1.Cert_nliLp_8282573160_face_3d_s8_HH
import Kepler.Nli.LpCompact.W1.Cert_nliLp_7043724150_a_reduced_v2_s1_clean_y4
import Kepler.Nli.LpCompact.W1.Cert_nliLp_7043724150_a_reduced_v2_s2_dirty_y1_S0
import Kepler.Nli.LpCompact.W1.Cert_nliLp_7043724150_a_reduced_v2_s2_dirty_y1_S1
import Kepler.Nli.LpCompact.W1.Cert_nliLp_7043724150_a_reduced_v2_s2_dirty_y1_S2
import Kepler.Nli.LpCompact.W1.Cert_nliLp_7043724150_a_reduced_v2_s3_euler_4d
import Kepler.Nli.LpCompact.W1.Cert_nliLp_1642527039_s1_clean_y5
import Kepler.Nli.LpCompact.W1.Cert_nliLp_1642527039_s2_dirty_y1
import Kepler.Nli.LpCompact.W1.Cert_nliLp_1642527039_s3_dirty_y2
import Kepler.Nli.LpCompact.W1.Cert_nliLp_1642527039_s4_euler_1d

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

/-! ## 1. Fermat 4-Disjunction Elimination & `nliLp_8282573160` (`lpIneqStatement_051`) -/

private def fermatSlotCond (s : Fin 3) (c : ℝ) (x : Fin 6 → ℝ) : Prop :=
  0 < cleanDerivLinTarget s false c 0 x ∨ 0 < cleanDerivLinTarget s true c 0 x ∨
  0 < muTarget s c x ∨ 0 < uy2Target s c x

private theorem not_localMin_of_fermat4_0 {c K y1 y2 y3 y4 y5 y6 : ℝ} (hcne : c ≠ 0)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (h4 : 2 < y4 ∧ y4 < 63 / 25)
    (hD : ∀ q ∈ Set.Icc (2 : ℝ) (63 / 25), 0 < deltaY y1 y2 y3 q y5 y6)
    (hU : ∀ q ∈ Set.Icc (2 : ℝ) (63 / 25), 0 < upsX (y2 * y2) (y3 * y3) (q * q))
    (hcond : fermatSlotCond 0 c (vec6 y1 y2 y3 y4 y5 y6)) :
    ¬ IsLocalMin (fun q => taum y1 y2 y3 q y5 y6 + c * q + K) y4 := by
  intro hloc
  have hy4 : 0 < y4 := by linarith [h4.1]
  have h4I : y4 ∈ Set.Icc (2 : ℝ) (63 / 25) := ⟨le_of_lt h4.1, le_of_lt h4.2⟩
  have hD4 := hD y4 h4I; have hU4 := hU y4 h4I
  set g : ℝ → ℝ := fun q => taum y1 y2 y3 q y5 y6 + c * q + K
  set g' : ℝ → ℝ := fun q => q * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6 /
      (y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) * Real.sqrt (deltaY y1 y2 y3 q y5 y6)) + c
  have hderiv : ∀ q ∈ Set.Icc (2 : ℝ) (63 / 25), HasDerivAt g (g' q) q := by
    intro q hq
    have ht : HasDerivAt (fun s => taum y1 y2 y3 s y5 y6)
        (q * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6 /
          (y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) * Real.sqrt (deltaY y1 y2 y3 q y5 y6))) q := by
      simpa using taumCombo_hasDerivAt_y4_M 0 y1 y2 y3 q y5 y6 hy1 hy2 hy3 (by linarith [hq.1]) (hD q hq) (hU q hq)
    have hlin : HasDerivAt (fun s => c * s) c q := by simpa using (hasDerivAt_id q).const_mul c
    exact (ht.add hlin).add_const K
  have hd0 : g' y4 = 0 := hloc.hasDerivAt_eq_zero (hderiv y4 h4I)
  have hg_ev : ∀ᶠ s in 𝓝 y4, HasDerivAt g (g' s) s := by filter_upwards [Icc_mem_nhds h4.1 h4.2] with s hs; exact hderiv s hs
  have hden : 0 < y2 * y3 * upsX (y2 * y2) (y3 * y3) (y4 * y4) * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := by
    have := Real.sqrt_pos.mpr hD4; positivity
  rcases hcond with hpos | hneg | hmu | huy
  · simp only [cleanDerivLinTarget, cleanDerivLinCore, Bool.false_eq_true, ↓reduceIte, Fin.val_zero, vec6, add_zero, hcne] at hpos
    have : 0 < g' y4 := by dsimp only [g']; rw [div_add' _ _ _ (ne_of_gt hden)]; exact div_pos (by nlinarith) hden
    linarith
  · simp only [cleanDerivLinTarget, cleanDerivLinCore, ↓reduceIte, Fin.val_zero, vec6, add_zero, hcne] at hneg
    have : g' y4 < 0 := by dsimp only [g']; rw [div_add' _ _ _ (ne_of_gt hden)]; exact div_neg_of_neg_of_pos (by nlinarith) hden
    linarith
  · simp only [muTarget, Fin.val_zero, vec6] at hmu
    have hW_deriv := taum_weighted_deriv_mu (cLin := c) hy1 hy2 hy3 hy4 hD4 hU4
    simp only [hcne, ↓reduceIte] at hW_deriv
    have hW_ev : ∀ᶠ s in 𝓝 y4, 0 < y2 * y3 * Real.sqrt (deltaY y1 y2 y3 s y5 y6) / s := by
      filter_upwards [Icc_mem_nhds h4.1 h4.2] with s hs
      have := Real.sqrt_pos.mpr (hD s hs)
      have hs0 : 0 < s := by linarith [hs.1]
      positivity
    have hfac : 0 < y4 / upsX (y2 * y2) (y3 * y3) (y4 * y4) := by positivity
    exact not_isLocalMin_of_weighted_deriv_neg (hderiv y4 h4I) hd0 hW_ev hg_ev hW_deriv (by nlinarith) hloc
  · simp only [uy2Target, Fin.val_zero, vec6] at huy
    have hW_deriv := taum_weighted_deriv_uy2 (cLin := c) hy1 hy2 hy3 hy4 hD4 hU4
    have hW_ev : ∀ᶠ s in 𝓝 y4, 0 < y2 * y3 * upsX (y2 * y2) (y3 * y3) (s * s) / (s * s) := by
      filter_upwards [Icc_mem_nhds h4.1 h4.2] with s hs
      have := hU s hs
      have hs0 : 0 < s := by linarith [hs.1]
      positivity
    have hsd := Real.sqrt_pos.mpr hD4
    have hfac : 0 < 1 / (y4 * y4 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)) := by positivity
    exact not_isLocalMin_of_weighted_deriv_neg (hderiv y4 h4I) hd0 hW_ev hg_ev hW_deriv (by nlinarith) hloc

private theorem fermat_2d_pos_of_corners {c K y1 y2 y3 y4 y5 y6 : ℝ} (hcne : c ≠ 0)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 3) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (h5d : ∀ t5 t6, (2 < t5 ∧ t5 < 63 / 25) → (2 < t6 ∧ t6 < 63 / 25) →
      fermatSlotCond 1 c (vec6 y1 y2 y3 y4 t5 t6) ∨ fermatSlotCond 2 c (vec6 y1 y2 y3 y4 t5 t6))
    (h4d_lo : ∀ t6, (2 < t6 ∧ t6 < 63 / 25) → fermatSlotCond 2 c (vec6 y1 y2 y3 y4 2 t6))
    (h4d_hi : ∀ t6, (2 < t6 ∧ t6 < 63 / 25) → fermatSlotCond 2 c (vec6 y1 y2 y3 y4 (63 / 25) t6))
    (h4d_lo_sw : ∀ t5, (2 < t5 ∧ t5 < 63 / 25) → fermatSlotCond 1 c (vec6 y1 y2 y3 y4 t5 2))
    (h4d_hi_sw : ∀ t5, (2 < t5 ∧ t5 < 63 / 25) → fermatSlotCond 1 c (vec6 y1 y2 y3 y4 t5 (63 / 25)))
    (hcor : ∀ a5, (a5 = 2 ∨ a5 = 63 / 25) → ∀ a6, (a6 = 2 ∨ a6 = 63 / 25) →
      0 < taum y1 y2 y3 y4 a5 a6 + c * a5 + c * a6 + K) :
    0 < taum y1 y2 y3 y4 y5 y6 + c * y5 + c * y6 + K := by
  let S : Set (ℝ × ℝ) := Set.Icc (2 : ℝ) (63 / 25) ×ˢ Set.Icc (2 : ℝ) (63 / 25)
  let F : ℝ × ℝ → ℝ := fun p => taum y1 y2 y3 y4 p.1 p.2 + c * p.1 + c * p.2 + K
  have hcont : ContinuousOn F S := by
    have hD : ∀ p ∈ S, 0 < deltaY y1 y2 y3 y4 p.1 p.2 := fun p hp => deltaY_pos_252_30_4 h1 h2 h3 h4 hp.1 hp.2
    have hdih : ∀ (a b d : ℝ) (f4 f5 f6 : ℝ × ℝ → ℝ),
        0 < a → Continuous f4 → Continuous f5 → Continuous f6 →
        (∀ p ∈ S, 0 < deltaY a b d (f4 p) (f5 p) (f6 p)) →
        ContinuousOn (fun p => dihY a b d (f4 p) (f5 p) (f6 p)) S := by
      intro a b d f4 f5 f6 ha hf4 hf5 hf6 hDp
      refine ContinuousOn.congr (f := fun p => Real.pi / 2 + Real.arctan (-deltaX4 (a * a) (b * b) (d * d) (f4 p * f4 p) (f5 p * f5 p) (f6 p * f6 p) *
          (Real.sqrt (4 * (a * a) * deltaY a b d (f4 p) (f5 p) (f6 p)))⁻¹)) ?_ ?_
      · refine continuousOn_const.add (Real.continuous_arctan.comp_continuousOn ?_)
        refine ContinuousOn.mul ?_ (ContinuousOn.inv₀ ?_ ?_)
        · exact ((by unfold deltaX4; fun_prop : Continuous fun p => -deltaX4 (a * a) (b * b) (d * d) (f4 p * f4 p) (f5 p * f5 p) (f6 p * f6 p))).continuousOn
        · exact ((by unfold deltaY deltaX; fun_prop : Continuous fun p => Real.sqrt (4 * (a * a) * deltaY a b d (f4 p) (f5 p) (f6 p)))).continuousOn
        · intro p hp; exact ne_of_gt (Real.sqrt_pos.mpr (mul_pos (by positivity) (hDp p hp)))
      · intro p hp; exact Kepler.Text.OxAtanBridge.dihY_eq_atn ha (hDp p hp)
    have heq : F = (fun p => rho y1 * dihY y1 y2 y3 y4 p.1 p.2 + rho y2 * dihY y2 y3 y1 p.1 p.2 y4 +
        rho y3 * dihY y3 y1 y2 p.2 y4 p.1 - (Real.pi + sol0) + c * p.1 + c * p.2 + K) := by
      funext p; dsimp only [F]; rw [taum_eq_rhoDih]
    rw [heq]
    have hd1 := hdih y1 y2 y3 (fun _ => y4) (fun p => p.1) (fun p => p.2) (by linarith) continuous_const continuous_fst continuous_snd hD
    have hd2 := hdih y2 y3 y1 (fun p => p.1) (fun p => p.2) (fun _ => y4) (by linarith) continuous_fst continuous_snd continuous_const
      (fun p hp => by have : deltaY y2 y3 y1 p.1 p.2 y4 = deltaY y1 y2 y3 y4 p.1 p.2 := by unfold deltaY deltaX; ring
                      rw [this]; exact hD p hp)
    have hd3 := hdih y3 y1 y2 (fun p => p.2) (fun _ => y4) (fun p => p.1) (by linarith) continuous_snd continuous_const continuous_fst
      (fun p hp => by have : deltaY y3 y1 y2 p.2 y4 p.1 = deltaY y1 y2 y3 y4 p.1 p.2 := by unfold deltaY deltaX; ring
                      rw [this]; exact hD p hp)
    exact ((((((continuousOn_const.mul hd1).add (continuousOn_const.mul hd2)).add (continuousOn_const.mul hd3)).sub continuousOn_const).add
      (continuousOn_const.mul continuousOn_fst)).add (continuousOn_const.mul continuousOn_snd)).add continuousOn_const
  obtain ⟨⟨t5, t6⟩, ⟨ht5, ht6⟩, ht_min⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn ⟨(y5, y6), ⟨h5, h6⟩⟩ hcont
  have ht_min' : ∀ p ∈ S, F (t5, t6) ≤ F p := fun p hp => isMinOn_iff.mp ht_min p hp
  suffices hpos : 0 < F (t5, t6) from lt_of_lt_of_le hpos (ht_min' (y5, y6) ⟨h5, h6⟩)
  have hno5 : (2 < t5 ∧ t5 < 63 / 25) → fermatSlotCond 1 c (vec6 y1 y2 y3 y4 t5 t6) → False := by
    intro h5o hf
    have hf0 : fermatSlotCond 0 c (vec6 y2 y3 y1 t5 t6 y4) := by
      rcases hf with h | h | h | h
      · exact Or.inl (by simpa [cleanDerivLinTarget, Fin.val_zero, Fin.val_one, vec6, add_zero] using h)
      · exact Or.inr (Or.inl (by simpa [cleanDerivLinTarget, Fin.val_zero, Fin.val_one, vec6, add_zero] using h))
      · exact Or.inr (Or.inr (Or.inl (by simpa [muTarget, Fin.val_zero, Fin.val_one, vec6] using h)))
      · exact Or.inr (Or.inr (Or.inr (by simpa [uy2Target, Fin.val_zero, Fin.val_one, vec6] using h)))
    refine not_localMin_of_fermat4_0 (K := c * t6 + K) hcne (by linarith) (by linarith) (by linarith) h5o
      (fun q hq => by have := deltaY_pos_252_30_4 h1 h2 h3 h4 hq ht6; have : deltaY y2 y3 y1 q t6 y4 = deltaY y1 y2 y3 y4 q t6 := (by unfold deltaY deltaX; ring); linarith)
      (fun q hq => upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1]) (by linarith [hq.2, h3.1, h1.1]) (by linarith [hq.1, h3.1, h1.2]) (by linarith [hq.1, h3.2, h1.1]))
      hf0 ?_
    rw [show (fun q => taum y2 y3 y1 q t6 y4 + c * q + (c * t6 + K)) = fun q => F (q, t6) by funext q; dsimp only [F]; rw [← taum_cyc]; ring]
    exact Filter.eventually_of_mem (Icc_mem_nhds h5o.1 h5o.2) fun q hq => ht_min' (q, t6) ⟨hq, ht6⟩
  have hno6 : (2 < t6 ∧ t6 < 63 / 25) → fermatSlotCond 2 c (vec6 y1 y2 y3 y4 t5 t6) → False := by
    intro h6o hf
    have hf0 : fermatSlotCond 0 c (vec6 y3 y1 y2 t6 y4 t5) := by
      rcases hf with h | h | h | h
      · exact Or.inl (by simpa [cleanDerivLinTarget, Fin.val_zero, Fin.val_two, vec6, add_zero] using h)
      · exact Or.inr (Or.inl (by simpa [cleanDerivLinTarget, Fin.val_zero, Fin.val_two, vec6, add_zero] using h))
      · exact Or.inr (Or.inr (Or.inl (by simpa [muTarget, Fin.val_zero, Fin.val_two, vec6] using h)))
      · exact Or.inr (Or.inr (Or.inr (by simpa [uy2Target, Fin.val_zero, Fin.val_two, vec6] using h)))
    refine not_localMin_of_fermat4_0 (K := c * t5 + K) hcne (by linarith) (by linarith) (by linarith) h6o
      (fun q hq => by have := deltaY_pos_252_30_4 h1 h2 h3 h4 ht5 hq; have : deltaY y3 y1 y2 q y4 t5 = deltaY y1 y2 y3 y4 t5 q := (by unfold deltaY deltaX; ring); linarith)
      (fun q hq => upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1]) (by linarith [hq.2, h1.1, h2.1]) (by linarith [hq.1, h1.1, h2.2]) (by linarith [hq.1, h1.2, h2.1]))
      hf0 ?_
    rw [show (fun q => taum y3 y1 y2 q y4 t5 + c * q + (c * t5 + K)) = fun q => F (t5, q) by funext q; dsimp only [F]; rw [← taum_cyc2]; ring]
    exact Filter.eventually_of_mem (Icc_mem_nhds h6o.1 h6o.2) fun q hq => ht_min' (t5, q) ⟨ht5, hq⟩
  by_cases hb5 : t5 = 2 ∨ t5 = 63 / 25
  · by_cases hb6 : t6 = 2 ∨ t6 = 63 / 25
    · exact hcor t5 hb5 t6 hb6
    · push Not at hb6; have h6o : 2 < t6 ∧ t6 < 63 / 25 := ⟨lt_of_le_of_ne ht6.1 (Ne.symm hb6.1), lt_of_le_of_ne ht6.2 hb6.2⟩
      rcases hb5 with rfl | rfl
      · exact False.elim (hno6 h6o (h4d_lo t6 h6o))
      · exact False.elim (hno6 h6o (h4d_hi t6 h6o))
  · push Not at hb5; have h5o : 2 < t5 ∧ t5 < 63 / 25 := ⟨lt_of_le_of_ne ht5.1 (Ne.symm hb5.1), lt_of_le_of_ne ht5.2 hb5.2⟩
    by_cases hb6 : t6 = 2 ∨ t6 = 63 / 25
    · rcases hb6 with rfl | rfl
      · exact False.elim (hno5 h5o (h4d_lo_sw t5 h5o))
      · exact False.elim (hno5 h5o (h4d_hi_sw t5 h5o))
    · push Not at hb6; have h6o : 2 < t6 ∧ t6 < 63 / 25 := ⟨lt_of_le_of_ne ht6.1 (Ne.symm hb6.1), lt_of_le_of_ne ht6.2 hb6.2⟩
      rcases h5d t5 t6 h5o h6o with h | h
      · exact False.elim (hno5 h5o h)
      · exact False.elim (hno6 h6o h)

private theorem fermat_8282_disj8 {b : CBox6} {t : LpTreeL2Plus}
    (hc : CheckLpTreeOK
      [mkCleanDerivLinAdapter 1 false ⟨-241, 999⟩ ⟨0, 0⟩, mkCleanDerivLinAdapter 1 true ⟨-241, 999⟩ ⟨0, 0⟩,
       mkMuAdapter 1 ⟨-241, 999⟩, mkUy2Adapter 1 ⟨-241, 999⟩,
       mkCleanDerivLinAdapter 2 false ⟨-241, 999⟩ ⟨0, 0⟩, mkCleanDerivLinAdapter 2 true ⟨-241, 999⟩ ⟨0, 0⟩,
       mkMuAdapter 2 ⟨-241, 999⟩, mkUy2Adapter 2 ⟨-241, 999⟩] none [(1, 2)] b t)
    {x : Fin 6 → ℝ} (hx : (tBox b).mem x) (h23 : x 1 ≤ x 2) :
    fermatSlotCond 1 (-(241 / 1000 : ℝ)) x ∨ fermatSlotCond 2 (-(241 / 1000 : ℝ)) x := by
  have hne : (⟨-241, 999⟩ : QR).n ≠ 0 := by decide
  have hq : (qrToQ ⟨-241, 999⟩ : ℝ) = -(241 / 1000 : ℝ) := by dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
  have h0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
  have hres := checkLpTreeOK_sound
    [mkCleanDerivLinAdapter 1 false ⟨-241, 999⟩ ⟨0, 0⟩, mkCleanDerivLinAdapter 1 true ⟨-241, 999⟩ ⟨0, 0⟩,
     mkMuAdapter 1 ⟨-241, 999⟩, mkUy2Adapter 1 ⟨-241, 999⟩,
     mkCleanDerivLinAdapter 2 false ⟨-241, 999⟩ ⟨0, 0⟩, mkCleanDerivLinAdapter 2 true ⟨-241, 999⟩ ⟨0, 0⟩,
     mkMuAdapter 2 ⟨-241, 999⟩, mkUy2Adapter 2 ⟨-241, 999⟩]
    [cleanDerivLinTarget 1 false (qrToQ ⟨-241, 999⟩ : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     cleanDerivLinTarget 1 true (qrToQ ⟨-241, 999⟩ : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     muTarget 1 (qrToQ ⟨-241, 999⟩ : ℝ), uy2Target 1 (qrToQ ⟨-241, 999⟩ : ℝ),
     cleanDerivLinTarget 2 false (qrToQ ⟨-241, 999⟩ : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     cleanDerivLinTarget 2 true (qrToQ ⟨-241, 999⟩ : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     muTarget 2 (qrToQ ⟨-241, 999⟩ : ℝ), uy2Target 2 (qrToQ ⟨-241, 999⟩ : ℝ)]
    none b rfl
    (fun idx mk F hmk hF => by
      match idx with
      | 0 => simp at hmk hF; subst hmk hF; exact spec_cleanDerivLin 1 false _ _ hne b
      | 1 => simp at hmk hF; subst hmk hF; exact spec_cleanDerivLin 1 true _ _ hne b
      | 2 => simp at hmk hF; subst hmk hF; exact spec_mu 1 _ hne b
      | 3 => simp at hmk hF; subst hmk hF; exact spec_uy2 1 _ hne b
      | 4 => simp at hmk hF; subst hmk hF; exact spec_cleanDerivLin 2 false _ _ hne b
      | 5 => simp at hmk hF; subst hmk hF; exact spec_cleanDerivLin 2 true _ _ hne b
      | 6 => simp at hmk hF; subst hmk hF; exact spec_mu 2 _ hne b
      | 7 => simp at hmk hF; subst hmk hF; exact spec_uy2 2 _ hne b
      | _ + 8 => simp at hmk)
    t [(1, 2)] b (fun _ h => h) hc x hx (fun p hp => by simp at hp; subst hp; exact h23) trivial
  rcases hres with ⟨F, hF, hpos⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl (by simpa [hq, h0] using hpos))
  · exact Or.inl (Or.inr (Or.inl (by simpa [hq, h0] using hpos)))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (by simpa [hq] using hpos))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (by simpa [hq] using hpos))))
  · exact Or.inr (Or.inl (by simpa [hq, h0] using hpos))
  · exact Or.inr (Or.inr (Or.inl (by simpa [hq, h0] using hpos)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa [hq] using hpos))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa [hq] using hpos))))

private theorem fermat_8282_disj4 {b : CBox6} {t : LpTreeL2Plus}
    (hc : CheckLpTreeOK
      [mkCleanDerivLinAdapter 2 false ⟨-241, 999⟩ ⟨0, 0⟩, mkCleanDerivLinAdapter 2 true ⟨-241, 999⟩ ⟨0, 0⟩,
       mkMuAdapter 2 ⟨-241, 999⟩, mkUy2Adapter 2 ⟨-241, 999⟩] none [] b t)
    {x : Fin 6 → ℝ} (hx : (tBox b).mem x) : fermatSlotCond 2 (-(241 / 1000 : ℝ)) x := by
  have hne : (⟨-241, 999⟩ : QR).n ≠ 0 := by decide
  have hq : (qrToQ ⟨-241, 999⟩ : ℝ) = -(241 / 1000 : ℝ) := by dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
  have h0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
  have hres := checkLpTreeOK_sound
    [mkCleanDerivLinAdapter 2 false ⟨-241, 999⟩ ⟨0, 0⟩, mkCleanDerivLinAdapter 2 true ⟨-241, 999⟩ ⟨0, 0⟩,
     mkMuAdapter 2 ⟨-241, 999⟩, mkUy2Adapter 2 ⟨-241, 999⟩]
    [cleanDerivLinTarget 2 false (qrToQ ⟨-241, 999⟩ : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     cleanDerivLinTarget 2 true (qrToQ ⟨-241, 999⟩ : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     muTarget 2 (qrToQ ⟨-241, 999⟩ : ℝ), uy2Target 2 (qrToQ ⟨-241, 999⟩ : ℝ)]
    none b rfl
    (fun idx mk F hmk hF => by
      match idx with
      | 0 => simp at hmk hF; subst hmk hF; exact spec_cleanDerivLin 2 false _ _ hne b
      | 1 => simp at hmk hF; subst hmk hF; exact spec_cleanDerivLin 2 true _ _ hne b
      | 2 => simp at hmk hF; subst hmk hF; exact spec_mu 2 _ hne b
      | 3 => simp at hmk hF; subst hmk hF; exact spec_uy2 2 _ hne b
      | _ + 4 => simp at hmk)
    t [] b (fun _ h => h) hc x hx (fun _ h => by cases h) trivial
  rcases hres with ⟨F, hF, hpos⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact Or.inl (by simpa [hq, h0] using hpos)
  · exact Or.inr (Or.inl (by simpa [hq, h0] using hpos))
  · exact Or.inr (Or.inr (Or.inl (by simpa [hq] using hpos)))
  · exact Or.inr (Or.inr (Or.inr (by simpa [hq] using hpos)))

private theorem muCore_wing (c a1 a2 a3 a4 a5 a6 : ℝ) :
    muCore c a1 a2 a3 a4 a5 a6 = muCore c a1 a3 a2 a4 a6 a5 := by
  have hd : deltaY a1 a2 a3 a4 a5 a6 = deltaY a1 a3 a2 a4 a6 a5 := by unfold deltaY deltaX; ring
  have hm : mPolyCore (rho a1) (rho a2) (rho a3) a1 a2 a3 a4 a5 a6 =
      mPolyCore (rho a1) (rho a3) (rho a2) a1 a3 a2 a4 a6 a5 := by unfold mPolyCore deltaX4; ring
  have hmp : mpPolyCore (rho a1) (rho a2) (rho a3) a1 a2 a3 a4 a5 a6 =
      mpPolyCore (rho a1) (rho a3) (rho a2) a1 a3 a2 a4 a6 a5 := by unfold mpPolyCore deltaX4; ring
  have ha1 : a2 * a2 + a3 * a3 - a4 * a4 = a3 * a3 + a2 * a2 - a4 * a4 := by ring
  have hmul : a2 * a3 = a3 * a2 := mul_comm a2 a3
  have hmul2 : a2 * a2 * (a3 * a3) = a3 * a3 * (a2 * a2) := by ring
  have hdm_poly :
      a1 * a1 * (a4 * a4 * (a4 * a4) - (a2 * a2 - a3 * a3) * (a2 * a2 - a3 * a3)) -
        a2 * a2 * ((a1 * a1 + a3 * a3 - a5 * a5) * (a1 * a1 + a3 * a3 - a5 * a5)) -
        a3 * a3 * ((a1 * a1 + a2 * a2 - a6 * a6) * (a1 * a1 + a2 * a2 - a6 * a6)) +
        (a2 * a2 + a3 * a3) * ((a1 * a1 + a3 * a3 - a5 * a5) * (a1 * a1 + a2 * a2 - a6 * a6)) =
      a1 * a1 * (a4 * a4 * (a4 * a4) - (a3 * a3 - a2 * a2) * (a3 * a3 - a2 * a2)) -
        a3 * a3 * ((a1 * a1 + a2 * a2 - a6 * a6) * (a1 * a1 + a2 * a2 - a6 * a6)) -
        a2 * a2 * ((a1 * a1 + a3 * a3 - a5 * a5) * (a1 * a1 + a3 * a3 - a5 * a5)) +
        (a3 * a3 + a2 * a2) * ((a1 * a1 + a2 * a2 - a6 * a6) * (a1 * a1 + a3 * a3 - a5 * a5)) := by ring
  simp only [muCore]
  rw [hm, hmp, ha1, hmul, hmul2, hdm_poly, hd]

private theorem uy2Core_wing (c a1 a2 a3 a4 a5 a6 : ℝ) :
    uy2Core c a1 a2 a3 a4 a5 a6 = uy2Core c a1 a3 a2 a4 a6 a5 := by
  have hd : deltaY a1 a2 a3 a4 a5 a6 = deltaY a1 a3 a2 a4 a6 a5 := by unfold deltaY deltaX; ring
  have hd4 : deltaX4 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
      deltaX4 (a1 * a1) (a3 * a3) (a2 * a2) (a4 * a4) (a6 * a6) (a5 * a5) := by unfold deltaX4; ring
  have hm : mPolyCore (rho a1) (rho a2) (rho a3) a1 a2 a3 a4 a5 a6 =
      mPolyCore (rho a1) (rho a3) (rho a2) a1 a3 a2 a4 a6 a5 := by unfold mPolyCore deltaX4; ring
  have hmp : mpPolyCore (rho a1) (rho a2) (rho a3) a1 a2 a3 a4 a5 a6 =
      mpPolyCore (rho a1) (rho a3) (rho a2) a1 a3 a2 a4 a6 a5 := by unfold mpPolyCore deltaX4; ring
  have hmul : a2 * a3 = a3 * a2 := mul_comm a2 a3
  have hsq : (a2 * a2 - a3 * a3) * (a2 * a2 - a3 * a3) = (a3 * a3 - a2 * a2) * (a3 * a3 - a2 * a2) := by ring
  simp only [uy2Core]
  rw [hm, hmp, hd, hd4, hmul, hsq]

private theorem fermatSlotCond_0_wing {c a1 a2 a3 a4 a5 a6 : ℝ}
    (h : fermatSlotCond 0 c (vec6 a1 a2 a3 a4 a5 a6)) :
    fermatSlotCond 0 c (vec6 a1 a3 a2 a4 a6 a5) := by
  have hd : deltaY a1 a2 a3 a4 a5 a6 = deltaY a1 a3 a2 a4 a6 a5 := by unfold deltaY deltaX; ring
  have hu : upsX (a2 * a2) (a3 * a3) (a4 * a4) = upsX (a3 * a3) (a2 * a2) (a4 * a4) := by unfold upsX; ring
  have hm : mPolyCore (rho a1) (rho a2) (rho a3) a1 a2 a3 a4 a5 a6 =
      mPolyCore (rho a1) (rho a3) (rho a2) a1 a3 a2 a4 a6 a5 := by unfold mPolyCore deltaX4; ring
  have hmul : a2 * a3 = a3 * a2 := mul_comm a2 a3
  simp only [fermatSlotCond, cleanDerivLinTarget, muTarget, uy2Target, Fin.val_zero, vec6] at h ⊢
  rcases h with h | h | h | h
  · left; simp only [cleanDerivLinCore, Bool.false_eq_true, ↓reduceIte, add_zero] at h ⊢; rwa [hm, hmul, hu, hd] at h
  · right; left; simp only [cleanDerivLinCore, ↓reduceIte, add_zero] at h ⊢; rwa [hm, hmul, hu, hd] at h
  · right; right; left; rwa [muCore_wing] at h
  · right; right; right; rwa [uy2Core_wing] at h

private theorem fermatSlotCond_1_iff (c a1 a2 a3 a4 a5 a6 : ℝ) :
    fermatSlotCond 1 c (vec6 a1 a2 a3 a4 a5 a6) ↔ fermatSlotCond 0 c (vec6 a2 a3 a1 a5 a6 a4) := by
  simp only [fermatSlotCond, cleanDerivLinTarget, muTarget, uy2Target, Fin.val_zero, Fin.val_one, vec6, add_zero]

private theorem fermatSlotCond_2_iff (c a1 a2 a3 a4 a5 a6 : ℝ) :
    fermatSlotCond 2 c (vec6 a1 a2 a3 a4 a5 a6) ↔ fermatSlotCond 0 c (vec6 a3 a1 a2 a6 a4 a5) := by
  simp only [fermatSlotCond, cleanDerivLinTarget, muTarget, uy2Target, Fin.val_zero, Fin.val_two, vec6, add_zero]

private theorem fermatSlotCond_swap23 {c y1 y2 y3 y4 y5 y6 : ℝ}
    (h : fermatSlotCond 2 c (vec6 y1 y3 y2 y4 y6 y5)) : fermatSlotCond 1 c (vec6 y1 y2 y3 y4 y5 y6) :=
  (fermatSlotCond_1_iff c y1 y2 y3 y4 y5 y6).mpr (fermatSlotCond_0_wing ((fermatSlotCond_2_iff c y1 y3 y2 y4 y6 y5).mp h))

private theorem fermatSlotCond_swap23_sym {c y1 y2 y3 y4 y5 y6 : ℝ}
    (h : fermatSlotCond 1 c (vec6 y1 y3 y2 y4 y6 y5)) : fermatSlotCond 2 c (vec6 y1 y2 y3 y4 y5 y6) :=
  (fermatSlotCond_2_iff c y1 y2 y3 y4 y5 y6).mpr (fermatSlotCond_0_wing ((fermatSlotCond_1_iff c y1 y3 y2 y4 y6 y5).mp h))

private theorem tags_8282_s8_HH : treeTagsOk (fun s => decide (s = 0)) tree_nliLp_8282573160_face_3d_s8_HH = true := by decide +kernel
private theorem tags_8282_s8_LH : treeTagsOk (fun s => decide (s = 0 ∨ s = 4)) tree_nliLp_8282573160_face_3d_s8_LH = true := by decide +kernel
private theorem tags_8282_s8_LL : treeTagsOk (fun s => decide (s = 20 ∨ s = 22)) tree_nliLp_8282573160_face_3d_s8_LL = true := by decide +kernel

theorem lpW1_8282573160 : lpIneqStatement_051 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hf1 : (2.18 : ℝ) = 109 / 50 := by norm_num
  have hf2 : (2.52 : ℝ) = 63 / 25 := by norm_num
  have hf3 : (2.0 : ℝ) = 2 := (by norm_num); have hf4 : (4.0 : ℝ) = 4 := by norm_num
  have hf5 : (0.1413 : ℝ) = 1413 / 10000 := (by norm_num); have hf6 : (0.214 : ℝ) = 107 / 500 := by norm_num
  have hf7 : (0.1259 : ℝ) = 1259 / 10000 := (by norm_num); have hf8 : (0.067 : ℝ) = 67 / 1000 := by norm_num
  have hf9 : (0.241 : ℝ) = 241 / 1000 := by norm_num
  simp only [hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hmu_y4 : ∀ a4, (63 / 25 ≤ a4 ∧ a4 ≤ sqrt8) → 0 ≤ muCore (-(67 / 1000 : ℝ)) y1 y2 y3 a4 y5 y6 := by
    intro a4 ha4
    have hq : (qrToQ ⟨-67, 999⟩ : ℝ) = -(67 / 1000 : ℝ) := by dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
    have ha4_hi := le_trans ha4.2 sqrt8_le_hi
    by_cases h23 : y2 ≤ y3
    · have hp := mu_pos_of_treeOK 0 ⟨-67, 999⟩ none _ [(1, 2)] _ (lpCert cert_nliLp_8282573160_mu_6d_y4_c067)
        (vec6 y1 y2 y3 a4 y5 y6) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_mu_6d_y4_c067, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, hy2.1, hy2.2, hy3.1, hy3.2, ha4.1, ha4_hi, hy5.1, hy5.2, hy6.1, hy6.2]))
        (fun p hp => by simp at hp; subst hp; exact h23) trivial
      simp only [muTarget, Fin.val_zero, vec6, hq] at hp; exact le_of_lt hp
    · have hp := mu_pos_of_treeOK 0 ⟨-67, 999⟩ none _ [(1, 2)] _ (lpCert cert_nliLp_8282573160_mu_6d_y4_c067)
        (vec6 y1 y3 y2 a4 y6 y5) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_mu_6d_y4_c067, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, hy2.1, hy2.2, hy3.1, hy3.2, ha4.1, ha4_hi, hy5.1, hy5.2, hy6.1, hy6.2]))
        (fun p hp => by simp at hp; subst hp; exact le_of_not_ge h23) trivial
      simp only [muTarget, Fin.val_zero, vec6, hq] at hp
      rw [muCore_wing] at hp; exact le_of_lt hp
  have hmin4 := taum_min_at_endpoints_of_mu (cLin := -(67 / 1000 : ℝ)) (y1 := y1) (y2 := y2) (y3 := y3) (y5 := y5) (y6 := y6)
    (a := 63 / 25) (b := sqrt8) (y4 := y4) (by linarith) (by linarith) (by linarith) (by norm_num)
    (fun q hq => deltaY_pos_252_30_4 ⟨by linarith [hy1.1], hy1.2⟩ ⟨hy2.1, by linarith [hy2.2]⟩ ⟨hy3.1, by linarith [hy3.2]⟩
      ⟨by linarith [hq.1], le_trans hq.2 (le_trans sqrt8_le_hi (by norm_num))⟩ hy5 hy6)
    (fun q hq => upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1])
      (by linarith [hq.2, sqrt8_le_hi, hy2.1, hy3.1]) (by linarith [hq.1, hy2.1, hy3.2]) (by linarith [hq.1, hy2.2, hy3.1]))
    (fun q hq => hmu_y4 q ⟨le_of_lt hq.1, le_of_lt hq.2⟩) hy4
  suffices hboth : ∀ a4, (a4 = 63 / 25 ∨ a4 = sqrt8) →
      0 < taum y1 y2 y3 a4 y5 y6 + -(241 / 1000 : ℝ) * y5 + -(241 / 1000 : ℝ) * y6 +
        (98083 / 50000 - 107 / 500 * y1 - 1259 / 10000 * y2 - 1259 / 10000 * y3 - 67 / 1000 * a4) by
    have hL := hboth (63 / 25) (Or.inl rfl); have hR := hboth sqrt8 (Or.inr rfl)
    have := lt_of_lt_of_le (lt_min (show -(98083 / 50000 - 107 / 500 * y1 - 1259 / 10000 * y2 - 1259 / 10000 * y3 - 241 / 1000 * y5 - 241 / 1000 * y6) < taum y1 y2 y3 (63 / 25) y5 y6 + -(67 / 1000) * (63 / 25) by linarith) (show -(98083 / 50000 - 107 / 500 * y1 - 1259 / 10000 * y2 - 1259 / 10000 * y3 - 241 / 1000 * y5 - 241 / 1000 * y6) < taum y1 y2 y3 sqrt8 y5 y6 + -(67 / 1000) * sqrt8 by linarith)) hmin4; linarith
  intro a4 ha4
  set c0q : QR := ⟨98083, 49999⟩
  set cyq : Fin 6 → QR := vec6 ⟨-107, 499⟩ ⟨-1259, 9999⟩ ⟨-1259, 9999⟩ ⟨-67, 999⟩ ⟨-241, 999⟩ ⟨-241, 999⟩
  have h1w : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨by linarith [hy1.1], hy1.2⟩
  have h2w : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨hy2.1, by linarith [hy2.2]⟩
  have h3w : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨hy3.1, by linarith [hy3.2]⟩
  rcases ha4 with rfl | rfl
  · have heval252 : ∀ {b t sp} (hsub : ∀ x, (tBox b).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
        (hc : CheckLpTreeOK [mkEulerTaumAdapter ⟨0, 0⟩ c0q cyq] none sp b t)
        {b2 b3 a5 a6 : ℝ}, (tBox b).mem (vec6 y1 b2 b3 (63 / 25) a5 a6) →
        (∀ p ∈ sp, vec6 y1 b2 b3 (63 / 25) a5 a6 p.1 ≤ vec6 y1 b2 b3 (63 / 25) a5 a6 p.2) →
        0 < taum y1 b2 b3 (63 / 25) a5 a6 + -(241 / 1000 : ℝ) * a5 + -(241 / 1000 : ℝ) * a6 +
          (98083 / 50000 - 107 / 500 * y1 - 1259 / 10000 * b2 - 1259 / 10000 * b3 - 67 / 1000 * (63 / 25)) := by
      intro b t sp hsub hc b2 b3 a5 a6 hm hsp
      have hp := eulerTaum_pos_on_sub252 hsub hc hm hsp
      simp only [Fin.sum_univ_six, c0q, cyq, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp; norm_num at hp; linarith
    have h252_LH : ∀ b2 b3, (2 ≤ b2 ∧ b2 ≤ 109 / 50) → (2 ≤ b3 ∧ b3 ≤ 109 / 50) →
        0 < taum y1 b2 b3 (63 / 25) 2 (63 / 25) + -(241 / 1000 : ℝ) * 2 + -(241 / 1000 : ℝ) * (63 / 25) +
          (98083 / 50000 - 107 / 500 * y1 - 1259 / 10000 * b2 - 1259 / 10000 * b3 - 67 / 1000 * (63 / 25)) := by
      intro b2 b3 hb2 hb3
      exact heval252 (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_8282573160_face_3d_252_LH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith [hi.1], by linarith [hi.2]⟩))
        (lpCert cert_nliLp_8282573160_face_3d_252_LH) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_face_3d_252_LH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact hy1 | exact hb2 | exact hb3)) (fun _ h => by cases h)
    refine fermat_2d_pos_of_corners (by norm_num) h1w h2w h3w (by norm_num) hy5 hy6 ?_ ?_ ?_ ?_ ?_ ?_
    · intro t5 t6 ht5 ht6
      by_cases h23 : y2 ≤ y3
      · exact fermat_8282_disj8 (lpCert cert_nliLp_8282573160_fermat_5d_252) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_fermat_5d_252, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, hy2.1, hy2.2, hy3.1, hy3.2, ht5.1, ht5.2, ht6.1, ht6.2])) h23
      · rcases fermat_8282_disj8 (lpCert cert_nliLp_8282573160_fermat_5d_252) (x := vec6 y1 y3 y2 (63 / 25) t6 t5) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_fermat_5d_252, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, hy2.1, hy2.2, hy3.1, hy3.2, ht5.1, ht5.2, ht6.1, ht6.2])) (le_of_not_ge h23) with h1' | h2'
        · exact Or.inr (fermatSlotCond_swap23_sym h1')
        · exact Or.inl (fermatSlotCond_swap23 h2')
    · intro t6 ht6; exact fermat_8282_disj4 (lpCert cert_nliLp_8282573160_fermat_4d_252_lo) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_fermat_4d_252_lo, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, hy2.1, hy2.2, hy3.1, hy3.2, ht6.1, ht6.2]))
    · intro t6 ht6; exact fermat_8282_disj4 (lpCert cert_nliLp_8282573160_fermat_4d_252_hi) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_fermat_4d_252_hi, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, hy2.1, hy2.2, hy3.1, hy3.2, ht6.1, ht6.2]))
    · intro t5 ht5; exact fermatSlotCond_swap23 (fermat_8282_disj4 (lpCert cert_nliLp_8282573160_fermat_4d_252_lo) (x := vec6 y1 y3 y2 (63 / 25) 2 t5) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_fermat_4d_252_lo, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, hy2.1, hy2.2, hy3.1, hy3.2, ht5.1, ht5.2])))
    · intro t5 ht5; exact fermatSlotCond_swap23 (fermat_8282_disj4 (lpCert cert_nliLp_8282573160_fermat_4d_252_hi) (x := vec6 y1 y3 y2 (63 / 25) (63 / 25) t5) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_fermat_4d_252_hi, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, hy2.1, hy2.2, hy3.1, hy3.2, ht5.1, ht5.2])))
    · intro a5 ha5 a6 ha6
      rcases ha5 with rfl | rfl <;> rcases ha6 with rfl | rfl
      · have hsub : ∀ x, (tBox box_nliLp_8282573160_face_3d_252_LL).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25 := fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_8282573160_face_3d_252_LL, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith [hi.1], by linarith [hi.2]⟩)
        by_cases h23 : y2 ≤ y3
        · exact heval252 hsub (lpCert cert_nliLp_8282573160_face_3d_252_LL) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_face_3d_252_LL, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact hy1 | exact hy2 | exact hy3)) (fun p hp => by simp at hp; subst hp; exact h23)
        · rw [taum_swap23]
          have := heval252 (b2 := y3) (b3 := y2) (a5 := 2) (a6 := 2) hsub (lpCert cert_nliLp_8282573160_face_3d_252_LL) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_face_3d_252_LL, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact hy1 | exact hy3 | exact hy2)) (fun p hp => by simp at hp; subst hp; exact le_of_not_ge h23)
          linarith
      · exact h252_LH y2 y3 hy2 hy3
      · rw [taum_swap23]; have := h252_LH y3 y2 hy3 hy2; linarith
      · have hsub : ∀ x, (tBox box_nliLp_8282573160_face_3d_252_HH).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25 := fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_8282573160_face_3d_252_HH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; exact ⟨by linarith [hi.1], by linarith [hi.2]⟩)
        by_cases h23 : y2 ≤ y3
        · exact heval252 hsub (lpCert cert_nliLp_8282573160_face_3d_252_HH) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_face_3d_252_HH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact hy1 | exact hy2 | exact hy3)) (fun p hp => by simp at hp; subst hp; exact h23)
        · rw [taum_swap23]
          have := heval252 (b2 := y3) (b3 := y2) (a5 := 63 / 25) (a6 := 63 / 25) hsub (lpCert cert_nliLp_8282573160_face_3d_252_HH) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_face_3d_252_HH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact hy1 | exact hy3 | exact hy2)) (fun p hp => by simp at hp; subst hp; exact le_of_not_ge h23)
          linarith
  · have hs8_mem : 1414213562373 / 500000000000 ≤ sqrt8 ∧ sqrt8 ≤ 2828427124747 / 1000000000000 := ⟨lo5_le_sqrt8, sqrt8_le_hi⟩
    have hs8_23 : 2 ≤ sqrt8 ∧ sqrt8 ≤ 3 := ⟨by linarith [lo5_le_sqrt8], by linarith [sqrt8_le_hi]⟩
    have haux_s8 : ∀ {b : CBox6} (hb : ∀ x, (tBox b).mem x → (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧ (2 ≤ x 3 ∧ x 3 ≤ 3) ∧ (2 ≤ x 4 ∧ x 4 ≤ 63 / 25) ∧ (2 ≤ x 5 ∧ x 5 ≤ 63 / 25))
        {allowLo allowHi : Fin 3 → Prop}
        (hlo : ∀ (k : Fin 3), allowLo k → ∀ x, (tBox b).mem x →
          (let (i1, i2, i3, i4, i5, i6) := cycPerm k.val;
           let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0;
           -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6)) *
             (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1))
        (hhi : ∀ (k : Fin 3), allowHi k → ∀ x, (tBox b).mem x →
          (let (i1, i2, i3, i4, i5, i6) := cycPerm k.val;
           let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0;
           -1 < -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6)) *
             (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹)),
        LpDeltaTagCond b allowLo allowHi ∧ (∀ x, (tBox b).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) ∧
        (∀ x, (tBox b).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)) ∧
        (∀ x, (tBox b).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)) ∧
        (∀ x, (tBox b).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := fun {b} hb {allowLo allowHi} hlo hhi =>
      ⟨⟨fun x hx i => by have ⟨b0,b1,b2,b3,b4,b5⟩ := hb x hx; fin_cases i <;> (dsimp only; simp only [fin6_val]; linarith [b0.1, b1.1, b2.1, b3.1, b4.1, b5.1]),
        fun x hx => by have ⟨b0,b1,b2,b3,b4,b5⟩ := hb x hx; exact deltaY_pos_252_30_4 b0 b1 b2 b3 b4 b5, hlo, hhi⟩,
       fun x hx => by have ⟨b0,b1,b2,b3,b4,b5⟩ := hb x hx; exact (eulerAux_y4_wide b0 b1 b2 b3 b4 b5).1,
       fun x hx => by have ⟨b0,b1,b2,b3,b4,b5⟩ := hb x hx; exact (eulerAux_y4_wide b0 b1 b2 b3 b4 b5).2.1,
       fun x hx => by have ⟨b0,b1,b2,b3,b4,b5⟩ := hb x hx; exact (eulerAux_y4_wide b0 b1 b2 b3 b4 b5).2.2.1,
       fun x hx => by have ⟨b0,b1,b2,b3,b4,b5⟩ := hb x hx; exact (eulerAux_y4_wide b0 b1 b2 b3 b4 b5).2.2.2⟩
    have hs8_LH : ∀ b2 b3, (2 ≤ b2 ∧ b2 ≤ 109 / 50) → (2 ≤ b3 ∧ b3 ≤ 109 / 50) →
        0 < taum y1 b2 b3 sqrt8 2 (63 / 25) + -(241 / 1000 : ℝ) * 2 + -(241 / 1000 : ℝ) * (63 / 25) +
          (98083 / 50000 - 107 / 500 * y1 - 1259 / 10000 * b2 - 1259 / 10000 * b3 - 67 / 1000 * sqrt8) := by
      intro b2 b3 hb2 hb3
      have ⟨hcnd, hu1, hu2, hu3, hea⟩ := haux_s8 (b := box_nliLp_8282573160_face_3d_s8_LH)
        (fun x hx => by have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5; dsimp [box_nliLp_8282573160_face_3d_s8_LH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'; exact ⟨⟨by linarith [h0.1], h0.2⟩, ⟨h1'.1, by linarith [h1'.2]⟩, ⟨h2'.1, by linarith [h2'.2]⟩, ⟨by linarith [h3'.1], by linarith [h3'.2]⟩, ⟨by linarith [h4'.1], by linarith [h4'.2]⟩, ⟨by linarith [h5'.1], by linarith [h5'.2]⟩⟩)
        (allowLo := fun k => k = 1) (allowHi := fun _ => False)
        (fun k hk x hx => by
          subst hk; have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5
          dsimp [box_nliLp_8282573160_face_3d_s8_LH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'
          dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; refine t_lt_one_of_d4_pos (by first | linarith [h0.1] | linarith [h1'.1] | linarith [h2'.1] | linarith [h0] | linarith [h1'] | linarith [h2']) (deltaY_pos_252_30_4 ⟨by linarith [h0.1], h0.2⟩ ⟨h1'.1, by linarith [h1'.2]⟩ ⟨h2'.1, by linarith [h2'.2]⟩ ⟨by linarith [h3'.1], by linarith [h3'.2]⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'.1], by linarith [h5'.2]⟩) ?_
          exact deltaX4_gt_of_corners (S := 10000) (by norm_num) (cI := 0) (a1 := 40000) (b1 := 63504) (a2 := 40000) (b2 := 63504) (a3 := 40000) (b3 := 63504) (a4 := 40000) (b4 := 40000) (a5 := 63504) (b5 := 63504) (a6 := 79999) (b6 := 80001) (by norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [h1'.1, h1'.2]) (by push_cast; constructor <;> nlinarith [h2'.1, h2'.2]) (by push_cast; constructor <;> nlinarith [h0.1, h0.2]) (by push_cast; constructor <;> nlinarith [h4'.1, h4'.2]) (by push_cast; constructor <;> nlinarith [h5'.1, h5'.2]) (by push_cast; constructor <;> nlinarith [h3'.1, h3'.2]))
        (fun _ h => False.elim h)
      have hp := eulerTaum_pos_of_treeL2Plus_tagged ⟨0, 0⟩ c0q cyq (fun s => decide (s = 0 ∨ s = 4))
        (fun k => k = 1) (fun _ => False) none _ [] _ hcnd
        (fun s hs => by simp only [decide_eq_true_eq] at hs; rcases hs with rfl | rfl <;> decide)
        hu1 hu2 hu3 hea tags_8282_s8_LH (lpCert cert_nliLp_8282573160_face_3d_s8_LH) (vec6 y1 b2 b3 sqrt8 2 (63 / 25))
        (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_face_3d_s8_LH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact hy1 | exact hb2 | exact hb3 | exact hs8_mem)) (fun _ h => by cases h) trivial
      simp only [eulerTaumTarget, Fin.sum_univ_six, c0q, cyq, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp; norm_num at hp; linarith
    refine fermat_2d_pos_of_corners (by norm_num) h1w h2w h3w hs8_23 hy5 hy6 ?_ ?_ ?_ ?_ ?_ ?_
    · intro t5 t6 ht5 ht6
      by_cases h23 : y2 ≤ y3
      · exact fermat_8282_disj8 (lpCert cert_nliLp_8282573160_fermat_5d_s8) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_fermat_5d_s8, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, hy2.1, hy2.2, hy3.1, hy3.2, hs8_mem.1, hs8_mem.2, ht5.1, ht5.2, ht6.1, ht6.2])) h23
      · rcases fermat_8282_disj8 (lpCert cert_nliLp_8282573160_fermat_5d_s8) (x := vec6 y1 y3 y2 sqrt8 t6 t5) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_fermat_5d_s8, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, hy2.1, hy2.2, hy3.1, hy3.2, hs8_mem.1, hs8_mem.2, ht5.1, ht5.2, ht6.1, ht6.2])) (le_of_not_ge h23) with h1' | h2'
        · exact Or.inr (fermatSlotCond_swap23_sym h1')
        · exact Or.inl (fermatSlotCond_swap23 h2')
    · intro t6 ht6; exact fermat_8282_disj4 (lpCert cert_nliLp_8282573160_fermat_4d_s8_lo) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_fermat_4d_s8_lo, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, hy2.1, hy2.2, hy3.1, hy3.2, hs8_mem.1, hs8_mem.2, ht6.1, ht6.2]))
    · intro t6 ht6; exact fermat_8282_disj4 (lpCert cert_nliLp_8282573160_fermat_4d_s8_hi) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_fermat_4d_s8_hi, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, hy2.1, hy2.2, hy3.1, hy3.2, hs8_mem.1, hs8_mem.2, ht6.1, ht6.2]))
    · intro t5 ht5; exact fermatSlotCond_swap23 (fermat_8282_disj4 (lpCert cert_nliLp_8282573160_fermat_4d_s8_lo) (x := vec6 y1 y3 y2 sqrt8 2 t5) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_fermat_4d_s8_lo, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, hy2.1, hy2.2, hy3.1, hy3.2, hs8_mem.1, hs8_mem.2, ht5.1, ht5.2])))
    · intro t5 ht5; exact fermatSlotCond_swap23 (fermat_8282_disj4 (lpCert cert_nliLp_8282573160_fermat_4d_s8_hi) (x := vec6 y1 y3 y2 sqrt8 (63 / 25) t5) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_fermat_4d_s8_hi, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, hy2.1, hy2.2, hy3.1, hy3.2, hs8_mem.1, hs8_mem.2, ht5.1, ht5.2])))
    · intro a5 ha5 a6 ha6
      rcases ha5 with rfl | rfl <;> rcases ha6 with rfl | rfl
      · have ⟨hcnd, hu1, hu2, hu3, hea⟩ := haux_s8 (b := box_nliLp_8282573160_face_3d_s8_LL)
          (fun x hx => by have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5; dsimp [box_nliLp_8282573160_face_3d_s8_LL, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'; exact ⟨⟨by linarith [h0.1], h0.2⟩, ⟨h1'.1, by linarith [h1'.2]⟩, ⟨h2'.1, by linarith [h2'.2]⟩, ⟨by linarith [h3'.1], by linarith [h3'.2]⟩, ⟨by linarith [h4'.1], by linarith [h4'.2]⟩, ⟨by linarith [h5'.1], by linarith [h5'.2]⟩⟩)
          (allowLo := fun k => k = 1 ∨ k = 2) (allowHi := fun k => k = 0)
          (fun k hk x hx => by
            have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5
            dsimp [box_nliLp_8282573160_face_3d_s8_LL, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'
            have hD : 0 < deltaXY x := deltaY_pos_252_30_4 ⟨by linarith [h0.1], h0.2⟩ ⟨h1'.1, by linarith [h1'.2]⟩ ⟨h2'.1, by linarith [h2'.2]⟩ ⟨by linarith [h3'.1], by linarith [h3'.2]⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'.1], by linarith [h5'.2]⟩
            rcases hk with rfl | rfl
            · dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; exact t_lt_one_of_d4_pos (by linarith [h1'.1]) hD (deltaX4_gt_of_corners (S := 10000) (by norm_num) (cI := 0) (a1 := 40000) (b1 := 63504) (a2 := 40000) (b2 := 63504) (a3 := 40000) (b3 := 63504) (a4 := 40000) (b4 := 40000) (a5 := 40000) (b5 := 40000) (a6 := 79999) (b6 := 80001) (by norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [h1'.1, h1'.2]) (by push_cast; constructor <;> nlinarith [h2'.1, h2'.2]) (by push_cast; constructor <;> nlinarith [h0.1, h0.2]) (by push_cast; constructor <;> nlinarith [h4'.1, h4'.2]) (by push_cast; constructor <;> nlinarith [h5'.1, h5'.2]) (by push_cast; constructor <;> nlinarith [h3'.1, h3'.2]))
            · dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; exact t_lt_one_of_d4_pos (by linarith [h2'.1]) hD (deltaX4_gt_of_corners (S := 10000) (by norm_num) (cI := 0) (a1 := 40000) (b1 := 63504) (a2 := 40000) (b2 := 63504) (a3 := 40000) (b3 := 63504) (a4 := 40000) (b4 := 40000) (a5 := 79999) (b5 := 80001) (a6 := 40000) (b6 := 40000) (by norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [h2'.1, h2'.2]) (by push_cast; constructor <;> nlinarith [h0.1, h0.2]) (by push_cast; constructor <;> nlinarith [h1'.1, h1'.2]) (by push_cast; constructor <;> nlinarith [h5'.1, h5'.2]) (by push_cast; constructor <;> nlinarith [h3'.1, h3'.2]) (by push_cast; constructor <;> nlinarith [h4'.1, h4'.2])))
          (fun k hk x hx => by
            subst hk; have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5
            dsimp [box_nliLp_8282573160_face_3d_s8_LL, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'
            dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; refine neg_one_lt_t_of_d4_neg (by first | linarith [h0.1] | linarith [h1'.1] | linarith [h2'.1] | linarith [h0] | linarith [h1'] | linarith [h2']) (deltaY_pos_252_30_4 ⟨by linarith [h0.1], h0.2⟩ ⟨h1'.1, by linarith [h1'.2]⟩ ⟨h2'.1, by linarith [h2'.2]⟩ ⟨by linarith [h3'.1], by linarith [h3'.2]⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'.1], by linarith [h5'.2]⟩) ?_
            exact deltaX4_lt_of_corners (S := 10000) (by norm_num) (cI := 0) (m := 55080) (a1 := 46656) (b1 := 63504) (a2 := 40000) (b2 := 63504) (a3 := 40000) (b3 := 63504) (a4 := 79999) (b4 := 80001) (a5 := 40000) (b5 := 40000) (a6 := 40000) (b6 := 40000) (by norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [h0.1, h0.2]) (by push_cast; constructor <;> nlinarith [h1'.1, h1'.2]) (by push_cast; constructor <;> nlinarith [h2'.1, h2'.2]) (by push_cast; constructor <;> nlinarith [h3'.1, h3'.2]) (by push_cast; constructor <;> nlinarith [h4'.1, h4'.2]) (by push_cast; constructor <;> nlinarith [h5'.1, h5'.2]))
        have hev := eulerTaum_pos_of_treeL2Plus_tagged ⟨0, 0⟩ c0q cyq (fun s => decide (s = 20 ∨ s = 22))
          (fun k => k = 1 ∨ k = 2) (fun k => k = 0) none _ [(1, 2)] _ hcnd
          (fun s hs => by simp only [decide_eq_true_eq] at hs; rcases hs with rfl | rfl <;> decide)
          hu1 hu2 hu3 hea tags_8282_s8_LL (lpCert cert_nliLp_8282573160_face_3d_s8_LL)
        by_cases h23 : y2 ≤ y3
        · have hp := hev (vec6 y1 y2 y3 sqrt8 2 2) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_face_3d_s8_LL, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact hy1 | exact hy2 | exact hy3 | exact hs8_mem)) (fun p hp => by simp at hp; subst hp; exact h23) trivial
          simp only [eulerTaumTarget, Fin.sum_univ_six, c0q, cyq, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp; norm_num at hp; linarith
        · rw [taum_swap23]; have hp := hev (vec6 y1 y3 y2 sqrt8 2 2) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_face_3d_s8_LL, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact hy1 | exact hy3 | exact hy2 | exact hs8_mem)) (fun p hp => by simp at hp; subst hp; exact le_of_not_ge h23) trivial
          simp only [eulerTaumTarget, Fin.sum_univ_six, c0q, cyq, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp; norm_num at hp; linarith
      · exact hs8_LH y2 y3 hy2 hy3
      · rw [taum_swap23]; have := hs8_LH y3 y2 hy3 hy2; linarith
      · have ⟨hcnd, hu1, hu2, hu3, hea⟩ := haux_s8 (b := box_nliLp_8282573160_face_3d_s8_HH)
          (fun x hx => by have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5; dsimp [box_nliLp_8282573160_face_3d_s8_HH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'; exact ⟨⟨by linarith [h0.1], h0.2⟩, ⟨h1'.1, by linarith [h1'.2]⟩, ⟨h2'.1, by linarith [h2'.2]⟩, ⟨by linarith [h3'.1], by linarith [h3'.2]⟩, ⟨by linarith [h4'.1], by linarith [h4'.2]⟩, ⟨by linarith [h5'.1], by linarith [h5'.2]⟩⟩)
          (allowLo := fun _ => False) (allowHi := fun _ => False) (fun _ h => False.elim h) (fun _ h => False.elim h)
        have hev := eulerTaum_pos_of_treeL2Plus_tagged ⟨0, 0⟩ c0q cyq (fun s => decide (s = 0))
          (fun _ => False) (fun _ => False) none _ [(1, 2)] _ hcnd
          (fun s hs => by simp only [decide_eq_true_eq] at hs; subst hs; decide)
          hu1 hu2 hu3 hea tags_8282_s8_HH (lpCert cert_nliLp_8282573160_face_3d_s8_HH)
        by_cases h23 : y2 ≤ y3
        · have hp := hev (vec6 y1 y2 y3 sqrt8 (63 / 25) (63 / 25)) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_face_3d_s8_HH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact hy1 | exact hy2 | exact hy3 | exact hs8_mem)) (fun p hp => by simp at hp; subst hp; exact h23) trivial
          simp only [eulerTaumTarget, Fin.sum_univ_six, c0q, cyq, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp; norm_num at hp; linarith
        · rw [taum_swap23]; have hp := hev (vec6 y1 y3 y2 sqrt8 (63 / 25) (63 / 25)) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8282573160_face_3d_s8_HH, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact hy1 | exact hy3 | exact hy2 | exact hs8_mem)) (fun p hp => by simp at hp; subst hp; exact le_of_not_ge h23) trivial
          simp only [eulerTaumTarget, Fin.sum_univ_six, c0q, cyq, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp; norm_num at hp; linarith

/-! ## 2. `nliLp_7043724150_a_reduced_v2` (`lpIneqStatement_117`) -/

private theorem tags_7043_s2_s0 : treeTagsOk (fun s => decide (s = 0 ∨ s = 1)) tree_nliLp_7043724150_a_reduced_v2_s2_dirty_y1_s0 = true := by decide +kernel
private theorem tags_7043_s2_s1 : treeTagsOk (fun s => decide (s = 0 ∨ s = 1)) tree_nliLp_7043724150_a_reduced_v2_s2_dirty_y1_s1 = true := by decide +kernel
private theorem tags_7043_s2_s2 : treeTagsOk (fun s => decide (s = 0 ∨ s = 1)) tree_nliLp_7043724150_a_reduced_v2_s2_dirty_y1_s2 = true := by decide +kernel
private theorem tags_7043_s3 : treeTagsOk (fun s => decide (s = 0 ∨ s = 1 ∨ s = 17 ∨ s = 25)) tree_nliLp_7043724150_a_reduced_v2_s3_euler_4d = true := by decide +kernel

theorem lpW1_7043724150_a_reduced_v2 : lpIneqStatement_117 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hh0 : (2 : ℝ) * h0 = 63 / 25 := by unfold h0; norm_num
  have hf1 : (4.72 : ℝ) = 118 / 25 := (by norm_num); have hf2 : (6.248 : ℝ) / (2 : ℝ) = 781 / 250 := by norm_num
  simp only [hh0, hf1, hf2] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hy5' : 63 / 25 ≤ y5 ∧ y5 ≤ 2828427124747 / 1000000000000 := ⟨hy5.1, le_trans hy5.2 sqrt8_le_hi⟩
  have hy5_23 : 2 ≤ y5 ∧ y5 ≤ 3 := ⟨by linarith [hy5'.1], by linarith [hy5'.2]⟩
  have h1 : taumCombo (118 / 25) y1 y2 y3 2 y5 y6 ≤ taumCombo (118 / 25) y1 y2 y3 y4 y5 y6 :=
    tc_mono_y4 (118 / 25) y1 y2 y3 2 y4 y5 y6 (by linarith) (by linarith) (by linarith) (by norm_num) hy4.1
      (fun q hq => deltaY_pos_y5_wide hy1 hy2 hy3 ⟨hq.1, le_trans hq.2 hy4.2⟩ hy5_23 hy6)
      (fun q hq => upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1]) (by linarith [hq.2, hy4.2, hy2.1, hy3.1]) (by linarith [hq.1, hy2.1, hy3.2]) (by linarith [hq.1, hy2.2, hy3.1]))
      (fun q hq => by
        have hp := cleanDeriv_pos_of_treeOK 0 false ⟨118, 24⟩ none _ [] _ (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_7043724150_a_reduced_v2_s1_clean_y4, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi; norm_num at hi; dsimp only; simp only [fin6_val]; linarith [hi.1])) (lpCert cert_nliLp_7043724150_a_reduced_v2_s1_clean_y4)
          (vec6 y1 y2 y3 q y5 y6) (fun i => by fin_cases i <;> (dsimp [box_nliLp_7043724150_a_reduced_v2_s1_clean_y4, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, hy2.1, hy2.2, hy3.1, hy3.2, hq.1, hq.2, hy4.2, hy5'.1, hy5'.2, hy6.1, hy6.2])) (fun _ h => by cases h) trivial
        simp only [cleanDerivTarget, Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp; norm_num at hp; exact hp)
  have h2 : taumCombo (118 / 25) 2 y2 y3 2 y5 y6 ≤ taumCombo (118 / 25) y1 y2 y3 2 y5 y6 := by
    have hok : ∀ tag, decide (tag = 0 ∨ tag = 1) = true → (tag = 1 → (0 : Fin 3) = 0) ∧ (tag ≠ 0 ∧ tag ≠ 1 → False) := fun t ht => by simp only [decide_eq_true_eq] at ht; rcases ht with rfl | rfl <;> decide
    have hcond_s2 : ∀ {b : CBox6},
        (∀ x, (tBox b).mem x → (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
          x 3 = 2 ∧ (63 / 25 ≤ x 4 ∧ x 4 ≤ 2828427124747 / 1000000000000) ∧ (2 ≤ x 5 ∧ x 5 ≤ 63 / 25)) →
        LpDeltaTagCond b (fun k => k = 0) (fun _ => False) := fun hb =>
      ⟨fun x hx i => by have ⟨b0,b1,b2,b3,b4,b5⟩ := hb x hx; fin_cases i <;> (dsimp only; simp only [fin6_val]; linarith [b0.1, b1.1, b2.1, b3, b4.1, b5.1]),
       fun x hx => by have ⟨b0,b1,b2,b3,b4,b5⟩ := hb x hx; exact deltaY_pos_y5_wide b0 b1 b2 ⟨by linarith [b3], by linarith [b3]⟩ ⟨by linarith [b4.1], by linarith [b4.2]⟩ b5,
       fun k hk x hx => by
         subst hk; have ⟨b0,b1,b2,b3,b4,b5⟩ := hb x hx
         dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; refine t_lt_one_of_d4_pos (by first | linarith [b0.1] | linarith [h0.1] | linarith [h1'.1] | linarith [h2'.1] | linarith [h0] | linarith [h1'] | linarith [h2']) (deltaY_pos_y5_wide b0 b1 b2 ⟨by linarith [b3], by linarith [b3]⟩ ⟨by linarith [b4.1], by linarith [b4.2]⟩ b5) ?_
         exact deltaX4_gt_of_corners (S := 10000) (by norm_num) (cI := 0) (a1 := 40000) (b1 := 63504) (a2 := 40000) (b2 := 63504) (a3 := 40000) (b3 := 63504) (a4 := 40000) (b4 := 40000) (a5 := 63504) (b5 := 80001) (a6 := 40000) (b6 := 63504) (by norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [b0.1, b0.2]) (by push_cast; constructor <;> nlinarith [b1.1, b1.2]) (by push_cast; constructor <;> nlinarith [b2.1, b2.2]) (by push_cast; constructor <;> nlinarith [b3]) (by push_cast; constructor <;> nlinarith [b4.1, b4.2]) (by push_cast; constructor <;> nlinarith [b5.1, b5.2]),
       fun _ h => False.elim h⟩
    refine tc_mono_y1 (118 / 25) 2 y1 y2 y3 2 y5 y6 (by norm_num) (by linarith) (by linarith) hy1.1
      (fun q hq => deltaY_pos_y5_wide ⟨hq.1, le_trans hq.2 hy1.2⟩ hy2 hy3 (by norm_num) hy5_23 hy6)
      (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by linarith) (by linarith) (by linarith [hq.1, hy2.1, hy6.2]) (by linarith [hq.2, hy1.2, hy2.1, hy6.1]) (by linarith [hq.1, hy2.2, hy6.1]))
      (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by linarith) (by linarith) (by linarith [hq.1, hy3.1, hy5'.2]) (by linarith [hq.2, hy1.2, hy3.1, hy5'.1]) (by linarith [hq.1, hy3.2, hy5'.1]))
      (fun q hq => by
        have hq' : 2 ≤ q ∧ q ≤ 63 / 25 := ⟨hq.1, le_trans hq.2 hy1.2⟩
        have hpos : 0 < dirtyDerivTarget 0 false (qrToQ ⟨118, 24⟩ : ℝ) (vec6 q y2 y3 2 y5 y6) := by
          by_cases hq1 : q ≤ 113 / 50
          · by_cases hq2 : y2 ≤ 113 / 50
            · exact dirtyDeriv_pos_of_treeL2Plus_tagged 0 false ⟨118, 24⟩ _ (fun k => k = 0) (fun _ => False) none _ [] _
                (hcond_s2 fun x hx => by have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5; dsimp [box_nliLp_7043724150_a_reduced_v2_s2_dirty_y1_s0, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'; exact ⟨⟨h0.1, by linarith [h0.2]⟩, ⟨h1'.1, by linarith [h1'.2]⟩, h2', by linarith [h3'.1, h3'.2], h4', h5'⟩)
                hok tags_7043_s2_s0 (lpCert cert_nliLp_7043724150_a_reduced_v2_s2_dirty_y1_s0) (vec6 q y2 y3 2 y5 y6) (fun i => by fin_cases i <;> (dsimp [box_nliLp_7043724150_a_reduced_v2_s2_dirty_y1_s0, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hq'.1, hq1, hy2.1, hq2, hy3.1, hy3.2, hy5'.1, hy5'.2, hy6.1, hy6.2])) (fun _ h => by cases h) trivial
            · exact dirtyDeriv_pos_of_treeL2Plus_tagged 0 false ⟨118, 24⟩ _ (fun k => k = 0) (fun _ => False) none _ [] _
                (hcond_s2 fun x hx => by have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5; dsimp [box_nliLp_7043724150_a_reduced_v2_s2_dirty_y1_s1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'; exact ⟨⟨h0.1, by linarith [h0.2]⟩, ⟨by linarith [h1'.1], h1'.2⟩, h2', by linarith [h3'.1, h3'.2], h4', h5'⟩)
                hok tags_7043_s2_s1 (lpCert cert_nliLp_7043724150_a_reduced_v2_s2_dirty_y1_s1) (vec6 q y2 y3 2 y5 y6) (fun i => by fin_cases i <;> (dsimp [box_nliLp_7043724150_a_reduced_v2_s2_dirty_y1_s1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hq'.1, hq1, hy2.2, hq2, hy3.1, hy3.2, hy5'.1, hy5'.2, hy6.1, hy6.2])) (fun _ h => by cases h) trivial
          · exact dirtyDeriv_pos_of_treeL2Plus_tagged 0 false ⟨118, 24⟩ _ (fun k => k = 0) (fun _ => False) none _ [] _
              (hcond_s2 fun x hx => by have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5; dsimp [box_nliLp_7043724150_a_reduced_v2_s2_dirty_y1_s2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'; exact ⟨⟨by linarith [h0.1], h0.2⟩, h1', h2', by linarith [h3'.1, h3'.2], h4', h5'⟩)
              hok tags_7043_s2_s2 (lpCert cert_nliLp_7043724150_a_reduced_v2_s2_dirty_y1_s2) (vec6 q y2 y3 2 y5 y6) (fun i => by fin_cases i <;> (dsimp [box_nliLp_7043724150_a_reduced_v2_s2_dirty_y1_s2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hq'.2, hq1, hy2.1, hy2.2, hy3.1, hy3.2, hy5'.1, hy5'.2, hy6.1, hy6.2])) (fun _ h => by cases h) trivial
        simp only [dirtyDerivTarget, Bool.false_eq_true, ↓reduceIte, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hpos; norm_num at hpos; exact hpos)
  have h3 : 0 < taumCombo (118 / 25) 2 y2 y3 2 y5 y6 - 781 / 250 := by
    have hmem_s3 : ∀ x, (tBox box_nliLp_7043724150_a_reduced_v2_s3_euler_4d).mem x →
        x 0 = 2 ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧ x 3 = 2 ∧
        (63 / 25 ≤ x 4 ∧ x 4 ≤ 2828427124747 / 1000000000000) ∧ (2 ≤ x 5 ∧ x 5 ≤ 63 / 25) := fun x hx => by
      have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5
      dsimp [box_nliLp_7043724150_a_reduced_v2_s3_euler_4d, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'
      norm_num at h0 h1' h2' h3' h4' h5'; exact ⟨by linarith [h0.1, h0.2], h1', h2', by linarith [h3'.1, h3'.2], h4', h5'⟩
    have hD64 : ∀ x, (tBox box_nliLp_7043724150_a_reduced_v2_s3_euler_4d).mem x → 64 < deltaXY x := fun x hx => by
      have ⟨hx0, h1', h2', hx3, h4', h5'⟩ := hmem_s3 x hx
      unfold deltaXY deltaX; rw [hx0, hx3]
      set a := x 1 * x 1; set b := x 2 * x 2; set e := x 4 * x 4; set f := x 5 * x 5
      have ha : 4 ≤ a ∧ a ≤ 3969 / 625 := ⟨by nlinarith, by nlinarith⟩
      have hb : 4 ≤ b ∧ b ≤ 3969 / 625 := ⟨by nlinarith, by nlinarith⟩
      have he : 3969 / 625 ≤ e ∧ e ≤ 8000001 / 1000000 := ⟨by nlinarith, by nlinarith⟩
      have hf : 4 ≤ f ∧ f ≤ 3969 / 625 := ⟨by nlinarith, by nlinarith⟩
      nlinarith [sq_nonneg (a - 5), sq_nonneg (b - 5), sq_nonneg (e - 7), sq_nonneg (f - 5),
        mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr hb.1), mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2),
        mul_nonneg (sub_nonneg.mpr he.1) (sub_nonneg.mpr hf.1), mul_nonneg (sub_nonneg.mpr he.2) (sub_nonneg.mpr hf.2)]
    have hcnd : LpDeltaTagCond box_nliLp_7043724150_a_reduced_v2_s3_euler_4d (fun k => k = 0 ∨ k = 2) (fun k => k = 1) :=
      ⟨fun x hx i => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem_s3 x hx; fin_cases i <;> (dsimp only; simp only [fin6_val]; linarith [h0, h1'.1, h2'.1, h3', h4'.1, h5'.1]),
       fun x hx => by linarith [hD64 x hx],
       fun k hk x hx => by
         have ⟨hx0, h1', h2', hx3, h4', h5'⟩ := hmem_s3 x hx
         have hD := hD64 x hx
         have hsd8 : 8 < Real.sqrt (deltaXY x) := by rw [show (8 : ℝ) = Real.sqrt 64 by norm_num]; exact Real.sqrt_lt_sqrt (by norm_num) hD
         rcases hk with rfl | rfl
         · dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; refine t_lt_one_of_d4_ge_neg (by first | linarith [hx0] | linarith [h1'.1] | linarith [h2'.1]) (by linarith) ?_
           have : 0 < deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by exact deltaX4_gt_of_corners (S := 10000) (by norm_num) (cI := 0) (a1 := 40000) (b1 := 40000) (a2 := 40000) (b2 := 63504) (a3 := 40000) (b3 := 63504) (a4 := 40000) (b4 := 40000) (a5 := 63504) (b5 := 80001) (a6 := 40000) (b6 := 63504) (by norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [hx0]) (by push_cast; constructor <;> nlinarith [h1'.1, h1'.2]) (by push_cast; constructor <;> nlinarith [h2'.1, h2'.2]) (by push_cast; constructor <;> nlinarith [hx3]) (by push_cast; constructor <;> nlinarith [h4'.1, h4'.2]) (by push_cast; constructor <;> nlinarith [h5'.1, h5'.2])
           nlinarith
         · dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; refine t_lt_one_of_d4_ge_neg (by first | linarith [hx0] | linarith [h1'.1] | linarith [h2'.1]) (by linarith) ?_
           have : -10 < deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) := by exact deltaX4_gt_of_corners (S := 10000) (by norm_num) (cI := -1000000000) (a1 := 40000) (b1 := 63504) (a2 := 40000) (b2 := 40000) (a3 := 40000) (b3 := 63504) (a4 := 40000) (b4 := 63504) (a5 := 40000) (b5 := 40000) (a6 := 63504) (b6 := 80001) (by norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [h2'.1, h2'.2]) (by push_cast; constructor <;> nlinarith [hx0]) (by push_cast; constructor <;> nlinarith [h1'.1, h1'.2]) (by push_cast; constructor <;> nlinarith [h5'.1, h5'.2]) (by push_cast; constructor <;> nlinarith [hx3]) (by push_cast; constructor <;> nlinarith [h4'.1, h4'.2])
           nlinarith,
       fun k hk x hx => by
         subst hk; have ⟨hx0, h1', h2', hx3, h4', h5'⟩ := hmem_s3 x hx
         have hD := hD64 x hx
         have hsd8 : 8 < Real.sqrt (deltaXY x) := by rw [show (8 : ℝ) = Real.sqrt 64 by norm_num]; exact Real.sqrt_lt_sqrt (by norm_num) hD
         dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; refine neg_one_lt_t_of_d4_lt (by first | linarith [hx0] | linarith [h1'.1] | linarith [h2'.1]) (by linarith) ?_
         have : deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) < 25 := by exact deltaX4_lt_of_corners (S := 10000) (by norm_num) (cI := 2500000000) (m := 51752) (a1 := 40000) (b1 := 63504) (a2 := 40000) (b2 := 63504) (a3 := 40000) (b3 := 40000) (a4 := 63504) (b4 := 80001) (a5 := 40000) (b5 := 63504) (a6 := 40000) (b6 := 40000) (by norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [h1'.1, h1'.2]) (by push_cast; constructor <;> nlinarith [h2'.1, h2'.2]) (by push_cast; constructor <;> nlinarith [hx0]) (by push_cast; constructor <;> nlinarith [h4'.1, h4'.2]) (by push_cast; constructor <;> nlinarith [h5'.1, h5'.2]) (by push_cast; constructor <;> nlinarith [hx3])
         nlinarith⟩
    have hp := eulerTaum_pos_of_treeL2Plus_tagged ⟨118, 24⟩ ⟨-781, 249⟩ (vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩)
      (fun s => decide (s = 0 ∨ s = 1 ∨ s = 17 ∨ s = 25)) (fun k => k = 0 ∨ k = 2) (fun k => k = 1) none _ [] _ hcnd
      (fun s hs => by simp only [decide_eq_true_eq] at hs; rcases hs with rfl | rfl | rfl | rfl <;> decide)
      (fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem_s3 x hx; exact (eulerAux_y5_wide ⟨by linarith [h0], by linarith [h0]⟩ h1' h2' ⟨by linarith [h3'], by linarith [h3']⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ h5').1)
      (fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem_s3 x hx; exact (eulerAux_y5_wide ⟨by linarith [h0], by linarith [h0]⟩ h1' h2' ⟨by linarith [h3'], by linarith [h3']⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ h5').2.1)
      (fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem_s3 x hx; exact (eulerAux_y5_wide ⟨by linarith [h0], by linarith [h0]⟩ h1' h2' ⟨by linarith [h3'], by linarith [h3']⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ h5').2.2.1)
      (fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem_s3 x hx; exact (eulerAux_y5_wide ⟨by linarith [h0], by linarith [h0]⟩ h1' h2' ⟨by linarith [h3'], by linarith [h3']⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ h5').2.2.2)
      tags_7043_s3 (lpCert cert_nliLp_7043724150_a_reduced_v2_s3_euler_4d) (vec6 2 y2 y3 2 y5 y6)
      (fun i => by fin_cases i <;> (dsimp [box_nliLp_7043724150_a_reduced_v2_s3_euler_4d, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> first | exact hy2 | exact hy3 | exact hy5' | exact hy6)) (fun _ h => by cases h) trivial
    simp only [eulerTaumTarget, Fin.sum_univ_six, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp; norm_num at hp; unfold taumCombo; linarith
  have := lt_of_lt_of_le (by linarith : (781 / 250 : ℝ) < taumCombo (118 / 25) 2 y2 y3 2 y5 y6) (le_trans h2 h1)
  unfold taumCombo at this; linarith

/-! ## 3. `nliLp_1642527039` (`lpIneqStatement_059`) -/

private theorem tags_1642_s2 : treeTagsOk (fun s => decide (s = 0 ∨ s = 2)) tree_nliLp_1642527039_s2_dirty_y1 = true := by decide +kernel
private theorem tags_1642_s3 : treeTagsOk (fun s => decide (s = 0 ∨ s = 1)) tree_nliLp_1642527039_s3_dirty_y2 = true := by decide +kernel
private theorem tags_1642_s4 : treeTagsOk (fun s => decide (s = 20)) tree_nliLp_1642527039_s4_euler_1d = true := by decide +kernel

theorem lpW1_1642527039 : lpIneqStatement_059 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hf1 : (2.0 : ℝ) = 2 := (by norm_num); have hf2 : (2.52 : ℝ) = 63 / 25 := (by norm_num); have hf3 : (3.0 : ℝ) = 3 := by norm_num
  have hf4 : (0.128 : ℝ) = 16 / 125 := (by norm_num); have hf5 : (0.053 : ℝ) = 53 / 1000 := (by norm_num); have hf6 : (2.75 : ℝ) / (2 : ℝ) = 11 / 8 := by norm_num
  simp only [hf1, hf2, hf3, hf4, hf5, hf6] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hy4' : 1414213562373 / 500000000000 ≤ y4 ∧ y4 ≤ 3 := ⟨le_trans lo5_le_sqrt8 hy4.1, hy4.2⟩
  have hy4_23 : 2 ≤ y4 ∧ y4 ≤ 3 := ⟨by linarith [hy4'.1], hy4.2⟩
  have hclean5 : ∀ a1 a2 a3 a5 a6 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (2 ≤ a5 ∧ a5 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) →
      taum a1 a2 a3 y4 2 a6 - 53 / 1000 * 2 ≤ taum a1 a2 a3 y4 a5 a6 - 53 / 1000 * a5 := by
    intro a1 a2 a3 a5 a6 b1 b2 b3 b5 b6
    have := tl_mono_y5 (-(53 / 1000 : ℝ)) a1 a2 a3 y4 2 a5 a6 (by linarith) (by linarith) (by linarith) (by norm_num) b5.1
      (fun q hq => deltaY_pos_252_30_4 b1 b2 b3 hy4_23 ⟨hq.1, le_trans hq.2 b5.2⟩ b6)
      (fun q hq => upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1]) (by linarith [hq.2, b5.2, b1.1, b3.1]) (by linarith [hq.1, b1.1, b3.2]) (by linarith [hq.1, b1.2, b3.1]))
      (fun q hq => by
        have hp := cleanDerivLin_pos_of_treeOK 1 false ⟨-53, 999⟩ ⟨0, 0⟩ (by decide) none _ [] _ (lpCert cert_nliLp_1642527039_s1_clean_y5)
          (vec6 a1 a2 a3 y4 q a6) (fun i => by fin_cases i <;> (dsimp [box_nliLp_1642527039_s1_clean_y5, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, hy4'.1, hy4'.2, hq.1, hq.2, b5.2, b6.1, b6.2])) (fun _ h => by cases h) trivial
        simp only [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp; norm_num at hp; exact le_of_lt hp)
    linarith
  have hs1a := hclean5 y1 y2 y3 y5 y6 hy1 hy2 hy3 hy5 hy6
  have hs1b : taum y1 y2 y3 y4 2 2 - 53 / 1000 * 2 ≤ taum y1 y2 y3 y4 2 y6 - 53 / 1000 * y6 := by
    rw [taum_swap23 y1 y2 y3 y4 2 2, taum_swap23 y1 y2 y3 y4 2 y6]; exact hclean5 y1 y3 y2 y6 2 hy1 hy3 hy2 hy6 (by norm_num)
  have hs2 : taum 2 y2 y3 y4 2 2 ≤ taum y1 y2 y3 y4 2 2 := by
    have hcnd : LpDeltaTagCond box_nliLp_1642527039_s2_dirty_y1 (fun _ => False) (fun k => k = 0) :=
      ⟨fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_1642527039_s2_dirty_y1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi; norm_num at hi; dsimp only; simp only [fin6_val]; linarith [hi.1]),
       fun x hx => by have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5; dsimp [box_nliLp_1642527039_s2_dirty_y1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'; exact deltaY_pos_252_30_4 h0 h1' h2' ⟨by linarith [h3'.1], h3'.2⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'.1], by linarith [h5'.2]⟩,
       fun _ h => False.elim h,
       fun k hk x hx => by
         subst hk; have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5
         dsimp [box_nliLp_1642527039_s2_dirty_y1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'
         dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; refine neg_one_lt_t_of_d4_neg (by first | linarith [h0.1] | linarith [h1'.1] | linarith [h2'.1] | linarith [h0] | linarith [h1'] | linarith [h2']) (deltaY_pos_252_30_4 h0 h1' h2' ⟨by linarith [h3'.1], h3'.2⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'.1], by linarith [h5'.2]⟩) ?_
         exact deltaX4_lt_of_corners (S := 10000) (by norm_num) (cI := 0) (m := 51752) (a1 := 40000) (b1 := 63504) (a2 := 40000) (b2 := 63504) (a3 := 40000) (b3 := 63504) (a4 := 79999) (b4 := 90000) (a5 := 40000) (b5 := 40000) (a6 := 40000) (b6 := 40000) (by norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [h0.1, h0.2]) (by push_cast; constructor <;> nlinarith [h1'.1, h1'.2]) (by push_cast; constructor <;> nlinarith [h2'.1, h2'.2]) (by push_cast; constructor <;> nlinarith [h3'.1, h3'.2]) (by push_cast; constructor <;> nlinarith [h4'.1, h4'.2]) (by push_cast; constructor <;> nlinarith [h5'.1, h5'.2])⟩
    have hev := dirtyDeriv_pos_of_treeL2Plus_tagged 0 false ⟨0, 0⟩ _ (fun _ => False) (fun k => k = 0) none _ [(1, 2)] _ hcnd
      (fun t ht => by simp only [decide_eq_true_eq] at ht; rcases ht with rfl | rfl <;> decide) tags_1642_s2 (lpCert cert_nliLp_1642527039_s2_dirty_y1)
    have hm : ∀ a2 a3, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → a2 ≤ a3 → taumCombo 0 2 a2 a3 y4 2 2 ≤ taumCombo 0 y1 a2 a3 y4 2 2 := fun a2 a3 b2 b3 h23 =>
      tc_mono_y1 0 2 y1 a2 a3 y4 2 2 (by norm_num) (by linarith) (by linarith) hy1.1
        (fun q hq => deltaY_pos_252_30_4 ⟨hq.1, le_trans hq.2 hy1.2⟩ b2 b3 hy4_23 (by norm_num) (by norm_num))
        (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by linarith) (by norm_num) (by linarith [hq.1, b2.1]) (by linarith [hq.2, hy1.2, b2.1]) (by linarith [hq.1, b2.2]))
        (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by linarith) (by norm_num) (by linarith [hq.1, b3.1]) (by linarith [hq.2, hy1.2, b3.1]) (by linarith [hq.1, b3.2]))
        (fun q hq => by
          have hp := hev (vec6 q a2 a3 y4 2 2) (fun i => by fin_cases i <;> (dsimp [box_nliLp_1642527039_s2_dirty_y1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hq.1, hq.2, hy1.2, b2.1, b2.2, b3.1, b3.2, hy4'.1, hy4'.2])) (fun p hp => by simp at hp; subst hp; exact h23) trivial
          simp only [dirtyDerivTarget, Bool.false_eq_true, ↓reduceIte, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp; norm_num at hp; exact hp)
    by_cases h23 : y2 ≤ y3
    · simpa [taumCombo] using hm y2 y3 hy2 hy3 h23
    · rw [taum_swap23 2 y2 y3 y4 2 2, taum_swap23 y1 y2 y3 y4 2 2]; simpa [taumCombo] using hm y3 y2 hy3 hy2 (le_of_not_ge h23)
  have hs3 : taum 2 2 2 y4 2 2 ≤ taum 2 y2 y3 y4 2 2 := by
    have hcnd : LpDeltaTagCond box_nliLp_1642527039_s3_dirty_y2 (fun k => k = 1) (fun _ => False) :=
      ⟨fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_1642527039_s3_dirty_y2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi; norm_num at hi; dsimp only; simp only [fin6_val]; linarith [hi.1]),
       fun x hx => by have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5; dsimp [box_nliLp_1642527039_s3_dirty_y2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'; exact deltaY_pos_252_30_4 ⟨by linarith [h0.1], by linarith [h0.2]⟩ h1' h2' ⟨by linarith [h3'.1], h3'.2⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'.1], by linarith [h5'.2]⟩,
       fun k hk x hx => by
         subst hk; have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5
         dsimp [box_nliLp_1642527039_s3_dirty_y2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'
         dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; refine t_lt_one_of_d4_pos (by first | linarith [h0.1] | linarith [h1'.1] | linarith [h2'.1] | linarith [h0] | linarith [h1'] | linarith [h2']) (deltaY_pos_252_30_4 ⟨by linarith [h0.1], by linarith [h0.2]⟩ h1' h2' ⟨by linarith [h3'.1], h3'.2⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'.1], by linarith [h5'.2]⟩) ?_
         exact deltaX4_gt_of_corners (S := 10000) (by norm_num) (cI := 0) (a1 := 40000) (b1 := 63504) (a2 := 40000) (b2 := 63504) (a3 := 40000) (b3 := 40000) (a4 := 40000) (b4 := 40000) (a5 := 40000) (b5 := 40000) (a6 := 79999) (b6 := 90000) (by norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [h1'.1, h1'.2]) (by push_cast; constructor <;> nlinarith [h2'.1, h2'.2]) (by push_cast; constructor <;> nlinarith [h0.1, h0.2]) (by push_cast; constructor <;> nlinarith [h4'.1, h4'.2]) (by push_cast; constructor <;> nlinarith [h5'.1, h5'.2]) (by push_cast; constructor <;> nlinarith [h3'.1, h3'.2]),
       fun _ h => False.elim h⟩
    have hev := dirtyDeriv_pos_of_treeL2Plus_tagged 1 false ⟨0, 0⟩ _ (fun k => k = 1) (fun _ => False) none _ [] _ hcnd
      (fun t ht => by simp only [decide_eq_true_eq] at ht; rcases ht with rfl | rfl <;> decide) tags_1642_s3 (lpCert cert_nliLp_1642527039_s3_dirty_y2)
    have hstep : ∀ a2 a3, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → taum 2 2 a3 y4 2 2 ≤ taum 2 a2 a3 y4 2 2 := fun a2 a3 b2 b3 => by
      simpa [taumCombo] using tc_mono_y2 0 2 2 a2 a3 y4 2 2 (by norm_num) (by norm_num) (by linarith) b2.1
        (fun q hq => deltaY_pos_252_30_4 (by norm_num) ⟨hq.1, le_trans hq.2 b2.2⟩ b3 hy4_23 (by norm_num) (by norm_num))
        (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by linarith) (by linarith [hy4_23.1]) (by linarith [hq.1, b3.1, hy4_23.2]) (by linarith [hq.2, b2.2, b3.1, hy4_23.1]) (by linarith [hq.1, b3.2, hy4_23.1]))
        (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by norm_num) (by norm_num) (by linarith [hq.1]) (by linarith [hq.2, b2.2]) (by linarith [hq.1]))
        (fun q hq => by
          have hp := hev (vec6 2 q a3 y4 2 2) (fun i => by fin_cases i <;> (dsimp [box_nliLp_1642527039_s3_dirty_y2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> constructor <;> linarith [hq.1, hq.2, b2.2, b3.1, b3.2, hy4'.1, hy4'.2])) (fun _ h => by cases h) trivial
          simp only [dirtyDerivTarget, Bool.false_eq_true, ↓reduceIte, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp; norm_num at hp; exact hp)
    have := hstep y2 y3 hy2 hy3
    have : taum 2 2 2 y4 2 2 ≤ taum 2 2 y3 y4 2 2 := by rw [taum_swap23 2 2 2 y4 2 2, taum_swap23 2 2 y3 y4 2 2]; exact hstep y3 2 hy3 (by norm_num)
    linarith
  have hs4 : 0 < taum 2 2 2 y4 2 2 + 583 / 8000 * y4 - 53 / 1000 * 2 - 53 / 1000 * 2 - 976973013727501 / 8000000000000000 := by
    have hmem : ∀ x, (tBox box_nliLp_1642527039_s4_euler_1d).mem x → x 0 = 2 ∧ x 1 = 2 ∧ x 2 = 2 ∧ (1414213562373 / 500000000000 ≤ x 3 ∧ x 3 ≤ 3) ∧ x 4 = 2 ∧ x 5 = 2 := fun x hx => by
      have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5
      dsimp [box_nliLp_1642527039_s4_euler_1d, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'
      exact ⟨by linarith [h0.1, h0.2], by linarith [h1'.1, h1'.2], by linarith [h2'.1, h2'.2], h3', by linarith [h4'.1, h4'.2], by linarith [h5'.1, h5'.2]⟩
    have hcnd : LpDeltaTagCond box_nliLp_1642527039_s4_euler_1d (fun k => k = 1 ∨ k = 2) (fun _ => False) :=
      ⟨fun x hx i => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; fin_cases i <;> (dsimp only; simp only [fin6_val]; first | linarith [h0] | linarith [h1'] | linarith [h2'] | linarith [h3'.1] | linarith [h4'] | linarith [h5']),
       fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; exact deltaY_pos_252_30_4 ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'.1], h3'.2⟩ ⟨by linarith [h4'], by linarith [h4']⟩ ⟨by linarith [h5'], by linarith [h5']⟩,
       fun k hk x hx => by
         have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx
         have hD : 0 < deltaXY x := deltaY_pos_252_30_4 ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'.1], h3'.2⟩ ⟨by linarith [h4'], by linarith [h4']⟩ ⟨by linarith [h5'], by linarith [h5']⟩
         rcases hk with rfl | rfl
         · dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; exact t_lt_one_of_d4_pos (by linarith [h1']) hD (deltaX4_gt_of_corners (S := 10000) (by norm_num) (cI := 0) (a1 := 40000) (b1 := 40000) (a2 := 40000) (b2 := 40000) (a3 := 40000) (b3 := 40000) (a4 := 40000) (b4 := 40000) (a5 := 40000) (b5 := 40000) (a6 := 79999) (b6 := 90000) (by norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [h1']) (by push_cast; constructor <;> nlinarith [h2']) (by push_cast; constructor <;> nlinarith [h0]) (by push_cast; constructor <;> nlinarith [h4']) (by push_cast; constructor <;> nlinarith [h5']) (by push_cast; constructor <;> nlinarith [h3'.1, h3'.2]))
         · dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; exact t_lt_one_of_d4_pos (by linarith [h2']) hD (deltaX4_gt_of_corners (S := 10000) (by norm_num) (cI := 0) (a1 := 40000) (b1 := 40000) (a2 := 40000) (b2 := 40000) (a3 := 40000) (b3 := 40000) (a4 := 40000) (b4 := 40000) (a5 := 79999) (b5 := 90000) (a6 := 40000) (b6 := 40000) (by norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [h2']) (by push_cast; constructor <;> nlinarith [h0]) (by push_cast; constructor <;> nlinarith [h1']) (by push_cast; constructor <;> nlinarith [h5']) (by push_cast; constructor <;> nlinarith [h3'.1, h3'.2]) (by push_cast; constructor <;> nlinarith [h4'])),
       fun _ h => False.elim h⟩
    have hp := eulerTaum_pos_of_treeL2Plus_tagged ⟨0, 0⟩ ⟨-976973013727501, 7999999999999999⟩
      (vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨583, 7999⟩ ⟨-53, 999⟩ ⟨-53, 999⟩) (fun s => decide (s = 20))
      (fun k => k = 1 ∨ k = 2) (fun _ => False) none _ [] _ hcnd (fun s hs => by simp only [decide_eq_true_eq] at hs; subst hs; decide)
      (fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; exact (eulerAux_y4_wide ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'.1], h3'.2⟩ ⟨by linarith [h4'], by linarith [h4']⟩ ⟨by linarith [h5'], by linarith [h5']⟩).1)
      (fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; exact (eulerAux_y4_wide ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'.1], h3'.2⟩ ⟨by linarith [h4'], by linarith [h4']⟩ ⟨by linarith [h5'], by linarith [h5']⟩).2.1)
      (fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; exact (eulerAux_y4_wide ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'.1], h3'.2⟩ ⟨by linarith [h4'], by linarith [h4']⟩ ⟨by linarith [h5'], by linarith [h5']⟩).2.2.1)
      (fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; exact (eulerAux_y4_wide ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'.1], h3'.2⟩ ⟨by linarith [h4'], by linarith [h4']⟩ ⟨by linarith [h5'], by linarith [h5']⟩).2.2.2)
      tags_1642_s4 (lpCert cert_nliLp_1642527039_s4_euler_1d) (vec6 2 2 2 y4 2 2)
      (fun i => by fin_cases i <;> (dsimp [box_nliLp_1642527039_s4_euler_1d, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num <;> exact hy4')) (fun _ h => by cases h) trivial
    simp only [eulerTaumTarget, Fin.sum_univ_six, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hp; norm_num at hp; linarith
  have hs8 := sqrt8_le_hi; linarith

end Kepler.Nli.LpCompact.CloseW1
