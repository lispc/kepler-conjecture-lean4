/-
Kepler.Text.Packing.Ox3q1h.RealModel — Modular `OXLZLEZ` / 3q1h cell-cluster layer.
-/
module

public import Kepler.Text.Packing.Ox3q1h.ZtgSpine

@[expose] public section

/-!
# Real Cell-Cluster Model Assembly and `OXLZLEZ` Capstone (`Kepler.Text.Packing.Ox3q1h.RealModel`)

Completes the remaining 2/3-cell and `IXPOTPA`/`TXQTPVC`/`TEWNSCJ` clauses of the
real cell-cluster model (`cc_real_model_data`), packages the cluster counterexample
data (`CELL_CLUSTER_ESTIMATE_PROPS`), and proves the Flyspeck `OXLZLEZ` cell-cluster
inequality (`cellClusterInequality V`) via `GRHIDFA_concl`.
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Pointwise

private theorem p25w6_dihY_swap (y1 y2 y6 : ℝ) :
    dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6
      = dihY y1 (Real.sqrt 2) y6 (Real.sqrt 2) y2 (Real.sqrt 2) := by
  rw [p25m_dihY_rev y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6]
  exact p25w4_dihY_sym23 y1 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y2

private theorem p25w6_matan (z : ℝ) (hz : 0 < z) :
    matan z = Real.arctan (Real.sqrt z) / Real.sqrt z := by
  rw [matan, if_neg (ne_of_gt hz), if_pos hz]

private theorem p25w6_dihXf_atn (x1 x2 x3 x4 x5 x6 : ℝ) (h1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) :
    dihXf x1 x2 x3 x4 x5 x6
      = Real.pi / 2 - Real.arctan (deltaX4 x1 x2 x3 x4 x5 x6
          / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) := by
  have hA : 0 < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) :=
    Real.sqrt_pos.mpr (by positivity)
  unfold dihXf
  rw [p25w_atn2_eq_arctan hA]
  rw [show (-deltaX4 x1 x2 x3 x4 x5 x6 / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
      = -(deltaX4 x1 x2 x3 x4 x5 x6 / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) from
    by ring, Real.arctan_neg]
  ring

private theorem p25w6_dihalg (a d d4 D : ℝ) (ha : 0 < a) (hd : 0 < d) (hd4 : 0 < d4)
    (hD : D = d) :
    Real.pi / 2 - Real.arctan (d4 / Real.sqrt (4 * a * d))
      = Real.sqrt D * (Real.sqrt (4 * a) / d4 * matan (4 * a * d / d4 ^ 2)) := by
  set z : ℝ := Real.sqrt (4 * a * d) / d4 with hzdef
  have harg : 0 < 4 * a * d / d4 ^ 2 := by positivity
  have hsqd : Real.sqrt (4 * a * d / d4 ^ 2) = z := by
    rw [hzdef, show 4 * a * d / d4 ^ 2 = (Real.sqrt (4 * a * d) / d4) ^ 2 by
      rw [div_pow, Real.sq_sqrt (by positivity)]]
    exact Real.sqrt_sq (le_of_lt (by positivity : 0 < Real.sqrt (4 * a * d) / d4))
  have hmat : matan (4 * a * d / d4 ^ 2) = Real.arctan z / z := by
    rw [p25w6_matan _ harg, hsqd]
  have hcomp : Real.arctan z = Real.pi / 2 - Real.arctan (d4 / Real.sqrt (4 * a * d)) := by
    have h : Real.arctan ((d4 / Real.sqrt (4 * a * d))⁻¹)
        = Real.pi / 2 - Real.arctan (d4 / Real.sqrt (4 * a * d)) :=
      Real.arctan_inv_of_pos (div_pos hd4 (Real.sqrt_pos.mpr (by positivity)))
    have hinv : (d4 / Real.sqrt (4 * a * d))⁻¹ = z := by
      rw [hzdef]; field_simp
    rw [← h, hinv]
  rw [← hcomp, hmat, hD, hzdef]
  have hsq : Real.sqrt d * Real.sqrt (4 * a) = Real.sqrt (4 * a * d) := by
    rw [mul_comm]
    exact (Real.sqrt_mul (by positivity : (0:ℝ) ≤ 4 * a) d).symm
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hd), ne_of_gt hd4]
  exact hsq.symm

private theorem p25w6_dihXf_bridge (x1 x2 x3 x4 x5 x6 : ℝ) (hx1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) (hd4 : 0 < deltaX4 x1 x2 x3 x4 x5 x6) :
    dihXf x1 x2 x3 x4 x5 x6
      = Real.sqrt (deltaX x1 x2 x3 x4 x5 x6)
        * dihXDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 := by
  rw [p25w6_dihXf_atn x1 x2 x3 x4 x5 x6 hx1 hd]
  unfold dihXDivSqrtdeltaPosbranch
  dsimp only
  exact p25w6_dihalg x1 (deltaX x1 x2 x3 x4 x5 x6) (deltaX4 x1 x2 x3 x4 x5 x6)
    (deltaX x1 x2 x3 x4 x5 x6) hx1 hd hd4 rfl

private theorem p25w6_dihY_bridge (y4 y5 y6 : ℝ)
    (h4 : 2 ≤ y4) (h4' : y4 ≤ Real.sqrt 8)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ Real.sqrt 8)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ Real.sqrt 8)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) :
    dihY y4 (Real.sqrt 2) y6 (Real.sqrt 2) y5 (Real.sqrt 2)
      = Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6))
        * yOfX dih4XDivSqrtdeltaPosbranch (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)
            y4 y5 y6 := by
  have hs2 : (Real.sqrt 2 * Real.sqrt 2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
  have hd0 : 0 < deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) :=
    (mi_ETA_Y_BOUNDS y4 y5 y6 h4 h4' h5 h5' h6 h6' het).2
  have hd : deltaX (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2
      = deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) := by
    simp only [deltaX]; ring
  have hD : 0 < deltaX (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 := by
    rw [hd]; exact hd0
  have hd4 : 0 < deltaX4 (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 := by
    rw [show deltaX4 (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2
        = y4 * y4 * (y5 * y5 + y6 * y6 - y4 * y4) by simp only [deltaX4]; ring]
    have h5sq : (4:ℝ) ≤ y5 * y5 := by nlinarith
    have h6sq : (4:ℝ) ≤ y6 * y6 := by nlinarith
    have h4lt : y4 * y4 < 8 := by
      have hlt := (mi_ETA_Y_LE_IMP_LT_ALL y4 y5 y6 h4 h4' h5 h5' h6 h6' het).1
      have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    exact mul_pos (by positivity) (by linarith)
  have hX : yOfX dih4XDivSqrtdeltaPosbranch (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)
      y4 y5 y6 = dihXDivSqrtdeltaPosbranch (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 := by
    unfold yOfX
    rw [hs2]
    rfl
  have hunf : dihY y4 (Real.sqrt 2) y6 (Real.sqrt 2) y5 (Real.sqrt 2)
      = dihXf (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 := by
    unfold dihY
    rw [hs2]
  rw [hX, hunf, ← hd]
  exact p25w6_dihXf_bridge (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2
    (by positivity) hD hd4

private theorem p25w6_undiv_gamma3_nn (y4 y5 y6 w w' : ℝ) (hw' : 0 < w')
    (hg : 0 ≤ gamma3f y4 y5 y6 (Real.sqrt 2) lmfun)
    (h4 : 2 ≤ y4) (h5 : 2 ≤ y5) (h6 : 2 ≤ y6)
    (h4' : y4 ≤ 2 * Real.sqrt 2) (h5' : y5 ≤ 2 * Real.sqrt 2)
    (h6' : y6 ≤ 2 * hminus)
    (het : eta_y y4 y5 y6 < Real.sqrt 2)
    (hwle : w' ≤ w)
    (hbank : 0.008 * yOfX dih4XDivSqrtdeltaPosbranch (Real.sqrt 2) (Real.sqrt 2)
        (Real.sqrt 2) y4 y5 y6
      < yOfX (gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1)
          (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 / w) :
    0.008 * dihY y4 (Real.sqrt 2) y6 (Real.sqrt 2) y5 (Real.sqrt 2)
      < gamma3f y4 y5 y6 (Real.sqrt 2) lmfun / w' := by
  have hs2 : (Real.sqrt 2 * Real.sqrt 2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
  have h8a : y4 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact h4'
  have h8b : y5 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact h5'
  have h8c : y6 ≤ Real.sqrt 8 := le_trans h6' mi_two_hminus_le_sqrt8
  have hDpos : 0 < deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) :=
    (mi_ETA_Y_BOUNDS y4 y5 y6 h4 h8a h5 h8b h6 h8c het).2
  have hcut6 : h0cut y6 = 1 := by
    simp only [h0cut, if_pos (le_trans h6' mi_two_hminus_le_two_h0)]
  have hgamma : gamma3f y4 y5 y6 (Real.sqrt 2) lmfun
      = Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6))
        * yOfX (gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1)
            (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 := by
    have hG := mi_gamma3f_gamma3f_x_div_sqrtdelta (2:ℝ) 2 2 y4 y5 y6 h4 h5 h6 h4' h5'
      (by rw [← mi_sqrt8_eq]; exact h8c) het
    rw [hcut6] at hG
    have hY : yOfX (gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1)
        (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6
        = gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1 2 2 2
            (y4 * y4) (y5 * y5) (y6 * y6) := by
      unfold yOfX
      rw [hs2]
    rw [hY, hG]
    ring
  have hdih : 0.008 * dihY y4 (Real.sqrt 2) y6 (Real.sqrt 2) y5 (Real.sqrt 2)
      = Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6))
        * (0.008 * yOfX dih4XDivSqrtdeltaPosbranch (Real.sqrt 2) (Real.sqrt 2)
            (Real.sqrt 2) y4 y5 y6) := by
    rw [p25w6_dihY_bridge y4 y5 y6 h4 h8a h5 h8b h6 h8c het]
    ring
  have hsqrt : 0 < Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6)) :=
    Real.sqrt_pos.mpr hDpos
  have hmul := mul_lt_mul_of_pos_left hbank hsqrt
  have hR : Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6))
        * (yOfX (gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1)
            (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 / w)
      = gamma3f y4 y5 y6 (Real.sqrt 2) lmfun / w := by
    calc Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6))
          * (yOfX (gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1)
              (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 / w)
        = (Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6))
            * yOfX (gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1)
                (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6) / w := by ring
      _ = gamma3f y4 y5 y6 (Real.sqrt 2) lmfun / w := by rw [← hgamma]
  rw [← hdih, hR] at hmul
  have hmono : gamma3f y4 y5 y6 (Real.sqrt 2) lmfun / w
      ≤ gamma3f y4 y5 y6 (Real.sqrt 2) lmfun / w' :=
    div_le_div_of_nonneg_left hg hw' hwle
  linarith

private theorem p25w6_cell3_008_aux (hb : cell3_bank) :
    ∀ y1 y2 y6 : ℝ, 2 * hminus ≤ y1 → 2 ≤ y2 → 2 ≤ y6 → y1 ≤ 2 * hplus →
      y2 ≤ 2 * Real.sqrt 2 → y6 ≤ 2 * Real.sqrt 2 →
      eta_y y1 y2 y6 < Real.sqrt 2 →
      0.008 * dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 ≤
        gamma3f y1 y2 y6 (Real.sqrt 2) lmfun / (wtcount3Y y1 y2 y6 : ℝ) := by
  have h_wt1 : bank_QZECFICwt1 := hb.2.2.2.1
  have h_wt2 : bank_QZECFICwt2A := hb.2.2.2.2.1
  have h_ciht : bank_CIHTIUM := hb.2.2.2.2.2.1

  have sorted : ∀ y1 y2 y6 : ℝ, 2 * hminus ≤ y1 → 2 ≤ y2 → 2 ≤ y6 →
      y1 ≤ 2 * hplus → y2 ≤ 2 * Real.sqrt 2 → y6 ≤ 2 * Real.sqrt 2 →
      eta_y y1 y2 y6 < Real.sqrt 2 → y6 ≤ y2 →
      0.008 * dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 ≤
        gamma3f y1 y2 y6 (Real.sqrt 2) lmfun / (wtcount3Y y1 y2 y6 : ℝ) := by
    intro y1 y2 y6 h1 h2 h6 h1' h2' h6' het hle
    classical
    have hs2 : (Real.sqrt 2 * Real.sqrt 2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
    have h2le : 2 ≤ y1 := le_trans mi_two_le_two_hminus h1
    have h1_22 : y1 ≤ 2 * Real.sqrt 2 := le_trans h1' mi_two_hplus_le_two_sqrt2
    have h8a : y1 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact h1_22
    have h8b : y2 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact h2'
    have h8c : y6 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact h6'

    have hups := (mi_ETA_Y_BOUNDS y1 y2 y6 h2le h8a h2 h8b h6 h8c het).1
    have hq0 : 0 ≤ (y1 * y1) * (y2 * y2) * (y6 * y6)
        / upsX (y1 * y1) (y2 * y2) (y6 * y6) :=
      div_nonneg (by positivity) (le_of_lt hups)
    have het2 : eta_y y1 y2 y6 ^ 2 < 2 := by
      have hq2 : (y1 * y1) * (y2 * y2) * (y6 * y6)
          / upsX (y1 * y1) (y2 * y2) (y6 * y6) < 2 :=
        (Real.sqrt_lt_sqrt_iff hq0).mp het
      have hsq : eta_y y1 y2 y6 ^ 2 = (y1 * y1) * (y2 * y2) * (y6 * y6)
          / upsX (y1 * y1) (y2 * y2) (y6 * y6) := by
        show Real.sqrt ((y1 * y1) * (y2 * y2) * (y6 * y6)
          / upsX (y1 * y1) (y2 * y2) (y6 * y6)) ^ 2 = _
        exact Real.sq_sqrt hq0
      rw [hsq]; exact hq2

    have hg : 0 ≤ gamma3f y1 y2 y6 (Real.sqrt 2) lmfun :=
      cell3_from_ineq_thm hb y1 y2 y6 h2le h2 h6 h1_22 h2' h6' het
    rcases lt_or_ge y2 (2 * hminus) with h2lt | h2ge
    ·
      have h6lt : y6 < 2 * hminus := lt_of_le_of_lt hle h2lt
      have hcut2 : h0cut y2 = 1 := by
        simp only [h0cut, if_pos (le_trans (le_of_lt h2lt) mi_two_hminus_le_two_h0)]
      have hw : wtcount3Y y1 y2 y6 = 1 := by
        unfold wtcount3Y
        have hc1 : criticalEdgeY y1 := ⟨h1, h1'⟩
        have hc2 : ¬ criticalEdgeY y2 := fun hc => absurd hc.1 (not_le.mpr h2lt)
        have hc6 : ¬ criticalEdgeY y6 := fun hc => absurd hc.1 (not_le.mpr h6lt)
        rw [if_pos hc1, if_neg hc2, if_neg hc6]
      obtain hbank | heta := h_wt1 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)
        y1 y2 y6 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl h1 h1' h2
        (le_of_lt h2lt) h6 (le_of_lt h6lt)
      · have hbank' : 0.008 * yOfX dih4XDivSqrtdeltaPosbranch (Real.sqrt 2)
            (Real.sqrt 2) (Real.sqrt 2) y1 y2 y6
            < yOfX (gamma3fXDivSqrtdelta (h0cut y1) (h0cut y2) 1)
                (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y1 y2 y6 / 1 := by
          rw [hcut2]
          simpa using hbank
        have h := p25w6_undiv_gamma3_nn y1 y2 y6 1 1 one_pos hg h2le h2 h6
          h1_22 h2' (le_of_lt h6lt) het (le_refl 1) hbank'
        rw [← p25w6_dihY_swap y1 y2 y6] at h
        rw [hw]
        simpa using le_of_lt h
      · linarith [het2]
    ·
      have h6lt : y6 < 2 * hminus := by
        rcases lt_or_ge y6 (2 * hminus) with h | h
        · exact h
        · exfalso
          have hbig := h_ciht 1 1 1 y1 y2 y6 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
            h1 h8a h2ge h8b h h8c
          linarith [het2]
      obtain hbank | heta := h_wt2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)
        y1 y2 y6 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl h1 h8a h2ge h8b h6
        (le_of_lt h6lt)
      · by_cases h2c : criticalEdgeY y2
        · have hw : wtcount3Y y1 y2 y6 = 2 := by
            unfold wtcount3Y
            have hc1 : criticalEdgeY y1 := ⟨h1, h1'⟩
            have hc6 : ¬ criticalEdgeY y6 := fun hc => absurd hc.1 (not_le.mpr h6lt)
            rw [if_pos hc1, if_pos h2c, if_neg hc6]
          have h := p25w6_undiv_gamma3_nn y1 y2 y6 2 2 (by norm_num) hg h2le h2 h6
            h1_22 h2' (le_of_lt h6lt) het (le_refl 2) hbank
          rw [← p25w6_dihY_swap y1 y2 y6] at h
          rw [hw]
          simpa using le_of_lt h
        · have hw : wtcount3Y y1 y2 y6 = 1 := by
            unfold wtcount3Y
            have hc1 : criticalEdgeY y1 := ⟨h1, h1'⟩
            have hc6 : ¬ criticalEdgeY y6 := fun hc => absurd hc.1 (not_le.mpr h6lt)
            rw [if_pos hc1, if_neg h2c, if_neg hc6]
          have h := p25w6_undiv_gamma3_nn y1 y2 y6 2 1 one_pos hg h2le h2 h6
            h1_22 h2' (le_of_lt h6lt) het (by norm_num) hbank
          rw [← p25w6_dihY_swap y1 y2 y6] at h
          rw [hw]
          simpa using le_of_lt h
      · linarith [het2]
  intro y1 y2 y6 h1 h2 h6 h1' h2' h6' het
  rcases le_or_gt y6 y2 with hle | hlt
  · exact sorted y1 y2 y6 h1 h2 h6 h1' h2' h6' het hle
  ·
    have het' : eta_y y1 y6 y2 < Real.sqrt 2 := by
      rwa [← (mi_eta_y_sym y1 y2 y6).2]
    have h := sorted y1 y6 y2 h1 h6 h2 h1' h6' h2' het' (le_of_lt hlt)
    rw [show dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6
        = dihY y1 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y2 from
      p25m_dihY_rev y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6]
    rw [show gamma3f y1 y2 y6 (Real.sqrt 2) lmfun
        = gamma3f y1 y6 y2 (Real.sqrt 2) lmfun from (mi_gamma3f_sym y1 y2 y6).1]
    rw [show wtcount3Y y1 y2 y6 = wtcount3Y y1 y6 y2 from by
      unfold wtcount3Y; omega]
    exact h

theorem MCELL3_008 (V : Set V3) (X : Set V3) (u0 u1 : V3) (ul : List V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hp : Packing V) (hs : saturated V)
    (hX : X = mcell3 V ul) (hcey : criticalEdgeY (dist u0 u1))
    (he : {u0, u1} ∈ edgeX V X) (hb : barV V 3 ul) :
    0.008 * dihX V X (u0, u1) ≤
      gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X := by
  subst hX

  have hnu : ¬ nullSet (mcell3 V ul) := by
    intro hnull
    rw [BumpP4.MCELL3] at hnull
    have hempt := BumpP4.RIJRIED V ul 3 hnull
    rw [← BumpP4.MCELL3] at hempt
    rw [hempt] at he
    exact Set.notMem_empty _ he

  obtain ⟨vl, hbvl, hu0, hu1, hcell⟩ :=
    MCELL3_EDGE_FIRST (V := V) (ul := ul) hs hp hb he
  have h4 : vl.length = 4 := hbvl.1
  let v1 := vl.getD 2 0
  let v2 := vl.getD 3 0
  have hvl_eq : vl = [u0, u1, v1, v2] := by
    have hl4 : vl = [vl.getD 0 0, vl.getD 1 0, vl.getD 2 0, vl.getD 3 0] := by
      cases vl with
      | nil => simp at h4
      | cons a t =>
        cases t with
        | nil => simp at h4
        | cons b t =>
          cases t with
          | nil => simp at h4
          | cons c t =>
            cases t with
            | nil => simp at h4
            | cons d t =>
              cases t with
              | nil => rfl
              | cons e t => simp at h4
    rw [hl4, ← hu0, ← hu1]
  have hXeq : mcell3 V ul = mcell3 V [u0, u1, v1, v2] := by rw [hcell, hvl_eq]
  rw [hXeq]
  have hb' : barV V 3 [u0, u1, v1, v2] := by rw [← hvl_eq]; exact hbvl
  have hnu' : ¬ nullSet (mcell3 V [u0, u1, v1, v2]) := by rw [← hXeq]; exact hnu
  have hnu3 : ¬ nullSet (mcell 3 V [u0, u1, v1, v2]) := by
    rw [← BumpP4.MCELL3]; exact hnu'
  have he' : {u0, u1} ∈ edgeX V (mcell3 V [u0, u1, v1, v2]) := by rw [← hXeq]; exact he

  have hres := gammaX_gamma3f (V := V) (X := mcell3 V [u0, u1, v1, v2])
    (ul := [u0, u1, v1, v2]) (u0 := u0) (u1 := u1) (u2 := v1) (u3 := v2)
    (y4 := dist u1 v1) (y5 := dist u0 v1) (y6 := dist u0 u1)
    hs hp hb' (BumpP4.MCELL3 V [u0, u1, v1, v2]) hnu' rfl rfl rfl rfl
  have hgX := hres.2.2.2.2.2.2.2
  have hdX := hres.2.2.2.2.1
  have hcw := MCELL3_CRITICAL_WEIGHT V (mcell3 V [u0, u1, v1, v2]) u0 u1 v1 v2 hnl
    hp hs hcey rfl he' hb'
  have hbb : betaBumpV1 V ({u0, u1} : Set V3) (mcell3 V [u0, u1, v1, v2]) = 0 :=
    BumpP4.MCELL_BUMP_0 V [u0, u1, v1, v2] {u0, u1} 3 (by omega) hp hs hb' hnu3

  have hdom := MCELL3_DOMAIN V [u0, u1, v1, v2] hs hp hb' hnu'
  have h2 : 2 ≤ dist u1 v1 := hdom.2.1
  have h6 : 2 ≤ dist u0 v1 := hdom.2.2.1
  have h2' : dist u1 v1 ≤ 2 * Real.sqrt 2 := le_of_lt hdom.2.2.2.2.1
  have h6' : dist u0 v1 ≤ 2 * Real.sqrt 2 := le_of_lt hdom.2.2.2.2.2.1
  have het : eta_y (dist u0 u1) (dist u1 v1) (dist u0 v1) < Real.sqrt 2 := by
    rw [(mi_eta_y_sym (dist u0 u1) (dist u1 v1) (dist u0 v1)).2]
    exact hdom.2.2.2.2.2.2.2

  have hwtw : wtcount3Y (dist u0 u1) (dist u0 v1) (dist u1 v1) =
      wtcount3Y (dist u0 u1) (dist u1 v1) (dist u0 v1) := by
    unfold wtcount3Y
    omega
  rw [hgX, hdX, hcw, hwtw, hbb, add_zero]
  rw [← (mi_gamma3f_sym (dist u0 u1) (dist u1 v1) (dist u0 v1)).2]
  have h008 := p25w6_cell3_008_aux (proj_cell3_bank hnl) (dist u0 u1) (dist u1 v1)
    (dist u0 v1) hcey.1 h2 h6 hcey.2 h2' h6' het
  simpa [mul_one_div, div_eq_mul_inv] using h008

theorem real_model_008 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f)
    (hno4 : ¬ cc_4 V u0 u1 f i) :
    setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
        X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
        X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}
        (fun X => 0.008 * dihX V X (u0, u1)) ≤
      setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
        X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
        X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}
        (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X) := by
  have hfinS : ({X : Set V3 | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
      X ⊆ wedgeGe u0 u1 (f i) (f (i + 1))} : Set (Set V3)).Finite :=
    Set.Finite.subset (FINITE_EDGE_X2 V {u0, u1} u0 u1 hp hs rfl)
      (fun z hz => ⟨hz.1, hz.2.1⟩)
  have hfinR : ({X : Set V3 | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
      X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
      X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]} :
      Set (Set V3)).Finite :=
    Set.Finite.subset hfinS (fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1⟩)
  simp only [setSum, dif_pos hfinR]
  refine Finset.sum_le_sum fun X hX => ?_
  obtain ⟨hm, he, hsub, hXA, hXB⟩ := hfinR.mem_toFinset.mp hX
  have hnn : ¬ nullSet X := by
    intro hnull
    obtain ⟨k, ul, hXeq, hb⟩ := hm
    have hE : edgeX V X = ∅ := by
      rw [hXeq] at hnull
      rw [hXeq]
      exact BumpP4.RIJRIED V ul k hnull
    rw [hE] at he
    exact absurd he (by simp)
  obtain ⟨k, v1, v2, hb, hk, hXeq⟩ :=
    EDGE_IMP_K23 V X u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hno4 hnc hcey hr
      hm he hsub
  have hk4 : k < 4 := by rcases hk with h | h <;> omega
  have hnm : ¬ nullSet (mcell k V [u0, u1, v1, v2]) := by rw [← hXeq]; exact hnn
  have hbb : betaBumpV1 V ({u0, u1} : Set V3) X = 0 := by
    rw [hXeq]
    exact BumpP4.MCELL_BUMP_0 V [u0, u1, v1, v2] {u0, u1} k hk4 hp hs hb hnm
  rcases hk with hk2 | hk3
  ·
    have hX2 : X = mcell2 V [u0, u1, v1, v2] := by rw [hXeq, hk2, BumpP4.MCELL2]
    have hcw := MCELL2_CRITICAL_WEIGHT1 V X u0 u1 [u0, u1, v1, v2] hnl hp hs hcey
      hX2 he hb
    have h008 := (CC_2_PROPS V X u0 u1 [u0, u1, v1, v2] hnl hp hs hcey hX2 he hb).2.2.2
    rw [hcw, hbb, add_zero, mul_one]
    exact le_of_lt h008
  ·
    have hX3 : X = mcell 3 V [u0, u1, v1, v2] := by rw [hXeq, hk3]
    have he3 : {u0, u1} ∈ edgeX V (mcell 3 V [u0, u1, v1, v2]) := by
      rw [← hX3]; exact he
    have h3 := MCELL3_008 V (mcell 3 V [u0, u1, v1, v2]) u0 u1
      [u0, u1, v1, v2] hnl hp hs (BumpP4.MCELL3 V [u0, u1, v1, v2]).symm hcey he3 hb
    rw [hX3]
    exact h3

theorem real_model_cell23 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i →
      gammaX V (ccCell V [u0, u1, f i]) lmfun *
          criticalWeight V (ccCell V [u0, u1, f i]) +
          gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
            criticalWeight V (ccCell V [u1, u0, f (i + 1)]) ≤
        gg_mcell V f u0 u1 i := by
  intro i hno4

  obtain ⟨-, -, -, hbbA, hbbB, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4

  have hgg : gg_mcell V f u0 u1 i =
      (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X)
          (ccCell V [u0, u1, f i]) +
      (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X)
          (ccCell V [u1, u0, f (i + 1)]) +
      setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
          X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
          X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}
        (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X) := by
    unfold gg_mcell
    exact CC_3_SUM_fn V u0 u1 w0 n f i
      (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X)
      hnl hn hp hs hsize h0 h1 hper hno4 hnc hcey hr

  have hRnn : 0 ≤
      setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
          X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
          X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}
        (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X) := by
    have hfinS : ({X : Set V3 | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
        X ⊆ wedgeGe u0 u1 (f i) (f (i + 1))} : Set (Set V3)).Finite :=
      Set.Finite.subset (FINITE_EDGE_X2 V {u0, u1} u0 u1 hp hs rfl)
        (fun z hz => ⟨hz.1, hz.2.1⟩)
    have hfinR : ({X : Set V3 | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
        X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
        X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]} :
        Set (Set V3)).Finite :=
      Set.Finite.subset hfinS (fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1⟩)
    rw [setSum, dif_pos hfinR]
    refine Finset.sum_nonneg fun X hX => ?_
    obtain ⟨hm, he, hsub, hXA, hXB⟩ := hfinR.mem_toFinset.mp hX
    obtain ⟨k, ul, hXeq, hb⟩ := hm
    have hnn : ¬ nullSet X := by
      intro hnull
      have hE : edgeX V X = ∅ := by
        rw [hXeq] at hnull
        rw [hXeq]
        exact BumpP4.RIJRIED V ul k hnull
      rw [hE] at he
      exact absurd he (by simp)
    rcases lt_or_ge k 2 with hk2 | hk2
    ·
      have hk1 : k ≤ 1 := by omega
      have hE := BumpP4.EDGE_IMP_K2 V ul k hs hp hb hk1
      rw [hXeq] at he
      rw [hE] at he
      exact absurd he (by simp)
    · rcases lt_or_ge k 3 with hk3 | hk3
      ·
        have hk2' : k = 2 := by omega
        have hk4 : k < 4 := by omega
        have hX2 : X = mcell2 V ul := by
          rw [hXeq, hk2', BumpP4.MCELL2]
        have hg : gammaX V X lmfun ≥ 0 :=
          TSKAJXY_2 V X ul hnl hs hp hb hX2
        have hcrit : ({u0, u1} : Set V3) ∈ criticalEdgeX V X :=
          (critical_edgeX_critical_edge_y V X u0 u1).2 ⟨he, hcey⟩
        exact GAMMAX_NO_BETA V ul X {u0, u1} k hp hs hb hXeq hnn hk4 hcrit hg
      · rcases lt_or_ge k 4 with hk4 | hk4
        ·
          have hk3' : k = 3 := by omega
          have hX3 : X = mcell 3 V ul := by rw [hXeq, hk3']
          have hg : gammaX V X lmfun ≥ 0 :=
            TSKAJXY034W2.p21h_cell3_branch (V := V) (X := X) hs hp
              (cell3_from_ineq_thm hnl.1) hb hk3' hXeq
          have hcrit : ({u0, u1} : Set V3) ∈ criticalEdgeX V X :=
            (critical_edgeX_critical_edge_y V X u0 u1).2 ⟨he, hcey⟩
          exact GAMMAX_NO_BETA V ul X {u0, u1} k hp hs hb hXeq hnn hk4 hcrit hg
        ·
          have hk4ge : 4 ≤ k := by omega
          have hX4 : X = mcell4 V ul := by
            rw [hXeq]
            simp only [mcell]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega)]
          have he4 : {u0, u1} ∈ edgeX V (mcell4 V ul) := by rwa [hX4] at he
          have hsub4 : mcell4 V ul ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) := by
            rwa [hX4] at hsub
          exact absurd ⟨ul, hb, he4, hsub4⟩ hno4

  have hstepA :
      (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X)
          (ccCell V [u0, u1, f i]) =
        gammaX V (ccCell V [u0, u1, f i]) lmfun *
          criticalWeight V (ccCell V [u0, u1, f i]) := by
    simp [hbbA]
  have hstepB :
      (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X)
          (ccCell V [u1, u0, f (i + 1)]) =
        gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
          criticalWeight V (ccCell V [u1, u0, f (i + 1)]) := by
    simp [hbbB]
  rw [hgg, hstepA, hstepB]
  linarith

theorem real_model_cell23_008 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i →
      (gammaX V (ccCell V [u0, u1, f i]) lmfun *
          criticalWeight V (ccCell V [u0, u1, f i]) -
          0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1)) +
          (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
              criticalWeight V (ccCell V [u1, u0, f (i + 1)]) -
            0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) +
          0.008 * azim_mcell V f u0 u1 i ≤
        gg_mcell V f u0 u1 i := by
  intro i hno4
  have haz := CC_3_SUM_fn V u0 u1 w0 n f i (fun X => dihX V X (u0, u1))
    hnl hn hp hs hsize h0 h1 hper hno4 hnc hcey hr
  have hgg := CC_3_SUM_fn V u0 u1 w0 n f i
    (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X)
    hnl hn hp hs hsize h0 h1 hper hno4 hnc hcey hr
  obtain ⟨-, -, -, hbbA, hbbB, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have h008 := real_model_008 V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper
    hnc hcey hr hno4

  have hfinS : ({X : Set V3 | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
      X ⊆ wedgeGe u0 u1 (f i) (f (i + 1))} : Set (Set V3)).Finite :=
    Set.Finite.subset (FINITE_EDGE_X2 V {u0, u1} u0 u1 hp hs rfl)
      (fun z hz => ⟨hz.1, hz.2.1⟩)
  have hfinR : ({X : Set V3 | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
      X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
      X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]} :
      Set (Set V3)).Finite :=
    Set.Finite.subset hfinS (fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1⟩)
  have hlin : setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
        X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
        X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}
        (fun X => 0.008 * dihX V X (u0, u1)) =
      0.008 * setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
        X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
        X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}
        (fun X => dihX V X (u0, u1)) := by
    simp only [setSum, dif_pos hfinR]
    exact (Finset.mul_sum (s := hfinR.toFinset)
      (f := fun X => dihX V X (u0, u1)) (a := 0.008)).symm
  rw [azim_mcell, gg_mcell, haz, hgg, hbbA, hbbB]
  simp only [add_zero] at h008 ⊢
  linarith [h008, hlin]

theorem GAMMAX_008a (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f)
    (hno4 : ¬ cc_4 V u0 u1 f i) :
    0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1) ≤
      gammaX V (ccCell V [u0, u1, f i]) lmfun *
        criticalWeight V (ccCell V [u0, u1, f i]) := by
  obtain ⟨hk3a, hbarA, -, hbbA, -, -, -, -, -, -, -, -, -, -, hleafA, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnnA, -, -, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hstem := STEM_EDGEX (V := V) (ul := [u0, u1, f i]) hp hs hleafA
  have e0 := (EL_CC_UH (V := V) (ul := [u0, u1, f i]) hp hs hleafA).1
  have e1 := (EL_CC_UH (V := V) (ul := [u0, u1, f i]) hp hs hleafA).2.1
  simp only [List.getD_cons_zero, List.getD_cons_succ] at e0 e1
  rw [e0, e1] at hstem
  have hX : ccCell V [u0, u1, f i] = mcell3 V (ccUh V [u0, u1, f i]) := by
    unfold ccCell
    rw [hk3a]
    exact (BumpP4.MCELL3 V (ccUh V [u0, u1, f i])).symm
  have h3 := MCELL3_008 V (ccCell V [u0, u1, f i]) u0 u1
    (ccUh V [u0, u1, f i]) hnl hp hs hX hcey hstem hbarA
  rw [hbbA, add_zero] at h3
  exact h3

theorem GAMMAX_008b (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f)
    (hno4 : ¬ cc_4 V u0 u1 f i) :
    0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1) ≤
      gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
        criticalWeight V (ccCell V [u1, u0, f (i + 1)]) := by
  obtain ⟨-, -, hbarB, -, hbbB, hk3b, -, -, -, -, -, -, -, -, -, -, hleafB, -, -, -, -, -, -, -, -, -, -, -, -, -, hnnB, -, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hstem := STEM_EDGEX (V := V) (ul := [u1, u0, f (i + 1)]) hp hs hleafB
  have e0B := (EL_CC_UH (V := V) (ul := [u1, u0, f (i + 1)]) hp hs hleafB).1
  have e1B := (EL_CC_UH (V := V) (ul := [u1, u0, f (i + 1)]) hp hs hleafB).2.1
  simp only [List.getD_cons_zero, List.getD_cons_succ] at e0B e1B
  rw [e0B, e1B] at hstem
  have hset : ({u1, u0} : Set V3) = {u0, u1} := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hset] at hstem
  have hk3b' : ccKe V [u1, u0, f (i + 1)] = 3 := hk3b
  have hX : ccCell V [u1, u0, f (i + 1)] = mcell3 V (ccUh V [u1, u0, f (i + 1)]) := by
    unfold ccCell
    rw [hk3b']
    exact (BumpP4.MCELL3 V (ccUh V [u1, u0, f (i + 1)])).symm
  have h3 := MCELL3_008 V (ccCell V [u1, u0, f (i + 1)]) u0 u1
    (ccUh V [u1, u0, f (i + 1)]) hnl hp hs hX hcey hstem hbarB
  rw [hbbB, add_zero] at h3
  exact h3

theorem real_model_3a (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i →
      0 ≤ gammaX V (ccCell V [u0, u1, f i]) lmfun *
        criticalWeight V (ccCell V [u0, u1, f i]) := by
  intro i hno4

  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd01, hd02, -, hd14, -,
    hu01, hu02, -, hu14, -, hetA, -, -, -, -, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  refine mul_nonneg ?_ (CRITICAL_WEIGHT_POS_LE V (ccCell V [u0, u1, f i]))
  rw [mcell3_gammaX_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4]
  exact cell3_from_ineq_thm hnl.1 (dist u0 u1) (dist u0 (f i)) (dist u1 (f i))
    hd01 hd02 hd14 hu01 hu02 hu14 hetA

theorem real_model_3b (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i →
      0 ≤ gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
        criticalWeight V (ccCell V [u1, u0, f (i + 1)]) := by
  intro i hno4

  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd01, -, hd02, -, hd12,
    hu01, -, hu02, -, hu12, -, hetB, -, -, -, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  refine mul_nonneg ?_ (CRITICAL_WEIGHT_POS_LE V (ccCell V [u1, u0, f (i + 1)]))
  rw [mcell3_gammaXb_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4]
  exact cell3_from_ineq_thm hnl.1 (dist u0 u1) (dist u0 (f (i + 1)))
    (dist u1 (f (i + 1))) hd01 hd02 hd12 hu01 hu02 hu12 hetB

theorem real_model_gr (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i →
      0.008 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by
  intro i hno4
  have h := real_model_cell23_008 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper
    hnc hcey hr i hno4
  have ha := GAMMAX_008a V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey hr hno4
  have hb := GAMMAX_008b V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey hr hno4
  linarith

theorem JSP_BOUNDS (u0 u1 u2 : V3) (hnl : pack_nonlinear_non_ox3q1h)
    (hnc : ¬ Collinear3 u0 u1 u2) (hhl : hl [u0, u1, u2] ≤ 1.34)
    (h1 : 2 * hminus ≤ dist u0 u1) (h2 : 2 ≤ dist u0 u2) (h3 : 2 ≤ dist u1 u2) :
    dist u0 u2 < 2 * hminus ∧ dist u1 u2 < 2 * hminus := by
  have hb1 := JSPEVYT_EXPLICIT u0 u1 u2 hnl hnc hhl h1 h2
  refine ⟨?_, hb1⟩
  have hnc' : ¬ Collinear3 u1 u0 u2 := by
    intro h
    exact hnc (by
      show Collinear ℝ ({u0, u1, u2} : Set V3)
      have h' : Collinear ℝ ({u1, u0, u2} : Set V3) := h
      have hset : ({u1, u0, u2} : Set V3) = ({u0, u1, u2} : Set V3) := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rwa [hset] at h')
  have hhl' : hl [u1, u0, u2] ≤ 1.34 := by
    have hset : setOfList [u1, u0, u2] = setOfList [u0, u1, u2] := by
      ext x; simp [setOfList, or_comm, or_left_comm]
    have h1r : radV (setOfList [u0, u1, u2]) ≤ 1.34 := by
      have h := hhl
      rw [hl] at h
      exact h
    have h2r : radV (setOfList [u1, u0, u2]) ≤ 1.34 := by
      rw [hset]
      exact h1r
    rw [hl]
    exact h2r
  have h1' : 2 * hminus ≤ dist u1 u0 := by rw [dist_comm]; exact h1
  exact JSPEVYT_EXPLICIT u1 u0 u2 hnl hnc' hhl' h1' h3

private theorem p25w7_rhoX_sym23 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rhoX x1 x2 x3 x4 x5 x6 = rhoX x1 x3 x2 x4 x6 x5 := by
  unfold rhoX; ring

private theorem p25w7_rad2X_sym23 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rad2X x1 x2 x3 x4 x5 x6 = rad2X x1 x3 x2 x4 x6 x5 := by
  unfold rad2X
  rw [p25w4_deltaX_sym23, p25w7_rhoX_sym23]

private theorem p25w7_rad2Y_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    rad2YP25 y1 y2 y3 y4 y5 y6 = rad2YP25 y1 y3 y2 y4 y6 y5 := by
  show rad2XP25 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
    = rad2XP25 (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5)
  exact p25w7_rad2X_sym23 _ _ _ _ _ _

private theorem p25w7_gamma23Keep135X_yOfX_eq (y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : criticalEdgeY y1) (hb3 : 2 ≤ y3) (hb3' : y3 ≤ 2 * hminus)
    (hb5 : 2 ≤ y5) (hb5' : y5 ≤ 2 * hminus) :
    yOfX (gamma23Keep135X (h0cut y1)) y1 y2 y3 y4 y5 y6
      = gamma3f y1 y3 y5 (Real.sqrt 2) lmfun
        + (dihY y1 y2 y3 y4 y5 y6
            - dihY y1 (Real.sqrt 2) y3 (Real.sqrt 2) y5 (Real.sqrt 2)) * 0.008 := by
  have hsq2 : (Real.sqrt 2 * Real.sqrt 2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
  have he0 : dihY y1 y2 y3 y4 y5 y6
      = dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := rfl
  have hd : dihY y1 (Real.sqrt 2) y3 (Real.sqrt 2) y5 (Real.sqrt 2)
      = dihXf (y1 * y1) 2 (y3 * y3) 2 (y5 * y5) 2 := by
    show dihXf (y1 * y1) (Real.sqrt 2 * Real.sqrt 2) (y3 * y3)
      (Real.sqrt 2 * Real.sqrt 2) (y5 * y5) (Real.sqrt 2 * Real.sqrt 2) = _
    rw [hsq2]
  rw [show yOfX (gamma23Keep135X (h0cut y1)) y1 y2 y3 y4 y5 y6
      = gamma23Keep135X (h0cut y1) (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
          (y5 * y5) (y6 * y6) from rfl,
    show gamma23Keep135X (h0cut y1) (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
          (y5 * y5) (y6 * y6)
      = gamma3X (h0cut y1) 0 0 0 (y1 * y1) (y3 * y3) (y5 * y5)
        + (dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
            - dihXf (y1 * y1) 2 (y3 * y3) 2 (y5 * y5) 2) * 0.008 from rfl,
    mi_gamma3_x_gamma3f 0 0 0 y1 y3 y5 hy1.1 hb3 hb3' hb5 hb5',
    ← he0, hd]

theorem real_model_pema (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i ∧
        hl [u0, u1, f i] < 1.34 ∧ ¬ (hl [u0, u1, f (i + 1)] < 1.34) ∧
        azim_mcell V f u0 u1 i < 1.074 →
      a_spine5 + b_spine5 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by
  intro i h
  obtain ⟨hno4, hltA, hnltB, hazlt⟩ := h
  have hc23 := real_model_cell23_008 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper
    hnc hcey hr i hno4
  have hgB := GAMMAX_008b V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4
  obtain ⟨-, -, -, -, -, -, -, -, -, hcolA, hcolB, -, -, -, -, -, -, hd01, hd02,
    hd03, hd12, hd13, hu01, hu02, hu03, hu12, hu13, hetA, hetB, -, -, hazm, hy4⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  obtain ⟨y4, hy4lo, hy4hi, hy4d, hy4dih, hy4rad2, hy4last⟩ := hy4
  have hjA := JSP_BOUNDS u0 u1 (f i) hnl hcolA (le_of_lt hltA) hcey.1 hd02 hd12
  have hbneg : b_spine5 ≤ 0 := by unfold b_spine5; norm_num
  have hy4ub : y4 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact hy4hi
  have hb2' : dist u0 (f (i + 1)) ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact hu03
  have hb6' : dist u1 (f (i + 1)) ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact hu13

  have hbank := proj_bank_PEMKWU hnl (dist u0 u1) (dist u0 (f (i + 1)))
    (dist u0 (f i)) y4 (dist u1 (f i)) (dist u1 (f (i + 1)))
    hcey.1 hcey.2 hd03 hb2' hd02 (le_of_lt hjA.1) hy4lo hy4ub hd12 (le_of_lt hjA.2)
    hd13 hb6'
  have hbridge := p25w7_gamma23Keep135X_yOfX_eq (dist u0 u1) (dist u0 (f (i + 1)))
    (dist u0 (f i)) y4 (dist u1 (f i)) (dist u1 (f (i + 1))) hcey hd02 (le_of_lt hjA.1)
    hd12 (le_of_lt hjA.2)
  rw [hbridge] at hbank

  have hcwA := critical_weight1a V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey hr hno4 hjA
  have hgA := mcell3_gammaX_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hdA := mcell3_dihX_dih_y V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hdA' : dihY (dist u0 u1) (Real.sqrt 2) (dist u0 (f i)) (Real.sqrt 2)
      (dist u1 (f i)) (Real.sqrt 2) = dihX V (ccCell V [u0, u1, f i]) (u0, u1) := by
    rw [hdA]
    exact (p25w4_dihY_sym23 _ _ _ _ _ _).symm
  have hEq : gamma3f (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) (Real.sqrt 2) lmfun
        + (dihY (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i)) y4
              (dist u1 (f i)) (dist u1 (f (i + 1)))
            - dihX V (ccCell V [u0, u1, f i]) (u0, u1)) * 0.008
      = (gammaX V (ccCell V [u0, u1, f i]) lmfun *
            criticalWeight V (ccCell V [u0, u1, f i]) -
          0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1)) +
        0.008 * dihY (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i)) y4
          (dist u1 (f i)) (dist u1 (f (i + 1))) := by
    rw [hgA, hcwA]
    ring
  have hdyle : dihY (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i)) y4
      (dist u1 (f i)) (dist u1 (f (i + 1))) ≤ azim_mcell V f u0 u1 i := by
    rw [hazm]
    rw [← p25w4_dihY_sym23 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
      (dist u1 (f (i + 1))) (dist u1 (f i))]
    exact hy4dih

  have hetaBnn : 0 ≤ eta_y (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1))) :=
    ETA_Y_POS_LE_ALT u0 u1 (f (i + 1))
  have hetaAnn : 0 ≤ eta_y (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) :=
    ETA_Y_POS_LE_ALT u0 u1 (f i)
  have hsqrt2sq : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hetB2 : eta_y (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1))) ^ 2 < 2 := by
    nlinarith [hetB, hetaBnn, hsqrt2sq, Real.sqrt_nonneg 2]
  have hetA134 : eta_y (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) ^ 2 ≤ (1.34 : ℝ) ^ 2 :=
    ETA_Y_LEMMA_ALT u0 u1 (f i) 1.34 hcolA (le_of_lt hltA)
  have hlt134B : (1.34 : ℝ) ^ 2 ≤ eta_y (dist u0 u1) (dist u0 (f (i + 1)))
      (dist u1 (f (i + 1))) ^ 2 :=
    ETA_Y_LEMMA u0 u1 (f (i + 1)) 1.34 hcolB (by norm_num) (not_lt.mp hnltB)
  rcases hbank with h1 | h2 | h3 | h4 | h5 | h6
  · have hmain : a_spine5 + b_spine5 * dihY (dist u0 u1) (dist u0 (f (i + 1)))
        (dist u0 (f i)) y4 (dist u1 (f i)) (dist u1 (f (i + 1)))
        < (gammaX V (ccCell V [u0, u1, f i]) lmfun *
              criticalWeight V (ccCell V [u0, u1, f i]) -
            0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1)) +
          0.008 * dihY (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i)) y4
            (dist u1 (f i)) (dist u1 (f (i + 1))) := by
      have h1' := h1
      rw [hdA'] at h1'
      rw [← hEq]
      exact h1'
    have hmul : b_spine5 * azim_mcell V f u0 u1 i ≤
        b_spine5 * dihY (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i)) y4
          (dist u1 (f i)) (dist u1 (f (i + 1))) :=
      mul_le_mul_of_nonpos_left hdyle hbneg
    have hgap : (gammaX V (ccCell V [u0, u1, f i]) lmfun *
            criticalWeight V (ccCell V [u0, u1, f i]) -
          0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1)) +
        0.008 * dihY (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i)) y4
          (dist u1 (f i)) (dist u1 (f (i + 1)))
        ≤ (gammaX V (ccCell V [u0, u1, f i]) lmfun *
              criticalWeight V (ccCell V [u0, u1, f i]) -
            0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1)) +
          0.008 * azim_mcell V f u0 u1 i := by
      linarith [hdyle]
    have hfinal : (gammaX V (ccCell V [u0, u1, f i]) lmfun *
            criticalWeight V (ccCell V [u0, u1, f i]) -
          0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1)) +
        0.008 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by
      linarith [hc23, hgB]
    linarith [hmain, hmul, hgap, hfinal]
  · have h2' : rad2YP25 (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i)) y4
        (dist u1 (f i)) (dist u1 (f (i + 1))) < 2 := h2
    rw [p25w7_rad2Y_sym23] at h2'
    linarith [hy4rad2, h2']
  · linarith [hdyle, hazlt, h3]
  · linarith [hetB2, h4]
  · linarith [hlt134B, h5]
  · linarith [hetA134, h6]

theorem real_model_pemb (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i ∧
        ¬ (hl [u0, u1, f i] < 1.34) ∧ hl [u0, u1, f (i + 1)] < 1.34 ∧
        azim_mcell V f u0 u1 i < 1.074 →
      a_spine5 + b_spine5 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by
  intro i h
  obtain ⟨hno4, hnltA, hltB, hazlt⟩ := h
  have hc23 := real_model_cell23_008 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper
    hnc hcey hr i hno4
  have hgA := GAMMAX_008a V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4
  obtain ⟨-, -, -, -, -, -, -, -, -, hcolA, hcolB, -, -, -, -, -, -, hd01, hd02,
    hd03, hd12, hd13, hu01, hu02, hu03, hu12, hu13, hetA, hetB, -, -, hazm, hy4⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  obtain ⟨y4, hy4lo, hy4hi, hy4d, hy4dih, hy4rad2, hy4last⟩ := hy4
  have hjB := JSP_BOUNDS u0 u1 (f (i + 1)) hnl hcolB (le_of_lt hltB) hcey.1 hd03 hd13
  have hbneg : b_spine5 ≤ 0 := by unfold b_spine5; norm_num
  have hy4ub : y4 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact hy4hi
  have hb2' : dist u0 (f i) ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact hu02
  have hb6' : dist u1 (f i) ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact hu12

  have hbank := proj_bank_PEMKWU hnl (dist u0 u1) (dist u0 (f i))
    (dist u0 (f (i + 1))) y4 (dist u1 (f (i + 1))) (dist u1 (f i))
    hcey.1 hcey.2 hd02 hb2' hd03 (le_of_lt hjB.1) hy4lo hy4ub hd13 (le_of_lt hjB.2)
    hd12 hb6'
  have hbridge := p25w7_gamma23Keep135X_yOfX_eq (dist u0 u1) (dist u0 (f i))
    (dist u0 (f (i + 1))) y4 (dist u1 (f (i + 1))) (dist u1 (f i)) hcey hd03
    (le_of_lt hjB.1) hd13 (le_of_lt hjB.2)
  rw [hbridge] at hbank

  have hcwB := critical_weight1b V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey hr hno4 hjB
  have hgB := mcell3_gammaXb_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hdB := mcell3_dihXb_dih_y V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hdB' : dihY (dist u0 u1) (Real.sqrt 2) (dist u0 (f (i + 1))) (Real.sqrt 2)
      (dist u1 (f (i + 1))) (Real.sqrt 2) = dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1) := by
    rw [hdB]
    exact (p25w4_dihY_sym23 _ _ _ _ _ _).symm
  have hEq : gamma3f (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1)))
          (Real.sqrt 2) lmfun
        + (dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
              (dist u1 (f (i + 1))) (dist u1 (f i))
            - dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) * 0.008
      = (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
            criticalWeight V (ccCell V [u1, u0, f (i + 1)]) -
          0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) +
        0.008 * dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
          (dist u1 (f (i + 1))) (dist u1 (f i)) := by
    rw [hgB, hcwB]
    ring
  have hdyle : dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
      (dist u1 (f (i + 1))) (dist u1 (f i)) ≤ azim_mcell V f u0 u1 i := by
    rw [hazm]
    exact hy4dih

  have hetaAnn : 0 ≤ eta_y (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) :=
    ETA_Y_POS_LE_ALT u0 u1 (f i)
  have hsqrt2sq : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hetA2 : eta_y (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) ^ 2 < 2 := by
    nlinarith [hetA, hetaAnn, hsqrt2sq, Real.sqrt_nonneg 2]
  have hlt134A : (1.34 : ℝ) ^ 2 ≤ eta_y (dist u0 u1) (dist u0 (f i))
      (dist u1 (f i)) ^ 2 :=
    ETA_Y_LEMMA u0 u1 (f i) 1.34 hcolA (by norm_num) (not_lt.mp hnltA)
  have hetB134 : eta_y (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1))) ^ 2
      ≤ (1.34 : ℝ) ^ 2 :=
    ETA_Y_LEMMA_ALT u0 u1 (f (i + 1)) 1.34 hcolB (le_of_lt hltB)
  rcases hbank with h1 | h2 | h3 | h4 | h5 | h6
  · have h1' := h1
    rw [hdB'] at h1'
    have hmain : a_spine5 + b_spine5 * dihY (dist u0 u1) (dist u0 (f i))
        (dist u0 (f (i + 1))) y4 (dist u1 (f (i + 1))) (dist u1 (f i))
        < (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
              criticalWeight V (ccCell V [u1, u0, f (i + 1)]) -
            0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) +
          0.008 * dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
            (dist u1 (f (i + 1))) (dist u1 (f i)) := by
      rw [← hEq]
      exact h1'
    have hmul : b_spine5 * azim_mcell V f u0 u1 i ≤
        b_spine5 * dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
          (dist u1 (f (i + 1))) (dist u1 (f i)) :=
      mul_le_mul_of_nonpos_left hdyle hbneg
    have hgap : (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
            criticalWeight V (ccCell V [u1, u0, f (i + 1)]) -
          0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) +
        0.008 * dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
          (dist u1 (f (i + 1))) (dist u1 (f i))
        ≤ (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
              criticalWeight V (ccCell V [u1, u0, f (i + 1)]) -
            0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) +
          0.008 * azim_mcell V f u0 u1 i := by
      linarith [hdyle]
    have hfinal : (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
            criticalWeight V (ccCell V [u1, u0, f (i + 1)]) -
          0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) +
        0.008 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by
      linarith [hc23, hgA]
    linarith [hmain, hmul, hgap, hfinal]
  · have h2' : rad2YP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
        (dist u1 (f (i + 1))) (dist u1 (f i)) < 2 := h2
    linarith [hy4rad2, h2']
  · linarith [hdyle, hazlt, h3]
  · linarith [hetA2, h4]
  · linarith [hlt134A, h5]
  · linarith [hetB134, h6]

private theorem p25_arctan_ge_taylor6 (t : ℝ) (ht : 0 ≤ t) :
    t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - t ^ 11 / 11 ≤ Real.arctan t := by
  have h3 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 3 / 3) (u ^ 2) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 3).div_const 3
  have h5 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 5 / 5) (u ^ 4) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 5).div_const 5
  have h7 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 7 / 7) (u ^ 6) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 7).div_const 7
  have h9 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 9 / 9) (u ^ 8) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 9).div_const 9
  have h11 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 11 / 11) (u ^ 10) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 11).div_const 11
  have hpoly : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7
      + v ^ 9 / 9 - v ^ 11 / 11) (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8 - u ^ 10) u := by
    intro u
    have s1 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3) (1 - u ^ 2) u :=
      (hasDerivAt_id u).sub (h3 u)
    have s2 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5)
        (1 - u ^ 2 + u ^ 4) u := s1.add (h5 u)
    have s3 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7)
        (1 - u ^ 2 + u ^ 4 - u ^ 6) u := s2.sub (h7 u)
    have s4 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7
        + v ^ 9 / 9) (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8) u := s3.add (h9 u)
    exact s4.sub (h11 u)
  have hf' : deriv (fun u => Real.arctan u
      - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9 - u ^ 11 / 11))
      = fun u => u ^ 12 / (1 + u ^ 2) := by
    funext u
    have hd : HasDerivAt (fun v : ℝ => Real.arctan v
        - (v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7 + v ^ 9 / 9 - v ^ 11 / 11))
        (1 / (1 + u ^ 2) - (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8 - u ^ 10)) u :=
      HasDerivAt.sub (Real.hasDerivAt_arctan u) (hpoly u)
    rw [hd.deriv]
    field_simp
    ring
  have hdiff : ∀ x ∈ uIcc (0:ℝ) t, DifferentiableAt ℝ (fun u => Real.arctan u
      - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9 - u ^ 11 / 11)) x := by
    intro x _
    have hp : DifferentiableAt ℝ (fun u : ℝ =>
        u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9 - u ^ 11 / 11) x := by fun_prop
    exact DifferentiableAt.sub (Real.differentiableAt_arctan x) hp
  have hcont : Continuous (fun u : ℝ => u ^ 12 / (1 + u ^ 2)) := by
    have hnum : Continuous (fun u : ℝ => u ^ 12) := by fun_prop
    have hden : Continuous (fun u : ℝ => 1 + u ^ 2) := by fun_prop
    exact Continuous.div hnum hden (fun u => ne_of_gt (by positivity : (0:ℝ) < 1 + u ^ 2))
  have hftc := intervalIntegral.integral_deriv_eq_sub'
    (fun u => Real.arctan u
      - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9 - u ^ 11 / 11)) hf' hdiff
    hcont.continuousOn
  have hint : ∫ y in (0:ℝ)..t, y ^ 12 / (1 + y ^ 2)
      = Real.arctan t - (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - t ^ 11 / 11) := by
    have hzero : (fun u => Real.arctan u
        - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9 - u ^ 11 / 11)) (0:ℝ) = 0 := by
      simp [Real.arctan_zero]
    simpa [hzero] using hftc
  have hnonneg : (0:ℝ) ≤ ∫ y in (0:ℝ)..t, y ^ 12 / (1 + y ^ 2) :=
    intervalIntegral.integral_nonneg ht
      (fun y (hy : y ∈ Icc (0:ℝ) t) => div_nonneg (pow_nonneg hy.1 12) (by positivity))
  linarith

private theorem p25_arctan_le_taylor5 (t : ℝ) (ht : 0 ≤ t) :
    Real.arctan t ≤ t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 := by
  have h3 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 3 / 3) (u ^ 2) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 3).div_const 3
  have h5 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 5 / 5) (u ^ 4) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 5).div_const 5
  have h7 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 7 / 7) (u ^ 6) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 7).div_const 7
  have h9 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 9 / 9) (u ^ 8) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 9).div_const 9
  have hpoly : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7
      + v ^ 9 / 9) (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8) u := by
    intro u
    have s1 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3) (1 - u ^ 2) u :=
      (hasDerivAt_id u).sub (h3 u)
    have s2 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5)
        (1 - u ^ 2 + u ^ 4) u := s1.add (h5 u)
    have s3 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7)
        (1 - u ^ 2 + u ^ 4 - u ^ 6) u := s2.sub (h7 u)
    exact s3.add (h9 u)
  have hf' : deriv (fun u => Real.arctan u
      - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9))
      = fun u => -(u ^ 10 / (1 + u ^ 2)) := by
    funext u
    have hd : HasDerivAt (fun v : ℝ => Real.arctan v
        - (v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7 + v ^ 9 / 9))
        (1 / (1 + u ^ 2) - (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8)) u :=
      HasDerivAt.sub (Real.hasDerivAt_arctan u) (hpoly u)
    rw [hd.deriv]
    field_simp
    ring
  have hdiff : ∀ x ∈ uIcc (0:ℝ) t, DifferentiableAt ℝ (fun u => Real.arctan u
      - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9)) x := by
    intro x _
    have hp : DifferentiableAt ℝ (fun u : ℝ =>
        u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9) x := by fun_prop
    exact DifferentiableAt.sub (Real.differentiableAt_arctan x) hp
  have hcont : Continuous (fun u : ℝ => -(u ^ 10 / (1 + u ^ 2))) := by
    have hnum : Continuous (fun u : ℝ => u ^ 10) := by fun_prop
    have hden : Continuous (fun u : ℝ => 1 + u ^ 2) := by fun_prop
    exact (Continuous.div hnum hden (fun u => ne_of_gt (by positivity : (0:ℝ) < 1 + u ^ 2))).neg
  have hftc := intervalIntegral.integral_deriv_eq_sub'
    (fun u => Real.arctan u
      - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9)) hf' hdiff hcont.continuousOn
  have hint : ∫ y in (0:ℝ)..t, -(y ^ 10 / (1 + y ^ 2))
      = Real.arctan t - (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9) := by
    have hzero : (fun u => Real.arctan u
        - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9)) (0:ℝ) = 0 := by
      simp [Real.arctan_zero]
    simpa [hzero] using hftc
  have hpos : (0:ℝ) ≤ ∫ y in (0:ℝ)..t, y ^ 10 / (1 + y ^ 2) :=
    intervalIntegral.integral_nonneg ht
      (fun y (hy : y ∈ Icc (0:ℝ) t) => div_nonneg (pow_nonneg hy.1 10) (by positivity))
  have hneg : (∫ y in (0:ℝ)..t, -(y ^ 10 / (1 + y ^ 2))) ≤ 0 := by
    have hne : (∫ y in (0:ℝ)..t, -(y ^ 10 / (1 + y ^ 2)))
        = -(∫ y in (0:ℝ)..t, y ^ 10 / (1 + y ^ 2)) :=
      intervalIntegral.integral_neg (f := fun y : ℝ => y ^ 10 / (1 + y ^ 2))
    linarith [hne, hpos]
  linarith

private theorem p25_arctan_add_arctan_inv (x : ℝ) (hx : 0 < x) :
    Real.arctan x + Real.arctan (x⁻¹) = Real.pi / 2 := by
  have hpos1 : (0:ℝ) < Real.arctan x := by
    have h := Real.arctan_lt_arctan_iff.2 hx
    rwa [Real.arctan_zero] at h
  have hpos2 : (0:ℝ) < Real.arctan (x⁻¹) := by
    have h := Real.arctan_lt_arctan_iff.2 (inv_pos.2 hx)
    rwa [Real.arctan_zero] at h
  have hcos : Real.cos (Real.arctan x + Real.arctan (x⁻¹)) = 0 := by
    rw [Real.cos_add]
    have e1 : Real.sin (Real.arctan x) * Real.sin (Real.arctan (x⁻¹))
        = Real.cos (Real.arctan x) * Real.cos (Real.arctan (x⁻¹)) := by
      rw [Real.sin_arctan, Real.sin_arctan, Real.cos_arctan, Real.cos_arctan]
      field_simp
    linarith
  have hrange1 : Real.arctan x + Real.arctan (x⁻¹) ∈ Icc (0:ℝ) Real.pi :=
    ⟨le_of_lt (by linarith),
      by linarith [Real.arctan_lt_pi_div_two x, Real.arctan_lt_pi_div_two (x⁻¹),
        Real.pi_pos]⟩
  have hrange2 : (Real.pi / 2 : ℝ) ∈ Icc (0:ℝ) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have heq := Real.strictAntiOn_cos.injOn hrange1 hrange2
    (by rw [Real.cos_pi_div_two]; exact hcos)
  linarith

theorem c2089 : Real.arctan (Real.sqrt 3.07) < Real.pi - 2.089 := by
  have hcomp := p25_arctan_add_arctan_inv (Real.sqrt 3.07) (by positivity)
  have hz2 : (Real.sqrt 3.07)⁻¹ * (Real.sqrt 3.07)⁻¹ = 100 / 307 := by
    have hsq : Real.sqrt 3.07 * Real.sqrt 3.07 = 3.07 := Real.mul_self_sqrt (by norm_num)
    calc (Real.sqrt 3.07)⁻¹ * (Real.sqrt 3.07)⁻¹
        = (Real.sqrt 3.07 * Real.sqrt 3.07)⁻¹ := by field_simp
      _ = 100 / 307 := by rw [hsq]; norm_num
  have hfact : (Real.sqrt 3.07)⁻¹ - ((Real.sqrt 3.07)⁻¹) ^ 3 / 3
      + ((Real.sqrt 3.07)⁻¹) ^ 5 / 5 - ((Real.sqrt 3.07)⁻¹) ^ 7 / 7
      + ((Real.sqrt 3.07)⁻¹) ^ 9 / 9 - ((Real.sqrt 3.07)⁻¹) ^ 11 / 11
      = (Real.sqrt 3.07)⁻¹ * (1 - ((Real.sqrt 3.07)⁻¹ * (Real.sqrt 3.07)⁻¹) / 3
        + ((Real.sqrt 3.07)⁻¹ * (Real.sqrt 3.07)⁻¹) ^ 2 / 5
        - ((Real.sqrt 3.07)⁻¹ * (Real.sqrt 3.07)⁻¹) ^ 3 / 7
        + ((Real.sqrt 3.07)⁻¹ * (Real.sqrt 3.07)⁻¹) ^ 4 / 9
        - ((Real.sqrt 3.07)⁻¹ * (Real.sqrt 3.07)⁻¹) ^ 5 / 11) := by
    ring
  have hlow := p25_arctan_ge_taylor6 ((Real.sqrt 3.07)⁻¹)
    (inv_nonneg.2 (Real.sqrt_nonneg 3.07))
  rw [hfact, hz2] at hlow
  have hFpos : (0:ℝ) < 1 - (100:ℝ)/307/3 + ((100:ℝ)/307) ^ 2 / 5 - ((100:ℝ)/307) ^ 3 / 7
      + ((100:ℝ)/307) ^ 4 / 9 - ((100:ℝ)/307) ^ 5 / 11 := by norm_num
  have hzge : (190 / 333 : ℝ) ≤ (Real.sqrt 3.07)⁻¹ := by
    have h1 : Real.sqrt 3.07 ≤ 333 / 190 := by
      calc Real.sqrt 3.07 ≤ Real.sqrt ((333 / 190 : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by norm_num : (3.07:ℝ) ≤ (333 / 190) ^ 2)
        _ = 333 / 190 := Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 333 / 190)
    calc (190:ℝ) / 333 = (333 / 190)⁻¹ := by field_simp
      _ ≤ (Real.sqrt 3.07)⁻¹ :=
            (inv_le_inv₀ (by norm_num : (0:ℝ) < 333 / 190) (by positivity)).2 h1
  have hL0 : (190:ℝ) * 9086 / (333 * 10000) ≤ Real.arctan ((Real.sqrt 3.07)⁻¹) := by
    calc (190:ℝ) * 9086 / (333 * 10000)
        = (190 / 333) * (9086 / 10000) := by norm_num
      _ ≤ (190 / 333) * (1 - (100:ℝ)/307/3 + ((100:ℝ)/307) ^ 2 / 5 - ((100:ℝ)/307) ^ 3 / 7
            + ((100:ℝ)/307) ^ 4 / 9 - ((100:ℝ)/307) ^ 5 / 11) :=
            mul_le_mul_of_nonneg_left (by norm_num) (by norm_num)
      _ ≤ (Real.sqrt 3.07)⁻¹ * (1 - (100:ℝ)/307/3 + ((100:ℝ)/307) ^ 2 / 5
            - ((100:ℝ)/307) ^ 3 / 7 + ((100:ℝ)/307) ^ 4 / 9 - ((100:ℝ)/307) ^ 5 / 11) :=
            mul_le_mul_of_nonneg_right hzge hFpos.le
      _ ≤ Real.arctan ((Real.sqrt 3.07)⁻¹) := hlow
  have h1 : Real.arctan (Real.sqrt 3.07) = Real.pi / 2 - Real.arctan ((Real.sqrt 3.07)⁻¹) := by
    linarith
  rw [h1]
  linarith [hL0, Real.pi_gt_d6]

theorem c1946 : Real.pi - 1.946 < Real.arctan (Real.sqrt 6.45) := by
  have hcomp := p25_arctan_add_arctan_inv (Real.sqrt 6.45) (by positivity)
  have hz2 : (Real.sqrt 6.45)⁻¹ * (Real.sqrt 6.45)⁻¹ = 20 / 129 := by
    have hsq : Real.sqrt 6.45 * Real.sqrt 6.45 = 6.45 := Real.mul_self_sqrt (by norm_num)
    calc (Real.sqrt 6.45)⁻¹ * (Real.sqrt 6.45)⁻¹
        = (Real.sqrt 6.45 * Real.sqrt 6.45)⁻¹ := by field_simp
      _ = 20 / 129 := by rw [hsq]; norm_num
  have hfact : (Real.sqrt 6.45)⁻¹ - ((Real.sqrt 6.45)⁻¹) ^ 3 / 3
      + ((Real.sqrt 6.45)⁻¹) ^ 5 / 5 - ((Real.sqrt 6.45)⁻¹) ^ 7 / 7
      + ((Real.sqrt 6.45)⁻¹) ^ 9 / 9
      = (Real.sqrt 6.45)⁻¹ * (1 - ((Real.sqrt 6.45)⁻¹ * (Real.sqrt 6.45)⁻¹) / 3
        + ((Real.sqrt 6.45)⁻¹ * (Real.sqrt 6.45)⁻¹) ^ 2 / 5
        - ((Real.sqrt 6.45)⁻¹ * (Real.sqrt 6.45)⁻¹) ^ 3 / 7
        + ((Real.sqrt 6.45)⁻¹ * (Real.sqrt 6.45)⁻¹) ^ 4 / 9) := by
    ring
  have hupp := p25_arctan_le_taylor5 ((Real.sqrt 6.45)⁻¹)
    (inv_nonneg.2 (Real.sqrt_nonneg 6.45))
  rw [hfact, hz2] at hupp
  have hzle : (Real.sqrt 6.45)⁻¹ ≤ 1969 / 5000 := by
    have h1 : (5000:ℝ) / 1969 ≤ Real.sqrt 6.45 := Real.le_sqrt_of_sq_le (by norm_num)
    calc (Real.sqrt 6.45)⁻¹ ≤ (5000 / 1969)⁻¹ :=
          (inv_le_inv₀ (by positivity) (by norm_num : (0:ℝ) < 5000 / 1969)).2 h1
      _ = 1969 / 5000 := by field_simp
  have hgle : 1 - (20:ℝ)/129/3 + ((20:ℝ)/129) ^ 2 / 5 - ((20:ℝ)/129) ^ 3 / 7
      + ((20:ℝ)/129) ^ 4 / 9 ≤ 95266 / 100000 := by norm_num
  have hL0 : Real.arctan ((Real.sqrt 6.45)⁻¹)
      ≤ (1969:ℝ) * 95266 / (5000 * 100000) := by
    calc Real.arctan ((Real.sqrt 6.45)⁻¹)
        ≤ (Real.sqrt 6.45)⁻¹ * (1 - (20:ℝ)/129/3 + ((20:ℝ)/129) ^ 2 / 5
            - ((20:ℝ)/129) ^ 3 / 7 + ((20:ℝ)/129) ^ 4 / 9) := hupp
      _ ≤ (1969 / 5000) * (1 - (20:ℝ)/129/3 + ((20:ℝ)/129) ^ 2 / 5
            - ((20:ℝ)/129) ^ 3 / 7 + ((20:ℝ)/129) ^ 4 / 9) :=
            mul_le_mul_of_nonneg_right hzle (by positivity)
      _ ≤ (1969 / 5000) * (95266 / 100000) := mul_le_mul_of_nonneg_left hgle (by norm_num)
      _ = (1969:ℝ) * 95266 / (5000 * 100000) := by norm_num
  have h1 : Real.arctan (Real.sqrt 6.45) = Real.pi / 2 - Real.arctan ((Real.sqrt 6.45)⁻¹) := by
    linarith
  rw [h1]
  linarith [hL0, Real.pi_lt_d4]

private theorem p25_gamma23Full8X_yOfX_eq (y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : criticalEdgeY y1) (hb2 : 2 ≤ y2) (hb2' : y2 ≤ 2 * hminus)
    (hb3 : 2 ≤ y3) (hb3' : y3 ≤ 2 * hminus)
    (hb5 : 2 ≤ y5) (hb5' : y5 ≤ 2 * hminus)
    (hb6 : 2 ≤ y6) (hb6' : y6 ≤ 2 * hminus) :
    yOfX (gamma23Full8X (h0cut y1)) y1 y2 y3 y4 y5 y6
      = gamma3f y1 y2 y6 (Real.sqrt 2) lmfun
        + gamma3f y1 y3 y5 (Real.sqrt 2) lmfun
        + (dihY y1 y2 y3 y4 y5 y6
            - (dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6
              + dihY y1 (Real.sqrt 2) y3 (Real.sqrt 2) y5 (Real.sqrt 2)))
          * 0.008 := by
  have hsq2 : (Real.sqrt 2 * Real.sqrt 2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
  have he0 : dihY y1 y2 y3 y4 y5 y6
      = dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := rfl
  have hd1 : dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6
      = dihXf (y1 * y1) (y2 * y2) 2 2 2 (y6 * y6) := by
    show dihXf (y1 * y1) (y2 * y2) (Real.sqrt 2 * Real.sqrt 2)
      (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (y6 * y6) = _
    rw [hsq2]
  have hd2 : dihY y1 (Real.sqrt 2) y3 (Real.sqrt 2) y5 (Real.sqrt 2)
      = dihXf (y1 * y1) 2 (y3 * y3) 2 (y5 * y5) 2 := by
    show dihXf (y1 * y1) (Real.sqrt 2 * Real.sqrt 2) (y3 * y3)
      (Real.sqrt 2 * Real.sqrt 2) (y5 * y5) (Real.sqrt 2 * Real.sqrt 2) = _
    rw [hsq2]
  rw [show yOfX (gamma23Full8X (h0cut y1)) y1 y2 y3 y4 y5 y6
      = gamma23Full8X (h0cut y1) (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
          (y5 * y5) (y6 * y6) from rfl,
    show gamma23Full8X (h0cut y1) (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
          (y5 * y5) (y6 * y6)
      = gamma3X (h0cut y1) 0 0 0 (y1 * y1) (y2 * y2) (y6 * y6)
        + gamma3X (h0cut y1) 0 0 0 (y1 * y1) (y3 * y3) (y5 * y5)
        + (dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
            - (dihXf (y1 * y1) (y2 * y2) 2 2 2 (y6 * y6)
              + dihXf (y1 * y1) 2 (y3 * y3) 2 (y5 * y5) 2)) * 0.008 from rfl,
    mi_gamma3_x_gamma3f 0 0 0 y1 y2 y6 hy1.1 hb2 hb2' hb6 hb6',
    mi_gamma3_x_gamma3f 0 0 0 y1 y3 y5 hy1.1 hb3 hb3' hb5 hb5',
    ← he0, hd1, hd2]

theorem IXPOTPA_MERGED (y1 y2 y3 y4 y5 y6 : ℝ) (hnl : pack_nonlinear_non_ox3q1h)
    (hcey : criticalEdgeY y1) (hb2 : 2 ≤ y2) (hb2' : y2 ≤ 2 * hminus)
    (hb3 : 2 ≤ y3) (hb3' : y3 ≤ 2 * hminus)
    (hb4 : Real.sqrt 8 ≤ y4) (hb4' : y4 ≤ y5 + y6)
    (hb5 : 2 ≤ y5) (hb5' : y5 ≤ 2 * hminus) (hb6 : 2 ≤ y6) (hb6' : y6 ≤ 2 * hminus)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hdi1 : dihY y1 y2 y3 y4 y5 y6 ≤ 2.089)
    (hdi2 : 1.946 ≤ dihY y1 y2 y3 y4 y5 y6)
    (he1 : eta_y y1 y2 y6 ^ 2 ≤ 1.34 ^ 2) (he2 : eta_y y1 y3 y5 ^ 2 ≤ 1.34 ^ 2) :
    3 * 0.0057 ≤ gamma3f y1 y2 y6 (Real.sqrt 2) lmfun +
      gamma3f y1 y3 y5 (Real.sqrt 2) lmfun +
      (dihY y1 y2 y3 y4 y5 y6 -
          (dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 +
            dihY y1 (Real.sqrt 2) y3 (Real.sqrt 2) y5 (Real.sqrt 2))) * 0.008 := by

  obtain ⟨hy1lo, hy1hi⟩ := id hcey
  have hy4ub : y4 ≤ 4 * hminus := by linarith
  have hy1pos : (0 : ℝ) < y1 := by
    have h12 := mi_hminus_prop.1
    linarith
  have hpi2 : Real.pi / 2 < dihY y1 y2 y3 y4 y5 y6 := by
    have hpi : Real.pi < (3.892 : ℝ) := by linarith [Real.pi_lt_d4]
    linarith
  have hd4neg : delta4Y y1 y2 y3 y4 y5 y6 < 0 :=
    mi_dih_gt_pi2 (x1 := y1 * y1) (by positivity)
      (show 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5)
        (y6 * y6) from hd)
      (show Real.pi / 2 < dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
        (y5 * y5) (y6 * y6) from hpi2)

  have hsq3 : Real.sqrt 3.07 ^ 2 = (3.07 : ℝ) := by
    rw [pow_two]; exact Real.mul_self_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6.45 ^ 2 = (6.45 : ℝ) := by
    rw [pow_two]; exact Real.mul_self_sqrt (by norm_num)
  have h307 : (3.07 : ℝ) * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6
      < 4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6 := by
    have hdihlt : dihY y1 y2 y3 y4 y5 y6
        < Real.pi - Real.arctan (Real.sqrt 3.07) := by
      linarith [hdi1, c2089]
    have hif := (mi_lindihpi_lt_y (a := Real.sqrt 3.07) hy1pos (by positivity) hd
      hd4neg).mp hdihlt
    rwa [hsq3] at hif
  have h645 : 4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6
      < (6.45 : ℝ) * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6 := by
    have hdihgt : Real.pi - Real.arctan (Real.sqrt 6.45)
        < dihY y1 y2 y3 y4 y5 y6 := by
      linarith [hdi2, c1946]
    have hif := (mi_lindihpi_gt_y (a := Real.sqrt 6.45) hy1pos (by positivity) hd
      hd4neg).mp hdihgt
    rwa [hsq6] at hif

  have hbank := proj_bank_IXPOTPA hnl y1 y2 y3 y4 y5 y6 hcey.1 hcey.2 hb2 hb2' hb3
    hb3' hb4 hy4ub hb5 hb5' hb6 hb6'
  rcases hbank with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact absurd h1 (by linarith)
  · linarith
  · exact absurd h3 (by linarith)
  · linarith
  · exact absurd h5 (by linarith)
  · exact absurd h6 (by linarith)
  · have hbr := p25_gamma23Full8X_yOfX_eq y1 y2 y3 y4 y5 y6 hcey hb2 hb2' hb3 hb3'
      hb5 hb5' hb6 hb6'
    rw [hbr] at h7
    linarith

theorem TXQTPVC_MERGED (y1 y2 y3 y4 y5 y6 : ℝ) (hnl : pack_nonlinear_non_ox3q1h)
    (hcey : criticalEdgeY y1) (hb2 : 2 ≤ y2) (hb2' : y2 ≤ 2 * hminus)
    (hb3 : 2 ≤ y3) (hb3' : y3 ≤ 2 * hminus)
    (hb4 : 2 ≤ y4) (hb4' : y4 ≤ y5 + y6)
    (hrad : 2 ≤ rad2YP25 y1 y2 y3 y4 y5 y6)
    (hb5 : 2 ≤ y5) (hb5' : y5 ≤ 2 * hminus) (hb6 : 2 ≤ y6) (hb6' : y6 ≤ 2 * hminus)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hdi1 : dihY y1 y2 y3 y4 y5 y6 ≤ 2.089)
    (hdi2 : 1.946 ≤ dihY y1 y2 y3 y4 y5 y6)
    (he1 : eta_y y1 y2 y6 ^ 2 ≤ 1.34 ^ 2) (he2 : eta_y y1 y3 y5 ^ 2 ≤ 1.34 ^ 2) :
    3 * 0.0057 ≤ gamma3f y1 y2 y6 (Real.sqrt 2) lmfun +
      gamma3f y1 y3 y5 (Real.sqrt 2) lmfun +
      (dihY y1 y2 y3 y4 y5 y6 -
          (dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 +
            dihY y1 (Real.sqrt 2) y3 (Real.sqrt 2) y5 (Real.sqrt 2))) * 0.008 := by
  rcases lt_trichotomy (Real.sqrt 8) y4 with hsup | heq | hsub
  ·
    exact IXPOTPA_MERGED y1 y2 y3 y4 y5 y6 hnl hcey hb2 hb2' hb3 hb3'
      (le_of_lt hsup) hb4' hb5 hb5' hb6 hb6' hd hdi1 hdi2 he1 he2
  ·
    exact IXPOTPA_MERGED y1 y2 y3 y4 y5 y6 hnl hcey hb2 hb2' hb3 hb3'
      (le_of_eq heq) hb4' hb5 hb5' hb6 hb6' hd hdi1 hdi2 he1 he2
  ·

    have hy4ub : y4 ≤ Real.sqrt 8 := le_of_lt hsub
    have hbank := proj_bank_TXQTPVC hnl y1 y2 y3 y4 y5 y6 hcey.1 hcey.2 hb2 hb2'
      hb3 hb3' hb4 (le_of_lt hsub) hb5 hb5' hb6 hb6'
    have hbr := p25_gamma23Full8X_yOfX_eq y1 y2 y3 y4 y5 y6 hcey hb2 hb2' hb3 hb3'
      hb5 hb5' hb6 hb6'
    have hrad2 : rad2YP25 y1 y2 y3 y4 y5 y6 = yOfX rad2X y1 y2 y3 y4 y5 y6 := rfl
    rcases hbank with h1 | h2 | h3 | h4 | h5 | h6
    · rw [hbr] at h1
      linarith
    · have hrad' : (2 : ℝ) ≤ yOfX rad2X y1 y2 y3 y4 y5 y6 := by
        rw [← hrad2]; exact hrad
      linarith
    · linarith
    · linarith
    · exact absurd h5 (by linarith)
    · exact absurd h6 (by linarith)

theorem TEWNSCJ_MERGED (y1 y2 y3 y4 y5 y6 : ℝ) (hnl : pack_nonlinear_non_ox3q1h)
    (hcey : criticalEdgeY y1) (hb2 : 2 ≤ y2) (hb2' : y2 ≤ 2 * hminus)
    (hb3 : 2 ≤ y3) (hb3' : y3 ≤ 2 * hminus)
    (hb4 : 2 ≤ y4) (hb4' : y4 ≤ Real.sqrt 8)
    (hrad : 2 ≤ rad2YP25 y1 y2 y3 y4 y5 y6)
    (hb5 : 2 ≤ y5) (hb5' : y5 ≤ 2 * hminus) (hb6 : 2 ≤ y6) (hb6' : y6 ≤ 2 * hminus)
    (he1 : eta_y y1 y2 y6 ^ 2 ≤ 1.34 ^ 2) (he2 : eta_y y1 y3 y5 ^ 2 ≤ 1.34 ^ 2) :
    a_spine5 + b_spine5 * dihY y1 y2 y3 y4 y5 y6 ≤
      gamma3f y1 y2 y6 (Real.sqrt 2) lmfun +
        gamma3f y1 y3 y5 (Real.sqrt 2) lmfun +
        (dihY y1 y2 y3 y4 y5 y6 -
            (dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 +
              dihY y1 (Real.sqrt 2) y3 (Real.sqrt 2) y5 (Real.sqrt 2))) * 0.008 := by

  have hbank := proj_bank_TEWNSCJ hnl y1 y2 y3 y4 y5 y6 hcey.1 hcey.2 hb2 hb2'
    hb3 hb3' hb4 hb4' hb5 hb5' hb6 hb6'
  have hrad2 : rad2YP25 y1 y2 y3 y4 y5 y6 = yOfX rad2X y1 y2 y3 y4 y5 y6 := rfl
  rcases hbank with h1 | h2 | h3 | h4
  · have hbr := p25_gamma23Full8X_yOfX_eq y1 y2 y3 y4 y5 y6 hcey hb2 hb2' hb3 hb3'
      hb5 hb5' hb6 hb6'
    rw [hbr] at h1
    rw [show a_spine5 = aSpine5 from rfl, show b_spine5 = bSpine5 from rfl]
    linarith
  ·
    have hrad' : (2 : ℝ) ≤ yOfX rad2X y1 y2 y3 y4 y5 y6 := by
      rw [← hrad2]; exact hrad
    linarith
  · linarith
  · linarith

private theorem p25w3_cexp_sin_im (r : ℝ) :
    (Complex.exp ((r : ℂ) * Complex.I)).im = Real.sin r :=
  Complex.exp_ofReal_mul_I_im r

private theorem p25w3_exists_combo_of_mem_affineSpan3 {a b c z : V3}
    (hz : z ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3)) :
    ∃ d1 d2 : ℝ, z = a + d1 • (b - a) + d2 • (c - a) := by
  have h1 : z -ᵥ a ∈ vectorSpan ℝ ({a, b, c} : Set V3) :=
    vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan (SetLike.mem_coe.mp hz)
      (mem_affineSpan ℝ (by simp))
  rw [vectorSpan_eq_span_vsub_set_right ℝ
    (by simp : a ∈ ({a, b, c} : Set V3))] at h1
  have hle : Submodule.span ℝ ((· -ᵥ a) '' ({a, b, c} : Set V3)) ≤
      Submodule.span ℝ ({b - a, c - a} : Set V3) := by
    refine Submodule.span_le.mpr ?_
    rintro p ⟨z', hz'set, hp⟩
    dsimp only at hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'set
    rcases hz'set with hz' | hz' | hz'
    · rw [← hp, hz', vsub_self]
      exact Submodule.zero_mem _
    · rw [← hp, hz', vsub_eq_sub]
      exact Submodule.subset_span (by simp)
    · rw [← hp, hz', vsub_eq_sub]
      exact Submodule.subset_span (by simp)
  obtain ⟨d1, d2, hd⟩ := Submodule.mem_span_pair.mp (hle h1)
  have hd' : d1 • (b - a) + d2 • (c - a) = z - a := by
    rw [hd, vsub_eq_sub]
  refine ⟨d1, d2, ?_⟩
  calc z = a + (z - a) := by abel
    _ = a + (d1 • (b - a) + d2 • (c - a)) := by rw [hd']
    _ = a + d1 • (b - a) + d2 • (c - a) := by abel

private theorem p25w3_complex_mul_of_span_two {P Q zv zw : ℂ}
    {β1 β2 α1 α2 γ1 γ2 : ℝ}
    (hzu : ((β1 : ℝ) : ℂ) * P + ((β2 : ℝ) : ℂ) * Q = 0)
    (hzv : zv = ((α1 : ℝ) : ℂ) * P + ((α2 : ℝ) : ℂ) * Q)
    (hzw : zw = ((γ1 : ℝ) : ℂ) * P + ((γ2 : ℝ) : ℂ) * Q)
    (hβ : β1 ≠ 0 ∨ β2 ≠ 0) (hzw0 : zw ≠ 0) :
    ∃ μ : ℝ, zv = ((μ : ℝ) : ℂ) * zw := by
  by_cases hβ1 : β1 = 0
  · have hβ2 : β2 ≠ 0 := by
      rcases hβ with h | h
      · exact absurd hβ1 h
      · exact h
    have hβ2' : ((β2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hβ2
    have h1 : ((β2 : ℝ) : ℂ) * Q = 0 := by
      have h1' := hzu
      rw [hβ1, Complex.ofReal_zero, zero_mul, zero_add] at h1'
      exact h1'
    have hQ : Q = 0 := by
      have h2 : Q = (((β2 : ℝ) : ℂ)⁻¹ * ((β2 : ℝ) : ℂ)) * Q := by
        rw [inv_mul_cancel₀ hβ2', one_mul]
      calc Q = (((β2 : ℝ) : ℂ)⁻¹ * ((β2 : ℝ) : ℂ)) * Q := h2
        _ = ((β2 : ℝ) : ℂ)⁻¹ * (((β2 : ℝ) : ℂ) * Q) := by ring
        _ = ((β2 : ℝ) : ℂ)⁻¹ * 0 := by rw [h1]
        _ = 0 := by rw [mul_zero]
    have hγ1 : γ1 ≠ 0 := by
      intro h0
      rw [hzw, h0, hQ] at hzw0
      simp at hzw0
    have hd1 : ((α1 / γ1 : ℝ) : ℂ) * ((γ1 : ℝ) : ℂ) = ((α1 : ℝ) : ℂ) := by
      exact_mod_cast div_mul_cancel₀ α1 hγ1
    refine ⟨α1 / γ1, ?_⟩
    rw [hzv, hzw, hQ, mul_add, ← mul_assoc, hd1]
    simp [mul_zero]
  · have hβ1' : ((β1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hβ1
    have hP : P = ((-(β2 / β1) : ℝ) : ℂ) * Q := by
      have h1 : ((β1 : ℝ) : ℂ) * P = -((β2 : ℝ) : ℂ) * Q := by
        linear_combination hzu
      have h2 : P = (((β1 : ℝ) : ℂ)⁻¹ * ((β1 : ℝ) : ℂ)) * P := by
        rw [inv_mul_cancel₀ hβ1', one_mul]
      calc P = (((β1 : ℝ) : ℂ)⁻¹ * ((β1 : ℝ) : ℂ)) * P := h2
        _ = ((β1 : ℝ) : ℂ)⁻¹ * (((β1 : ℝ) : ℂ) * P) := by ring
        _ = ((β1 : ℝ) : ℂ)⁻¹ * (-((β2 : ℝ) : ℂ) * Q) := by rw [h1]
        _ = ((-(β2 / β1) : ℝ) : ℂ) * Q := by
            push_cast
            field_simp [hβ1']
    have hzvQ : zv = ((α2 - α1 * β2 / β1 : ℝ) : ℂ) * Q := by
      rw [hzv, hP]; push_cast; ring
    have hzwQ : zw = ((γ2 - γ1 * β2 / β1 : ℝ) : ℂ) * Q := by
      rw [hzw, hP]; push_cast; ring
    have hκ : γ2 - γ1 * β2 / β1 ≠ 0 := by
      intro h0
      rw [hzwQ, h0] at hzw0
      simp at hzw0
    have hd2 : (((α2 - α1 * β2 / β1 : ℝ) / (γ2 - γ1 * β2 / β1 : ℝ) : ℝ) : ℂ)
        * ((γ2 - γ1 * β2 / β1 : ℝ) : ℂ) = ((α2 - α1 * β2 / β1 : ℝ) : ℂ) := by
      exact_mod_cast div_mul_cancel₀ _ hκ
    refine ⟨(α2 - α1 * β2 / β1) / (γ2 - γ1 * β2 / β1), ?_⟩
    rw [hzvQ, hzwQ, ← mul_assoc, hd2]

private theorem p25w3_azim_eq_0_or_pi_of_coplanar {x u v w : V3}
    (hncv : ¬ Collinear3 x u v) (hncw : ¬ Collinear3 x u w)
    (hcop : Coplanar ({x, u, v, w} : Set V3)) :
    azim x u w v = 0 ∨ azim x u w v = Real.pi := by
  have hux : u ≠ x := fun he => hncw (collinear3_of_eq he)
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (u - x) (sub_ne_zero.mpr hux)
  have hax : (u - x : V3) = dist u x • f3 := by rw [dist_eq_norm]; exact halign
  have hzwne : zOf f1 f2 (w - x) ≠ 0 := (zOf_ne_zero_iff hon hax hux w).mpr hncw
  obtain ⟨ψ, rb, ra, hrb, hra, hzwrep, hzvrep⟩ := azim_frame_spec hncw hncv hon hax hux

  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, zOf f1 f2 (v - x) = ((μ : ℝ) : ℂ) * zOf f1 f2 (w - x) := by
    obtain ⟨a, b, c, hsub⟩ := hcop
    have hxS : x ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3) := hsub (by simp)
    have huS : u ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3) := hsub (by simp)
    have hvS : v ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3) := hsub (by simp)
    have hwS : w ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3) := hsub (by simp)
    obtain ⟨ξ1, ξ2, hξ⟩ := p25w3_exists_combo_of_mem_affineSpan3 hxS
    obtain ⟨β1, β2, hβ⟩ := p25w3_exists_combo_of_mem_affineSpan3 huS
    obtain ⟨α1, α2, hα⟩ := p25w3_exists_combo_of_mem_affineSpan3 hvS
    obtain ⟨γ1, γ2, hγ⟩ := p25w3_exists_combo_of_mem_affineSpan3 hwS
    have hvx : v - x = (α1 - ξ1) • (b - a) + (α2 - ξ2) • (c - a) := by
      rw [hα, hξ]; module
    have hwx : w - x = (γ1 - ξ1) • (b - a) + (γ2 - ξ2) • (c - a) := by
      rw [hγ, hξ]; module
    have huxc : u - x = (β1 - ξ1) • (b - a) + (β2 - ξ2) • (c - a) := by
      rw [hβ, hξ]; module
    have hzlin : ∀ p q : V3, ∀ d1 d2 : ℝ, p - q = d1 • (b - a) + d2 • (c - a) →
        zOf f1 f2 (p - q) = ((d1 : ℝ) : ℂ) * zOf f1 f2 (b - a)
          + ((d2 : ℝ) : ℂ) * zOf f1 f2 (c - a) := by
      intro p q d1 d2 hd
      rw [hd, zOf_add, zOf_smul, zOf_smul]
    have hzc := hzlin v x (α1 - ξ1) (α2 - ξ2) hvx
    have hzd := hzlin w x (γ1 - ξ1) (γ2 - ξ2) hwx
    have hzu0 := hzlin u x (β1 - ξ1) (β2 - ξ2) huxc
    have hf3z : zOf f1 f2 f3 = 0 := by
      obtain ⟨-, -, -, -, h13, h23, -⟩ := hon
      unfold zOf
      rw [dotProduct_comm f3 f1, dotProduct_comm f3 f2, h13, h23]
      norm_num
    rw [hax, zOf_smul, hf3z, mul_zero] at hzu0
    have hne2 : β1 - ξ1 ≠ 0 ∨ β2 - ξ2 ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hux
      have hzero : u - x = 0 := by
        rw [huxc, hcon.1, hcon.2]
        module
      exact sub_eq_zero.mp hzero
    exact p25w3_complex_mul_of_span_two hzu0.symm hzc hzd hne2 hzwne

  have hkey : ((ra : ℝ) : ℂ) * Complex.exp (((azim x u w v : ℝ) : ℂ) * Complex.I)
      = ((μ * rb : ℝ) : ℂ) := by
    have h1 : ((ra : ℝ) : ℂ)
          * Complex.exp ((((ψ + azim x u w v : ℝ) : ℂ)) * Complex.I)
        = ((μ : ℝ) : ℂ) * (((rb : ℝ) : ℂ) * Complex.exp (((ψ : ℝ) : ℂ) * Complex.I)) := by
      rw [← hzvrep, ← hzwrep]
      exact hμ
    have hexp : Complex.exp ((((ψ + azim x u w v : ℝ) : ℂ)) * Complex.I)
        = Complex.exp (((ψ : ℝ) : ℂ) * Complex.I)
          * Complex.exp (((azim x u w v : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp] at h1
    have h2 : ((ra : ℝ) : ℂ) * Complex.exp (((azim x u w v : ℝ) : ℂ) * Complex.I)
          * Complex.exp (((ψ : ℝ) : ℂ) * Complex.I)
        = ((μ * rb : ℝ) : ℂ) * Complex.exp (((ψ : ℝ) : ℂ) * Complex.I) := by
      push_cast
      linear_combination h1
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) h2
  have hsin : Real.sin (azim x u w v) = 0 := by
    have h := congrArg Complex.im hkey
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, p25w3_cexp_sin_im,
      mul_zero, add_zero, zero_mul] at h
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' (by exact_mod_cast (ne_of_gt hra))
    · exact h'
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hn0 : (0:ℤ) ≤ n := by
    by_contra hcon
    push_neg at hcon
    have hnle : ((n:ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega)
    have hθn : azim x u w v < 0 := by rw [← hn]; nlinarith [hnle, hpi]
    exact absurd (azim_nonneg x u w v) (not_le.mpr hθn)
  have hn2 : n < 2 := by
    by_contra hcon
    push_neg at hcon
    have hnge : (2:ℝ) ≤ ((n:ℤ) : ℝ) := by exact_mod_cast (by omega)
    have hθbig : 2 * Real.pi ≤ azim x u w v := by rw [← hn]; nlinarith [hnge, hpi]
    exact absurd hθbig (not_le.mpr (azim_lt_two_pi x u w v))
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · exact Or.inl (by rw [← hn]; push_cast; norm_num)
  · exact Or.inr (by rw [← hn]; push_cast; norm_num)

theorem CC_3_AZIM_LT_PI_COPLANAR (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V)
    (hs : saturated V) (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V)
    (h1 : u1 ∈ V) (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hno4 : ¬ cc_4 V u0 u1 f i)
    (hr : leaf_rank V [u0, u1] w0 n f)
    (hapi : azim u0 u1 (f i) (f (i + 1)) < Real.pi) :
    ¬ Coplanar ({u0, u1, f i, f (i + 1)} : Set V3) := by
  have _ := hnl
  have _ := hsize
  have _ := h0
  have _ := h1
  have _ := hper
  have _ := hcey
  have _ := hno4
  intro hcop
  have hnc1 : ¬ Collinear3 u0 u1 (f i) := by
    simpa [elV] using LEAF_RANK_COLLINEAR V [u0, u1] w0 n f i hp hs hr
  have hnc2 : ¬ Collinear3 u0 u1 (f (i + 1)) := by
    simpa [elV] using LEAF_RANK_COLLINEAR V [u0, u1] w0 n f (i + 1) hp hs hr
  have hset : ({u0, u1, f i, f (i + 1)} : Set V3) =
      ({u0, u1, f (i + 1), f i} : Set V3) := by
    ext q
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hset] at hcop
  rcases p25w3_azim_eq_0_or_pi_of_coplanar hnc2 hnc1 hcop with h | h
  · have hz := LEAF_RANK_AZIM_NZ V [u0, u1] w0 n f i hs hp hr hn hnc
    exact hz (by simpa [elV] using h)
  · linarith

theorem real_model_txq (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i ∧
        hl [u0, u1, f i] < 1.34 ∧ hl [u0, u1, f (i + 1)] < 1.34 ∧
        1.946 ≤ azim_mcell V f u0 u1 i ∧ azim_mcell V f u0 u1 i ≤ 2.089 →
      3.0 * 0.0057 ≤ gg_mcell V f u0 u1 i := by
  intro i h
  obtain ⟨hno4, hltA, hltB, hge, hle⟩ := h
  have hc23 := real_model_cell23_008 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper
    hnc hcey hr i hno4
  obtain ⟨-, -, -, -, -, -, -, -, -, hcolA, hcolB, -, -, -, -, -, -, hd01, hd02,
    hd03, hd12, hd13, -, -, -, -, -, -, -, -, -, hazm, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4

  have hjA := JSP_BOUNDS u0 u1 (f i) hnl hcolA (le_of_lt hltA) hcey.1 hd02 hd12
  have hjB := JSP_BOUNDS u0 u1 (f (i + 1)) hnl hcolB (le_of_lt hltB) hcey.1 hd03 hd13
  obtain ⟨hj02, hj12⟩ := hjA
  obtain ⟨hj03, hj13⟩ := hjB

  have hpi : azim u0 u1 (f i) (f (i + 1)) < Real.pi := by
    rw [← hazm]
    linarith [hle, Real.pi_gt_three]
  have haz : azim_mcell V f u0 u1 i =
      dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := by
    rw [hazm, azim_dihv_same hcolA hcolB hpi]
    exact DIHV_EQ_DIH_Y_4PT_B u0 u1 (f i) (f (i + 1)) hcolA hcolB

  have hncop : ¬ Coplanar ({u0, u1, f i, f (i + 1)} : Set V3) :=
    CC_3_AZIM_LT_PI_COPLANAR V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
      hcey hno4 hr hpi
  have hd : 0 < deltaY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) :=
    (coplanar_delta_y u0 u1 (f i) (f (i + 1))).mp hncop

  have hradVle : Real.sqrt 2 ≤ radV ({u0, u1, f i, f (i + 1)} : Set V3) := by
    refine not_lt.mp ?_
    intro hlt
    obtain ⟨ul, hsub, hbar, hedge⟩ :=
      RAD_PI_IMP_WEDGE4 V f w0 n i u0 u1 hn hp hs hnc hr hpi hlt
    exact hno4 ⟨ul, hbar, hedge, hsub⟩
  have hrad2 : (2 : ℝ) ≤ rad2YP25 (dist u0 u1) (dist u0 (f i))
      (dist u0 (f (i + 1))) (dist (f i) (f (i + 1))) (dist u1 (f (i + 1)))
      (dist u1 (f i)) := by
    have hG := GDRQXLGv3 u0 u1 (f i) (f (i + 1)) hncop
    have hY : rad2YP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
        = radV ({u0, u1, f i, f (i + 1)} : Set V3) ^ 2 := by
      show rad2XP25 (dist u0 u1 * dist u0 u1) (dist u0 (f i) * dist u0 (f i))
          (dist u0 (f (i + 1)) * dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1)) * dist (f i) (f (i + 1)))
          (dist u1 (f (i + 1)) * dist u1 (f (i + 1)))
          (dist u1 (f i) * dist u1 (f i)) = radV ({u0, u1, f i, f (i + 1)} : Set V3) ^ 2
      rw [hG]
      simp only [pow_two]
    rw [hY, pow_two]
    have hmul := mul_self_le_mul_self (Real.sqrt_nonneg 2) hradVle
    rwa [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hmul

  have he1 : eta_y (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) ^ 2 ≤ 1.34 ^ 2 :=
    ETA_Y_LEMMA_ALT u0 u1 (f i) 1.34 hcolA (le_of_lt hltA)
  have he2 : eta_y (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1))) ^ 2
      ≤ 1.34 ^ 2 :=
    ETA_Y_LEMMA_ALT u0 u1 (f (i + 1)) 1.34 hcolB (le_of_lt hltB)

  have hbank := TXQTPVC_MERGED (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
    (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) hnl hcey
    hd02 (le_of_lt hj02) hd03 (le_of_lt hj03)
    (DIST_I_SUCI V u0 u1 w0 n f i hnl hn hp hs hnc hr)
    (by
      have ht := dist_triangle (f i) u1 (f (i + 1))
      have h1 : dist (f i) u1 = dist u1 (f i) := dist_comm _ _
      linarith)
    hrad2 hd13 (le_of_lt hj13) hd12 (le_of_lt hj12) hd
    (by rw [← haz]; exact hle) (by rw [← haz]; exact hge) he1 he2

  have hcwA := critical_weight1a V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey hr hno4 ⟨hj02, hj12⟩
  have hcwB := critical_weight1b V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey hr hno4 ⟨hj03, hj13⟩
  have hgA := mcell3_gammaX_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hgB := mcell3_gammaXb_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hdA := mcell3_dihX_dih_y V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hdB := mcell3_dihXb_dih_y V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hdB' : dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1) =
      dihY (dist u0 u1) (Real.sqrt 2) (dist u0 (f (i + 1))) (Real.sqrt 2)
        (dist u1 (f (i + 1))) (Real.sqrt 2) := by
    rw [hdB]
    exact p25w4_dihY_sym23 _ _ _ _ _ _
  have hEq :
      gamma3f (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) (Real.sqrt 2) lmfun
        + gamma3f (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1)))
            (Real.sqrt 2) lmfun
        + (dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
              (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
            - (dihY (dist u0 u1) (dist u0 (f i)) (Real.sqrt 2) (Real.sqrt 2)
                  (Real.sqrt 2) (dist u1 (f i))
              + dihY (dist u0 u1) (Real.sqrt 2) (dist u0 (f (i + 1)))
                  (Real.sqrt 2) (dist u1 (f (i + 1))) (Real.sqrt 2))) * 0.008
      = (gammaX V (ccCell V [u0, u1, f i]) lmfun *
            criticalWeight V (ccCell V [u0, u1, f i]) -
          0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1)) +
        (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
            criticalWeight V (ccCell V [u1, u0, f (i + 1)]) -
          0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) +
        0.008 * azim_mcell V f u0 u1 i := by
    rw [hgA, hgB, hdA, hdB', hcwA, hcwB, ← haz]
    ring
  have h3 : (3.0 : ℝ) * 0.0057 = 3 * 0.0057 := by norm_num
  rw [h3]
  linarith [hbank, hEq, hc23]

theorem real_model_tew (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i ∧
        hl [u0, u1, f i] < 1.34 ∧ hl [u0, u1, f (i + 1)] < 1.34 →
      a_spine5 + b_spine5 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by
  intro i h
  obtain ⟨hno4, hltA, hltB⟩ := h
  have hc23 := real_model_cell23_008 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper
    hnc hcey hr i hno4
  obtain ⟨-, -, -, -, -, -, -, -, -, hcolA, hcolB, -, -, -, -, -, -, hd01, hd02,
    hd03, hd12, hd13, -, -, -, -, -, -, -, -, -, hazm, hy4⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hjA := JSP_BOUNDS u0 u1 (f i) hnl hcolA (le_of_lt hltA) hcey.1 hd02 hd12
  have hjB := JSP_BOUNDS u0 u1 (f (i + 1)) hnl hcolB (le_of_lt hltB) hcey.1 hd03 hd13
  obtain ⟨hj02, hj12⟩ := hjA
  obtain ⟨hj03, hj13⟩ := hjB
  obtain ⟨y4, hy4lo, hy4hi, hy4d, hy4dih, hy4rad2, hy4last⟩ := hy4
  have hy4ub : y4 ≤ Real.sqrt 8 := by
    rw [mi_sqrt8_eq]
    exact hy4hi
  have hbneg : b_spine5 ≤ 0 := by unfold b_spine5; norm_num
  have he1 : eta_y (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) ^ 2 ≤ 1.34 ^ 2 :=
    ETA_Y_LEMMA_ALT u0 u1 (f i) 1.34 hcolA (le_of_lt hltA)
  have he2 : eta_y (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1))) ^ 2
      ≤ 1.34 ^ 2 :=
    ETA_Y_LEMMA_ALT u0 u1 (f (i + 1)) 1.34 hcolB (le_of_lt hltB)
  have hbank := TEWNSCJ_MERGED (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
    y4 (dist u1 (f (i + 1))) (dist u1 (f i)) hnl hcey
    hd02 (le_of_lt hj02) hd03 (le_of_lt hj03) hy4lo hy4ub
    hy4rad2 hd13 (le_of_lt hj13) hd12 (le_of_lt hj12) he1 he2
  have hcwA := critical_weight1a V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey hr hno4 ⟨hj02, hj12⟩
  have hcwB := critical_weight1b V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey hr hno4 ⟨hj03, hj13⟩
  have hgA := mcell3_gammaX_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hgB := mcell3_gammaXb_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hdA := mcell3_dihX_dih_y V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hdB := mcell3_dihXb_dih_y V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hdB' : dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1) =
      dihY (dist u0 u1) (Real.sqrt 2) (dist u0 (f (i + 1))) (Real.sqrt 2)
        (dist u1 (f (i + 1))) (Real.sqrt 2) := by
    rw [hdB]
    exact p25w4_dihY_sym23 _ _ _ _ _ _
  have hEq :
      gamma3f (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) (Real.sqrt 2) lmfun
        + gamma3f (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1)))
            (Real.sqrt 2) lmfun
        + (dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
              y4 (dist u1 (f (i + 1))) (dist u1 (f i))
            - (dihY (dist u0 u1) (dist u0 (f i)) (Real.sqrt 2) (Real.sqrt 2)
                  (Real.sqrt 2) (dist u1 (f i))
              + dihY (dist u0 u1) (Real.sqrt 2) (dist u0 (f (i + 1)))
                  (Real.sqrt 2) (dist u1 (f (i + 1))) (Real.sqrt 2))) * 0.008
      = (gammaX V (ccCell V [u0, u1, f i]) lmfun *
            criticalWeight V (ccCell V [u0, u1, f i]) -
          0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1)) +
        (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
            criticalWeight V (ccCell V [u1, u0, f (i + 1)]) -
          0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) +
        0.008 * dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          y4 (dist u1 (f (i + 1))) (dist u1 (f i)) := by
    rw [hgA, hgB, hdA, hdB', hcwA, hcwB]
    ring
  have hdyle : dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      y4 (dist u1 (f (i + 1))) (dist u1 (f i)) ≤ azim_mcell V f u0 u1 i := by
    rw [hazm]
    exact hy4dih
  have hgap : (gammaX V (ccCell V [u0, u1, f i]) lmfun *
            criticalWeight V (ccCell V [u0, u1, f i]) -
          0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1)) +
        (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
            criticalWeight V (ccCell V [u1, u0, f (i + 1)]) -
          0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) +
        0.008 * dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          y4 (dist u1 (f (i + 1))) (dist u1 (f i))
      ≤ (gammaX V (ccCell V [u0, u1, f i]) lmfun *
            criticalWeight V (ccCell V [u0, u1, f i]) -
          0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1)) +
        (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
            criticalWeight V (ccCell V [u1, u0, f (i + 1)]) -
          0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) +
        0.008 * azim_mcell V f u0 u1 i := by
    linarith [hdyle]
  have hmul : b_spine5 * azim_mcell V f u0 u1 i ≤
      b_spine5 * dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        y4 (dist u1 (f (i + 1))) (dist u1 (f i)) :=
    mul_le_mul_of_nonpos_left hdyle hbneg
  linarith [hbank, hEq, hgap, hc23, hmul]

private theorem pk_card_eq (V : Set V3) (f : ℕ → V3) (u0 u1 : V3) (n : ℕ)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) :
    cc_card_v11 (cc_data_v8 V f u0 u1) = n := by
  rw [cc_card_data]
  exact hsize.2

private theorem pk_qu_geometric (V : Set V3) (f : ℕ → V3) (u0 u1 : V3) (i : ℕ) :
    cc_qu_v11 (cc_data_v8 V f u0 u1) i ↔
      cc_4 V u0 u1 f i ∧ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
        dist (f i) (f (i + 1)) < 2 * hminus := by
  rw [(cc_real_dat_def V f u0 u1).2.2.1]

private theorem pk_qx_geometric (V : Set V3) (f : ℕ → V3) (u0 u1 : V3) (i : ℕ) :
    cc_qx_v11 (cc_data_v8 V f u0 u1) i ↔
      cc_4 V u0 u1 f i ∧
        ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
          dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
          dist (f i) (f (i + 1)) < 2 * hminus) := by
  rw [(cc_real_dat_def V f u0 u1).1]

private theorem pk_qy_geometric (V : Set V3) (f : ℕ → V3) (u0 u1 : V3) (i : ℕ) :
    cc_qy_v11 (cc_data_v8 V f u0 u1) i ↔ ¬ cc_4 V u0 u1 f i := by
  rw [(cc_real_dat_def V f u0 u1).2.1]

private theorem pk_hassmall_geometric (V : Set V3) (f : ℕ → V3) (u0 u1 : V3)
    (i : ℕ) :
    cc_hassmall_v11 (cc_data_v8 V f u0 u1) i ↔
      (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus := by
  rw [(cc_real_dat_def V f u0 u1).2.2.2]

private theorem pk_three_eps : (3 : ℝ) * cc_eps = 3.0 * 0.0057 := by
  norm_num [cc_eps]

theorem cc_real_model_data (V : Set V3) (f : ℕ → V3) (w0 : V3) (n : ℕ) (u0 u1 : V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hox : ox3q1hP25) (hn : 1 < n) (hp : Packing V)
    (hs : saturated V) (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V)
    (h1 : u1 ∈ V) (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    cc_real_model_v11 (cc_data_v8 V f u0 u1) := by
  have hcard := pk_card_eq V f u0 u1 n hsize
  have hpd := real_periodic_data V u0 u1 f n hper
  have hquG := fun i hq => (pk_qu_geometric V f u0 u1 i).mp hq
  have hqxG := fun i hx => (pk_qx_geometric V f u0 u1 i).mp hx
  have hqyG := fun i hy => (pk_qy_geometric V f u0 u1 i).mp hy
  have hsmG := fun i hm => (pk_hassmall_geometric V f u0 u1 i).mp hm
  refine ⟨fun i => by rw [hcard]; exact hpd.1 i,
    fun i => by rw [hcard]; exact hpd.2.1 i,
    fun i => by rw [hcard]; exact hpd.2.2.2.2.1 i,
    fun i => by rw [hcard]; exact hpd.2.2.2.2.2 i,
    fun i => real_model_gckb V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i,
    fun i h4 => real_model_azim_c4 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i h4,
    by rw [hcard]; exact real_model_sum_azim V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h4n, i, hi4, hcrit, hq1, hq2, hq3⟩
    rw [hcard]
    exact real_model_ox3q1h_merge V u0 u1 w0 n f hnl hox hn hp hs hsize h0 h1 hper hnc hcey hr
      ⟨h4n, i, hi4, hcrit.1, hcrit.2,
        hq1.2.1, hq1.1.1, hq1.1.2.1, hq1.1.2.2, hq1.2.2,
        hq2.2.1, hq2.1.1, hq2.1.2.1, hq2.1.2.2, hq2.2.2,
        hq3.2.1, hq3.1.1, hq3.1.2.1, hq3.1.2.2, hq3.2.2⟩
  · intro i hq; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG i hq
    exact real_model_gamma_qu V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i h4 ⟨hp1, hp2, hp3, hp4⟩
  · rintro i ⟨hq, hse⟩; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG i hq
    exact real_model_fhbv2_sym V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨⟨h4, hp1, hp2, hp3, hp4⟩, hse⟩
  · rintro i ⟨hq, hse⟩; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG i hq
    exact real_model_fhbv2 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨⟨h4, hp1, hp2, hp3, hp4⟩, hse⟩
  · rintro i ⟨hq, hqy⟩; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG i hq
    exact real_model_quqy V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨⟨h4, hp1, hp2, hp3, hp4⟩, hqyG (i + 1) hqy⟩
  · rintro i ⟨hq, hqy⟩; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG (i + 1) hq
    exact real_model_quqy_sym V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨⟨h4, hp1, hp2, hp3, hp4⟩, hqyG i hqy⟩
  · exact real_model_ztg4 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr
  · intro i hq; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG i hq
    exact real_model_azim1 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i h4 ⟨hp1, hp2, hp3, hp4⟩
  · intro i hq; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG i hq
    exact real_model_gaz4 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i h4 ⟨hp1, hp2, hp3, hp4⟩
  · intro i hq; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG i hq
    exact real_model_gaz6 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i h4 ⟨hp1, hp2, hp3, hp4⟩
  · intro i hx; obtain ⟨h4, hn5⟩ := hqxG i hx
    exact real_model_gamma_qx V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i h4 hn5
  · rintro i ⟨hx, haz⟩
    exact real_model_g_qxd V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i (hqxG i hx) haz
  · rintro i ⟨hx, hsm, hqy⟩
    exact real_model_gamma10 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqxG i hx, hsmG i hsm, hqyG (i + 1) hqy⟩
  · rintro i ⟨hx, hsm, hqy⟩
    exact real_model_gamma11 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqxG (i + 1) hx, hsmG (i + 1) hsm, hqyG i hqy⟩
  · rintro i ⟨hx, hsm1, hsm2⟩
    exact real_model_gamma8 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqxG i hx, hsm1, hsm2⟩
  · rintro i ⟨hx, hsm1, hsm2⟩
    exact real_model_gamma8b V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqxG i hx, hsm1, hsm2⟩
  · rintro i ⟨hx, hsm⟩
    exact real_model_gaz9 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqxG i hx, hsmG i hsm⟩
  · rintro i ⟨hx, hsm, hsc⟩
    exact real_model_azim2 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqxG i hx, hsmG i hsm, hsc⟩
  · exact fun i hqy => real_model_cell23 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i (hqyG i hqy)
  · exact fun i hqy => real_model_3a V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i (hqyG i hqy)
  · exact fun i hqy => real_model_3b V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i (hqyG i hqy)
  · exact fun i hqy => real_model_gr V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i (hqyG i hqy)
  · rintro i ⟨hqy, hse1, hse2, haz⟩
    exact real_model_pema V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqyG i hqy, hse1, hse2, haz⟩
  · rintro i ⟨hqy, hse1, hse2, haz⟩
    exact real_model_pemb V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqyG i hqy, hse1, hse2, haz⟩
  · rintro i ⟨hqy, hse1, hse2⟩
    exact real_model_tew V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqyG i hqy, hse1, hse2⟩
  · rintro i ⟨hqy, hse1, hse2, haz1, haz2⟩
    rw [pk_three_eps]
    exact real_model_txq V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqyG i hqy, hse1, hse2, haz1, haz2⟩

theorem CELL_CLUSTER_ESTIMATE_PROPS (V : Set V3) (hp : Packing V) (hs : saturated V)
    (hcc : ¬ cellClusterInequality V) (hnl : pack_nonlinear_non_ox3q1h)
    (hox : ox3q1hP25) :
    ∃ u0 u1 n f, 1 < n ∧
      ∑ i ∈ Finset.Icc 0 (n - 1), gg_mcell V f u0 u1 i < 0 ∧
      n = cc_card_v11 (cc_data_v8 V f u0 u1) ∧
      cc_bool_model_v11 (cc_data_v8 V f u0 u1) ∧
      cc_bool_prep_v11 (cc_data_v8 V f u0 u1) ∧
      cc_real_model_v11 (cc_data_v8 V f u0 u1) := by
  obtain ⟨u0, u1, n, w0, f, hn, hsize, hu0ne, hlo, hhi, hnc, hr, h0, h1, hper,
    hleaf, hcey, hneg, -, -, hbm, hbp⟩ := LEAF_RANK_PROPS V hp hs hcc hnl
  refine ⟨u0, u1, n, f, hn, hneg, ?_, hbm, hbp, ?_⟩
  ·
    rw [cc_card_data]
    exact hsize.2.symm
  · exact cc_real_model_data V f w0 n u0 u1 hnl hox hn hp hs hsize h0 h1 hper
      hnc hcey hr

theorem OXLZLEZ (V : Set V3) (hnl : pack_nonlinear_non_ox3q1h) (hox : ox3q1hP25)
    (hp : Packing V) (hs : saturated V) : cellClusterInequality V := by
  by_contra hcc
  obtain ⟨u0, u1, n, f, hn, hneg, hcard, hbm, hprep, hr⟩ :=
    CELL_CLUSTER_ESTIMATE_PROPS V hp hs hcc hnl hox
  have hsum : ∑ i ∈ Finset.Icc 0 (cc_card_v11 (cc_data_v8 V f u0 u1) - 1),
      cc_gg_v11 (cc_data_v8 V f u0 u1) i < 0 := by
    rw [← hcard, (cc_real_data V f u0 u1).2.1]
    exact hneg
  exact GRHIDFA_concl _ hbm hprep hr hsum

end Kepler.Text
