/-
Kepler.Text.TaylorSecond.NLI6.Taum161.StmtBridge — lane `taum-kit-b-goref-w1` (2026-12-10).

LP #109 (`1611600345x`): `taum > (0.10-0.0011)+0.115(y3-2)+0.135(y2-2) ∨ y2<y3`.
Chain: y5->2, y6->2 monotone pins (num1 certificates + `Delta.deltaY_161` for the
frame delta positivity), then the 4D halfatn tree `hleaf` on
xf = ![y1^2,y2^2,y3^2,y4^2,4,4] and `taumComboTarget_eq_add`.

Trust: standard three only; zero new axioms.
-/
import Kepler.Text.TaylorSecond.NLI6.Taum161.Root
import Kepler.Text.TaylorSecond.NLI6.Taum161.Delta
import Kepler.Text.TaylorSecond.NLI6.Taum161.Delta34
import Kepler.Text.TaylorSecond.NLI6.Taum161.Num1Y5.NRoot
import Kepler.Text.TaylorSecond.NLI6.Taum161.Num1Y6.NRoot
import Kepler.Nli.Kc.TaumMonoBridge
import Kepler.Assembly.LpIneqProps

namespace Kepler.Text.TaylorSecond.NLI6.Taum161

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6 (Box6 PosTree6)
open Kepler.Text.TaylorSecond.NLI6.Taum161.Num1Y5 (num1cert_161_y5)
open Kepler.Text.TaylorSecond.NLI6.Taum161.Num1Y6 (num1cert_161_y6)
open Kepler.Text.TaylorSecond.NLI6.Taum161.Delta (deltaY_161)

set_option autoImplicit false

theorem sq_bounds {u lo hi : ℝ} (h1 : lo ≤ u) (h2 : u ≤ hi) (hl : 0 ≤ lo) (hh : 0 ≤ hi) :
    lo * lo ≤ u * u ∧ u * u ≤ hi * hi := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show (0:ℝ) ≤ u + lo by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show (0:ℝ) ≤ hi + u by linarith)]

theorem derivY5_frame (A B C Y4 E c : ℝ)
    (hA : (2:ℝ) ≤ A ∧ A ≤ ((63:ℝ)/25)) (hB : (2:ℝ) ≤ B ∧ B ≤ ((63:ℝ)/25))
    (hC : (2:ℝ) ≤ C ∧ C ≤ ((63:ℝ)/25)) (hY4 : ((63:ℝ)/25) ≤ Y4 ∧ Y4 ≤ (3.01:ℝ))
    (hE : (2:ℝ) ≤ E ∧ E ≤ ((63:ℝ)/25)) (hc : (2:ℝ) ≤ c ∧ c ≤ ((63:ℝ)/25)) :
    DifferentiableAt ℝ (fun t => taum A B C t E Y4 + (0 : ℝ) * dihY A B C t E Y4) c ∧
    0 < deriv (fun t => taum A B C t E Y4 + (0 : ℝ) * dihY A B C t E Y4) c := by
  have hA1 : (0:ℝ) < A := by linarith [hA.1]
  have hB1 : (0:ℝ) < B := by linarith [hB.1]
  have hC1 : (0:ℝ) < C := by linarith [hC.1]
  have hc1 : (0:ℝ) < c := by linarith [hc.1]
  have hA2 : (2:ℝ) ≤ A ∧ A ≤ (2.52:ℝ) := ⟨hA.1, by linarith [hA.2]⟩
  have hB2 : (2:ℝ) ≤ B ∧ B ≤ (2.52:ℝ) := ⟨hB.1, by linarith [hB.2]⟩
  have hC2 : (2:ℝ) ≤ C ∧ C ≤ (2.52:ℝ) := ⟨hC.1, by linarith [hC.2]⟩
  have hc2 : (2:ℝ) ≤ c ∧ c ≤ (2.52:ℝ) := ⟨hc.1, by linarith [hc.2]⟩
  have hE2 : (2:ℝ) ≤ E ∧ E ≤ (2.52:ℝ) := ⟨hE.1, by linarith [hE.2]⟩
  have hY4b : ((63:ℝ)/25) ≤ Y4 ∧ Y4 ≤ ((301:ℝ)/100) := ⟨hY4.1, by linarith [hY4.2]⟩
  have hY4c : ((63:ℝ)/25) ≤ Y4 ∧ Y4 ≤ (3.01:ℝ) := ⟨hY4.1, by linarith [hY4.2]⟩
  have hnum := num1cert_161_y5 A B C c E Y4 hA2 hB2 hC2 hc2 hE2 hY4c
  have hd : (0:ℝ) < deltaY A B C c E Y4 := deltaY_161 A B C c E Y4 hA hB hC hc hE hY4b
  have hu4 : (0:ℝ) < upsX (B * B) (C * C) (c * c) :=
    Kepler.Nli.Kc.upsX_pos_box B C c hB.1 (by linarith [hB.2]) hC.1 (by linarith [hC.2]) hc.1 (by linarith [hc.2])
  refine ⟨?_, ?_⟩
  · exact (Kepler.Nli.Kc.taumCombo_hasDerivAt_y4 (0 : ℝ) A B C c E Y4
      hA1 hB1 hC1 hc1 hd hu4).differentiableAt
  · exact Kepler.Nli.Kc.taumCombo_deriv_pos_y4 (0 : ℝ) A B C c E Y4
      hA1 hB1 hC1 hc1 hd hu4 hnum

theorem derivY6_frame (A B C Y4 E c : ℝ)
    (hA : (2:ℝ) ≤ A ∧ A ≤ ((63:ℝ)/25)) (hB : (2:ℝ) ≤ B ∧ B ≤ ((63:ℝ)/25))
    (hC : (2:ℝ) ≤ C ∧ C ≤ ((63:ℝ)/25)) (hY4 : ((63:ℝ)/25) ≤ Y4 ∧ Y4 ≤ (3.01:ℝ))
    (hE : (2:ℝ) ≤ E ∧ E ≤ ((63:ℝ)/25)) (hc : (2:ℝ) ≤ c ∧ c ≤ ((63:ℝ)/25)) :
    DifferentiableAt ℝ (fun t => taum A B C t Y4 E + (0 : ℝ) * dihY A B C t Y4 E) c ∧
    0 < deriv (fun t => taum A B C t Y4 E + (0 : ℝ) * dihY A B C t Y4 E) c := by
  have hA1 : (0:ℝ) < A := by linarith [hA.1]
  have hB1 : (0:ℝ) < B := by linarith [hB.1]
  have hC1 : (0:ℝ) < C := by linarith [hC.1]
  have hc1 : (0:ℝ) < c := by linarith [hc.1]
  have hA2 : (2:ℝ) ≤ A ∧ A ≤ (2.52:ℝ) := ⟨hA.1, by linarith [hA.2]⟩
  have hB2 : (2:ℝ) ≤ B ∧ B ≤ (2.52:ℝ) := ⟨hB.1, by linarith [hB.2]⟩
  have hC2 : (2:ℝ) ≤ C ∧ C ≤ (2.52:ℝ) := ⟨hC.1, by linarith [hC.2]⟩
  have hc2 : (2:ℝ) ≤ c ∧ c ≤ (2.52:ℝ) := ⟨hc.1, by linarith [hc.2]⟩
  have hE2 : (2:ℝ) ≤ E ∧ E ≤ (2.52:ℝ) := ⟨hE.1, by linarith [hE.2]⟩
  have hY4b : ((63:ℝ)/25) ≤ Y4 ∧ Y4 ≤ ((301:ℝ)/100) := ⟨hY4.1, by linarith [hY4.2]⟩
  have hY4c : ((63:ℝ)/25) ≤ Y4 ∧ Y4 ≤ (3.01:ℝ) := ⟨hY4.1, by linarith [hY4.2]⟩
  have hnum := num1cert_161_y6 A B C c Y4 E hA2 hB2 hC2 hc2 hY4c hE2
  have hd : (0:ℝ) < deltaY A B C c Y4 E := by
    have hsym : deltaY A B C c Y4 E = deltaY C A B E c Y4 := by
      rw [Kepler.Text.TaylorSecond.NLI6.LP542Res.deltaY_eq,
          Kepler.Text.TaylorSecond.NLI6.LP542Res.deltaY_eq]
      exact Kepler.Text.TaylorSecond.NLI6.LP542Res.deltaX_cyc
        (C ^ 2) (A ^ 2) (B ^ 2) (E ^ 2) (c ^ 2) (Y4 ^ 2)
    rw [hsym]
    exact deltaY_161 C A B E c Y4 hC hA hB hE hc hY4b
  have hu4 : (0:ℝ) < upsX (B * B) (C * C) (c * c) :=
    Kepler.Nli.Kc.upsX_pos_box B C c hB.1 (by linarith [hB.2]) hC.1 (by linarith [hC.2]) hc.1 (by linarith [hc.2])
  refine ⟨?_, ?_⟩
  · exact (Kepler.Nli.Kc.taumCombo_hasDerivAt_y4 (0 : ℝ) A B C c Y4 E
      hA1 hB1 hC1 hc1 hd hu4).differentiableAt
  · exact Kepler.Nli.Kc.taumCombo_deriv_pos_y4 (0 : ℝ) A B C c Y4 E
      hA1 hB1 hC1 hc1 hd hu4 hnum

set_option maxHeartbeats 4000000 in
theorem lp161_proved :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      ((2 : ℝ) ≤ y1 ∧ y1 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y2 ∧ y2 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y3 ∧ y3 ≤ ((2 : ℝ) * h0)) →
      ((2.52 : ℝ) ≤ y4 ∧ y4 ≤ (3.01 : ℝ)) →
      ((2 : ℝ) ≤ y5 ∧ y5 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y6 ∧ y6 ≤ ((2 : ℝ) * h0)) →
      (((taum y1 y2 y3 y4 y5 y6) > ((((0.10 : ℝ) - (0.0011 : ℝ)) + ((0.115 : ℝ) * (y3 - (2 : ℝ)))) + ((0.135 : ℝ) * (y2 - (2 : ℝ))))) ∨ (y2 < y3)) := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h2h0 : ((2 : ℝ) * h0) = ((63 : ℝ) / 25) := by unfold h0; norm_num
  have hP : ∀ (u : ℝ), (2:ℝ) ≤ u ∧ u ≤ ((2:ℝ) * h0) → (2:ℝ) ≤ u ∧ u ≤ ((63:ℝ)/25) :=
    fun u hu => ⟨hu.1, by have h := hu.2; rw [h2h0] at h; exact h⟩
  have hQ : ∀ (u : ℝ), (2.52:ℝ) ≤ u ∧ u ≤ (3.01:ℝ) → ((63:ℝ)/25) ≤ u ∧ u ≤ (3.01:ℝ) := fun u hu => ⟨by linarith [hu.1], hu.2⟩
  have hy1 : (0:ℝ) < y1 := by linarith [h1.1]
  have hy2 : (0:ℝ) < y2 := by linarith [h2.1]
  have hy3 : (0:ℝ) < y3 := by linarith [h3.1]
  have hy4 : (0:ℝ) < y4 := by linarith [h4.1]
  have hs1 : Real.sqrt (y1 ^ 2) = y1 := Real.sqrt_sq (le_of_lt hy1)
  have hs2 : Real.sqrt (y2 ^ 2) = y2 := Real.sqrt_sq (le_of_lt hy2)
  have hs3 : Real.sqrt (y3 ^ 2) = y3 := Real.sqrt_sq (le_of_lt hy3)
  have hs4 : Real.sqrt (y4 ^ 2) = y4 := Real.sqrt_sq (le_of_lt hy4)
  have hm0 : (4:ℝ) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ ((3969 : ℝ) / 625) := by
    constructor <;> nlinarith [h1.1, h1.2, h2h0]
  have hm1 : (4:ℝ) ≤ y2 ^ 2 ∧ y2 ^ 2 ≤ ((3969 : ℝ) / 625) := by
    constructor <;> nlinarith [h2.1, h2.2, h2h0]
  have hm2 : (4:ℝ) ≤ y3 ^ 2 ∧ y3 ^ 2 ≤ ((3969 : ℝ) / 625) := by
    constructor <;> nlinarith [h3.1, h3.2, h2h0]
  have hm3 : ((3969 : ℝ) / 625) ≤ y4 ^ 2 ∧ y4 ^ 2 ≤ ((90601 : ℝ) / 10000) := by
    constructor <;> nlinarith [h4.1, h4.2]
  -- pin y5 -> 2
  have hstep1 : taum y1 y2 y3 y4 2 y6 ≤ taum y1 y2 y3 y4 y5 y6 := by
    by_cases h52 : y5 = 2
    · subst h52; exact le_refl _
    · have h25 : (2:ℝ) < y5 := lt_of_le_of_ne h5.1 (Ne.symm h52)
      have hrot : ∀ t : ℝ, taum y1 y2 y3 y4 t y6 = taum y2 y3 y1 t y6 y4 := fun t =>
        Kepler.Nli.Kc.taum_rot y1 y2 y3 y4 t y6
      have hcont : ContinuousOn (fun t => taum y2 y3 y1 t y6 y4
          + (0 : ℝ) * dihY y2 y3 y1 t y6 y4) (Set.Icc 2 y5) := by
        have hdiff : DifferentiableOn ℝ (fun t => taum y2 y3 y1 t y6 y4
            + (0 : ℝ) * dihY y2 y3 y1 t y6 y4) (Set.Icc 2 y5) := by
          intro c hc
          obtain ⟨hc1, hc2⟩ := hc
          exact (derivY5_frame y2 y3 y1 y4 y6 c (hP y2 h2) (hP y3 h3) (hP y1 h1) (hQ y4 h4) (hP y6 h6)
            ⟨hc1, by linarith [hc2, h5.2, h2h0]⟩).1.differentiableWithinAt
        exact hdiff.continuousOn
      have hdiffI : DifferentiableOn ℝ (fun t => taum y2 y3 y1 t y6 y4
          + (0 : ℝ) * dihY y2 y3 y1 t y6 y4) (Set.Ioo 2 y5) := by
        intro c hc
        obtain ⟨hc1, hc2⟩ := hc
        exact (derivY5_frame y2 y3 y1 y4 y6 c (hP y2 h2) (hP y3 h3) (hP y1 h1) (hQ y4 h4) (hP y6 h6)
          ⟨le_of_lt hc1, by linarith [le_of_lt hc2, h5.2, h2h0]⟩).1.differentiableWithinAt
      have hF := Kepler.Nli.Kc.mono_lt_of_deriv_pos (p := 2) (q := y5) h25 hcont hdiffI
        (fun c hc => by
          obtain ⟨hc1, hc2⟩ := hc
          exact (derivY5_frame y2 y3 y1 y4 y6 c (hP y2 h2) (hP y3 h3) (hP y1 h1) (hQ y4 h4) (hP y6 h6)
            ⟨le_of_lt hc1, by linarith [le_of_lt hc2, h5.2, h2h0]⟩).2)
      calc taum y1 y2 y3 y4 2 y6 = taum y2 y3 y1 2 y6 y4 := hrot 2
        _ ≤ taum y2 y3 y1 y5 y6 y4 := le_of_lt (by simpa only [zero_mul, add_zero] using hF)
        _ = taum y1 y2 y3 y4 y5 y6 := (hrot y5).symm
  -- pin y6 -> 2 (at y5 = 2)
  have hstep2 : taum y1 y2 y3 y4 2 2 ≤ taum y1 y2 y3 y4 2 y6 := by
    by_cases h62 : y6 = 2
    · subst h62; exact le_refl _
    · have h26 : (2:ℝ) < y6 := lt_of_le_of_ne h6.1 (Ne.symm h62)
      have hrot : ∀ s : ℝ, taum y1 y2 y3 y4 2 s = taum y3 y1 y2 s y4 2 := fun s =>
        Kepler.Nli.Kc.taum_rot2 y1 y2 y3 y4 2 s
      have hcont : ContinuousOn (fun s => taum y3 y1 y2 s y4 2
          + (0 : ℝ) * dihY y3 y1 y2 s y4 2) (Set.Icc 2 y6) := by
        have hdiff : DifferentiableOn ℝ (fun s => taum y3 y1 y2 s y4 2
            + (0 : ℝ) * dihY y3 y1 y2 s y4 2) (Set.Icc 2 y6) := by
          intro c hc
          obtain ⟨hc1, hc2⟩ := hc
          exact (derivY6_frame y3 y1 y2 y4 2 c (hP y3 h3) (hP y1 h1) (hP y2 h2) (hQ y4 h4) ⟨by norm_num, by norm_num⟩
            ⟨hc1, by linarith [hc2, h6.2, h2h0]⟩).1.differentiableWithinAt
        exact hdiff.continuousOn
      have hdiffI : DifferentiableOn ℝ (fun s => taum y3 y1 y2 s y4 2
          + (0 : ℝ) * dihY y3 y1 y2 s y4 2) (Set.Ioo 2 y6) := by
        intro c hc
        obtain ⟨hc1, hc2⟩ := hc
        exact (derivY6_frame y3 y1 y2 y4 2 c (hP y3 h3) (hP y1 h1) (hP y2 h2) (hQ y4 h4) ⟨by norm_num, by norm_num⟩
          ⟨le_of_lt hc1, by linarith [le_of_lt hc2, h6.2, h2h0]⟩).1.differentiableWithinAt
      have hF := Kepler.Nli.Kc.mono_lt_of_deriv_pos (p := 2) (q := y6) h26 hcont hdiffI
        (fun c hc => by
          obtain ⟨hc1, hc2⟩ := hc
          exact (derivY6_frame y3 y1 y2 y4 2 c (hP y3 h3) (hP y1 h1) (hP y2 h2) (hQ y4 h4) ⟨by norm_num, by norm_num⟩
            ⟨le_of_lt hc1, by linarith [le_of_lt hc2, h6.2, h2h0]⟩).2)
      calc taum y1 y2 y3 y4 2 2 = taum y3 y1 y2 2 y4 2 := hrot 2
        _ ≤ taum y3 y1 y2 y6 y4 2 := le_of_lt (by simpa only [zero_mul, add_zero] using hF)
        _ = taum y1 y2 y3 y4 2 y6 := (hrot y6).symm
  have hchain : taum y1 y2 y3 y4 2 2 ≤ taum y1 y2 y3 y4 y5 y6 := le_trans hstep2 hstep1
  -- the pinned point
  set xf : Fin 6 → ℝ := ![y1 ^ 2, y2 ^ 2, y3 ^ 2, y4 ^ 2, (2:ℝ)^2, (2:ℝ)^2] with hxf
  have hmemf : rootBox.mem xf := by
    intro i
    fin_cases i
    · simp only [rootBox, hxf, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, QR.toQ]
      norm_num
      exact hm0
    · simp only [rootBox, hxf, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, QR.toQ]
      norm_num
      exact hm1
    · simp only [rootBox, hxf, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, QR.toQ]
      norm_num
      exact hm2
    · simp only [rootBox, hxf, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, QR.toQ]
      norm_num
      exact hm3
    · simp only [rootBox, hxf, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, QR.toQ]
      norm_num
    · simp only [rootBox, hxf, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, QR.toQ]
      norm_num
  rcases hleaf xf hmemf with ⟨htgt, hdX⟩ | hx12
  · -- targetFun > 0  (and deltaX > 0)
    left
    have hd' : (0:ℝ) < deltaX (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) ((2:ℝ)^2) ((2:ℝ)^2) := by
      simpa only [hxf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hdX
    have hface : targetFun xf = taum y1 y2 y3 y4 2 2 + (-989 : ℝ)/10000
        + (-115 : ℝ)/1000 * (y3 - 2) + (-135 : ℝ)/1000 * (y2 - 2) := by
      unfold targetFun
      rw [Kepler.Nli.Kc.taumComboTarget_eq_add ((0:ℝ)/1) ((-989 : ℝ)/10000) ((0:ℝ)/1)
        y1 y2 y3 y4 2 2 hy1 hy2 hy3 hd']
      simp only [hxf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hs1, hs2, hs3, hs4]
      norm_num
    rw [hface] at htgt
    linarith [hchain, htgt]
  · right
    have hx12' : xf 1 < xf 2 := hx12
    simp only [hxf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx12'
    nlinarith [hx12', hy2, hy3]

#print axioms derivY5_frame
#print axioms derivY6_frame
#print axioms lp161_proved

end Kepler.Text.TaylorSecond.NLI6.Taum161
