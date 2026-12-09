/-
Kepler.Text.TaylorSecond.NLI6.Taum260.StmtBridge — lane `taum-kit-b-goref-w1` (2026-12-10).

LP #108 (`2608321088x`): `(taum + 0.10 - 0.0011 + 0.115(y3-2) + 0.135(y2-2)
+ 0.7573*dihY - 1.433) > 0 ∨ dihY > 1.621 ∨ y2 < y3`.
Chain: y4 -> 2.52 monotone pin (num1 certificate + `deltaY_eq`/`Delta.deltaX_161`
for the frame delta positivity + extended `upsX_pos_box`), then the 5D halfatn
tree `hleaf` on xf = ![y1^2,y2^2,y3^2,2.52^2,y5^2,y6^2] and
`taumComboTarget_eq_add`.

Trust: standard three only; zero new axioms.
-/
import Kepler.Text.TaylorSecond.NLI6.Taum260.Root
import Kepler.Text.TaylorSecond.NLI6.Taum161.Delta
import Kepler.Text.TaylorSecond.NLI6.Taum260.Num1Y4.NRoot
import Kepler.Nli.Kc.TaumMonoBridge
import Kepler.Assembly.LpIneqProps

namespace Kepler.Text.TaylorSecond.NLI6.Taum260

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6 (Box6 PosTree6)
open Kepler.Text.TaylorSecond.NLI6.Taum260.Num1Y4 (num1cert_260_y4)

set_option autoImplicit false

/-- `upsX (a²) (b²) (c²) > 0` for `a,b ∈ [2,2.52]`, `c ∈ [2,3.01]` (extended range). -/
theorem upsX_pos_box_ext (a b c : ℝ) (ha : 2 ≤ a) (ha' : a ≤ 2.52)
    (hb : 2 ≤ b) (hb' : b ≤ 2.52) (hc : 2 ≤ c) (hc' : c ≤ 3.01) :
    0 < upsX (a * a) (b * b) (c * c) := by
  unfold upsX
  have hA1 : (4:ℝ) ≤ a * a ∧ a * a ≤ (2.52 * 2.52 : ℝ) := ⟨by nlinarith, by nlinarith⟩
  have hB1 : (4:ℝ) ≤ b * b ∧ b * b ≤ (2.52 * 2.52 : ℝ) := ⟨by nlinarith, by nlinarith⟩
  have hC1 : (4:ℝ) ≤ c * c ∧ c * c ≤ ((90601:ℝ)/10000) := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hA1l, hA2⟩ := hA1
  obtain ⟨hB1l, hB2⟩ := hB1
  obtain ⟨hC1l, hC2⟩ := hC1
  have hex : -(a * a * (a * a)) - b * b * (b * b) - c * c * (c * c)
      + 2 * (a * a) * (c * c) + 2 * (a * a) * (b * b) + 2 * (b * b) * (c * c)
      = (c * c) * (2 * (a * a) + 2 * (b * b) - (c * c)) - (a * a - b * b) ^ 2 := by
    ring
  have hAB : (a * a - b * b) ^ 2 ≤ (2.3504 : ℝ) ^ 2 := by nlinarith [hA1l, hA2, hB1l, hB2]
  have hS : (0:ℝ) < 2 * (a * a) + 2 * (b * b) - (c * c) := by linarith
  have hPle : (4:ℝ) * (2 * (a * a) + 2 * (b * b) - (c * c))
      ≤ (c * c) * (2 * (a * a) + 2 * (b * b) - (c * c)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  rw [hex]
  linarith

theorem sq_bounds {u lo hi : ℝ} (h1 : lo ≤ u) (h2 : u ≤ hi) (hl : 0 ≤ lo) (hh : 0 ≤ hi) :
    lo * lo ≤ u * u ∧ u * u ≤ hi * hi := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show (0:ℝ) ≤ u + lo by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show (0:ℝ) ≤ hi + u by linarith)]

theorem deltaY_ext (A B C c E Y4 : ℝ)
    (hA : (2:ℝ) ≤ A ∧ A ≤ ((63:ℝ)/25)) (hB : (2:ℝ) ≤ B ∧ B ≤ ((63:ℝ)/25))
    (hC : (2:ℝ) ≤ C ∧ C ≤ ((63:ℝ)/25)) (hc : ((63:ℝ)/25) ≤ c ∧ c ≤ (3.01:ℝ))
    (hE : (2:ℝ) ≤ E ∧ E ≤ ((63:ℝ)/25)) (hY4 : (2:ℝ) ≤ Y4 ∧ Y4 ≤ ((63:ℝ)/25)) :
    (0:ℝ) < deltaY A B C c E Y4 := by
  rw [Kepler.Text.TaylorSecond.NLI6.LP542Res.deltaY_eq]
  have b0 : (4:ℝ) ≤ A ^ 2 := by nlinarith [sq_nonneg (A - 2), hA.1]
  have b1 : A ^ 2 ≤ ((3969:ℝ)/625) := by
    have h := (sq_bounds hA.1 hA.2 (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ (63:ℝ)/25)).2
    nlinarith [h]
  have b2 : (4:ℝ) ≤ B ^ 2 := by nlinarith [sq_nonneg (B - 2), hB.1]
  have b3 : B ^ 2 ≤ ((3969:ℝ)/625) := by
    have h := (sq_bounds hB.1 hB.2 (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ (63:ℝ)/25)).2
    nlinarith [h]
  have b4 : (4:ℝ) ≤ C ^ 2 := by nlinarith [sq_nonneg (C - 2), hC.1]
  have b5 : C ^ 2 ≤ ((3969:ℝ)/625) := by
    have h := (sq_bounds hC.1 hC.2 (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ (63:ℝ)/25)).2
    nlinarith [h]
  have b6 : ((3969:ℝ)/625) ≤ c ^ 2 := by nlinarith [sq_nonneg (c - (63:ℝ)/25), hc.1]
  have b7 : c ^ 2 ≤ ((90601:ℝ)/10000) := by
    have h := (sq_bounds hc.1 hc.2 (by norm_num : (0:ℝ) ≤ (63:ℝ)/25) (by norm_num : (0:ℝ) ≤ 3.01)).2
    nlinarith [h]
  have b8 : (4:ℝ) ≤ E ^ 2 := by nlinarith [sq_nonneg (E - 2), hE.1]
  have b9 : E ^ 2 ≤ ((3969:ℝ)/625) := by
    have h := (sq_bounds hE.1 hE.2 (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ (63:ℝ)/25)).2
    nlinarith [h]
  have b10 : (4:ℝ) ≤ Y4 ^ 2 := by nlinarith [sq_nonneg (Y4 - 2), hY4.1]
  have b11 : Y4 ^ 2 ≤ ((3969:ℝ)/625) := by
    have h := (sq_bounds hY4.1 hY4.2 (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ (63:ℝ)/25)).2
    nlinarith [h]
  have h := Kepler.Text.TaylorSecond.NLI6.Taum161.Delta.deltaX_161
    (A ^ 2) (B ^ 2) (C ^ 2) (c ^ 2) (E ^ 2) (Y4 ^ 2) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  linarith [h]

theorem derivY4_frame (A B C c E Y4 : ℝ)
    (hA : (2:ℝ) ≤ A ∧ A ≤ ((63:ℝ)/25)) (hB : (2:ℝ) ≤ B ∧ B ≤ ((63:ℝ)/25))
    (hC : (2:ℝ) ≤ C ∧ C ≤ ((63:ℝ)/25)) (hc : ((63:ℝ)/25) ≤ c ∧ c ≤ (3.01:ℝ))
    (hE : (2:ℝ) ≤ E ∧ E ≤ ((63:ℝ)/25)) (hY4 : (2:ℝ) ≤ Y4 ∧ Y4 ≤ ((63:ℝ)/25)) :
    DifferentiableAt ℝ (fun t => taum A B C t E Y4 + ((7573:ℝ)/10000) * dihY A B C t E Y4) c ∧
    0 < deriv (fun t => taum A B C t E Y4 + ((7573:ℝ)/10000) * dihY A B C t E Y4) c := by
  have hA1 : (0:ℝ) < A := by linarith [hA.1]
  have hB1 : (0:ℝ) < B := by linarith [hB.1]
  have hC1 : (0:ℝ) < C := by linarith [hC.1]
  have hc1 : (0:ℝ) < c := by linarith [hc.1]
  have hA2 : (2:ℝ) ≤ A ∧ A ≤ (2.52:ℝ) := ⟨hA.1, by linarith [hA.2]⟩
  have hB2 : (2:ℝ) ≤ B ∧ B ≤ (2.52:ℝ) := ⟨hB.1, by linarith [hB.2]⟩
  have hC2 : (2:ℝ) ≤ C ∧ C ≤ (2.52:ℝ) := ⟨hC.1, by linarith [hC.2]⟩
  have hE2 : (2:ℝ) ≤ E ∧ E ≤ (2.52:ℝ) := ⟨hE.1, by linarith [hE.2]⟩
  have hY42 : (2:ℝ) ≤ Y4 ∧ Y4 ≤ (2.52:ℝ) := ⟨hY4.1, by linarith [hY4.2]⟩
  have hnum := num1cert_260_y4 A B C c E Y4 hA2 hB2 hC2 hc hE2 hY42
  have hd : (0:ℝ) < deltaY A B C c E Y4 := deltaY_ext A B C c E Y4 hA hB hC hc hE hY4
  have hu4 : (0:ℝ) < upsX (B * B) (C * C) (c * c) :=
    upsX_pos_box_ext B C c hB.1 (by linarith [hB.2]) hC.1 (by linarith [hC.2])
      (by linarith [hc.1]) (by linarith [hc.2])
  refine ⟨?_, ?_⟩
  · exact (Kepler.Nli.Kc.taumCombo_hasDerivAt_y4 ((7573:ℝ)/10000) A B C c E Y4
      hA1 hB1 hC1 hc1 hd hu4).differentiableAt
  · exact Kepler.Nli.Kc.taumCombo_deriv_pos_y4 ((7573:ℝ)/10000) A B C c E Y4
      hA1 hB1 hC1 hc1 hd hu4 hnum

set_option maxHeartbeats 4000000 in
theorem lp260_proved :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      ((2 : ℝ) ≤ y1 ∧ y1 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y2 ∧ y2 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y3 ∧ y3 ≤ ((2 : ℝ) * h0)) →
      ((2.52 : ℝ) ≤ y4 ∧ y4 ≤ (3.01 : ℝ)) →
      ((2 : ℝ) ≤ y5 ∧ y5 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y6 ∧ y6 ≤ ((2 : ℝ) * h0)) →
(((((((((taum y1 y2 y3 y4 y5 y6) + (0.10 : ℝ)) - (0.0011 : ℝ)) + ((0.115 : ℝ) * (y3 - (2 : ℝ)))) + ((0.135 : ℝ) * (y2 - (2 : ℝ)))) + ((0.7573 : ℝ) * (dihY y1 y2 y3 y4 y5 y6))) - (1.433 : ℝ)) > (0 : ℝ)) ∨ (((dihY y1 y2 y3 y4 y5 y6) > (1.621 : ℝ)) ∨ (y2 < y3))) := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h2h0 : ((2 : ℝ) * h0) = ((63 : ℝ) / 25) := by unfold h0; norm_num
  have hP : ∀ (u : ℝ), (2:ℝ) ≤ u ∧ u ≤ ((2:ℝ) * h0) → (2:ℝ) ≤ u ∧ u ≤ ((63:ℝ)/25) :=
    fun u hu => ⟨hu.1, by have h := hu.2; rw [h2h0] at h; exact h⟩
  have hQ : ∀ (u : ℝ), (2.52:ℝ) ≤ u ∧ u ≤ (3.01:ℝ) → ((63:ℝ)/25) ≤ u ∧ u ≤ (3.01:ℝ) :=
    fun u hu => ⟨by linarith [hu.1], hu.2⟩
  have hy1 : (0:ℝ) < y1 := by linarith [h1.1]
  have hy2 : (0:ℝ) < y2 := by linarith [h2.1]
  have hy3 : (0:ℝ) < y3 := by linarith [h3.1]
  have hs1 : Real.sqrt (y1 ^ 2) = y1 := Real.sqrt_sq (le_of_lt hy1)
  have hs2 : Real.sqrt (y2 ^ 2) = y2 := Real.sqrt_sq (le_of_lt hy2)
  have hs3 : Real.sqrt (y3 ^ 2) = y3 := Real.sqrt_sq (le_of_lt hy3)
  have hs5 : Real.sqrt (y5 ^ 2) = y5 := Real.sqrt_sq (by linarith [h5.1])
  have hs6 : Real.sqrt (y6 ^ 2) = y6 := Real.sqrt_sq (by linarith [h6.1])
  have hm0 : (4:ℝ) ≤ y1 ^ 2 ∧ y1 ^ 2 ≤ ((3969 : ℝ) / 625) := by
    constructor <;> nlinarith [h1.1, h1.2, h2h0]
  have hm1 : (4:ℝ) ≤ y2 ^ 2 ∧ y2 ^ 2 ≤ ((3969 : ℝ) / 625) := by
    constructor <;> nlinarith [h2.1, h2.2, h2h0]
  have hm2 : (4:ℝ) ≤ y3 ^ 2 ∧ y3 ^ 2 ≤ ((3969 : ℝ) / 625) := by
    constructor <;> nlinarith [h3.1, h3.2, h2h0]
  have hm4 : (4:ℝ) ≤ y5 ^ 2 ∧ y5 ^ 2 ≤ ((3969 : ℝ) / 625) := by
    constructor <;> nlinarith [h5.1, h5.2, h2h0]
  have hm5 : (4:ℝ) ≤ y6 ^ 2 ∧ y6 ^ 2 ≤ ((3969 : ℝ) / 625) := by
    constructor <;> nlinarith [h6.1, h6.2, h2h0]
  -- pin y4 -> 2.52
  have hstep : taum y1 y2 y3 (2.52:ℝ) y5 y6 + ((7573:ℝ)/10000) * dihY y1 y2 y3 (2.52:ℝ) y5 y6
      ≤ taum y1 y2 y3 y4 y5 y6 + ((7573:ℝ)/10000) * dihY y1 y2 y3 y4 y5 y6 := by
    by_cases h42 : y4 = 2.52
    · subst h42; exact le_refl _
    · have h25 : (2.52:ℝ) < y4 := lt_of_le_of_ne h4.1 (Ne.symm h42)
      have hcont : ContinuousOn (fun t => taum y1 y2 y3 t y5 y6
          + ((7573:ℝ)/10000) * dihY y1 y2 y3 t y5 y6) (Set.Icc 2.52 y4) := by
        have hdiff : DifferentiableOn ℝ (fun t => taum y1 y2 y3 t y5 y6
            + ((7573:ℝ)/10000) * dihY y1 y2 y3 t y5 y6) (Set.Icc 2.52 y4) := by
          intro c hc
          obtain ⟨hc1, hc2⟩ := hc
          exact (derivY4_frame y1 y2 y3 c y5 y6 (hP y1 h1) (hP y2 h2) (hP y3 h3)
            ⟨by linarith [hc1], by linarith [hc2, h4.2]⟩ (hP y5 h5) (hP y6 h6)).1.differentiableWithinAt
        exact hdiff.continuousOn
      have hdiffI : DifferentiableOn ℝ (fun t => taum y1 y2 y3 t y5 y6
          + ((7573:ℝ)/10000) * dihY y1 y2 y3 t y5 y6) (Set.Ioo 2.52 y4) := by
        intro c hc
        obtain ⟨hc1, hc2⟩ := hc
        exact (derivY4_frame y1 y2 y3 c y5 y6 (hP y1 h1) (hP y2 h2) (hP y3 h3)
          ⟨by linarith [le_of_lt hc1], by linarith [le_of_lt hc2, h4.2]⟩ (hP y5 h5) (hP y6 h6)).1.differentiableWithinAt
      have hF := Kepler.Nli.Kc.mono_lt_of_deriv_pos (p := 2.52) (q := y4) h25 hcont hdiffI
        (fun c hc => by
          obtain ⟨hc1, hc2⟩ := hc
          exact (derivY4_frame y1 y2 y3 c y5 y6 (hP y1 h1) (hP y2 h2) (hP y3 h3)
            ⟨by linarith [le_of_lt hc1], by linarith [le_of_lt hc2, h4.2]⟩ (hP y5 h5) (hP y6 h6)).2)
      linarith [hF]
  -- the pinned point
  set xf : Fin 6 → ℝ := ![y1 ^ 2, y2 ^ 2, y3 ^ 2, ((2.52:ℝ)^2), y5 ^ 2, y6 ^ 2] with hxf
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
    · simp only [rootBox, hxf, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, QR.toQ]
      norm_num
      exact hm4
    · simp only [rootBox, hxf, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, QR.toQ]
      norm_num
      exact hm5
  rcases hleaf xf hmemf with ⟨htgt, hdX⟩ | hx12
  · left
    have hd' : (0:ℝ) < deltaX (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) ((2.52:ℝ)^2) (y5 ^ 2) (y6 ^ 2) := by
      simpa only [hxf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hdX
    have hface : targetFun xf = taum y1 y2 y3 (2.52:ℝ) y5 y6
        + ((7573:ℝ)/10000) * dihY y1 y2 y3 (2.52:ℝ) y5 y6
        + (-13341 : ℝ)/10000 + (115 : ℝ)/1000 * (y3 - 2) + (135 : ℝ)/1000 * (y2 - 2) := by
      unfold targetFun
      rw [Kepler.Nli.Kc.taumComboTarget_eq_add ((7573 : ℝ)/10000) ((-13341 : ℝ)/10000) ((0:ℝ)/1)
        y1 y2 y3 (2.52:ℝ) y5 y6 hy1 hy2 hy3 hd']
      simp only [hxf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hs1, hs2, hs3, hs5, hs6]
      norm_num
    rw [hface] at htgt
    linarith [hstep, htgt]
  · right; right
    have hx12' : xf 1 < xf 2 := hx12
    simp only [hxf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx12'
    nlinarith [hx12', hy2, hy3]

#print axioms upsX_pos_box_ext
#print axioms deltaY_ext
#print axioms derivY4_frame
#print axioms lp260_proved

end Kepler.Text.TaylorSecond.NLI6.Taum260
