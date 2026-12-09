/-
Kepler.Text.TaylorSecond.NLI6.C4652969746.C1.StmtBridge — lane `lp-batchA-close-w2` (2026-12-09).

c50_1 / LP #125 (4652969746 1): y-space monotone-chain bridge from the pinned-face certificate
(`Root.hleaf_wing` + wing lift via the (y2↔y3, y5↔y6) swap invariance) and the
num1 derivative certificates (`Num1.NRoot.num1cert_c501`) to the byte-matched LP
debt statement.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.Kc.TaumMonoBridge
import Kepler.Text.TaylorSecond.NLI6.C4652969746.C1.Root
import Kepler.Text.TaylorSecond.NLI6.C4652969746.C1.Num1.NRoot

namespace Kepler.Text.TaylorSecond.NLI6.C4652969746.C1

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6 (Box6)

set_option autoImplicit false

/-- Bridge the `2.0`-literal box bounds to the `2`-literal form that the
`Kepler.Nli.Kc` lemmas expect (decimal vs integer literal `ℝ` terms are not
syntactically interchangeable). -/
private theorem bnd {y u : ℝ} (h : (2.0 : ℝ) ≤ y ∧ y ≤ u) :
    (2 : ℝ) ≤ y ∧ y ≤ u := ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem bnd2 {y : ℝ} (h : (2 : ℝ) ≤ y ∧ y ≤ (2.52 : ℝ)) :
    (2.0 : ℝ) ≤ y ∧ y ≤ (2.52 : ℝ) := ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The rootBox upper endpoint as a decimal numeral. -/
private theorem hhiE : ((3969 : ℝ) / 625) = (6.3504 : ℝ) := by norm_num

/-- The case50 upper endpoint as a decimal numeral. -/
private theorem hhiE3 : ((473976441 : ℝ) / 100000000) = (4.73976441 : ℝ) := by norm_num

/-! ## 0. Root-box coordinate bounds and `deltaX` positivity -/

/-- Every coordinate of the QR rootBox lies in `[4, 6.3504]`. -/
private theorem hbox4 (x : Fin 6 → ℝ) (hx : rootBox.mem x) (i : Fin 6) :
    (4:ℝ) ≤ x i ∧ x i ≤ (6.3504:ℝ) := by
  have h := hx i
  revert h
  fin_cases i <;> intro h <;>
    simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      QR.toQ] at h <;> norm_num at h <;>
    exact ⟨le_trans (by norm_num) h.1, le_trans h.2 (by norm_num)⟩

private theorem deltaX_pos_root (x : Fin 6 → ℝ) (hx : rootBox.mem x) :
    0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  have hge := Kepler.Text.TaylorSecond.NLI6.C549StmtBridge.deltaX_ge_128 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    (hbox4 x hx 0).1 (hbox4 x hx 0).2 (hbox4 x hx 1).1 (hbox4 x hx 1).2
    (hbox4 x hx 2).1 (hbox4 x hx 2).2 (hbox4 x hx 3).1 (hbox4 x hx 3).2
    (hbox4 x hx 4).1 (hbox4 x hx 4).2 (hbox4 x hx 5).1 (hbox4 x hx 5).2
  linarith

/-- `deltaX > 0` at squared y-box lengths (all six in `[4, 6.3504]`). -/
private theorem deltaX_pos_y6 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1 : (4:ℝ) ≤ y1 ∧ y1 ≤ (6.3504:ℝ)) (h2 : (4:ℝ) ≤ y2 ∧ y2 ≤ (6.3504:ℝ))
    (h3 : (4:ℝ) ≤ y3 ∧ y3 ≤ (6.3504:ℝ)) (h4 : (4:ℝ) ≤ y4 ∧ y4 ≤ (6.3504:ℝ))
    (h5 : (4:ℝ) ≤ y5 ∧ y5 ≤ (6.3504:ℝ)) (h6 : (4:ℝ) ≤ y6 ∧ y6 ≤ (6.3504:ℝ)) :
    0 < deltaX (y1) (y2) (y3) (y4) (y5) (y6) := by
  have hge := Kepler.Text.TaylorSecond.NLI6.C549StmtBridge.deltaX_ge_128 y1 y2 y3 y4 y5 y6
    h1.1 h1.2 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2 h6.1 h6.2
  linarith

/-! ## 1. Wing lift of the main certificate -/

private theorem hrootwing (x : Fin 6 → ℝ) (hx : rootBox.mem x) :
    rootBox.mem ![x 0, x 2, x 1, x 3, x 5, x 4] := by
  intro j
  fin_cases j
  · have h := hx 0
    simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one, Fin.isValue, QR.toQ] at h ⊢
    exact h
  · have h := hx 2
    simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one, Fin.isValue, QR.toQ] at h ⊢
    exact h
  · have h := hx 1
    simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one, Fin.isValue, QR.toQ] at h ⊢
    exact h
  · have h := hx 3
    simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one, Fin.isValue, QR.toQ] at h ⊢
    exact h
  · have h := hx 5
    simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one, Fin.isValue, QR.toQ] at h ⊢
    exact h
  · have h := hx 4
    simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one, Fin.isValue, QR.toQ] at h ⊢
    exact h

private theorem deltaX_swap23 (a b c d e f : ℝ) :
    deltaX a c b d f e = deltaX a b c d e f := by
  unfold deltaX; ring

private theorem targetFun_wing (x : Fin 6 → ℝ) (hx : rootBox.mem x) :
    targetFun ![x 0, x 2, x 1, x 3, x 5, x 4] = targetFun x := by
  have hp : ∀ i : Fin 6, (0:ℝ) < x i := fun i => by
    have h := hbox4 x hx i
    linarith
  have hs : ∀ i : Fin 6, Real.sqrt (x i) ^ 2 = x i := fun i =>
    Real.sq_sqrt (le_of_lt (hp i))
  have hdP : 0 < deltaX (x 0) (x 2) (x 1) (x 3) (x 5) (x 4) := by
    rw [deltaX_swap23]
    exact deltaX_pos_root x hx
  have hdP' : 0 < deltaX (Real.sqrt (x 0) ^ 2) (Real.sqrt (x 2) ^ 2) (Real.sqrt (x 1) ^ 2)
      (Real.sqrt (x 3) ^ 2) (Real.sqrt (x 5) ^ 2) (Real.sqrt (x 4) ^ 2) := by
    rw [hs 0, hs 2, hs 1, hs 3, hs 5, hs 4]
    exact hdP
  have hdI' : 0 < deltaX (Real.sqrt (x 0) ^ 2) (Real.sqrt (x 1) ^ 2) (Real.sqrt (x 2) ^ 2)
      (Real.sqrt (x 3) ^ 2) (Real.sqrt (x 4) ^ 2) (Real.sqrt (x 5) ^ 2) := by
    rw [hs 0, hs 1, hs 2, hs 3, hs 4, hs 5]
    exact deltaX_pos_root x hx
  have hxv : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    ext j
    fin_cases j <;> simp
  unfold targetFun
  conv_rhs => rw [hxv]
  rw [← hs 0, ← hs 2, ← hs 1, ← hs 3, ← hs 5, ← hs 4]
  rw [Kepler.Nli.Kc.taumComboTarget_eq_add (0 : ℝ) ((-1 : ℝ) / 25) (0 : ℝ) (Real.sqrt (x 0)) (Real.sqrt (x 2))
      (Real.sqrt (x 1)) (Real.sqrt (x 3)) (Real.sqrt (x 5)) (Real.sqrt (x 4))
      (Real.sqrt_pos.mpr (hp 0)) (Real.sqrt_pos.mpr (hp 2)) (Real.sqrt_pos.mpr (hp 1)) hdP']
  rw [Kepler.Nli.Kc.taumComboTarget_eq_add (0 : ℝ) ((-1 : ℝ) / 25) (0 : ℝ) (Real.sqrt (x 0)) (Real.sqrt (x 1))
      (Real.sqrt (x 2)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5))
      (Real.sqrt_pos.mpr (hp 0)) (Real.sqrt_pos.mpr (hp 1)) (Real.sqrt_pos.mpr (hp 2)) hdI']
  linear_combination (Kepler.Nli.Kc.taumCombo_wing (0 : ℝ) (Real.sqrt (x 0)) (Real.sqrt (x 1))
    (Real.sqrt (x 2)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5))).symm

/-- Wing lift: `targetFun > 0` on the whole root box (no domain hypothesis). -/
theorem hfull (x : Fin 6 → ℝ) (hx : rootBox.mem x) : 0 < targetFun x := by
  by_cases h12 : x 1 ≤ x 2
  · exact hleaf_wing x hx h12
  · have h21 : x 2 ≤ x 1 := le_of_not_ge h12
    have h := hleaf_wing ![x 0, x 2, x 1, x 3, x 5, x 4] (hrootwing x hx) (by
      simp only [wingDom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one, Fin.isValue]
      exact h21)
    rw [targetFun_wing x hx] at h
    exact h

#print axioms hfull
/-! ## 1b. The num1 family combo coefficient -/

/-- aC of the num1 family, in targetFun-literal form. -/
private theorem hAC : Kepler.Text.TaylorSecond.NLI6.C4652969746.C1.Num1.aC = (0 : ℝ) := by
  unfold Kepler.Text.TaylorSecond.NLI6.C4652969746.C1.Num1.aC
  norm_num
/-! ## 2. The `y4 = 2.1771` pinned face (pure taum) -/

private theorem face_c501 (y1 y2 y3 : ℝ)
    (h1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (2.52 : ℝ)) (h2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (2.52 : ℝ))
    (h3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (2.52 : ℝ)) :
    0 < taum y1 y2 y3 ((21771 : ℝ) / 10000) 2 2 + ((-1 : ℝ) / 25) := by
  have hx : rootBox.mem ![y1 ^ 2, y2 ^ 2, y3 ^ 2, ((21771 : ℝ) / 10000) ^ 2,
      (2 : ℝ) ^ 2, (2 : ℝ) ^ 2] := by
    intro i
    fin_cases i
    · simp only [rootBox, Matrix.cons_val_zero, Matrix.head_cons, Matrix.cons_val_fin_one, Fin.isValue, QR.toQ]
      norm_num
      exact ⟨by nlinarith [h1.1, h1.2], by nlinarith [h1.2]⟩
    · simp only [rootBox, Matrix.cons_val_zero, Matrix.head_cons, Matrix.cons_val_fin_one, Fin.isValue, QR.toQ]
      norm_num
      exact ⟨by nlinarith [h2.1, h2.2], by nlinarith [h2.2]⟩
    · simp only [rootBox, Matrix.cons_val_zero, Matrix.head_cons, Matrix.cons_val_fin_one, Fin.isValue, QR.toQ]
      norm_num
      exact ⟨by nlinarith [h3.1, h3.2], by nlinarith [h3.2]⟩
    · simp only [rootBox, Matrix.cons_val_zero, Matrix.head_cons, Matrix.cons_val_fin_one, Fin.isValue, QR.toQ]
      try norm_num
    · simp only [rootBox, Matrix.cons_val_zero, Matrix.head_cons, Matrix.cons_val_fin_one, Fin.isValue, QR.toQ]
      try norm_num
    · simp only [rootBox, Matrix.cons_val_zero, Matrix.head_cons, Matrix.cons_val_fin_one, Fin.isValue, QR.toQ]
      try norm_num
  have hD : 0 < deltaX (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (((21771 : ℝ) / 10000) ^ 2)
      ((2 : ℝ) ^ 2) ((2 : ℝ) ^ 2) :=
    deltaX_pos_y6 (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (((21771 : ℝ) / 10000) ^ 2)
      ((2 : ℝ) ^ 2) ((2 : ℝ) ^ 2)
      ⟨by nlinarith [h1.1, h1.2], by nlinarith [h1.2]⟩
      ⟨by nlinarith [h2.1, h2.2], by nlinarith [h2.2]⟩
      ⟨by nlinarith [h3.1, h3.2], by nlinarith [h3.2]⟩
      ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩
  have hpos := hfull ![y1 ^ 2, y2 ^ 2, y3 ^ 2, ((21771 : ℝ) / 10000) ^ 2,
      (2 : ℝ) ^ 2, (2 : ℝ) ^ 2] hx
  unfold targetFun at hpos
  rw [Kepler.Nli.Kc.taumComboTarget_eq_add (0 : ℝ) ((-1 : ℝ) / 25) (0 : ℝ) y1 y2 y3 ((21771 : ℝ) / 10000) 2 2
    (by linarith) (by linarith) (by linarith) hD] at hpos
  simp only [zero_mul, add_zero] at hpos
  exact hpos
/-! ## 3. The `y5` / `y6` / `y4` monotone chains (pure taum; rotations are
legitimate because `a = 0` removes the `dihY` term and `taum` is cyclically
symmetric) -/

/-- Derivative positivity of pure `taum` in the `y4` slot. -/
private theorem deriv_pos_y4 (y1 y2 y3 q y5 y6 : ℝ)
    (h1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (2.52 : ℝ)) (h2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (2.52 : ℝ))
    (h3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (2.52 : ℝ)) (hq : (2 : ℝ) ≤ q ∧ q ≤ (2.52 : ℝ))
    (h5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (2.52 : ℝ)) (h6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (2.52 : ℝ)) :
    0 < deriv (fun t => taum y1 y2 y3 t y5 y6
      + (0 : ℝ) * dihY y1 y2 y3 t y5 y6) q := by
  have hnum := Num1.num1cert_c501 y1 y2 y3 q y5 y6 h1 h2 h3 hq h5 h6
  rw [hAC] at hnum
  exact Kepler.Nli.Kc.taumCombo_deriv_pos_y4 (0 : ℝ) y1 y2 y3 q y5 y6
    (by linarith) (by linarith) (by linarith) (by linarith [hq.1])
    (Kepler.Nli.Kc.deltaY_pos_box h1 h2 h3 hq h5 h6)
    (Kepler.Nli.Kc.upsX_pos_box y2 y3 q h2.1 h2.2 h3.1 h3.2 hq.1 hq.2) hnum

/-- The `y6` slot of pure `taum` = the `y4` slot of the `rot2` frame. -/
private theorem deriv_pos_y6rot (y1 y2 y3 q y5 : ℝ)
    (h1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (2.52 : ℝ)) (h2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (2.52 : ℝ))
    (h3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (2.52 : ℝ)) (hq : (2 : ℝ) ≤ q ∧ q ≤ (2.52 : ℝ))
    (h5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (2.52 : ℝ)) :
    0 < deriv (fun t => taum y3 y1 y2 t y5 2
      + (0 : ℝ) * dihY y3 y1 y2 t y5 2) q := by
  have hnum := Num1.num1cert_c501 y3 y1 y2 q y5 2 h3 h1 h2 hq h5 ⟨by norm_num, by norm_num⟩
  rw [hAC] at hnum
  exact Kepler.Nli.Kc.taumCombo_deriv_pos_y4 (0 : ℝ) y3 y1 y2 q y5 2
    (by linarith) (by linarith) (by linarith) (by linarith [hq.1])
    (Kepler.Nli.Kc.deltaY_pos_box h3 h1 h2 hq h5 ⟨by norm_num, by norm_num⟩)
    (Kepler.Nli.Kc.upsX_pos_box y1 y2 q h1.1 h1.2 h2.1 h2.2 hq.1 hq.2) hnum

-- **Exit**: LP #125 (`4652969746 1`), statement byte-matched to
-- `Kepler.Assembly.lpIneqStatement_125`.
set_option maxHeartbeats 1600000 in
theorem lpc501_proved :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      ((2 : ℝ) ≤ y1 ∧ y1 ≤ (2.52 : ℝ)) →
      ((2 : ℝ) ≤ y2 ∧ y2 ≤ (2.52 : ℝ)) →
      ((2 : ℝ) ≤ y3 ∧ y3 ≤ (2.52 : ℝ)) →
      ((2.1771 : ℝ) ≤ y4 ∧ y4 ≤ (2.52 : ℝ)) →
      ((2 : ℝ) ≤ y5 ∧ y5 ≤ (2.52 : ℝ)) →
      ((2 : ℝ) ≤ y6 ∧ y6 ≤ (2.52 : ℝ)) →
      ((taum y1 y2 y3 y4 y5 y6) > (0.04 : ℝ)) := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have hA : ((1 : ℝ) / 25) = (0.04 : ℝ) := by norm_num
  have hP : (2 : ℝ) ≤ ((21771 : ℝ) / 10000) ∧ ((21771 : ℝ) / 10000) ≤ (2.52 : ℝ) := by
    norm_num
  -- step 1: `y6` slot via the rot2 frame
  have hle2 : taum y1 y2 y3 ((21771 : ℝ) / 10000) 2 2
      + (0 : ℝ) * dihY y1 y2 y3 ((21771 : ℝ) / 10000) 2 2
      ≤ taum y1 y2 y3 ((21771 : ℝ) / 10000) 2 y6
        + (0 : ℝ) * dihY y1 y2 y3 ((21771 : ℝ) / 10000) 2 y6 := by
    by_cases h62 : y6 = 2
    · subst h62; exact le_refl _
    · have h26 : (2 : ℝ) < y6 := lt_of_le_of_ne h6.1 (Ne.symm h62)
      have hrot : ∀ t : ℝ, taum y1 y2 y3 ((21771 : ℝ) / 10000) 2 t
          = taum y3 y1 y2 t ((21771 : ℝ) / 10000) 2 := fun t =>
        Kepler.Nli.Kc.taum_rot2 y1 y2 y3 ((21771 : ℝ) / 10000) 2 t
      have hcont : ContinuousOn (fun t => taum y3 y1 y2 t ((21771 : ℝ) / 10000) 2
          + (0 : ℝ) * dihY y3 y1 y2 t ((21771 : ℝ) / 10000) 2) (Set.Icc 2 y6) := by
        have hdiff : DifferentiableOn ℝ
            (fun t => taum y3 y1 y2 t ((21771 : ℝ) / 10000) 2
              + (0 : ℝ) * dihY y3 y1 y2 t ((21771 : ℝ) / 10000) 2) (Set.Icc 2 y6) := by
          intro c hc
          obtain ⟨hc1, hc2⟩ := hc
          have hc25 : c ≤ (2.52 : ℝ) := le_trans hc2 h6.2
          have hnum := Num1.num1cert_c501 y3 y1 y2 c ((21771 : ℝ) / 10000) 2
            h3 h1 h2 ⟨hc1, hc25⟩ hP ⟨by norm_num, by norm_num⟩
          rw [hAC] at hnum
          exact ((Kepler.Nli.Kc.taumCombo_hasDerivAt_y4 (0 : ℝ) y3 y1 y2 c ((21771 : ℝ) / 10000) 2
            (by linarith) (by linarith) (by linarith) (by linarith [hc1])
            (Kepler.Nli.Kc.deltaY_pos_box h3 h1 h2 ⟨hc1, hc25⟩ hP ⟨by norm_num, by norm_num⟩)
            (Kepler.Nli.Kc.upsX_pos_box y1 y2 c h1.1 h1.2 h2.1 h2.2 hc1 hc25)).differentiableAt).differentiableWithinAt
        exact hdiff.continuousOn
      have hdiffI : DifferentiableOn ℝ
          (fun t => taum y3 y1 y2 t ((21771 : ℝ) / 10000) 2
            + (0 : ℝ) * dihY y3 y1 y2 t ((21771 : ℝ) / 10000) 2) (Set.Ioo 2 y6) := by
        intro c hc
        obtain ⟨hc1, hc2⟩ := hc
        have hc25 : c ≤ (2.52 : ℝ) := le_trans (le_of_lt hc2) h6.2
        have hnum := Num1.num1cert_c501 y3 y1 y2 c ((21771 : ℝ) / 10000) 2
          h3 h1 h2 ⟨le_of_lt hc1, hc25⟩ hP ⟨by norm_num, by norm_num⟩
        rw [hAC] at hnum
        exact ((Kepler.Nli.Kc.taumCombo_hasDerivAt_y4 (0 : ℝ) y3 y1 y2 c ((21771 : ℝ) / 10000) 2
          (by linarith) (by linarith) (by linarith) (by linarith [le_of_lt hc1])
          (Kepler.Nli.Kc.deltaY_pos_box h3 h1 h2 ⟨le_of_lt hc1, hc25⟩ hP ⟨by norm_num, by norm_num⟩)
          (Kepler.Nli.Kc.upsX_pos_box y1 y2 c h1.1 h1.2 h2.1 h2.2 (le_of_lt hc1) hc25)).differentiableAt).differentiableWithinAt
      have hF := Kepler.Nli.Kc.mono_lt_of_deriv_pos (p := 2) (q := y6) h26 hcont hdiffI
        (fun c hc => deriv_pos_y6rot y1 y2 y3 c ((21771 : ℝ) / 10000) h1
          h2 h3 ⟨le_of_lt hc.1, le_trans (le_of_lt hc.2) h6.2⟩ hP)
      rw [hrot 2, hrot y6]
      linarith
  -- step 2: `y5` slot via the rot1 frame
  have hle1 : taum y1 y2 y3 ((21771 : ℝ) / 10000) 2 y6
      + (0 : ℝ) * dihY y1 y2 y3 ((21771 : ℝ) / 10000) 2 y6
      ≤ taum y1 y2 y3 ((21771 : ℝ) / 10000) y5 y6
        + (0 : ℝ) * dihY y1 y2 y3 ((21771 : ℝ) / 10000) y5 y6 := by
    by_cases h52 : y5 = 2
    · subst h52; exact le_refl _
    · have h25 : (2 : ℝ) < y5 := lt_of_le_of_ne h5.1 (Ne.symm h52)
      have hrot : ∀ s : ℝ, taum y1 y2 y3 ((21771 : ℝ) / 10000) s y6
          = taum y2 y3 y1 s y6 ((21771 : ℝ) / 10000) := fun s =>
        Kepler.Nli.Kc.taum_rot y1 y2 y3 ((21771 : ℝ) / 10000) s y6
      have hcont : ContinuousOn (fun s => taum y2 y3 y1 s y6 ((21771 : ℝ) / 10000)
          + (0 : ℝ) * dihY y2 y3 y1 s y6 ((21771 : ℝ) / 10000)) (Set.Icc 2 y5) := by
        have hdiff : DifferentiableOn ℝ
            (fun s => taum y2 y3 y1 s y6 ((21771 : ℝ) / 10000)
              + (0 : ℝ) * dihY y2 y3 y1 s y6 ((21771 : ℝ) / 10000)) (Set.Icc 2 y5) := by
          intro c hc
          obtain ⟨hc1, hc2⟩ := hc
          have hc25 : c ≤ (2.52 : ℝ) := le_trans hc2 h5.2
          have hnum := Num1.num1cert_c501 y2 y3 y1 c y6 ((21771 : ℝ) / 10000)
            h2 h3 h1 ⟨hc1, hc25⟩ h6 hP
          rw [hAC] at hnum
          exact ((Kepler.Nli.Kc.taumCombo_hasDerivAt_y4 (0 : ℝ) y2 y3 y1 c y6 ((21771 : ℝ) / 10000)
            (by linarith) (by linarith) (by linarith) (by linarith [hc1])
            (Kepler.Nli.Kc.deltaY_pos_box h2 h3 h1 ⟨hc1, hc25⟩ h6 hP)
            (Kepler.Nli.Kc.upsX_pos_box y3 y1 c h3.1 h3.2 h1.1 h1.2 hc1 hc25)).differentiableAt).differentiableWithinAt
        exact hdiff.continuousOn
      have hdiffI : DifferentiableOn ℝ
          (fun s => taum y2 y3 y1 s y6 ((21771 : ℝ) / 10000)
            + (0 : ℝ) * dihY y2 y3 y1 s y6 ((21771 : ℝ) / 10000)) (Set.Ioo 2 y5) := by
        intro c hc
        obtain ⟨hc1, hc2⟩ := hc
        have hc25 : c ≤ (2.52 : ℝ) := le_trans (le_of_lt hc2) h5.2
        have hnum := Num1.num1cert_c501 y2 y3 y1 c y6 ((21771 : ℝ) / 10000)
          h2 h3 h1 ⟨le_of_lt hc1, hc25⟩ h6 hP
        rw [hAC] at hnum
        exact ((Kepler.Nli.Kc.taumCombo_hasDerivAt_y4 (0 : ℝ) y2 y3 y1 c y6 ((21771 : ℝ) / 10000)
          (by linarith) (by linarith) (by linarith) (by linarith [le_of_lt hc1])
          (Kepler.Nli.Kc.deltaY_pos_box h2 h3 h1 ⟨le_of_lt hc1, hc25⟩ h6 hP)
          (Kepler.Nli.Kc.upsX_pos_box y3 y1 c h3.1 h3.2 h1.1 h1.2 (le_of_lt hc1) hc25)).differentiableAt).differentiableWithinAt
      have hF := Kepler.Nli.Kc.mono_lt_of_deriv_pos (p := 2) (q := y5) h25 hcont hdiffI
        (fun c hc => deriv_pos_y4 y2 y3 y1 c y6 ((21771 : ℝ) / 10000)
          h2 h3 h1 ⟨le_of_lt hc.1, le_trans (le_of_lt hc.2) h5.2⟩ h6 hP)
      rw [hrot 2, hrot y5]
      linarith
  -- step 3: `y4` slot (identity frame)
  have hle3 : taum y1 y2 y3 ((21771 : ℝ) / 10000) y5 y6
      + (0 : ℝ) * dihY y1 y2 y3 ((21771 : ℝ) / 10000) y5 y6
      ≤ taum y1 y2 y3 y4 y5 y6 + (0 : ℝ) * dihY y1 y2 y3 y4 y5 y6 := by
    by_cases h42 : y4 = ((21771 : ℝ) / 10000)
    · subst h42; exact le_refl _
    · have h4D : ((21771 : ℝ) / 10000) ≤ y4 := by
        have hE : ((21771 : ℝ) / 10000) = (2.1771 : ℝ) := by norm_num
        rw [hE]; exact h4.1
      have h4P : ((21771 : ℝ) / 10000) < y4 := lt_of_le_of_ne h4D (Ne.symm h42)
      have hcont : ContinuousOn (fun t => taum y1 y2 y3 t y5 y6
          + (0 : ℝ) * dihY y1 y2 y3 t y5 y6) (Set.Icc ((21771 : ℝ) / 10000) y4) := by
        have hdiff : DifferentiableOn ℝ (fun t => taum y1 y2 y3 t y5 y6
            + (0 : ℝ) * dihY y1 y2 y3 t y5 y6)
            (Set.Icc ((21771 : ℝ) / 10000) y4) := by
          intro c hc
          obtain ⟨hc1, hc2⟩ := hc
          have hcP : (2 : ℝ) ≤ c := le_trans (by norm_num) hc1
          have hc25 : c ≤ (2.52 : ℝ) := le_trans hc2 h4.2
          have hnum := Num1.num1cert_c501 y1 y2 y3 c y5 y6 h1 h2 h3 ⟨hcP, hc25⟩ h5 h6
          rw [hAC] at hnum
          exact ((Kepler.Nli.Kc.taumCombo_hasDerivAt_y4 (0 : ℝ) y1 y2 y3 c y5 y6
            (by linarith) (by linarith) (by linarith) (by linarith [hcP])
            (Kepler.Nli.Kc.deltaY_pos_box h1 h2 h3 ⟨hcP, hc25⟩ h5 h6)
            (Kepler.Nli.Kc.upsX_pos_box y2 y3 c h2.1 h2.2 h3.1 h3.2 hcP hc25)).differentiableAt).differentiableWithinAt
        exact hdiff.continuousOn
      have hdiffI : DifferentiableOn ℝ (fun t => taum y1 y2 y3 t y5 y6
            + (0 : ℝ) * dihY y1 y2 y3 t y5 y6)
          (Set.Ioo ((21771 : ℝ) / 10000) y4) := by
        intro c hc
        obtain ⟨hc1, hc2⟩ := hc
        have hcP : (2 : ℝ) ≤ c := le_trans (by norm_num) (le_of_lt hc1)
        have hc25 : c ≤ (2.52 : ℝ) := le_trans (le_of_lt hc2) h4.2
        have hnum := Num1.num1cert_c501 y1 y2 y3 c y5 y6 h1 h2 h3 ⟨hcP, hc25⟩ h5 h6
        rw [hAC] at hnum
        exact ((Kepler.Nli.Kc.taumCombo_hasDerivAt_y4 (0 : ℝ) y1 y2 y3 c y5 y6
          (by linarith) (by linarith) (by linarith) (by linarith [hcP])
          (Kepler.Nli.Kc.deltaY_pos_box h1 h2 h3 ⟨hcP, hc25⟩ h5 h6)
          (Kepler.Nli.Kc.upsX_pos_box y2 y3 c h2.1 h2.2 h3.1 h3.2 hcP hc25)).differentiableAt).differentiableWithinAt
      have hF := Kepler.Nli.Kc.mono_lt_of_deriv_pos (p := ((21771 : ℝ) / 10000)) (q := y4)
        h4P hcont hdiffI
        (fun c hc => deriv_pos_y4 y1 y2 y3 c y5 y6 h1 h2 h3
          ⟨le_trans (by norm_num) (le_of_lt hc.1),
            le_trans (le_of_lt hc.2) h4.2⟩ h5 h6)
      linarith
  have hface := face_c501 y1 y2 y3 h1 h2 h3
  have hchain := le_trans (le_trans hle2 hle1) hle3
  have hfinal : (0 : ℝ) < taum y1 y2 y3 y4 y5 y6 + (0 : ℝ) * dihY y1 y2 y3 y4 y5 y6
      + (-1 / 25) := by
    linarith [hface, hchain]
  linarith [hfinal, hA]

#print axioms lpc501_proved
end Kepler.Text.TaylorSecond.NLI6.C4652969746.C1
