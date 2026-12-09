/-
Kepler.Text.TaylorSecond.NLI6.LP542Res.StmtBridge — lane `lp-v10-residual-w1`
(wave 6, 542 C1-reduction).

LP #112 (`5429228381`): `taum > -0.07 ∨ delta234 < 98`, byte-matched to
`Kepler.Assembly.lpIneqStatement_112`.  Chain:
  * wing lift of `hleaf_wing` (the (y2↔y3, y5↔y6) swap; taum/dihY/deltaPin invariance);
  * monotone pins y5 → 2, y6 → 2 (NUM1 derivative certificates, y5/y6 rotated frames);
  * the pinned-face certificate `hleaf_wing` on `rootBox` (F/P leaves).

Trust: standard three only; zero new axioms.
-/
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Root
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Num1Y5.NRoot
import Kepler.Text.TaylorSecond.NLI6.LP542Res.Num1Y6.NRoot
import Kepler.Nli.Kc.TaumMonoBridge
import Kepler.Nli.Banks.Rest.NliHminus
import Kepler.Assembly.LpIneqProps

namespace Kepler.Text.TaylorSecond.NLI6.LP542Res

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6.LP542Res.Num1Y5 (num1cert_542_y5)
open Kepler.Text.TaylorSecond.NLI6.LP542Res.Num1Y6 (num1cert_542_y6)

set_option autoImplicit false

/-! ## 0. Swap invariance helpers -/

/-- `taum` is invariant under the wing swap `(y2↔y3, y5↔y6)`. -/
theorem taum_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y3 y2 y4 y6 y5 = taum y1 y2 y3 y4 y5 y6 := by
  have h := Kepler.Nli.Kc.taumCombo_wing (0 : ℝ) y1 y2 y3 y4 y5 y6
  simp only [zero_mul, add_zero] at h
  exact h.symm

/-- The pinned delta polynomial is swap-invariant. -/
theorem deltaPinX_swap (x : Fin 6 → ℝ) :
    deltaPinX ![x 0, x 2, x 1, x 3, x 5, x 4] = deltaPinX x := by
  unfold deltaPinX
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  unfold deltaX
  ring

/-- The face target is swap-invariant. -/
theorem fFaceX_swap (x : Fin 6 → ℝ) :
    fFaceX ![x 0, x 2, x 1, x 3, x 5, x 4] = fFaceX x := by
  unfold fFaceX
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [taum_swap23 (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2)) (Real.sqrt (x 3)) 2 2]

/-! ## 0b. Slot-4/5 concavity of deltaX (twin of the landed private lemmas). -/

theorem dX_concave_slot4 (x1 x2 x3 x5 x6 : ℝ) (hx1 : 0 < x1)
    (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    min (deltaX x1 x2 x3 a x5 x6) (deltaX x1 x2 x3 b x5 x6) ≤
      deltaX x1 x2 x3 t x5 x6 := by
  set lam := (b - t) / (b - a) with hlam
  have hba : (0:ℝ) < b - a := by linarith
  have h0 : (0:ℝ) ≤ lam := by rw [hlam]; positivity
  have h1 : lam ≤ 1 := by rw [hlam, div_le_one hba]; linarith
  have hkey : deltaX x1 x2 x3 t x5 x6 -
      (lam * deltaX x1 x2 x3 a x5 x6 + (1 - lam) * deltaX x1 x2 x3 b x5 x6)
      = x1 * (t - a) * (b - t) := by
    rw [hlam]; field_simp; unfold deltaX; ring
  have hmin : min (deltaX x1 x2 x3 a x5 x6) (deltaX x1 x2 x3 b x5 x6) ≤
      lam * deltaX x1 x2 x3 a x5 x6 + (1 - lam) * deltaX x1 x2 x3 b x5 x6 := by
    have hl := min_le_left (deltaX x1 x2 x3 a x5 x6) (deltaX x1 x2 x3 b x5 x6)
    have hr := min_le_right (deltaX x1 x2 x3 a x5 x6) (deltaX x1 x2 x3 b x5 x6)
    nlinarith
  have hnn : (0:ℝ) ≤ x1 * (t - a) * (b - t) := by
    have h1' : (0:ℝ) ≤ t - a := by linarith
    have h2' : (0:ℝ) ≤ b - t := by linarith
    positivity
  linarith

theorem dX_concave_slot5 (x1 x2 x3 x4 x6 : ℝ) (hx2 : 0 < x2)
    (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    min (deltaX x1 x2 x3 x4 a x6) (deltaX x1 x2 x3 x4 b x6) ≤
      deltaX x1 x2 x3 x4 t x6 := by
  set lam := (b - t) / (b - a) with hlam
  have hba : (0:ℝ) < b - a := by linarith
  have h0 : (0:ℝ) ≤ lam := by rw [hlam]; positivity
  have h1 : lam ≤ 1 := by rw [hlam, div_le_one hba]; linarith
  have hkey : deltaX x1 x2 x3 x4 t x6 -
      (lam * deltaX x1 x2 x3 x4 a x6 + (1 - lam) * deltaX x1 x2 x3 x4 b x6)
      = x2 * (t - a) * (b - t) := by
    rw [hlam]; field_simp; unfold deltaX; ring
  have hmin : min (deltaX x1 x2 x3 x4 a x6) (deltaX x1 x2 x3 x4 b x6) ≤
      lam * deltaX x1 x2 x3 x4 a x6 + (1 - lam) * deltaX x1 x2 x3 x4 b x6 := by
    have hl := min_le_left (deltaX x1 x2 x3 x4 a x6) (deltaX x1 x2 x3 x4 b x6)
    have hr := min_le_right (deltaX x1 x2 x3 x4 a x6) (deltaX x1 x2 x3 x4 b x6)
    nlinarith
  have hnn : (0:ℝ) ≤ x2 * (t - a) * (b - t) := by
    have h1' : (0:ℝ) ≤ t - a := by linarith
    have h2' : (0:ℝ) ≤ b - t := by linarith
    positivity
  linarith

theorem dX_concave_slot6 (x1 x2 x3 x4 x5 : ℝ) (hx3 : 0 < x3)
    (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    min (deltaX x1 x2 x3 x4 x5 a) (deltaX x1 x2 x3 x4 x5 b) ≤
      deltaX x1 x2 x3 x4 x5 t := by
  set lam := (b - t) / (b - a) with hlam
  have hba : (0:ℝ) < b - a := by linarith
  have h0 : (0:ℝ) ≤ lam := by rw [hlam]; positivity
  have h1 : lam ≤ 1 := by rw [hlam, div_le_one hba]; linarith
  have hkey : deltaX x1 x2 x3 x4 x5 t -
      (lam * deltaX x1 x2 x3 x4 x5 a + (1 - lam) * deltaX x1 x2 x3 x4 x5 b)
      = x3 * (t - a) * (b - t) := by
    rw [hlam]; field_simp; unfold deltaX; ring
  have hmin : min (deltaX x1 x2 x3 x4 x5 a) (deltaX x1 x2 x3 x4 x5 b) ≤
      lam * deltaX x1 x2 x3 x4 x5 a + (1 - lam) * deltaX x1 x2 x3 x4 x5 b := by
    have hl := min_le_left (deltaX x1 x2 x3 x4 x5 a) (deltaX x1 x2 x3 x4 x5 b)
    have hr := min_le_right (deltaX x1 x2 x3 x4 x5 a) (deltaX x1 x2 x3 x4 x5 b)
    nlinarith
  have hnn : (0:ℝ) ≤ x3 * (t - a) * (b - t) := by
    have h1' : (0:ℝ) ≤ t - a := by linarith
    have h2' : (0:ℝ) ≤ b - t := by linarith
    linarith [mul_nonneg (mul_nonneg (le_of_lt hx3) h1') h2']
  linarith

set_option maxHeartbeats 1600000 in
/-- **Delta positivity from the pinned-delta condition**: on the 542 box,
`deltaPin >= 98` implies `Delta > 0` (multiconcavity reduces to the 8 vertices,
each closed by `nlinarith` under the condition). -/
theorem delta_pos_of_deltaPin (x0 x1 x2 x3 x4 x5 : ℝ)
    (h0l : (4:ℝ) ≤ x0) (h0h : x0 ≤ ((3969:ℝ)/625))
    (h1l : (4:ℝ) ≤ x1) (h1h : x1 ≤ ((3969:ℝ)/625))
    (h2l : (4:ℝ) ≤ x2) (h2h : x2 ≤ ((3969:ℝ)/625))
    (h3l : ((90601:ℝ)/10000) ≤ x3) (h3h : x3 ≤ ((7056:ℝ)/625))
    (h4l : (4:ℝ) ≤ x4) (h4h : x4 ≤ ((3969:ℝ)/625))
    (h5l : (4:ℝ) ≤ x5) (h5h : x5 ≤ ((3969:ℝ)/625))
    (hd : (98:ℝ) ≤ deltaX ((3969:ℝ)/625) x1 x2 x3 4 4) :
    (0:ℝ) < deltaX x0 x1 x2 x3 x4 x5 := by
  have hx1 : (0:ℝ) < x1 := by linarith
  have hx2 : (0:ℝ) < x2 := by linarith
  have hx3 : (0:ℝ) < x3 := by linarith
  have hx4 : (0:ℝ) < x4 := by linarith
  have hx0 : (0:ℝ) < x0 := by linarith
  have v000 : (0:ℝ) < deltaX 4 x1 x2 x3 4 4 := by
    unfold deltaX at *; nlinarith [h1l, h1h, h2l, h2h, h3l, h3h, hd]
  have v00H : (0:ℝ) < deltaX 4 x1 x2 x3 4 ((3969:ℝ)/625) := by
    unfold deltaX at *; nlinarith [h1l, h1h, h2l, h2h, h3l, h3h, hd]
  have v0H0 : (0:ℝ) < deltaX 4 x1 x2 x3 ((3969:ℝ)/625) 4 := by
    unfold deltaX at *; nlinarith [h1l, h1h, h2l, h2h, h3l, h3h, hd]
  have v0HH : (0:ℝ) < deltaX 4 x1 x2 x3 ((3969:ℝ)/625) ((3969:ℝ)/625) := by
    unfold deltaX at *; nlinarith [h1l, h1h, h2l, h2h, h3l, h3h, hd]
  have vH00 : (0:ℝ) < deltaX ((3969:ℝ)/625) x1 x2 x3 4 4 := by linarith
  have vH0H : (0:ℝ) < deltaX ((3969:ℝ)/625) x1 x2 x3 4 ((3969:ℝ)/625) := by
    unfold deltaX at *; nlinarith [h1l, h1h, h2l, h2h, h3l, h3h, hd]
  have vHH0 : (0:ℝ) < deltaX ((3969:ℝ)/625) x1 x2 x3 ((3969:ℝ)/625) 4 := by
    unfold deltaX at *; nlinarith [h1l, h1h, h2l, h2h, h3l, h3h, hd]
  have vHHH : (0:ℝ) < deltaX ((3969:ℝ)/625) x1 x2 x3 ((3969:ℝ)/625) ((3969:ℝ)/625) := by
    unfold deltaX at *; nlinarith [h1l, h1h, h2l, h2h, h3l, h3h, hd]
  -- lift over slot 6 (x5)
  have hA44 : (0:ℝ) < deltaX 4 x1 x2 x3 4 x5 :=
    lt_of_lt_of_le (lt_min v000 v00H)
      (dX_concave_slot6 4 x1 x2 x3 4 hx2 4 ((3969:ℝ)/625) x5
        h5l h5h (by norm_num))
  have hA4H : (0:ℝ) < deltaX 4 x1 x2 x3 ((3969:ℝ)/625) x5 :=
    lt_of_lt_of_le (lt_min v0H0 v0HH)
      (dX_concave_slot6 4 x1 x2 x3 ((3969:ℝ)/625) hx2 4 ((3969:ℝ)/625) x5
        h5l h5h (by norm_num))
  have hAH4 : (0:ℝ) < deltaX ((3969:ℝ)/625) x1 x2 x3 4 x5 :=
    lt_of_lt_of_le (lt_min vH00 vH0H)
      (dX_concave_slot6 ((3969:ℝ)/625) x1 x2 x3 4 hx2 4 ((3969:ℝ)/625) x5
        h5l h5h (by norm_num))
  have hAHH : (0:ℝ) < deltaX ((3969:ℝ)/625) x1 x2 x3 ((3969:ℝ)/625) x5 :=
    lt_of_lt_of_le (lt_min vHH0 vHHH)
      (dX_concave_slot6 ((3969:ℝ)/625) x1 x2 x3 ((3969:ℝ)/625) hx2 4 ((3969:ℝ)/625) x5
        h5l h5h (by norm_num))
  -- lift over slot 5 (x4)
  have hA : (0:ℝ) < deltaX 4 x1 x2 x3 x4 x5 :=
    lt_of_lt_of_le (lt_min hA44 hA4H)
      (dX_concave_slot5 4 x1 x2 x3 x5 hx1 4 ((3969:ℝ)/625) x4
        h4l h4h (by norm_num))
  have hB : (0:ℝ) < deltaX ((3969:ℝ)/625) x1 x2 x3 x4 x5 :=
    lt_of_lt_of_le (lt_min hAH4 hAHH)
      (dX_concave_slot5 ((3969:ℝ)/625) x1 x2 x3 x5 hx1 4 ((3969:ℝ)/625) x4
        h4l h4h (by norm_num))
  -- lift over slot 1 (x0)
  exact lt_of_lt_of_le (lt_min hA hB)
    (Kepler.NliHminus.dX_concave_1 x1 x2 x3 x4 x5 hx3 4 ((3969:ℝ)/625) x0
      h0l h0h (by norm_num))

/-! ## 0c. Rotations of deltaX and the monotone pins -/

/-- The cyclic relabeling `(1,2,3) -> (2,3,1)`, `(4,5,6) -> (5,6,4)` of `deltaX`. -/
theorem deltaX_cyc (a b c d e f : ℝ) :
    deltaX b c a e f d = deltaX a b c d e f := by
  unfold deltaX; ring

/-- `deltaY` in the squared-argument `deltaX` form. -/
theorem deltaY_eq (a b c d e f : ℝ) :
    deltaY a b c d e f = deltaX (a ^ 2) (b ^ 2) (c ^ 2) (d ^ 2) (e ^ 2) (f ^ 2) := by
  unfold deltaY
  simp only [pow_two]

/-! ## 1. The exit theorem -/

set_option maxHeartbeats 3000000 in
/-- Deriv frame block: differentiability + derivative positivity in the rotated
`y4` slot (`(A,B,C,c,E,Y4) = (y2,y3,y1,y5,y6,y4)` frame). -/
theorem derivY5_frame (A B C Y4 E c : ℝ)
    (hA : (2:ℝ) ≤ A ∧ A ≤ ((2:ℝ) * h0)) (hB : (2:ℝ) ≤ B ∧ B ≤ ((2:ℝ) * h0))
    (hC : (2:ℝ) ≤ C ∧ C ≤ ((2:ℝ) * h0)) (hY4 : (3.01:ℝ) ≤ Y4 ∧ Y4 ≤ (3.36:ℝ))
    (hE : (2:ℝ) ≤ E ∧ E ≤ ((2:ℝ) * h0)) (hc : (2:ℝ) ≤ c ∧ c ≤ ((2:ℝ) * h0))
    (hP : (98:ℝ) ≤ deltaX ((3969:ℝ)/625) (A ^ 2) (B ^ 2) (Y4 ^ 2) 4 4) :
    DifferentiableAt ℝ (fun t => taum A B C t E Y4 + (0 : ℝ) * dihY A B C t E Y4) c ∧
    0 < deriv (fun t => taum A B C t E Y4 + (0 : ℝ) * dihY A B C t E Y4) c := by
  have h2h0 : ((2 : ℝ) * h0) = ((63 : ℝ) / 25) := by unfold h0; norm_num
  have hc1 : (2:ℝ) ≤ c := hc.1
  have hc2' : c ≤ ((63:ℝ)/25) := by linarith [hc.2, h2h0]
  have hA1 : (0:ℝ) < A := by linarith [hA.1]
  have hB1 : (0:ℝ) < B := by linarith [hB.1]
  have hC1 : (0:ℝ) < C := by linarith [hC.1]
  have hc1' : (0:ℝ) < c := by linarith [hc1]
  have hY4l : ((90601:ℝ)/10000) ≤ Y4 ^ 2 := by nlinarith [hY4.1]
  have hY4h : Y4 ^ 2 ≤ ((7056:ℝ)/625) := by nlinarith [hY4.2]
  have hnum := num1cert_542_y5 A B C c E Y4
    ⟨hA.1, by linarith [hA.2, h2h0]⟩ ⟨hB.1, by linarith [hB.2, h2h0]⟩
    ⟨hC.1, by linarith [hC.2, h2h0]⟩ ⟨hc1, by linarith [hc2']⟩
    ⟨hE.1, by linarith [hE.2, h2h0]⟩ ⟨by linarith [hY4.1], by linarith [hY4.2]⟩
  have hd_frame : (0:ℝ) < deltaY A B C c E Y4 := by
    rw [deltaY_eq]
    rw [deltaX_cyc (C ^ 2) (A ^ 2) (B ^ 2) (Y4 ^ 2) (c ^ 2) (E ^ 2)]
    exact delta_pos_of_deltaPin (C ^ 2) (A ^ 2) (B ^ 2) (Y4 ^ 2) (c ^ 2) (E ^ 2)
      (by nlinarith [hC.1]) (by nlinarith [hC.2, h2h0])
      (by nlinarith [hA.1]) (by nlinarith [hA.2, h2h0])
      (by nlinarith [hB.1]) (by nlinarith [hB.2, h2h0])
      hY4l hY4h
      (by nlinarith [hc1]) (by nlinarith [hc2', h2h0])
      (by nlinarith [hE.1]) (by nlinarith [hE.2, h2h0]) hP
  have hu4 : (0:ℝ) < upsX (B * B) (C * C) (c * c) :=
    Kepler.Nli.Kc.upsX_pos_box B C c
      hB.1 (by linarith [hB.2, h2h0]) hC.1 (by linarith [hC.2, h2h0]) hc1 (by linarith [hc2'])
  refine ⟨?_, ?_⟩
  · exact (Kepler.Nli.Kc.taumCombo_hasDerivAt_y4 (0 : ℝ) A B C c E Y4
      hA1 hB1 hC1 hc1' hd_frame hu4).differentiableAt
  · exact Kepler.Nli.Kc.taumCombo_deriv_pos_y4 (0 : ℝ) A B C c E Y4
      hA1 hB1 hC1 hc1' hd_frame hu4 hnum

set_option maxHeartbeats 3000000 in
/-- Deriv frame block: differentiability + derivative positivity in the rotated
`y4` slot (`(A,B,C,c,E,Y4) = (y3,y1,y2,y6,y4,2)` frame). -/
theorem derivY6_frame (A B C Y4 E c : ℝ)
    (hA : (2:ℝ) ≤ A ∧ A ≤ ((2:ℝ) * h0)) (hB : (2:ℝ) ≤ B ∧ B ≤ ((2:ℝ) * h0))
    (hC : (2:ℝ) ≤ C ∧ C ≤ ((2:ℝ) * h0)) (hY4 : (3.01:ℝ) ≤ Y4 ∧ Y4 ≤ (3.36:ℝ))
    (hE : (2:ℝ) ≤ E ∧ E ≤ ((2:ℝ) * h0)) (hc : (2:ℝ) ≤ c ∧ c ≤ ((2:ℝ) * h0))
    (hP : (98:ℝ) ≤ deltaX ((3969:ℝ)/625) (C ^ 2) (A ^ 2) (Y4 ^ 2) 4 4) :
    DifferentiableAt ℝ (fun t => taum A B C t Y4 E + (0 : ℝ) * dihY A B C t Y4 E) c ∧
    0 < deriv (fun t => taum A B C t Y4 E + (0 : ℝ) * dihY A B C t Y4 E) c := by
  have h2h0 : ((2 : ℝ) * h0) = ((63 : ℝ) / 25) := by unfold h0; norm_num
  have hc1 : (2:ℝ) ≤ c := hc.1
  have hc2' : c ≤ ((63:ℝ)/25) := by linarith [hc.2, h2h0]
  have hA1 : (0:ℝ) < A := by linarith [hA.1]
  have hB1 : (0:ℝ) < B := by linarith [hB.1]
  have hC1 : (0:ℝ) < C := by linarith [hC.1]
  have hc1' : (0:ℝ) < c := by linarith [hc1]
  have hY4l : ((90601:ℝ)/10000) ≤ Y4 ^ 2 := by nlinarith [hY4.1]
  have hY4h : Y4 ^ 2 ≤ ((7056:ℝ)/625) := by nlinarith [hY4.2]
  have hnum := num1cert_542_y6 A B C c Y4 E
    ⟨hA.1, by linarith [hA.2, h2h0]⟩ ⟨hB.1, by linarith [hB.2, h2h0]⟩
    ⟨hC.1, by linarith [hC.2, h2h0]⟩ ⟨hc1, by linarith [hc2']⟩
    ⟨by linarith [hY4.1], by linarith [hY4.2]⟩ ⟨hE.1, by linarith [hE.2, h2h0]⟩
  have hd_frame : (0:ℝ) < deltaY A B C c Y4 E := by
    rw [deltaY_eq]
    rw [deltaX_cyc (C ^ 2) (A ^ 2) (B ^ 2) (E ^ 2) (c ^ 2) (Y4 ^ 2)]
    rw [deltaX_cyc (B ^ 2) (C ^ 2) (A ^ 2) (Y4 ^ 2) (E ^ 2) (c ^ 2)]
    exact delta_pos_of_deltaPin (B ^ 2) (C ^ 2) (A ^ 2) (Y4 ^ 2) (E ^ 2) (c ^ 2)
      (by nlinarith [hB.1]) (by nlinarith [hB.2, h2h0])
      (by nlinarith [hC.1]) (by nlinarith [hC.2, h2h0])
      (by nlinarith [hA.1]) (by nlinarith [hA.2, h2h0])
      hY4l hY4h
      (by nlinarith [hE.1]) (by nlinarith [hE.2, h2h0])
      (by nlinarith [hc1]) (by nlinarith [hc2', h2h0]) hP
  have hu4 : (0:ℝ) < upsX (B * B) (C * C) (c * c) :=
    Kepler.Nli.Kc.upsX_pos_box B C c
      hB.1 (by linarith [hB.2, h2h0]) hC.1 (by linarith [hC.2, h2h0]) hc1 (by linarith [hc2'])
  refine ⟨?_, ?_⟩
  · exact (Kepler.Nli.Kc.taumCombo_hasDerivAt_y4 (0 : ℝ) A B C c Y4 E
      hA1 hB1 hC1 hc1' hd_frame hu4).differentiableAt
  · exact Kepler.Nli.Kc.taumCombo_deriv_pos_y4 (0 : ℝ) A B C c Y4 E
      hA1 hB1 hC1 hc1' hd_frame hu4 hnum

set_option maxHeartbeats 4000000 in
theorem lp542_proved :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      ((2 : ℝ) ≤ y1 ∧ y1 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y2 ∧ y2 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y3 ∧ y3 ≤ ((2 : ℝ) * h0)) →
      ((3.01 : ℝ) ≤ y4 ∧ y4 ≤ (3.36 : ℝ)) →
      ((2 : ℝ) ≤ y5 ∧ y5 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y6 ∧ y6 ≤ ((2 : ℝ) * h0)) →
      (((taum y1 y2 y3 y4 y5 y6) > (-(0.07 : ℝ))) ∨
        ((yOfX (Kepler.Assembly.delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) (4 : ℝ) (4 : ℝ)) y1 y2 y3 y4 y5 y6)
          < (98 : ℝ))) := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h2h0 : ((2 : ℝ) * h0) = ((63 : ℝ) / 25) := by unfold h0; norm_num
  have h2h0sq : (((2 : ℝ) * h0) ^ (2 : ℕ)) = ((3969 : ℝ) / 625) := by
    rw [h2h0]; norm_num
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
  have hm3 : ((90601 : ℝ) / 10000) ≤ y4 ^ 2 ∧ y4 ^ 2 ≤ ((7056 : ℝ) / 625) := by
    constructor <;> nlinarith [h4.1, h4.2]
  -- the full point delta condition
  set xf : Fin 6 → ℝ := ![y1 ^ 2, y2 ^ 2, y3 ^ 2, y4 ^ 2, 4, 4] with hxf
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
  -- the delta-disjunct case: deltaPin < 98 (invariant in y5, y6)
  by_cases hP : deltaX ((3969:ℝ)/625) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) 4 4 < 98
  · right
    rw [h2h0sq]
    unfold yOfX Kepler.Assembly.delta234X
    simpa only [pow_two] using hP
  · push_neg at hP
    -- chain 1: pin y5 (rotation frame (y2,y3,y1,t,y6,y4))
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
            exact (derivY5_frame y2 y3 y1 y4 y6 c h2 h3 h1 h4 h6
              ⟨hc1, by linarith [hc2, h5.2, h2h0]⟩ hP).1.differentiableWithinAt
          exact hdiff.continuousOn
        have hdiffI : DifferentiableOn ℝ (fun t => taum y2 y3 y1 t y6 y4
            + (0 : ℝ) * dihY y2 y3 y1 t y6 y4) (Set.Ioo 2 y5) := by
          intro c hc
          obtain ⟨hc1, hc2⟩ := hc
          exact (derivY5_frame y2 y3 y1 y4 y6 c h2 h3 h1 h4 h6
            ⟨le_of_lt hc1, by linarith [le_of_lt hc2, h5.2, h2h0]⟩ hP).1.differentiableWithinAt
        have hF := Kepler.Nli.Kc.mono_lt_of_deriv_pos (p := 2) (q := y5) h25 hcont hdiffI
          (fun c hc => by
            obtain ⟨hc1, hc2⟩ := hc
            exact (derivY5_frame y2 y3 y1 y4 y6 c h2 h3 h1 h4 h6
              ⟨le_of_lt hc1, by linarith [le_of_lt hc2, h5.2, h2h0]⟩ hP).2)
        rw [hrot 2, hrot y5]
        linarith
    -- chain 2: pin y6 at y5 = 2 (rotation frame (y3,y1,y2,s,y4,2))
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
            exact (derivY6_frame y3 y1 y2 y4 2 c h3 h1 h2 h4 ⟨by norm_num, by unfold h0; norm_num⟩
              ⟨hc1, by linarith [hc2, h6.2, h2h0]⟩ hP).1.differentiableWithinAt
          exact hdiff.continuousOn
        have hdiffI : DifferentiableOn ℝ (fun s => taum y3 y1 y2 s y4 2
            + (0 : ℝ) * dihY y3 y1 y2 s y4 2) (Set.Ioo 2 y6) := by
          intro c hc
          obtain ⟨hc1, hc2⟩ := hc
          exact (derivY6_frame y3 y1 y2 y4 2 c h3 h1 h2 h4 ⟨by norm_num, by unfold h0; norm_num⟩
            ⟨le_of_lt hc1, by linarith [le_of_lt hc2, h6.2, h2h0]⟩ hP).1.differentiableWithinAt
        have hF := Kepler.Nli.Kc.mono_lt_of_deriv_pos (p := 2) (q := y6) h26 hcont hdiffI
          (fun c hc => by
            obtain ⟨hc1, hc2⟩ := hc
            exact (derivY6_frame y3 y1 y2 y4 2 c h3 h1 h2 h4 ⟨by norm_num, by unfold h0; norm_num⟩
              ⟨le_of_lt hc1, by linarith [le_of_lt hc2, h6.2, h2h0]⟩ hP).2)
        rw [hrot 2, hrot y6]
        linarith
    -- wing cases
    have hchain : taum y1 y2 y3 y4 2 2 ≤ taum y1 y2 y3 y4 y5 y6 := le_trans hstep2 hstep1
    by_cases h23 : y2 ≤ y3
    · have hwing : wingDom xf := by
        unfold wingDom
        simp only [hxf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        nlinarith
      have hres := hleaf_wing xf hmemf hwing
      rcases hres with hf | hp
      · left
        unfold fFaceX at hf
        simp only [hxf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hf
        rw [hs1, hs2, hs3, hs4] at hf
        linarith
      · have hp' : deltaX ((3969:ℝ)/625) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) 4 4 < 98 := by
          unfold deltaPinX at hp
          simp only [hxf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hp
          exact hp
        linarith
    · push_neg at h23
      set xs : Fin 6 → ℝ := ![xf 0, xf 2, xf 1, xf 3, xf 5, xf 4] with hxs
      have hxsv : xs = ![y1 ^ 2, y3 ^ 2, y2 ^ 2, y4 ^ 2, 4, 4] := by
        ext j
        fin_cases j <;> simp [hxs, hxf]
      have hmems : rootBox.mem xs := by
        rw [hxsv]
        intro i
        fin_cases i
        · simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Fin.isValue, QR.toQ]
          norm_num
          exact hm0
        · simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Fin.isValue, QR.toQ]
          norm_num
          exact hm2
        · simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Fin.isValue, QR.toQ]
          norm_num
          exact hm1
        · simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Fin.isValue, QR.toQ]
          norm_num
          exact hm3
        · simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Fin.isValue, QR.toQ]
          norm_num
        · simp only [rootBox, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Fin.isValue, QR.toQ]
          norm_num
      have hwings : wingDom xs := by
        unfold wingDom
        rw [hxsv]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        nlinarith
      have hres := hleaf_wing xs hmems hwings
      rcases hres with hf | hp
      · left
        rw [hxs, fFaceX_swap xf] at hf
        unfold fFaceX at hf
        simp only [hxf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hf
        rw [hs1, hs2, hs3, hs4] at hf
        linarith
      · have hp' : deltaX ((3969:ℝ)/625) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) 4 4 < 98 := by
          rw [hxs, deltaPinX_swap xf] at hp
          unfold deltaPinX at hp
          simp only [hxf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hp
          exact hp
        linarith

#print axioms lp542_proved

end Kepler.Text.TaylorSecond.NLI6.LP542Res
