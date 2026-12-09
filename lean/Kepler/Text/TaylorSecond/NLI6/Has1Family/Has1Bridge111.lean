/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Bridge111 — lane
`t11-has1-wave0-mono-and-111-w1` (2026-12-09).

The `1_1_1` four-debt bridge (scout `t11-has1-slabmono-scout-w1` two-piece
slab reduction):

* guard chain `y6 < y4` / `y5 < y6` — the frozen `s45`/`s56` disjuncts;
* `eulerAX < 0` — the frozen euler disjunct;
* `y5 ≤ 3.70` — M1 route: flatten `y4,y5,y6 → 3.01` (three `flatten_y*`
  applications), then the 18-leaf Piece-A cover;
* `y5 > 3.70` — M2 route: flatten `y4,y6 → 3.01`, then the 469-leaf Piece-B
  cover (`main ∨ euler`; the euler leaf contradicts the current `eulerAX ≥ 0`).

`deltaX > 0` along each segment is supplied by `supply` (the
`mainEstimate_7823243247` disjunction) plus the `eulerAX` anti-monotonicity
chains; `supply` is a hypothesis here and is instantiated by
`Has1Root111` from the landed `7823243247` root theorem.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Align111
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Pcert
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1LeavesA
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1TreeB
import Kepler.Text.TaylorSecond.NLI6.T11Branch755

namespace Kepler.Text.TaylorSecond.NLI6.Has1Family

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero QR.toQ)
open Kepler.Text.TaylorSecond.NLI6.LP829Family
open Kepler.Text.TaylorCert.Packed

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The `7823243247` disjunction as a delta-positivity supply. -/
def DeltaSupply : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ,
    (4 : ℝ) ≤ x1 → x1 ≤ (6.3504 : ℝ) → (4 : ℝ) ≤ x2 → x2 ≤ (6.3504 : ℝ) →
    (4 : ℝ) ≤ x3 → x3 ≤ (6.3504 : ℝ) → (9 : ℝ) ≤ x4 → x4 ≤ (15.328 : ℝ) →
    (9 : ℝ) ≤ x5 → x5 ≤ (15.328 : ℝ) → (9 : ℝ) ≤ x6 → x6 ≤ (15.328 : ℝ) →
    (0 : ℝ) ≤ eulerAX_t11 x1 x2 x3 x4 x5 x6 → (0 : ℝ) < deltaX x1 x2 x3 x4 x5 x6

theorem mainEstimate_7550003505_1_1_1_of_supply (supply : DeltaSupply) :
    mainEstimate_7550003505_1_1_1 := by
  unfold mainEstimate_7550003505_1_1_1 r755Ineq_t11
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  refine (Kepler.Text.T11Branch755.r755Body_1_1_1_iff y1 y2 y3 y4 y5 y6).mpr ?_
  -- rootBox3D membership of the short-edge vector
  have hy : rootBox3D.mem ![y1, y2, y3] := by
    intro i
    fin_cases i
    · constructor
      · norm_num [rootBox3D, QR.toQ, Matrix.cons_val_zero]
        linarith [h1]
      · norm_num [rootBox3D, QR.toQ, Matrix.cons_val_zero]
        linarith [h2]
    · constructor
      · norm_num [rootBox3D, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith [h3]
      · norm_num [rootBox3D, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith [h4]
    · constructor
      · norm_num [rootBox3D, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith [h5]
      · norm_num [rootBox3D, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith [h6]
  -- the x-level short-edge bounds
  have hx13 : (4 : ℝ) ≤ y1 * y1 ∧ y1 * y1 ≤ 6.3504 :=
    ⟨by nlinarith [h1], by nlinarith [h2]⟩
  have hx23 : (4 : ℝ) ≤ y2 * y2 ∧ y2 * y2 ≤ 6.3504 :=
    ⟨by nlinarith [h3], by nlinarith [h4]⟩
  have hx33 : (4 : ℝ) ≤ y3 * y3 ∧ y3 * y3 ≤ 6.3504 :=
    ⟨by nlinarith [h5], by nlinarith [h6]⟩
  -- long-edge square bounds
  have hsqlo : ∀ t : ℝ, 3.01 ≤ t → (9 : ℝ) ≤ t * t := by
    intro t ht; nlinarith [ht]
  have hsqhi : ∀ t : ℝ, 3.01 ≤ t → t ≤ 3.915 → t * t ≤ (15.328 : ℝ) := by
    intro t h0 ht; nlinarith [h0, ht]
  -- guard chain
  by_cases h46 : y6 < y4
  · exact Or.inr (Or.inr (Or.inl h46))
  by_cases h56 : y5 < y6
  · exact Or.inr (Or.inr (Or.inr h56))
  have h46' : y4 ≤ y6 := le_of_not_gt h46
  have h56' : y6 ≤ y5 := le_of_not_gt h56
  by_cases he : eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0
  · exact Or.inr (Or.inl he)
  have he0 : (0 : ℝ) ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) :=
    le_of_not_gt he
  -- eulerAX anti-monotonicity primitives
  have hx1nn : (0 : ℝ) ≤ y1 * y1 := by nlinarith [h1]
  have hx2nn : (0 : ℝ) ≤ y2 * y2 := by nlinarith [h3]
  have hx3nn : (0 : ℝ) ≤ y3 * y3 := by nlinarith [h5]
  have hsq_le : ∀ {u v : ℝ}, 3.01 ≤ u → u ≤ v → v ≤ 3.915 → u * u ≤ v * v := by
    intro u v hu huv hv
    nlinarith [hu, huv, hv]
  by_cases h57 : y5 ≤ 3.70
  · -- ===================== M1 route: flatten all of y4,y5,y6 to 3.01 =====================
    have h4h : y4 ≤ 3.70 := le_trans h46' (le_trans h56' h57)
    have h6h : y6 ≤ 3.70 := le_trans h56' h57
    -- euler at the 3.01-face point via the anti chain
    have hflatE : (0 : ℝ) ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3)
        (3.01 * 3.01) (3.01 * 3.01) (3.01 * 3.01) := by
      have e1 := eulerAX_anti_y4 (y1 * y1) (y2 * y2) (y3 * y3) (y5 * y5) (y6 * y6) hx1nn
        (u := 3.01 * 3.01) (v := y4 * y4) (hsq_le (by norm_num) h7 h8)
      have e2 := eulerAX_anti_y5 (y1 * y1) (y2 * y2) (y3 * y3) (3.01 * 3.01) (y6 * y6) hx2nn
        (u := 3.01 * 3.01) (v := y5 * y5) (hsq_le (by norm_num) h9 h10)
      have e3 := eulerAX_anti_y6 (y1 * y1) (y2 * y2) (y3 * y3) (3.01 * 3.01) (3.01 * 3.01) hx3nn
        (u := 3.01 * 3.01) (v := y6 * y6) (hsq_le (by norm_num) h11 h12)
      linarith
    -- delta supply at the 3.01-face point
    have hDflat : (0 : ℝ) < deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (3.01 * 3.01) (3.01 * 3.01) (3.01 * 3.01) :=
      supply (y1 * y1) (y2 * y2) (y3 * y3) (3.01 * 3.01) (3.01 * 3.01) (3.01 * 3.01) hx13.1 hx13.2 hx23.1 hx23.2 hx33.1 hx33.2
        (hsqlo _ (by norm_num)) (hsqhi _ (by norm_num) (by norm_num))
        (hsqlo _ (by norm_num)) (hsqhi _ (by norm_num) (by norm_num))
        (hsqlo _ (by norm_num)) (hsqhi _ (by norm_num) (by norm_num)) hflatE
    -- step 1: flatten y4
    have step1 : taum y1 y2 y3 (3.01 : ℝ) y5 y6 ≤ taum y1 y2 y3 y4 y5 y6 := by
      apply flatten_y4 (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6 := y6)
        (a := (3.01 : ℝ)) (b := y4)
        (hy1 := h1) (hy1h := h2) (hy2 := h3) (hy2h := h4) (hy3 := h5) (hy3h := h6)
        (hy5 := h9) (hy5h := h10) (hy6 := h11) (hy6h := h12)
        (ha := by norm_num) (hab := h7) (hbh := h8)
      · intro t ht hth
        have he_t : (0 : ℝ) ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (y5 * y5) (y6 * y6) := by
          have e1 := eulerAX_anti_y4 (y1 * y1) (y2 * y2) (y3 * y3) (y5 * y5) (y6 * y6) hx1nn
            (u := t * t) (v := y4 * y4) (hsq_le ht hth h8)
          linarith
        exact supply (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (y5 * y5) (y6 * y6) hx13.1 hx13.2 hx23.1 hx23.2 hx33.1 hx33.2
          (hsqlo t ht) (hsqhi t ht (le_trans hth h8)) (hsqlo y5 h9) (hsqhi y5 h9 h10)
          (hsqlo y6 h11) (hsqhi y6 h11 h12) he_t
      · intro t ht hth
        exact PcertM1y4 hy h9 h57 h11 h6h t ht (le_trans hth h4h)
    -- step 2: flatten y5 (with y4 already at 3.01)
    have step2 : taum y1 y2 y3 (3.01 : ℝ) (3.01 : ℝ) y6 ≤ taum y1 y2 y3 (3.01 : ℝ) y5 y6 := by
      apply flatten_y5 (y1 := y1) (y2 := y2) (y3 := y3) (y4 := (3.01 : ℝ)) (y5 := y5) (y6 := y6)
        (a := (3.01 : ℝ)) (b := y5)
        (hy1 := h1) (hy1h := h2) (hy2 := h3) (hy2h := h4) (hy3 := h5) (hy3h := h6)
        (hy4 := by norm_num) (hy4h := by norm_num) (hy6 := h11) (hy6h := h12)
        (ha := by norm_num) (hab := h9) (hbh := h10)
      · intro t ht hth
        have he_t : (0 : ℝ) ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (3.01 * 3.01) (t * t) (y6 * y6) := by
          have e1 := eulerAX_anti_y4 (y1 * y1) (y2 * y2) (y3 * y3) (y5 * y5) (y6 * y6) hx1nn
            (u := 3.01 * 3.01) (v := y4 * y4) (hsq_le (by norm_num) h7 h8)
          have e2 := eulerAX_anti_y5 (y1 * y1) (y2 * y2) (y3 * y3) (3.01 * 3.01) (y6 * y6) hx2nn
            (u := t * t) (v := y5 * y5) (hsq_le ht hth h10)
          linarith
        have hD := supply (y1 * y1) (y2 * y2) (y3 * y3) (3.01 * 3.01) (t * t) (y6 * y6) hx13.1 hx13.2 hx23.1 hx23.2 hx33.1 hx33.2
          (hsqlo (3.01 : ℝ) (by norm_num)) (hsqhi (3.01 : ℝ) (by norm_num) (by norm_num))
          (hsqlo t ht) (hsqhi t ht (le_trans hth h10))
          (hsqlo y6 h11) (hsqhi y6 h11 h12) he_t
        rw [deltaX_sigma]
        exact hD
      · intro t ht hth
        exact PcertM1y5 hy (by norm_num) (by norm_num) h11 h6h t ht (le_trans hth h57)
    -- step 3: flatten y6
    have step3 : taum y1 y2 y3 (3.01 : ℝ) (3.01 : ℝ) (3.01 : ℝ) ≤
        taum y1 y2 y3 (3.01 : ℝ) (3.01 : ℝ) y6 := by
      apply flatten_y6 (y1 := y1) (y2 := y2) (y3 := y3) (y4 := (3.01 : ℝ)) (y5 := (3.01 : ℝ)) (y6 := y6)
        (a := (3.01 : ℝ)) (b := y6)
        (hy1 := h1) (hy1h := h2) (hy2 := h3) (hy2h := h4) (hy3 := h5) (hy3h := h6)
        (hy4 := by norm_num) (hy4h := by norm_num) (hy5 := by norm_num) (hy5h := by norm_num)
        (ha := by norm_num) (hab := h11) (hbh := h12)
      · intro t ht hth
        have he_t : (0 : ℝ) ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (3.01 * 3.01) (3.01 * 3.01) (t * t) := by
          have e1 := eulerAX_anti_y4 (y1 * y1) (y2 * y2) (y3 * y3) (y5 * y5) (y6 * y6) hx1nn
            (u := 3.01 * 3.01) (v := y4 * y4) (hsq_le (by norm_num) h7 h8)
          have e2 := eulerAX_anti_y5 (y1 * y1) (y2 * y2) (y3 * y3) (3.01 * 3.01) (y6 * y6) hx2nn
            (u := 3.01 * 3.01) (v := y5 * y5) (hsq_le (by norm_num) h9 h10)
          have e3 := eulerAX_anti_y6 (y1 * y1) (y2 * y2) (y3 * y3) (3.01 * 3.01) (3.01 * 3.01) hx3nn
            (u := t * t) (v := y6 * y6) (hsq_le ht hth h12)
          linarith
        have hD := supply (y1 * y1) (y2 * y2) (y3 * y3) (3.01 * 3.01) (3.01 * 3.01) (t * t) hx13.1 hx13.2 hx23.1 hx23.2 hx33.1 hx33.2
          (hsqlo (3.01 : ℝ) (by norm_num)) (hsqhi (3.01 : ℝ) (by norm_num) (by norm_num))
          (hsqlo (3.01 : ℝ) (by norm_num)) (hsqhi (3.01 : ℝ) (by norm_num) (by norm_num))
          (hsqlo t ht) (hsqhi t ht (le_trans hth h12)) he_t
        rw [deltaX_sigma2]
        exact hD
      · intro t ht hth
        exact PcertM1y6 hy (by norm_num) (by norm_num) (by norm_num) (by norm_num) t ht (le_trans hth h6h)
    -- the Piece-A cover at the flattened point
    have hA : (0 : ℝ) < targetMainA ![y1, y2, y3] := coverA ![y1, y2, y3] hy
    have hflat : (0 : ℝ) < taum y1 y2 y3 (3.01 : ℝ) (3.01 : ℝ) (3.01 : ℝ) - (712 / 1000 : ℝ) := by
      rw [← targetMainA_eq (by linarith) (by linarith) (by linarith) hDflat]
      exact hA
    exact Or.inl (by linarith [le_trans step3 (le_trans step2 step1)])
  · -- ===================== M2 route: flatten y4,y6; Piece B with y5 free =====================
    have h570 : (3.70 : ℝ) ≤ y5 := by linarith
    have hb5 : (3.70 : ℝ) ≤ y5 := h570
    -- euler at the (3.01, y5, 3.01) point
    have hflatE : (0 : ℝ) ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3)
        (3.01 * 3.01) (y5 * y5) (3.01 * 3.01) := by
      have e1 := eulerAX_anti_y4 (y1 * y1) (y2 * y2) (y3 * y3) (y5 * y5) (y6 * y6) hx1nn
        (u := 3.01 * 3.01) (v := y4 * y4) (hsq_le (by norm_num) h7 h8)
      have e3 := eulerAX_anti_y6 (y1 * y1) (y2 * y2) (y3 * y3) (3.01 * 3.01) (y5 * y5) hx3nn
        (u := 3.01 * 3.01) (v := y6 * y6) (hsq_le (by norm_num) h11 h12)
      linarith
    -- step 1: flatten y4 (M2 certificate)
    have step1 : taum y1 y2 y3 (3.01 : ℝ) y5 y6 ≤ taum y1 y2 y3 y4 y5 y6 := by
      apply flatten_y4 (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6 := y6)
        (a := (3.01 : ℝ)) (b := y4)
        (hy1 := h1) (hy1h := h2) (hy2 := h3) (hy2h := h4) (hy3 := h5) (hy3h := h6)
        (hy5 := h9) (hy5h := h10) (hy6 := h11) (hy6h := h12)
        (ha := by norm_num) (hab := h7) (hbh := h8)
      · intro t ht hth
        have he_t : (0 : ℝ) ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (y5 * y5) (y6 * y6) := by
          have e1 := eulerAX_anti_y4 (y1 * y1) (y2 * y2) (y3 * y3) (y5 * y5) (y6 * y6) hx1nn
            (u := t * t) (v := y4 * y4) (hsq_le ht hth h8)
          linarith
        exact supply (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (y5 * y5) (y6 * y6) hx13.1 hx13.2 hx23.1 hx23.2 hx33.1 hx33.2
          (hsqlo t ht) (hsqhi t ht (le_trans hth h8)) (hsqlo y5 h9) (hsqhi y5 h9 h10)
          (hsqlo y6 h11) (hsqhi y6 h11 h12) he_t
      · intro t ht hth
        exact PcertM2y4 hy h570 h10 h11 h12 t ht (le_trans hth h8)
    -- step 2: flatten y6 (M2 certificate)
    have step2 : taum y1 y2 y3 (3.01 : ℝ) y5 (3.01 : ℝ) ≤ taum y1 y2 y3 (3.01 : ℝ) y5 y6 := by
      apply flatten_y6 (y1 := y1) (y2 := y2) (y3 := y3) (y4 := (3.01 : ℝ)) (y5 := y5) (y6 := y6)
        (a := (3.01 : ℝ)) (b := y6)
        (hy1 := h1) (hy1h := h2) (hy2 := h3) (hy2h := h4) (hy3 := h5) (hy3h := h6)
        (hy4 := by norm_num) (hy4h := by norm_num) (hy5 := h9) (hy5h := h10)
        (ha := by norm_num) (hab := h11) (hbh := h12)
      · intro t ht hth
        have he_t : (0 : ℝ) ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (3.01 * 3.01) (y5 * y5) (t * t) := by
          have e1 := eulerAX_anti_y4 (y1 * y1) (y2 * y2) (y3 * y3) (y5 * y5) (y6 * y6) hx1nn
            (u := 3.01 * 3.01) (v := y4 * y4) (hsq_le (by norm_num) h7 h8)
          have e3 := eulerAX_anti_y6 (y1 * y1) (y2 * y2) (y3 * y3) (3.01 * 3.01) (y5 * y5) hx3nn
            (u := t * t) (v := y6 * y6) (hsq_le ht hth h12)
          linarith
        have hD := supply (y1 * y1) (y2 * y2) (y3 * y3) (3.01 * 3.01) (y5 * y5) (t * t) hx13.1 hx13.2 hx23.1 hx23.2 hx33.1 hx33.2
          (hsqlo (3.01 : ℝ) (by norm_num)) (hsqhi (3.01 : ℝ) (by norm_num) (by norm_num))
          (hsqlo y5 h9) (hsqhi y5 h9 h10)
          (hsqlo t ht) (hsqhi t ht (le_trans hth h12)) he_t
        rw [deltaX_sigma2]
        exact hD
      · intro t ht hth
        exact PcertM2y6 hy (by norm_num) (by norm_num) h570 h10 t ht (le_trans hth h12)
    -- Piece-B cover at (y1,y2,y3,y5)
    have hyB : rootBox111B.mem ![y1, y2, y3, y5] := by
      intro i
      fin_cases i
      · constructor
        · norm_num [rootBox111B, QR.toQ, Matrix.cons_val_zero]
          linarith [h1]
        · norm_num [rootBox111B, QR.toQ, Matrix.cons_val_zero]
          linarith [h2]
      · constructor
        · norm_num [rootBox111B, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith [h3]
        · norm_num [rootBox111B, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith [h4]
      · constructor
        · norm_num [rootBox111B, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          linarith [h5]
        · norm_num [rootBox111B, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          linarith [h6]
      · constructor
        · norm_num [rootBox111B, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Matrix.cons_val_fin_one]
          linarith [h570]
        · norm_num [rootBox111B, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Matrix.cons_val_fin_one]
          linarith [h10]
    rcases coverB ![y1, y2, y3, y5] hyB with hmain | heul
    · -- main leaf: align and conclude
      have hDflat : (0 : ℝ) < deltaX (y1 * y1) (y2 * y2) (y3 * y3)
          (3.01 * 3.01) (y5 * y5) (3.01 * 3.01) :=
        supply (y1 * y1) (y2 * y2) (y3 * y3) (3.01 * 3.01) (y5 * y5) (3.01 * 3.01) hx13.1 hx13.2 hx23.1 hx23.2 hx33.1 hx33.2
          (hsqlo _ (by norm_num)) (hsqhi _ (by norm_num) (by norm_num))
          (hsqlo y5 h9) (hsqhi y5 h9 h10)
          (hsqlo _ (by norm_num)) (hsqhi _ (by norm_num) (by norm_num)) hflatE
      have hflat : (0 : ℝ) < taum y1 y2 y3 (3.01 : ℝ) y5 (3.01 : ℝ) - (712 / 1000 : ℝ) := by
        rw [← targetMainB_eq (by linarith) (by linarith) (by linarith) hDflat]
        exact hmain
      exact Or.inl (by linarith [le_trans step2 step1])
    · -- euler leaf contradicts eulerAX ≥ 0 at the same point
      have heq := targetEulerB_eq (y1 := y1) (y2 := y2) (y3 := y3) (y5 := y5)
        (by linarith) (by linarith) (by linarith)
      rw [heq] at heul
      linarith [hflatE, heul]

#print axioms mainEstimate_7550003505_1_1_1_of_supply

end Kepler.Text.TaylorSecond.NLI6.Has1Family
