/-
Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgDeltaPos — lane `tsk-wkguesb-2d-close-w3`
(2026-12-09).

Domain positivity and box-bound kit for the WKGUESB 6D→2D bridge:
* `quad_concave_min` — endpoint minimum for concave quadratics (`a ≤ 0`);
* `wkg_deltaX_ge` / `wkg_deltaY_pos_y2` (and V4-permuted y3/y5/y6 variants via `WkgSym`):
  `2.55 ≤ deltaX` on `[7,8] × [4.0401,6.07] × [4,6.07] × [7,8] × [4,6.07]²`;
* `wkg_deltaX5_ge` / `wkg_deltaX5_pos`:
  `32 ≤ deltaX5` on `[7,8] × [4,6.07]² × [7,8] × [4,6.07]²`;
* `wkg_upsX_ge` / `wkg_upsX_pos`:
  `63 ≤ upsX` on `[7,8] × [4,6.07] × [4,6.07]`;
* box constant bounds connecting `2*hplus`, `Real.sqrt 8`, `2*hminus` to the exact
  rational cover box `[6627/2500, 1767767/625000]` and `[2, 15397/6250]`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgSym
import Kepler.Nli.Banks.Rest.NliBanks17
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace Wkg2D

open Kepler.Text

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## 1. Box constant bounds -/

theorem wkg_two_hplus_eq : (2 : ℝ) * hplus = 6627 / 2500 := by
  unfold hplus; norm_num

theorem wkg_sqrt8_le_hi : Real.sqrt 8 ≤ (1767767 : ℝ) / 625000 := by
  have h1 : (0 : ℝ) ≤ (1767767 : ℝ) / 625000 := by norm_num
  have h2 : (8 : ℝ) ≤ ((1767767 : ℝ) / 625000) ^ 2 := by norm_num
  exact (Real.sqrt_le_iff).mpr ⟨h1, h2⟩

theorem wkg_two_hminus_le_hi : 2 * hminus ≤ (15397 : ℝ) / 6250 := by
  have h := Kepler.NliBanks17.nb17_two_hminus_bounds.2
  linarith

theorem wkg_two_hminus_ge_lo : (2.4635 : ℝ) ≤ 2 * hminus :=
  Kepler.NliBanks17.nb17_two_hminus_bounds.1

theorem wkg_sq_long {y : ℝ} (hl : 2 * hplus ≤ y) (hh : y ≤ Real.sqrt 8) :
    (7 : ℝ) ≤ y * y ∧ y * y ≤ 8 := by
  have hl' : (2.6508 : ℝ) ≤ y := by rw [wkg_two_hplus_eq] at hl; linarith
  have hsq8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hy0 : (0 : ℝ) ≤ y := by linarith
  constructor
  · have hmul : (2.6508 : ℝ) * 2.6508 ≤ y * y := mul_le_mul hl' hl' (by norm_num) hy0
    linarith [show (7 : ℝ) ≤ (2.6508 : ℝ) * 2.6508 by norm_num]
  · have hmul : y * y ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul hh hh hy0 (Real.sqrt_nonneg 8)
    linarith [hsq8]

theorem wkg_sq_short {y : ℝ} (hl : (2 : ℝ) ≤ y) (hh : y ≤ (15397 : ℝ) / 6250) :
    (4 : ℝ) ≤ y * y ∧ y * y ≤ (607 : ℝ) / 100 := by
  have hy0 : (0 : ℝ) ≤ y := by linarith
  constructor
  · have hmul : (2 : ℝ) * 2 ≤ y * y := mul_le_mul hl hl (by norm_num) hy0
    linarith
  · have hmul : y * y ≤ ((15397 : ℝ) / 6250) * ((15397 : ℝ) / 6250) :=
      mul_le_mul hh hh hy0 (by norm_num)
    linarith [show ((15397 : ℝ) / 6250) * ((15397 : ℝ) / 6250) ≤ (607 : ℝ) / 100 by norm_num]

theorem wkg_sq_short201 {y : ℝ} (hl : (2.01 : ℝ) ≤ y) (hh : y ≤ (15397 : ℝ) / 6250) :
    (40401 : ℝ) / 10000 ≤ y * y ∧ y * y ≤ (607 : ℝ) / 100 := by
  have hy0 : (0 : ℝ) ≤ y := by linarith
  constructor
  · have hmul : (2.01 : ℝ) * 2.01 ≤ y * y := mul_le_mul hl hl (by norm_num) hy0
    linarith [show (40401 : ℝ) / 10000 = (2.01 : ℝ) * 2.01 by norm_num]
  · exact (wkg_sq_short (by linarith) hh).2

/-! ## 2. Concave-quadratic endpoint minimum -/

/-- A quadratic `a t² + b t + c` with `a ≤ 0` (including affine `a = 0`) attains
its minimum on `[lo, hi]` at an endpoint. -/
theorem quad_concave_min {a b c lo hi t m : ℝ} (ha : a ≤ 0) (hl : lo ≤ t) (hh : t ≤ hi)
    (hlo : m ≤ a * lo * lo + b * lo + c) (hhi : m ≤ a * hi * hi + b * hi + c) :
    m ≤ a * t * t + b * t + c := by
  rcases eq_or_lt_of_le (le_trans hl hh) with heq | hlt
  · have htl : t = lo := le_antisymm (heq ▸ hh) hl
    rwa [htl]
  · have hpos : 0 < hi - lo := sub_pos.mpr hlt
    have hrem : 0 ≤ (-a) * (hi - lo) * (t - lo) * (hi - t) :=
      mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr ha) (le_of_lt hpos))
        (sub_nonneg.mpr hl)) (sub_nonneg.mpr hh)
    have hid : (hi - lo) * (a * t * t + b * t + c) =
        (hi - t) * (a * lo * lo + b * lo + c) + (t - lo) * (a * hi * hi + b * hi + c) +
        (-a) * (hi - lo) * (t - lo) * (hi - t) := by ring
    have h1 : (hi - t) * m ≤ (hi - t) * (a * lo * lo + b * lo + c) :=
      mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hh)
    have h2 : (t - lo) * m ≤ (t - lo) * (a * hi * hi + b * hi + c) :=
      mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr hl)
    have hmul : (hi - lo) * m ≤ (hi - lo) * (a * t * t + b * t + c) := by linarith
    exact le_of_mul_le_mul_left hmul hpos

private def pick (lo hi : ℝ) (b : Bool) : ℝ := if b then hi else lo

private theorem pick_nonneg {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : lo ≤ hi) (b : Bool) :
    0 ≤ pick lo hi b := by
  cases b <;> simp only [pick, Bool.false_eq_true, ↓reduceIte] <;> linarith

/-! ## 3. Coordinatewise concavity of `deltaX` -/

private theorem deltaX_min_x1 {lo hi x1 x2 x3 x4 x5 x6 m : ℝ}
    (hx4 : 0 ≤ x4) (hl : lo ≤ x1) (hh : x1 ≤ hi)
    (hlo : m ≤ deltaX lo x2 x3 x4 x5 x6) (hhi : m ≤ deltaX hi x2 x3 x4 x5 x6) :
    m ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  let a := -x4
  let b := x4 * (x2 + x3 - x4 + x5 + x6) + x2 * x5 + x3 * x6 - x3 * x5 - x2 * x6
  let c := x2 * x5 * (-x2 + x3 + x4 - x5 + x6) + x3 * x6 * (x2 - x3 + x4 + x5 - x6)
      - x2 * x3 * x4 - x4 * x5 * x6
  have heq : ∀ t, deltaX t x2 x3 x4 x5 x6 = a * t * t + b * t + c := by
    intro t; simp only [deltaX, a, b, c]; ring
  rw [heq] at hlo hhi ⊢
  exact quad_concave_min (neg_nonpos.mpr hx4) hl hh hlo hhi

private theorem deltaX_min_x2 {lo hi x1 x2 x3 x4 x5 x6 m : ℝ}
    (hx5 : 0 ≤ x5) (hl : lo ≤ x2) (hh : x2 ≤ hi)
    (hlo : m ≤ deltaX x1 lo x3 x4 x5 x6) (hhi : m ≤ deltaX x1 hi x3 x4 x5 x6) :
    m ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  let a := -x5
  let b := x5 * (x1 + x3 + x4 - x5 + x6) + x1 * x4 + x3 * x6 - x3 * x4 - x1 * x6
  let c := x1 * x4 * (-x1 + x3 - x4 + x5 + x6) + x3 * x6 * (x1 - x3 + x4 + x5 - x6)
      - x1 * x3 * x5 - x4 * x5 * x6
  have heq : ∀ t, deltaX x1 t x3 x4 x5 x6 = a * t * t + b * t + c := by
    intro t; simp only [deltaX, a, b, c]; ring
  rw [heq] at hlo hhi ⊢
  exact quad_concave_min (neg_nonpos.mpr hx5) hl hh hlo hhi

private theorem deltaX_min_x3 {lo hi x1 x2 x3 x4 x5 x6 m : ℝ}
    (hx6 : 0 ≤ x6) (hl : lo ≤ x3) (hh : x3 ≤ hi)
    (hlo : m ≤ deltaX x1 x2 lo x4 x5 x6) (hhi : m ≤ deltaX x1 x2 hi x4 x5 x6) :
    m ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  let a := -x6
  let b := x6 * (x1 + x2 + x4 + x5 - x6) + x1 * x4 + x2 * x5 - x2 * x4 - x1 * x5
  let c := x1 * x4 * (-x1 + x2 - x4 + x5 + x6) + x2 * x5 * (x1 - x2 + x4 - x5 + x6)
      - x1 * x2 * x6 - x4 * x5 * x6
  have heq : ∀ t, deltaX x1 x2 t x4 x5 x6 = a * t * t + b * t + c := by
    intro t; simp only [deltaX, a, b, c]; ring
  rw [heq] at hlo hhi ⊢
  exact quad_concave_min (neg_nonpos.mpr hx6) hl hh hlo hhi

private theorem deltaX_min_x4 {lo hi x1 x2 x3 x4 x5 x6 m : ℝ}
    (hx1 : 0 ≤ x1) (hl : lo ≤ x4) (hh : x4 ≤ hi)
    (hlo : m ≤ deltaX x1 x2 x3 lo x5 x6) (hhi : m ≤ deltaX x1 x2 x3 hi x5 x6) :
    m ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  let a := -x1
  let b := x1 * (-x1 + x2 + x3 + x5 + x6) + x2 * x5 + x3 * x6 - x2 * x3 - x5 * x6
  let c := x2 * x5 * (x1 - x2 + x3 - x5 + x6) + x3 * x6 * (x1 + x2 - x3 + x5 - x6)
      - x1 * x3 * x5 - x1 * x2 * x6
  have heq : ∀ t, deltaX x1 x2 x3 t x5 x6 = a * t * t + b * t + c := by
    intro t; simp only [deltaX, a, b, c]; ring
  rw [heq] at hlo hhi ⊢
  exact quad_concave_min (neg_nonpos.mpr hx1) hl hh hlo hhi

private theorem deltaX_min_x5 {lo hi x1 x2 x3 x4 x5 x6 m : ℝ}
    (hx2 : 0 ≤ x2) (hl : lo ≤ x5) (hh : x5 ≤ hi)
    (hlo : m ≤ deltaX x1 x2 x3 x4 lo x6) (hhi : m ≤ deltaX x1 x2 x3 x4 hi x6) :
    m ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  let a := -x2
  let b := x2 * (x1 - x2 + x3 + x4 + x6) + x1 * x4 + x3 * x6 - x1 * x3 - x4 * x6
  let c := x1 * x4 * (-x1 + x2 + x3 - x4 + x6) + x3 * x6 * (x1 + x2 - x3 + x4 - x6)
      - x2 * x3 * x4 - x1 * x2 * x6
  have heq : ∀ t, deltaX x1 x2 x3 x4 t x6 = a * t * t + b * t + c := by
    intro t; simp only [deltaX, a, b, c]; ring
  rw [heq] at hlo hhi ⊢
  exact quad_concave_min (neg_nonpos.mpr hx2) hl hh hlo hhi

private theorem deltaX_min_x6 {lo hi x1 x2 x3 x4 x5 x6 m : ℝ}
    (hx3 : 0 ≤ x3) (hl : lo ≤ x6) (hh : x6 ≤ hi)
    (hlo : m ≤ deltaX x1 x2 x3 x4 x5 lo) (hhi : m ≤ deltaX x1 x2 x3 x4 x5 hi) :
    m ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  let a := -x3
  let b := x3 * (x1 + x2 - x3 + x4 + x5) + x1 * x4 + x2 * x5 - x1 * x2 - x4 * x5
  let c := x1 * x4 * (-x1 + x2 + x3 - x4 + x5) + x2 * x5 * (x1 - x2 + x3 + x4 - x5)
      - x2 * x3 * x4 - x1 * x3 * x5
  have heq : ∀ t, deltaX x1 x2 x3 x4 x5 t = a * t * t + b * t + c := by
    intro t; simp only [deltaX, a, b, c]; ring
  rw [heq] at hlo hhi ⊢
  exact quad_concave_min (neg_nonpos.mpr hx3) hl hh hlo hhi

private theorem deltaX_box_ge {lo1 hi1 lo2 hi2 lo3 hi3 lo4 hi4 lo5 hi5 lo6 hi6 m : ℝ}
    (hlo1 : 0 ≤ lo1) (hlo2 : 0 ≤ lo2) (hlo3 : 0 ≤ lo3)
    (hlo4 : 0 ≤ lo4) (hlo5 : 0 ≤ lo5) (hlo6 : 0 ≤ lo6)
    (hcor : ∀ c1 c2 c3 c4 c5 c6 : Bool,
      m ≤ deltaX (pick lo1 hi1 c1) (pick lo2 hi2 c2) (pick lo3 hi3 c3)
                 (pick lo4 hi4 c4) (pick lo5 hi5 c5) (pick lo6 hi6 c6))
    {x1 x2 x3 x4 x5 x6 : ℝ}
    (h1l : lo1 ≤ x1) (h1h : x1 ≤ hi1) (h2l : lo2 ≤ x2) (h2h : x2 ≤ hi2)
    (h3l : lo3 ≤ x3) (h3h : x3 ≤ hi3) (h4l : lo4 ≤ x4) (h4h : x4 ≤ hi4)
    (h5l : lo5 ≤ x5) (h5h : x5 ≤ hi5) (h6l : lo6 ≤ x6) (h6h : x6 ≤ hi6) :
    m ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have s6 : ∀ c1 c2 c3 c4 c5 : Bool,
      m ≤ deltaX (pick lo1 hi1 c1) (pick lo2 hi2 c2) (pick lo3 hi3 c3)
                 (pick lo4 hi4 c4) (pick lo5 hi5 c5) x6 := fun c1 c2 c3 c4 c5 =>
    deltaX_min_x6 (pick_nonneg hlo3 (le_trans h3l h3h) c3) h6l h6h
      (hcor c1 c2 c3 c4 c5 false) (hcor c1 c2 c3 c4 c5 true)
  have s5 : ∀ c1 c2 c3 c4 : Bool,
      m ≤ deltaX (pick lo1 hi1 c1) (pick lo2 hi2 c2) (pick lo3 hi3 c3)
                 (pick lo4 hi4 c4) x5 x6 := fun c1 c2 c3 c4 =>
    deltaX_min_x5 (pick_nonneg hlo2 (le_trans h2l h2h) c2) h5l h5h
      (s6 c1 c2 c3 c4 false) (s6 c1 c2 c3 c4 true)
  have s4 : ∀ c1 c2 c3 : Bool,
      m ≤ deltaX (pick lo1 hi1 c1) (pick lo2 hi2 c2) (pick lo3 hi3 c3)
                 x4 x5 x6 := fun c1 c2 c3 =>
    deltaX_min_x4 (pick_nonneg hlo1 (le_trans h1l h1h) c1) h4l h4h
      (s5 c1 c2 c3 false) (s5 c1 c2 c3 true)
  have s3 : ∀ c1 c2 : Bool,
      m ≤ deltaX (pick lo1 hi1 c1) (pick lo2 hi2 c2) x3 x4 x5 x6 := fun c1 c2 =>
    deltaX_min_x3 (le_trans hlo6 h6l) h3l h3h (s4 c1 c2 false) (s4 c1 c2 true)
  have s2 : ∀ c1 : Bool,
      m ≤ deltaX (pick lo1 hi1 c1) x2 x3 x4 x5 x6 := fun c1 =>
    deltaX_min_x2 (le_trans hlo5 h5l) h2l h2h (s3 c1 false) (s3 c1 true)
  exact deltaX_min_x1 (le_trans hlo4 h4l) h1l h1h (s2 false) (s2 true)

/-- `2.55 ≤ deltaX` on `[7,8] × [4.0401,6.07] × [4,6.07] × [7,8] × [4,6.07]²`. -/
theorem wkg_deltaX_ge {x1 x2 x3 x4 x5 x6 : ℝ}
    (h1l : (7 : ℝ) ≤ x1) (h1h : x1 ≤ 8)
    (h2l : (40401 : ℝ) / 10000 ≤ x2) (h2h : x2 ≤ (607 : ℝ) / 100)
    (h3l : (4 : ℝ) ≤ x3) (h3h : x3 ≤ (607 : ℝ) / 100)
    (h4l : (7 : ℝ) ≤ x4) (h4h : x4 ≤ 8)
    (h5l : (4 : ℝ) ≤ x5) (h5h : x5 ≤ (607 : ℝ) / 100)
    (h6l : (4 : ℝ) ≤ x6) (h6h : x6 ≤ (607 : ℝ) / 100) :
    (255 : ℝ) / 100 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  refine deltaX_box_ge (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
    h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  intro c1 c2 c3 c4 c5 c6
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> cases c6 <;>
    norm_num [pick, deltaX]

/-- `deltaY > 0` on the WKGUESB box when `y2 ≥ 2.01`. -/
theorem wkg_deltaY_pos_y2 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1l : 2 * hplus ≤ y1) (h1h : y1 ≤ Real.sqrt 8)
    (h2l : (2.01 : ℝ) ≤ y2) (h2h : y2 ≤ (15397 : ℝ) / 6250)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ (15397 : ℝ) / 6250)
    (h4l : 2 * hplus ≤ y4) (h4h : y4 ≤ Real.sqrt 8)
    (h5l : (2 : ℝ) ≤ y5) (h5h : y5 ≤ (15397 : ℝ) / 6250)
    (h6l : (2 : ℝ) ≤ y6) (h6h : y6 ≤ (15397 : ℝ) / 6250) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  have q1 := wkg_sq_long h1l h1h
  have q2 := wkg_sq_short201 h2l h2h
  have q3 := wkg_sq_short h3l h3h
  have q4 := wkg_sq_long h4l h4h
  have q5 := wkg_sq_short h5l h5h
  have q6 := wkg_sq_short h6l h6h
  have hd := wkg_deltaX_ge q1.1 q1.2 q2.1 q2.2 q3.1 q3.2 q4.1 q4.2 q5.1 q5.2 q6.1 q6.2
  show 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
  linarith

/-- V4-permuted variant: `deltaY > 0` when `y3 ≥ 2.01` (used in the `y3` reduction). -/
theorem wkg_deltaY_pos_y3 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1l : 2 * hplus ≤ y1) (h1h : y1 ≤ Real.sqrt 8)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ (15397 : ℝ) / 6250)
    (h3l : (2.01 : ℝ) ≤ y3) (h3h : y3 ≤ (15397 : ℝ) / 6250)
    (h4l : 2 * hplus ≤ y4) (h4h : y4 ≤ Real.sqrt 8)
    (h5l : (2 : ℝ) ≤ y5) (h5h : y5 ≤ (15397 : ℝ) / 6250)
    (h6l : (2 : ℝ) ≤ y6) (h6h : y6 ≤ (15397 : ℝ) / 6250) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  have h := wkg_deltaY_pos_y2 h1l h1h h3l h3h h2l h2h h4l h4h h6l h6h h5l h5h
  simpa only [deltaY, deltaX_s23] using h

/-- V4-permuted variant: `deltaY > 0` when `y5 ≥ 2.01` (used in the `y5` reduction). -/
theorem wkg_deltaY_pos_y5 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1l : 2 * hplus ≤ y1) (h1h : y1 ≤ Real.sqrt 8)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ (15397 : ℝ) / 6250)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ (15397 : ℝ) / 6250)
    (h4l : 2 * hplus ≤ y4) (h4h : y4 ≤ Real.sqrt 8)
    (h5l : (2.01 : ℝ) ≤ y5) (h5h : y5 ≤ (15397 : ℝ) / 6250)
    (h6l : (2 : ℝ) ≤ y6) (h6h : y6 ≤ (15397 : ℝ) / 6250) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  have h := wkg_deltaY_pos_y2 h1l h1h h5l h5h h6l h6h h4l h4h h2l h2h h3l h3h
  simpa only [deltaY, deltaX_rho] using h

/-- V4-permuted variant: `deltaY > 0` when `y6 ≥ 2.01` (used in the `y6` reduction). -/
theorem wkg_deltaY_pos_y6 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1l : 2 * hplus ≤ y1) (h1h : y1 ≤ Real.sqrt 8)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ (15397 : ℝ) / 6250)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ (15397 : ℝ) / 6250)
    (h4l : 2 * hplus ≤ y4) (h4h : y4 ≤ Real.sqrt 8)
    (h5l : (2 : ℝ) ≤ y5) (h5h : y5 ≤ (15397 : ℝ) / 6250)
    (h6l : (2.01 : ℝ) ≤ y6) (h6h : y6 ≤ (15397 : ℝ) / 6250) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  have h := wkg_deltaY_pos_y2 h1l h1h h6l h6h h5l h5h h4l h4h h3l h3h h2l h2h
  simpa only [deltaY, deltaX_s01] using h

/-! ## 4. Coordinatewise concavity of `deltaX5` (all `x2..x6 ∈ [4, 6.07]`) -/

private theorem deltaX5_min_x1 {lo hi x1 x2 x3 x4 x5 x6 m : ℝ}
    (hl : lo ≤ x1) (hh : x1 ≤ hi)
    (hlo : m ≤ deltaX5 lo x2 x3 x4 x5 x6) (hhi : m ≤ deltaX5 hi x2 x3 x4 x5 x6) :
    m ≤ deltaX5 x1 x2 x3 x4 x5 x6 := by
  let b := -x3 + x4 + x2
  let c := -x2 * x5 + x3 * x6 - x4 * x6 + x2 * (-x2 + x3 + x4 - x5 + x6)
  have heq : ∀ t, deltaX5 t x2 x3 x4 x5 x6 = 0 * t * t + b * t + c := by
    intro t; simp only [deltaX5, b, c]; ring
  rw [heq] at hlo hhi ⊢
  exact quad_concave_min le_rfl hl hh hlo hhi

private theorem deltaX5_min_x2 {lo hi x1 x2 x3 x4 x5 x6 m : ℝ}
    (hl : lo ≤ x2) (hh : x2 ≤ hi)
    (hlo : m ≤ deltaX5 x1 lo x3 x4 x5 x6) (hhi : m ≤ deltaX5 x1 hi x3 x4 x5 x6) :
    m ≤ deltaX5 x1 x2 x3 x4 x5 x6 := by
  let b := x1 + x3 + x4 - 2 * x5 + x6
  let c := -x1 * x3 + x1 * x4 + x3 * x6 - x4 * x6
  have heq : ∀ t, deltaX5 x1 t x3 x4 x5 x6 = (-1) * t * t + b * t + c := by
    intro t; simp only [deltaX5, b, c]; ring
  rw [heq] at hlo hhi ⊢
  exact quad_concave_min (by norm_num) hl hh hlo hhi

private theorem deltaX5_min_x3 {lo hi x1 x2 x3 x4 x5 x6 m : ℝ}
    (hl : lo ≤ x3) (hh : x3 ≤ hi)
    (hlo : m ≤ deltaX5 x1 x2 lo x4 x5 x6) (hhi : m ≤ deltaX5 x1 x2 hi x4 x5 x6) :
    m ≤ deltaX5 x1 x2 x3 x4 x5 x6 := by
  let b := -x1 + x6 + x2
  let c := x1 * x4 - x2 * x5 - x4 * x6 + x2 * (x1 - x2 + x4 - x5 + x6)
  have heq : ∀ t, deltaX5 x1 x2 t x4 x5 x6 = 0 * t * t + b * t + c := by
    intro t; simp only [deltaX5, b, c]; ring
  rw [heq] at hlo hhi ⊢
  exact quad_concave_min le_rfl hl hh hlo hhi

private theorem deltaX5_min_x4 {lo hi x1 x2 x3 x4 x5 x6 m : ℝ}
    (hl : lo ≤ x4) (hh : x4 ≤ hi)
    (hlo : m ≤ deltaX5 x1 x2 x3 lo x5 x6) (hhi : m ≤ deltaX5 x1 x2 x3 hi x5 x6) :
    m ≤ deltaX5 x1 x2 x3 x4 x5 x6 := by
  let b := x1 - x6 + x2
  let c := -x1 * x3 - x2 * x5 + x3 * x6 + x2 * (x1 - x2 + x3 - x5 + x6)
  have heq : ∀ t, deltaX5 x1 x2 x3 t x5 x6 = 0 * t * t + b * t + c := by
    intro t; simp only [deltaX5, b, c]; ring
  rw [heq] at hlo hhi ⊢
  exact quad_concave_min le_rfl hl hh hlo hhi

private theorem deltaX5_min_x5 {lo hi x1 x2 x3 x4 x5 x6 m : ℝ}
    (hl : lo ≤ x5) (hh : x5 ≤ hi)
    (hlo : m ≤ deltaX5 x1 x2 x3 x4 lo x6) (hhi : m ≤ deltaX5 x1 x2 x3 x4 hi x6) :
    m ≤ deltaX5 x1 x2 x3 x4 x5 x6 := by
  let b := -2 * x2
  let c := -x1 * x3 + x1 * x4 + x3 * x6 - x4 * x6 + x2 * (x1 - x2 + x3 + x4 + x6)
  have heq : ∀ t, deltaX5 x1 x2 x3 x4 t x6 = 0 * t * t + b * t + c := by
    intro t; simp only [deltaX5, b, c]; ring
  rw [heq] at hlo hhi ⊢
  exact quad_concave_min le_rfl hl hh hlo hhi

private theorem deltaX5_min_x6 {lo hi x1 x2 x3 x4 x5 x6 m : ℝ}
    (hl : lo ≤ x6) (hh : x6 ≤ hi)
    (hlo : m ≤ deltaX5 x1 x2 x3 x4 x5 lo) (hhi : m ≤ deltaX5 x1 x2 x3 x4 x5 hi) :
    m ≤ deltaX5 x1 x2 x3 x4 x5 x6 := by
  let b := x3 - x4 + x2
  let c := -x1 * x3 + x1 * x4 - x2 * x5 + x2 * (x1 - x2 + x3 + x4 - x5)
  have heq : ∀ t, deltaX5 x1 x2 x3 x4 x5 t = 0 * t * t + b * t + c := by
    intro t; simp only [deltaX5, b, c]; ring
  rw [heq] at hlo hhi ⊢
  exact quad_concave_min le_rfl hl hh hlo hhi

/-- `32 ≤ deltaX5` on `[7,8] × [4,6.07]² × [7,8] × [4,6.07]²`. -/
theorem wkg_deltaX5_ge {x1 x2 x3 x4 x5 x6 : ℝ}
    (h1l : (7 : ℝ) ≤ x1) (h1h : x1 ≤ 8)
    (h2l : (4 : ℝ) ≤ x2) (h2h : x2 ≤ (607 : ℝ) / 100)
    (h3l : (4 : ℝ) ≤ x3) (h3h : x3 ≤ (607 : ℝ) / 100)
    (h4l : (7 : ℝ) ≤ x4) (h4h : x4 ≤ 8)
    (h5l : (4 : ℝ) ≤ x5) (h5h : x5 ≤ (607 : ℝ) / 100)
    (h6l : (4 : ℝ) ≤ x6) (h6h : x6 ≤ (607 : ℝ) / 100) :
    (32 : ℝ) ≤ deltaX5 x1 x2 x3 x4 x5 x6 := by
  have hcor : ∀ c1 c2 c3 c4 c5 c6 : Bool,
      (32 : ℝ) ≤ deltaX5 (pick 7 8 c1) (pick 4 (607 / 100) c2) (pick 4 (607 / 100) c3)
                         (pick 7 8 c4) (pick 4 (607 / 100) c5) (pick 4 (607 / 100) c6) := by
    intro c1 c2 c3 c4 c5 c6
    cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> cases c6 <;>
      norm_num [pick, deltaX5]
  have s6 : ∀ c1 c2 c3 c4 c5 : Bool,
      (32 : ℝ) ≤ deltaX5 (pick 7 8 c1) (pick 4 (607 / 100) c2) (pick 4 (607 / 100) c3)
                         (pick 7 8 c4) (pick 4 (607 / 100) c5) x6 := fun c1 c2 c3 c4 c5 =>
    deltaX5_min_x6 h6l h6h (hcor c1 c2 c3 c4 c5 false) (hcor c1 c2 c3 c4 c5 true)
  have s5 : ∀ c1 c2 c3 c4 : Bool,
      (32 : ℝ) ≤ deltaX5 (pick 7 8 c1) (pick 4 (607 / 100) c2) (pick 4 (607 / 100) c3)
                         (pick 7 8 c4) x5 x6 := fun c1 c2 c3 c4 =>
    deltaX5_min_x5 h5l h5h (s6 c1 c2 c3 c4 false) (s6 c1 c2 c3 c4 true)
  have s4 : ∀ c1 c2 c3 : Bool,
      (32 : ℝ) ≤ deltaX5 (pick 7 8 c1) (pick 4 (607 / 100) c2) (pick 4 (607 / 100) c3)
                         x4 x5 x6 := fun c1 c2 c3 =>
    deltaX5_min_x4 h4l h4h (s5 c1 c2 c3 false) (s5 c1 c2 c3 true)
  have s3 : ∀ c1 c2 : Bool,
      (32 : ℝ) ≤ deltaX5 (pick 7 8 c1) (pick 4 (607 / 100) c2) x3 x4 x5 x6 := fun c1 c2 =>
    deltaX5_min_x3 h3l h3h (s4 c1 c2 false) (s4 c1 c2 true)
  have s2 : ∀ c1 : Bool,
      (32 : ℝ) ≤ deltaX5 (pick 7 8 c1) x2 x3 x4 x5 x6 := fun c1 =>
    deltaX5_min_x2 h2l h2h (s3 c1 false) (s3 c1 true)
  exact deltaX5_min_x1 h1l h1h (s2 false) (s2 true)

theorem wkg_deltaX5_pos {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1l : 2 * hplus ≤ y1) (h1h : y1 ≤ Real.sqrt 8)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ (15397 : ℝ) / 6250)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ (15397 : ℝ) / 6250)
    (h4l : 2 * hplus ≤ y4) (h4h : y4 ≤ Real.sqrt 8)
    (h5l : (2 : ℝ) ≤ y5) (h5h : y5 ≤ (15397 : ℝ) / 6250)
    (h6l : (2 : ℝ) ≤ y6) (h6h : y6 ≤ (15397 : ℝ) / 6250) :
    0 < deltaX5 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
  have q1 := wkg_sq_long h1l h1h
  have q2 := wkg_sq_short h2l h2h
  have q3 := wkg_sq_short h3l h3h
  have q4 := wkg_sq_long h4l h4h
  have q5 := wkg_sq_short h5l h5h
  have q6 := wkg_sq_short h6l h6h
  have hd := wkg_deltaX5_ge q1.1 q1.2 q2.1 q2.2 q3.1 q3.2 q4.1 q4.2 q5.1 q5.2 q6.1 q6.2
  linarith

/-! ## 5. Coordinatewise concavity of `upsX` -/

private theorem upsX_min_1 {lo hi a b c m : ℝ} (hl : lo ≤ a) (hh : a ≤ hi)
    (hlo : m ≤ upsX lo b c) (hhi : m ≤ upsX hi b c) : m ≤ upsX a b c := by
  have heq : ∀ t, upsX t b c = (-1) * t * t + (2 * b + 2 * c) * t + (-b * b - c * c + 2 * b * c) := by
    intro t; simp only [upsX]; ring
  rw [heq] at hlo hhi ⊢
  exact quad_concave_min (by norm_num) hl hh hlo hhi

private theorem upsX_min_2 {lo hi a b c m : ℝ} (hl : lo ≤ b) (hh : b ≤ hi)
    (hlo : m ≤ upsX a lo c) (hhi : m ≤ upsX a hi c) : m ≤ upsX a b c := by
  have heq : ∀ t, upsX a t c = (-1) * t * t + (2 * a + 2 * c) * t + (-a * a - c * c + 2 * a * c) := by
    intro t; simp only [upsX]; ring
  rw [heq] at hlo hhi ⊢
  exact quad_concave_min (by norm_num) hl hh hlo hhi

private theorem upsX_min_3 {lo hi a b c m : ℝ} (hl : lo ≤ c) (hh : c ≤ hi)
    (hlo : m ≤ upsX a b lo) (hhi : m ≤ upsX a b hi) : m ≤ upsX a b c := by
  have heq : ∀ t, upsX a b t = (-1) * t * t + (2 * a + 2 * b) * t + (-a * a - b * b + 2 * a * b) := by
    intro t; simp only [upsX]; ring
  rw [heq] at hlo hhi ⊢
  exact quad_concave_min (by norm_num) hl hh hlo hhi

/-- `63 ≤ upsX a b c` on `[7,8] × [4,6.07] × [4,6.07]`. -/
theorem wkg_upsX_ge {a b c : ℝ}
    (hal : (7 : ℝ) ≤ a) (hah : a ≤ 8)
    (hbl : (4 : ℝ) ≤ b) (hbh : b ≤ (607 : ℝ) / 100)
    (hcl : (4 : ℝ) ≤ c) (hch : c ≤ (607 : ℝ) / 100) :
    (63 : ℝ) ≤ upsX a b c := by
  have hcor : ∀ c1 c2 c3 : Bool,
      (63 : ℝ) ≤ upsX (pick 7 8 c1) (pick 4 (607 / 100) c2) (pick 4 (607 / 100) c3) := by
    intro c1 c2 c3
    cases c1 <;> cases c2 <;> cases c3 <;> norm_num [pick, upsX]
  have s3 : ∀ c1 c2 : Bool, (63 : ℝ) ≤ upsX (pick 7 8 c1) (pick 4 (607 / 100) c2) c := fun c1 c2 =>
    upsX_min_3 hcl hch (hcor c1 c2 false) (hcor c1 c2 true)
  have s2 : ∀ c1 : Bool, (63 : ℝ) ≤ upsX (pick 7 8 c1) b c := fun c1 =>
    upsX_min_2 hbl hbh (s3 c1 false) (s3 c1 true)
  exact upsX_min_1 hal hah (s2 false) (s2 true)

theorem wkg_upsX_pos {y1 y2 y6 : ℝ}
    (h1l : 2 * hplus ≤ y1) (h1h : y1 ≤ Real.sqrt 8)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ (15397 : ℝ) / 6250)
    (h6l : (2 : ℝ) ≤ y6) (h6h : y6 ≤ (15397 : ℝ) / 6250) :
    0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) := by
  have q1 := wkg_sq_long h1l h1h
  have q2 := wkg_sq_short h2l h2h
  have q6 := wkg_sq_short h6l h6h
  have hu := wkg_upsX_ge q1.1 q1.2 q2.1 q2.2 q6.1 q6.2
  linarith

#print axioms wkg_deltaY_pos_y2
#print axioms wkg_deltaY_pos_y3
#print axioms wkg_deltaY_pos_y5
#print axioms wkg_deltaY_pos_y6
#print axioms wkg_deltaX5_pos
#print axioms wkg_upsX_pos

end Wkg2D
end NLI6
end Kepler.Text.TaylorSecond
