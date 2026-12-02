/-
Kepler.Text.TaylorCert.OxAtanBridge — lane `ox-atan2-bridge-w1` (2026-12-03).

**Semantic bridge kit for the 42 Ox `atan2`/`dih` debts** (the checker side is
the landed `NliUnifiedX.nliCheckWithX` / `nliValidAWithX`; this module is the
real-analysis bridge *outside* the checker).

Contents (all pure additions; no statement/definition is modified):

* `dihXf_eq_atn` / `dihY_eq_atn` — the (★) identity
  `dihXf = π/2 + arctan (−Δ4 · (√(4·x1·Δ))⁻¹)` for `x1 > 0`, `Δ > 0`
  (this is `atn2_eq_arctan` + `div_eq_mul_inv`; the arctan form is the one the
  tag-11 wide-`atan` DAG evaluates);
* the two arm forms `dihXf_eq_atn_sub` / `dihXf_eq_atn_add` (`Δ4 ≥ 0` and
  `Δ4 ≤ 0`), matching the tag-11 value/derivative brackets per sign;
* `atn2_zero_of_pos` / `atn2_zero_of_neg` / `atn2_zero_of_eq` and the `Δ ≤ 0`
  constant branches `dihXf_eq_zero_of_delta_nonpos` (`Δ4 > 0` → `0`),
  `dihXf_eq_pi_of_delta_nonpos` (`Δ4 < 0` → `π`),
  `dihXf_eq_three_pi_half_of_delta_nonpos` (`Δ4 = 0` → `3π/2`), plus
  `dihXf_nonneg` (all branches) — the 7 `Delta <= 0` debts;
* `lmfun_eq_lin` / `lmfun_eq_zero` — the rational-threshold piecewise
  (`lmfun h = (h0 − h)·(50/13)` for `1 ≤ h ≤ h0`; `0` above `h0`) — the 36
  `lmfun(2.52)` debts (`h = y_i/2`, `y_i ≤ 2hminus < 2h0 = 2.52`);
* `h0cut_eq_one` / `h0cut_eq_zero` / `h0cut_eq_one_or_zero` — the 5 `h0cut`
  debts' cell-split cover statement (`h0cut x ∈ {1, 0}` with the exact cut
  `x ≤ 2*h0`);
* `bump_range` — the 1 `bump` debt's interval cover statement
  (`h ∈ [h0, hplus] → bump h ∈ [0, 0.005]`);
* `mul_matan_sq` — the tag-8 arm-1 identity `u · matan (u²) = arctan u`
  (both signs; the `u·matan(u²)=atan(u)` key from `ATAN2_ENCODING.md` §4);
* `arctan_eq_half_pi_sub_arctan_inv` / `arctan_eq_neg_half_pi_sub_arctan_inv`
  — the B/C reciprocal arms (`|t| > 1` cells);
* `deltaX_ge_50_of_ybox` — `Δ > 0` on the rational y-box
  `[2.4627328, 2.6508] × [2, 2.463509]^5` (the `2hminus`/`2hplus` inner box of
  the `[2hmin,2hplus]×[2,2hmin]^5` family), via the landed
  `Kepler.NliBanks5.dX_box_ge_wide`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxHeartbeats` is
elaboration-only.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.Common
import Kepler.Text.PackingAuto21
import Kepler.Text.IneqClosureDefs

set_option maxHeartbeats 2000000

namespace Kepler.Text.OxAtanBridge

open Kepler.Text
open Kepler.Text.TaylorSecond.NLI6.T11Pilot (atn2_eq_arctan)

set_option autoImplicit false

/-! ## 1. The (★) `dihXf`/`dihY` → single `arctan` bridge -/

/-- **The (★) bridge**: for `x1 > 0` and `Δ > 0`,
`dihXf = π/2 + arctan (−Δ4 / √(4·x1·Δ))`, written in the `mul`/`inv` shape the
tag-11 DAG evaluates (`a / b = a * b⁻¹`). -/
theorem dihXf_eq_atn {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1)
    (hΔ : 0 < deltaX x1 x2 x3 x4 x5 x6) :
    dihXf x1 x2 x3 x4 x5 x6 =
      Real.pi / 2 + Real.arctan ((-(deltaX4 x1 x2 x3 x4 x5 x6)) *
        (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))⁻¹) := by
  have hA : 0 < 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by
    have h4 : (0 : ℝ) < 4 * x1 := by linarith
    exact mul_pos h4 hΔ
  have hx : 0 < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) :=
    Real.sqrt_pos.mpr hA
  unfold dihXf
  rw [atn2_eq_arctan hx]
  congr 1

/-- The same bridge at `dihY` (squared lengths `x_i = y_i²`). -/
theorem dihY_eq_atn {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 0 < y1)
    (hΔ : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    dihY y1 y2 y3 y4 y5 y6 =
      Real.pi / 2 + Real.arctan
        ((-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))) *
          (Real.sqrt (4 * (y1 * y1) *
            deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)))⁻¹) := by
  have h1' : 0 < y1 * y1 := mul_self_pos.mpr (ne_of_gt h1)
  exact dihXf_eq_atn h1' hΔ

/-- Arm form for `Δ4 ≥ 0`: `dihXf = π/2 − arctan (Δ4 / √(4·x1·Δ))`. -/
theorem dihXf_eq_atn_sub {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1)
    (hΔ : 0 < deltaX x1 x2 x3 x4 x5 x6)
    (h4 : 0 ≤ deltaX4 x1 x2 x3 x4 x5 x6) :
    dihXf x1 x2 x3 x4 x5 x6 =
      Real.pi / 2 - Real.arctan ((deltaX4 x1 x2 x3 x4 x5 x6) *
        (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))⁻¹) := by
  rw [dihXf_eq_atn h1 hΔ, sub_eq_add_neg, ← Real.arctan_neg]
  congr 1
  ring

/-- Arm form for `Δ4 ≤ 0`: `dihXf = π/2 + arctan ((−Δ4) / √(4·x1·Δ))`. -/
theorem dihXf_eq_atn_add {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1)
    (hΔ : 0 < deltaX x1 x2 x3 x4 x5 x6)
    (h4 : deltaX4 x1 x2 x3 x4 x5 x6 ≤ 0) :
    dihXf x1 x2 x3 x4 x5 x6 =
      Real.pi / 2 + Real.arctan ((-(deltaX4 x1 x2 x3 x4 x5 x6)) *
        (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))⁻¹) :=
  dihXf_eq_atn h1 hΔ

/-! ## 2. The `Δ ≤ 0` clamped-`sqrt` branches (the 7 `Delta <= 0` debts) -/

/-- `atn2 0 y = π/2` for `y > 0`. -/
theorem atn2_zero_of_pos {y : ℝ} (hy : 0 < y) : atn2 0 y = Real.pi / 2 := by
  unfold atn2
  rw [if_neg (not_lt.mpr (abs_nonneg y)), if_pos hy]
  simp

/-- `atn2 0 y = −π/2` for `y < 0`. -/
theorem atn2_zero_of_neg {y : ℝ} (hy : y < 0) : atn2 0 y = -(Real.pi / 2) := by
  unfold atn2
  rw [if_neg (not_lt.mpr (abs_nonneg y)), if_neg (not_lt.mpr (le_of_lt hy)), if_pos hy]
  simp

/-- `atn2 0 0 = π`. -/
theorem atn2_zero_of_eq {y : ℝ} (hy : y = 0) : atn2 0 y = Real.pi := by
  subst hy
  unfold atn2
  simp

/-- `Δ ≤ 0` and `Δ4 > 0`: `dihXf = 0` (`sqrt` clamps to `0`, `atn2 0 (neg)`). -/
theorem dihXf_eq_zero_of_delta_nonpos {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1)
    (hΔ : deltaX x1 x2 x3 x4 x5 x6 ≤ 0) (h4 : 0 < deltaX4 x1 x2 x3 x4 x5 x6) :
    dihXf x1 x2 x3 x4 x5 x6 = 0 := by
  have hA : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 ≤ 0 := by
    have h4' : (0 : ℝ) ≤ 4 * x1 := by linarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h4' hΔ]
  have hs : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) = 0 :=
    Real.sqrt_eq_zero_of_nonpos hA
  unfold dihXf
  rw [hs, atn2_zero_of_neg (by linarith)]
  ring

/-- `Δ ≤ 0` and `Δ4 < 0`: `dihXf = π`. -/
theorem dihXf_eq_pi_of_delta_nonpos {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1)
    (hΔ : deltaX x1 x2 x3 x4 x5 x6 ≤ 0) (h4 : deltaX4 x1 x2 x3 x4 x5 x6 < 0) :
    dihXf x1 x2 x3 x4 x5 x6 = Real.pi := by
  have hA : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 ≤ 0 := by
    have h4' : (0 : ℝ) ≤ 4 * x1 := by linarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h4' hΔ]
  have hs : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) = 0 :=
    Real.sqrt_eq_zero_of_nonpos hA
  unfold dihXf
  rw [hs, atn2_zero_of_pos (by linarith)]
  ring

/-- `Δ ≤ 0` and `Δ4 = 0`: `dihXf = 3π/2`. -/
theorem dihXf_eq_three_pi_half_of_delta_nonpos {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1)
    (hΔ : deltaX x1 x2 x3 x4 x5 x6 ≤ 0) (h4 : deltaX4 x1 x2 x3 x4 x5 x6 = 0) :
    dihXf x1 x2 x3 x4 x5 x6 = 3 * Real.pi / 2 := by
  have hA : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 ≤ 0 := by
    have h4' : (0 : ℝ) ≤ 4 * x1 := by linarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h4' hΔ]
  have hs : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) = 0 :=
    Real.sqrt_eq_zero_of_nonpos hA
  unfold dihXf
  rw [hs, h4, neg_zero, atn2_zero_of_eq rfl]
  ring

/-- `dihXf ≥ 0` in every branch (`Δ > 0` needs only the range of `arctan`;
`Δ ≤ 0` is one of `0`, `π`, `3π/2`). -/
theorem dihXf_nonneg {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1) :
    0 ≤ dihXf x1 x2 x3 x4 x5 x6 := by
  by_cases hΔ : 0 < deltaX x1 x2 x3 x4 x5 x6
  · rw [dihXf_eq_atn h1 hΔ]
    have h2 : (0:ℝ) ≤ Real.pi / 2 := by positivity
    have h3 := Real.arctan_mem_Ioo (-(deltaX4 x1 x2 x3 x4 x5 x6) *
      (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))⁻¹)
    nlinarith [h3.1]
  · have hΔ' : deltaX x1 x2 x3 x4 x5 x6 ≤ 0 := le_of_not_gt hΔ
    rcases lt_trichotomy (deltaX4 x1 x2 x3 x4 x5 x6) 0 with h4 | h4 | h4
    · rw [dihXf_eq_pi_of_delta_nonpos h1 hΔ' h4]; positivity
    · rw [dihXf_eq_three_pi_half_of_delta_nonpos h1 hΔ' h4]; positivity
    · rw [dihXf_eq_zero_of_delta_nonpos h1 hΔ' h4]

/-! ## 3. The rational-threshold piecewise covers (`lmfun` / `h0cut` / `bump`) -/

/-- **`lmfun` linear branch**: `1 ≤ h ≤ h0` gives
`lmfun h = (h0 − h)·(50/13)` (since `h0 − 1 = 13/50`). -/
theorem lmfun_eq_lin {h : ℝ} (h1 : 1 ≤ h) (hh : h ≤ h0) :
    lmfun h = (h0 - h) * (50 / 13) := by
  unfold lmfun
  rw [if_pos hh]
  unfold h0
  field_simp
  ring

/-- `lmfun` vanishes above `h0`. -/
theorem lmfun_eq_zero {h : ℝ} (hh : h0 < h) : lmfun h = 0 := by
  unfold lmfun
  rw [if_neg (not_le.mpr hh)]

/-- **The 36 `lmfun(2.52)` debts' cell split**: `lmfun (y/2)` is the linear
branch on `y ∈ [2, 2*h0]` (in particular on `y ≤ 2*hminus < 2*h0`). -/
theorem lmfun_div_two_eq_lin {y : ℝ} (h1 : 2 ≤ y) (hh : y ≤ 2 * h0) :
    lmfun (y / 2) = (h0 - y / 2) * (50 / 13) :=
  lmfun_eq_lin (by linarith) (by linarith)

/-- **`h0cut` cover, `1` side**: `x ≤ 2*h0` gives `h0cut x = 1`. -/
theorem h0cut_eq_one {x : ℝ} (hx : x ≤ 2 * h0) : h0cut x = 1 := by
  unfold h0cut
  rw [if_pos hx]

/-- **`h0cut` cover, `0` side**: `2*h0 < x` gives `h0cut x = 0`. -/
theorem h0cut_eq_zero {x : ℝ} (hx : 2 * h0 < x) : h0cut x = 0 := by
  unfold h0cut
  rw [if_neg (not_le.mpr hx)]

/-- **`h0cut` two-cell cover statement**: `h0cut` takes only `1` / `0`, with
the exact rational cut `x = 2*h0 = 2.52`. -/
theorem h0cut_eq_one_or_zero (x : ℝ) : h0cut x = 1 ∨ h0cut x = 0 := by
  by_cases hx : x ≤ 2 * h0
  · exact Or.inl (h0cut_eq_one hx)
  · exact Or.inr (h0cut_eq_zero (lt_of_not_ge hx))

/-- **`bump` cover statement**: on `h ∈ [h0, hplus]` the quadratic bump lies in
`[0, 0.005]`. -/
theorem bump_range {h : ℝ} (h1 : h0 ≤ h) (h2 : h ≤ hplus) :
    0 ≤ bump h ∧ bump h ≤ 0.005 := by
  have hw : (0 : ℝ) < hplus - h0 := by unfold hplus h0; norm_num
  have hnum : 0 ≤ h - h0 := by linarith
  have hle : h - h0 ≤ hplus - h0 := by linarith
  have hsq : (h - h0) ^ 2 ≤ (hplus - h0) ^ 2 := by
    have hm := mul_le_mul hle hle hnum (le_of_lt hw)
    simpa [pow_two] using hm
  have hq : (h - h0) ^ 2 / (hplus - h0) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hsq
  have hq0 : 0 ≤ (h - h0) ^ 2 / (hplus - h0) ^ 2 := by positivity
  unfold bump
  constructor <;> nlinarith

/-! ## 4. The `tag 8` arm-1 identity `u · matan (u²) = arctan u` -/

/-- `matan` at a positive argument is `arctan (√x) / √x`. -/
theorem matan_eq_of_pos {x : ℝ} (hx : 0 < x) :
    matan x = Real.arctan (Real.sqrt x) / Real.sqrt x := by
  unfold matan
  rw [if_neg (ne_of_gt hx), if_pos hx]

/-- **The tag-8 arm-1 identity** (both signs): `u · matan (u²) = arctan u`.
This is the key identity behind `ATAN2_ENCODING.md` §4 (`arm 1` suffices,
no tag-9 arms 2–12). -/
theorem mul_matan_sq (u : ℝ) : u * matan (u ^ 2) = Real.arctan u := by
  rcases lt_trichotomy u 0 with h | h | h
  · have hs : Real.sqrt (u ^ 2) = -u := by
      rw [Real.sqrt_sq_eq_abs, abs_of_neg h]
    have hpos : 0 < u ^ 2 := by
      rw [pow_two]; exact mul_pos_of_neg_of_neg h h
    rw [matan_eq_of_pos hpos, hs]
    have hneg : Real.arctan (-u) = -Real.arctan u := Real.arctan_neg u
    rw [hneg]
    have hu : u ≠ 0 := ne_of_lt h
    field_simp
  · subst h
    norm_num [matan, Real.arctan_zero]
  · have hs : Real.sqrt (u ^ 2) = u := by
      rw [Real.sqrt_sq_eq_abs, abs_of_pos h]
    have hpos : 0 < u ^ 2 := pow_pos h 2
    rw [matan_eq_of_pos hpos, hs]
    have hu : u ≠ 0 := ne_of_gt h
    field_simp

/-! ## 5. The reciprocal (`|t| > 1`) arms used by the tag-10 branch cells -/

/-- B arm: for `t > 0`, `arctan t = π/2 − arctan (1/t)`. -/
theorem arctan_eq_half_pi_sub_arctan_inv {t : ℝ} (ht : 0 < t) :
    Real.arctan t = Real.pi / 2 - Real.arctan (1 / t) := by
  rw [one_div]
  have h := Real.arctan_inv_of_pos ht
  linarith

/-- C arm: for `t < 0`, `arctan t = −π/2 − arctan (1/t)`. -/
theorem arctan_eq_neg_half_pi_sub_arctan_inv {t : ℝ} (ht : t < 0) :
    Real.arctan t = -(Real.pi / 2) - Real.arctan (1 / t) := by
  rw [one_div]
  have h := Real.arctan_inv_of_neg ht
  linarith

/-! ## 6. `Δ > 0` on the `[2hmin,2hplus]×[2,2hmin]^5` inner box -/

/-- **`Δ ≥ 50` on the rational inner box** `[2.4627328, 2.6508] × [2, 2.463509]^5`:
the y-box `2*hminus ≤ y1 ≤ 2*hplus`, `2 ≤ y_i ≤ 2*hminus` lies inside it
(`2*1.2313664 = 2.4627328`, `2*1.2317545 = 2.463509`), so the landed
`dX_box_ge_wide` applies verbatim. -/
theorem deltaX_ge_50_of_ybox {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1l : (2.4627328 : ℝ) ≤ y1) (h1h : y1 ≤ (2.6508 : ℝ))
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ (2.463509 : ℝ))
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ (2.463509 : ℝ))
    (h4l : (2 : ℝ) ≤ y4) (h4h : y4 ≤ (2.463509 : ℝ))
    (h5l : (2 : ℝ) ≤ y5) (h5h : y5 ≤ (2.463509 : ℝ))
    (h6l : (2 : ℝ) ≤ y6) (h6h : y6 ≤ (2.463509 : ℝ)) :
    (50 : ℝ) ≤ deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
  have s1l : (6.0650528 : ℝ) ≤ y1 * y1 := by nlinarith
  have s1h : y1 * y1 ≤ (7.02674064 : ℝ) := by nlinarith
  have s2l : (4 : ℝ) ≤ y2 * y2 := by nlinarith
  have s2h : y2 * y2 ≤ (8 : ℝ) := by nlinarith
  have s3l : (4 : ℝ) ≤ y3 * y3 := by nlinarith
  have s3h : y3 * y3 ≤ (8 : ℝ) := by nlinarith
  have s4l : (4 : ℝ) ≤ y4 * y4 := by nlinarith
  have s4h : y4 * y4 ≤ (8 : ℝ) := by nlinarith
  have s5l : (4 : ℝ) ≤ y5 * y5 := by nlinarith
  have s5h : y5 * y5 ≤ (8 : ℝ) := by nlinarith
  have s6l : (4 : ℝ) ≤ y6 * y6 := by nlinarith
  have s6h : y6 * y6 ≤ (8 : ℝ) := by nlinarith
  exact Kepler.NliBanks5.dX_box_ge_wide _ _ _ _ _ _ s1l s1h s2l s2h s3l s3h s4l s4h s5l s5h s6l s6h

#print axioms dihXf_eq_atn
#print axioms dihY_eq_atn
#print axioms dihXf_eq_atn_sub
#print axioms dihXf_eq_atn_add
#print axioms atn2_zero_of_pos
#print axioms atn2_zero_of_neg
#print axioms atn2_zero_of_eq
#print axioms dihXf_eq_zero_of_delta_nonpos
#print axioms dihXf_eq_pi_of_delta_nonpos
#print axioms dihXf_eq_three_pi_half_of_delta_nonpos
#print axioms dihXf_nonneg
#print axioms lmfun_eq_lin
#print axioms lmfun_eq_zero
#print axioms lmfun_div_two_eq_lin
#print axioms h0cut_eq_one
#print axioms h0cut_eq_zero
#print axioms h0cut_eq_one_or_zero
#print axioms bump_range
#print axioms matan_eq_of_pos
#print axioms mul_matan_sq
#print axioms arctan_eq_half_pi_sub_arctan_inv
#print axioms arctan_eq_neg_half_pi_sub_arctan_inv
#print axioms deltaX_ge_50_of_ybox

end Kepler.Text.OxAtanBridge
