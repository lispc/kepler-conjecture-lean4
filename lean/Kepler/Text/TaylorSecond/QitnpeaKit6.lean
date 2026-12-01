/-
Kepler.Text.TaylorSecond.QitnpeaKit6 — lane `qitnpea-hol2-lean-leaf-w1` (2026-11-27).

The strict **HOL second-order jet in six variables** (HOL2 generalization of
the wt0 `Wt0HOL2Kit.lean` Fin-3 kit to `Fin 6`), with the SAFE-CSE replay's
channels: value/first at the centre point, 21-entry lower-triangular
whole-box Hessian, HOL's `eval_m_taylor_error` / `eval_m_taylor_bound` /
`eval_m_taylor_partial_bound` w-inflated cross terms (`sum2q`, `errq`,
`VBq`, `PBq`), and the `pos_of_slack` pass terminal (HOL `check_cell`).

Differences vs the wt0 Fin-3 kit, all representation-level (values equal
HOL's at every channel up to the rational `roundOut` below):
  * dimension `Fin 3 → Fin 6`;
  * every stored channel endpoint passes through `roundOut` (floor/ceil to
    multiples of 2^-256), so emitted numerals stay small; soundness is the
    generic `outer_roundOut` via `QInterval.mem_of_outer`;
  * `atnUnaryBox` — the arctan C² certificate f1 needs (no landed asset):
    value = Taylor truncation enclosure [atanLo, atanHi] (order 19/17,
    odd-extended to all of ℝ), first = monotone enclosure of
    `(1 + t²)⁻¹`, second = `2R/((1+R²)(1+r2))` bound from monotonicity of
    `2t/(1+t²)` on [0, 1];
  * constant enclosures for the f1 constants (pi via `Real.pi_gt_d20 /
    pi_lt_d20`, sqrt2/sqrt8 via `Real.le_sqrt / Real.sqrt_lt'`, sol0 via
    `sol0 = π/2 − 3·arctan(1/√8)`), each a `QInterval.mem` fact;
  * `Box` segment/width side lemmas (`q6Box_seg`, `q6Box_abs_sub_le`).

No `axiom` / `sorry` / `admit` / `native_decide`; audited at the tail.
-/
import Kepler.Text.TaylorSecond.Basic
import Kepler.Text.TaylorSecond.Coordinate
import Kepler.Text.TaylorSecond.QInterval
import Kepler.Text.TaylorSecond.Arithmetic
import Kepler.Text.TaylorSecond.InvSqrt
import Kepler.Text.TaylorSecond.QitnpeaTaylor6
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

set_option maxHeartbeats 4000000

namespace Kepler.Text.TaylorSecond
namespace HOL26

open Kepler.Text
open Filter
open scoped Topology

/-! ## Outward rounding of stored channels -/

/-- Denominator bound: every stored endpoint is a multiple of 1/2^256. -/
def roundB : ℕ := 2 ^ 256

/-- Outward rounding of a `QInterval` to the `1/roundB` grid. -/
def roundOut (I : QInterval) : QInterval :=
  ⟨Rat.floor (I.lo * roundB) / roundB, Rat.ceil (I.hi * roundB) / roundB⟩

theorem roundB_pos : (0 : ℚ) < (roundB : ℚ) := by
  norm_num [roundB]

theorem outer_roundOut (I : QInterval) : QInterval.Outer I (roundOut I) := by
  have hB := roundB_pos
  constructor
  · show Rat.floor (I.lo * roundB) / roundB ≤ I.lo
    exact (div_le_iff₀ hB).mpr (Rat.floor_le _)
  · show I.hi ≤ Rat.ceil (I.hi * roundB) / roundB
    exact (le_div_iff₀ hB).mpr (Rat.le_ceil : I.hi * roundB ≤ _)

/-- Round a point-ish triple of channels through `roundOut`. -/
theorem mem_roundOut {I : QInterval} {x : ℝ} (h : I.mem x) : (roundOut I).mem x :=
  QInterval.mem_of_outer (outer_roundOut I) h

/-! ## Square enclosure on an interval -/

/-- Lower endpoint of `t^2` over `[a, b]`. -/
noncomputable def sqLo (a b : ℝ) : ℝ := if a ≤ 0 ∧ 0 ≤ b then 0 else min (a ^ 2) (b ^ 2)

/-- Upper endpoint of `t^2` over `[a, b]`. -/
noncomputable def sqHi (a b : ℝ) : ℝ := max (a ^ 2) (b ^ 2)

theorem sqHi_eq {a b : ℝ} : sqHi a b = (max |a| |b|) ^ 2 := by
  unfold sqHi
  by_cases h : |a| ≤ |b|
  · rw [max_eq_right (sq_le_sq.mpr h), max_eq_right h, sq_abs]
  · rw [max_eq_left (sq_le_sq.mpr (le_of_not_ge h)), max_eq_left (le_of_not_ge h), sq_abs]

theorem sqLo_nonneg {a b : ℝ} : 0 ≤ sqLo a b := by
  rw [sqLo]
  split_ifs with h
  · exact le_rfl
  · exact le_min (sq_nonneg a) (sq_nonneg b)

theorem abs_le_max_abs_abs' {a t b : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    |t| ≤ max |a| |b| := by
  by_cases h0 : 0 ≤ t
  · rw [abs_of_nonneg h0]
    exact le_max_of_le_right (le_trans hb (le_abs_self b))
  · rw [abs_of_nonpos (le_of_not_ge h0)]
    exact le_max_of_le_left (le_trans (neg_le_neg ha) (le_of_eq
      (abs_of_nonpos (le_trans ha (le_of_not_ge h0))).symm))

theorem sq_mem_Icc {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    t ^ 2 ∈ Set.Icc (sqLo a b) (sqHi a b) := by
  constructor
  · rw [sqLo]
    split_ifs with h
    · exact sq_nonneg t
    · simp only [not_and, not_le] at h
      by_cases ha0 : 0 < a
      · have h2 : a * a ≤ t * t :=
          mul_le_mul ha ha (le_of_lt ha0) (le_trans (le_of_lt ha0) ha)
        nlinarith [min_le_left (a ^ 2) (b ^ 2), h2]
      · have hb0 : b < 0 := h (le_of_not_gt ha0)
        exact le_trans (min_le_right _ _) (by
          apply sq_le_sq.mpr
          rw [abs_of_neg hb0, abs_of_nonpos (le_trans hb (le_of_lt hb0))]
          linarith)
  · rw [sqHi_eq]
    have h1 : |t| ≤ max |a| |b| := abs_le_max_abs_abs' ha hb
    have h2 : abs (max |a| |b|) = max |a| |b| :=
      abs_of_nonneg (le_max_of_le_left (abs_nonneg a))
    have h3 : |t| ≤ abs (max |a| |b|) := by rw [h2]; exact h1
    exact sq_le_sq.mpr h3

/-! ## Arctan Taylor enclosures (order 19 lower / 17 upper, odd-extended) -/

/-- Lower Taylor truncation: `atanLo s ≤ arctan s` for `0 ≤ s`. -/
noncomputable def atanLo (s : ℝ) : ℝ :=
  s - s ^ 3 / 3 + s ^ 5 / 5 - s ^ 7 / 7 + s ^ 9 / 9 - s ^ 11 / 11 + s ^ 13 / 13
    - s ^ 15 / 15 + s ^ 17 / 17 - s ^ 19 / 19

/-- Upper Taylor truncation: `arctan s ≤ atanHi s` for `0 ≤ s`. -/
noncomputable def atanHi (s : ℝ) : ℝ :=
  s - s ^ 3 / 3 + s ^ 5 / 5 - s ^ 7 / 7 + s ^ 9 / 9 - s ^ 11 / 11 + s ^ 13 / 13
    - s ^ 15 / 15 + s ^ 17 / 17

theorem differentiable_atanLo : Differentiable ℝ atanLo := by
  unfold atanLo
  fun_prop

theorem differentiable_atanHi : Differentiable ℝ atanHi := by
  unfold atanHi
  fun_prop

theorem continuous_atanLo : Continuous atanLo := differentiable_atanLo.continuous

theorem continuous_atanHi : Continuous atanHi := differentiable_atanHi.continuous

theorem atanLo_neg (s : ℝ) : atanLo (-s) = -atanLo s := by
  unfold atanLo
  ring

theorem atanHi_neg (s : ℝ) : atanHi (-s) = -atanHi s := by
  unfold atanHi
  ring

/-- `f 0 = 0`, `f' ≥ 0` everywhere, `f` continuous/differentiable ⇒ `0 ≤ f s`
for `0 ≤ s` (one-dimensional, on `[0, ∞)`). -/
theorem nonneg_of_deriv_nonneg_Ici {f : ℝ → ℝ} (hC : Continuous f)
    (hD : Differentiable ℝ f) (h0 : f 0 = 0) (hd : ∀ x : ℝ, 0 ≤ deriv f x)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ f s := by
  have hm : MonotoneOn f (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _) hC.continuousOn hD.differentiableOn
      (fun x _ => hd x)
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  rw [h0] at h
  exact h

/-- `HasDerivAt (fun y => y ^ n / n) (x ^ (n - 1)) x` for `0 < n`. -/
private theorem hasDerivAt_pow_div (n : ℕ) (hn : 0 < n) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ n / (n : ℝ)) (x ^ (n - 1)) x := by
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
  have h := (hasDerivAt_pow n x).div_const (n : ℝ)
  have heq : (n : ℝ) * x ^ (n - 1) / (n : ℝ) = x ^ (n - 1) := by
    field_simp
  rwa [heq] at h

/-- Derivative of the order-19 gap `arctan - atanLo`: `x ^ 20 / (1 + x ^ 2)`. -/
theorem deriv_arctan_sub_atanLo (x : ℝ) :
    deriv (fun y : ℝ => Real.arctan y - atanLo y) x = x ^ 20 / (1 + x ^ 2) := by
  have e1 : (fun y : ℝ => Real.arctan y - atanLo y)
      = fun y => (((((((((Real.arctan y - y + y ^ 3 / 3) - y ^ 5 / 5) + y ^ 7 / 7) - y ^ 9 / 9) + y ^ 11 / 11) - y ^ 13 / 13) + y ^ 15 / 15) - y ^ 17 / 17) + y ^ 19 / 19) := by
    funext y
    simp only [atanLo]
    ring
  have h := ((((((((((Real.hasDerivAt_arctan x).sub (hasDerivAt_id x)).add
    (hasDerivAt_pow_div 3 (by norm_num) x)).sub (hasDerivAt_pow_div 5 (by norm_num) x)).add
    (hasDerivAt_pow_div 7 (by norm_num) x)).sub (hasDerivAt_pow_div 9 (by norm_num) x)).add
    (hasDerivAt_pow_div 11 (by norm_num) x)).sub (hasDerivAt_pow_div 13 (by norm_num) x)).add
    (hasDerivAt_pow_div 15 (by norm_num) x)).sub (hasDerivAt_pow_div 17 (by norm_num) x)).add
    (hasDerivAt_pow_div 19 (by norm_num) x)
  calc deriv (fun y : ℝ => Real.arctan y - atanLo y) x
      = deriv (fun y => (((((((((Real.arctan y - y + y ^ 3 / 3) - y ^ 5 / 5) + y ^ 7 / 7) - y ^ 9 / 9) + y ^ 11 / 11) - y ^ 13 / 13) + y ^ 15 / 15) - y ^ 17 / 17) + y ^ 19 / 19)) x := congrArg (fun F : ℝ → ℝ => deriv F x) e1
    _ = (((((((((1 / (1 + x ^ 2) - 1 + x ^ 2) - x ^ 4) + x ^ 6) - x ^ 8) + x ^ 10) - x ^ 12) + x ^ 14) - x ^ 16) + x ^ 18) := h.deriv
    _ = x ^ 20 / (1 + x ^ 2) := by
        have hne : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
        field_simp
        ring

/-- Derivative of the order-17 gap `atanHi - arctan`: `x ^ 18 / (1 + x ^ 2)`. -/
theorem deriv_atanHi_sub_arctan (x : ℝ) :
    deriv (fun y : ℝ => atanHi y - Real.arctan y) x = x ^ 18 / (1 + x ^ 2) := by
  have e1 : (fun y : ℝ => atanHi y - Real.arctan y)
      = fun y => ((((((((y - y ^ 3 / 3 + y ^ 5 / 5) - y ^ 7 / 7) + y ^ 9 / 9) - y ^ 11 / 11) + y ^ 13 / 13) - y ^ 15 / 15) + y ^ 17 / 17) - Real.arctan y) := by
    funext y
    simp only [atanHi]
  have h := (((((((((hasDerivAt_id x).sub (hasDerivAt_pow_div 3 (by norm_num) x)).add
    (hasDerivAt_pow_div 5 (by norm_num) x)).sub (hasDerivAt_pow_div 7 (by norm_num) x)).add
    (hasDerivAt_pow_div 9 (by norm_num) x)).sub (hasDerivAt_pow_div 11 (by norm_num) x)).add
    (hasDerivAt_pow_div 13 (by norm_num) x)).sub (hasDerivAt_pow_div 15 (by norm_num) x)).add
    (hasDerivAt_pow_div 17 (by norm_num) x)).sub (Real.hasDerivAt_arctan x)
  calc deriv (fun y : ℝ => atanHi y - Real.arctan y) x
      = deriv (fun y => ((((((((y - y ^ 3 / 3 + y ^ 5 / 5) - y ^ 7 / 7) + y ^ 9 / 9) - y ^ 11 / 11) + y ^ 13 / 13) - y ^ 15 / 15) + y ^ 17 / 17) - Real.arctan y)) x := congrArg (fun F : ℝ → ℝ => deriv F x) e1
    _ = ((((((((1 - x ^ 2 + x ^ 4) - x ^ 6) + x ^ 8) - x ^ 10) + x ^ 12) - x ^ 14) + x ^ 16) - 1 / (1 + x ^ 2)) := h.deriv
    _ = x ^ 18 / (1 + x ^ 2) := by
        have hne : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
        field_simp
        ring

theorem atanLo_le_arctan_of_nonneg {s : ℝ} (hs : 0 ≤ s) : atanLo s ≤ Real.arctan s := by
  have key := nonneg_of_deriv_nonneg_Ici
    (f := fun x => Real.arctan x - atanLo x)
    (Real.continuous_arctan.sub continuous_atanLo)
    (Real.differentiable_arctan.sub differentiable_atanLo)
    (by norm_num [atanLo])
    (fun x => by rw [deriv_arctan_sub_atanLo]; positivity)
    hs
  exact sub_nonneg.mp key

theorem arctan_le_atanHi_of_nonneg {s : ℝ} (hs : 0 ≤ s) : Real.arctan s ≤ atanHi s := by
  have key := nonneg_of_deriv_nonneg_Ici
    (f := fun x => atanHi x - Real.arctan x)
    (continuous_atanHi.sub Real.continuous_arctan)
    (differentiable_atanHi.sub Real.differentiable_arctan)
    (by norm_num [atanHi])
    (fun x => by rw [deriv_atanHi_sub_arctan]; positivity)
    hs
  exact sub_nonneg.mp key

/-! ### Sign-robust endpoint lemmas for the arctan value enclosure -/

theorem atanLo_le_arctan_of_le {a t : ℝ} (ha0 : 0 ≤ a) (hat : a ≤ t) :
    atanLo a ≤ Real.arctan t :=
  le_trans (atanLo_le_arctan_of_nonneg ha0) (Real.arctan_mono hat)

theorem atanHi_le_arctan_nonpos {a t : ℝ} (hat : a ≤ t) (ht0 : t ≤ 0) :
    atanHi a ≤ Real.arctan t := by
  have hm : Real.arctan (-t) ≤ Real.arctan (-a) := Real.arctan_mono (by linarith)
  have hc : Real.arctan (-a) ≤ atanHi (-a) :=
    arctan_le_atanHi_of_nonneg (neg_nonneg.mpr (le_trans hat ht0))
  have h4 : atanHi a = -atanHi (-a) := by rw [← atanHi_neg, neg_neg]
  have h3 : Real.arctan t = -Real.arctan (-t) := by rw [Real.arctan_neg, neg_neg]
  rw [h4, h3, neg_le_neg_iff]
  exact le_trans hm hc

theorem atanHi_le_arctan_nonpos_left {a t : ℝ} (ha0 : a ≤ 0) (h0t : 0 ≤ t) :
    atanHi a ≤ Real.arctan t := by
  have h1 : atanHi a ≤ 0 := by
    have h2 : 0 ≤ atanHi (-a) := by
      have h3 := arctan_le_atanHi_of_nonneg (neg_nonneg.mpr ha0)
      have h4 : 0 ≤ Real.arctan (-a) := Real.arctan_nonneg.mpr (neg_nonneg.mpr ha0)
      linarith
    have hodd : atanHi a = -atanHi (-a) := by rw [← atanHi_neg, neg_neg]
    linarith
  exact le_trans h1 (Real.arctan_nonneg.mpr h0t)

theorem arctan_le_atanHi_of_le {t b : ℝ} (hb0 : 0 ≤ b) (htb : t ≤ b) :
    Real.arctan t ≤ atanHi b :=
  le_trans (Real.arctan_mono htb) (arctan_le_atanHi_of_nonneg hb0)

theorem arctan_le_atanLo_of_nonpos {s : ℝ} (hs : s ≤ 0) : Real.arctan s ≤ atanLo s := by
  have h1 : atanLo (-s) ≤ Real.arctan (-s) := atanLo_le_arctan_of_nonneg (neg_nonneg.mpr hs)
  have h2 : Real.arctan s = -Real.arctan (-s) := by rw [Real.arctan_neg, neg_neg]
  have h3 : atanLo s = -atanLo (-s) := by rw [← atanLo_neg, neg_neg]
  rw [h2, h3]
  exact neg_le_neg h1

theorem arctan_le_atanLo_nonpos {t b : ℝ} (htb : t ≤ b) (hb0 : b ≤ 0) :
    Real.arctan t ≤ atanLo b :=
  le_trans (Real.arctan_mono htb) (arctan_le_atanLo_of_nonpos hb0)

/-! ## Arctan second-derivative bound machinery -/

/-- `h t = 2t / (1 + t^2)` is monotone on `[0, 1]`. -/
theorem two_mul_div_one_add_sq_monotoneOn :
    MonotoneOn (fun t : ℝ => 2 * t / (1 + t ^ 2)) (Set.Icc 0 1) := by
  have hder : ∀ x : ℝ, HasDerivAt (fun t : ℝ => 2 * t / (1 + t ^ 2))
      ((2 * 1 * (1 + x ^ 2) - (2 * x) * (0 + 2 * x)) / (1 + x ^ 2) ^ 2) x := by
    intro x
    have hu : HasDerivAt (fun t : ℝ => 2 * t) (2 * 1) x := by
      exact (hasDerivAt_id x).const_mul 2
    have hv0 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      have hv1 := hasDerivAt_pow 2 x
      rwa [show (2:ℕ) * x ^ (2 - 1) = 2 * x by norm_num] at hv1
    have hv : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (0 + 2 * x) x := by
      exact (hasDerivAt_const x (1:ℝ)).add hv0
    have h1 : (1:ℝ) + x ^ 2 ≠ 0 := by positivity
    have hd := hu.div hv h1
    have efg : (fun t : ℝ => 2 * t / (1 + t ^ 2))
        = (fun t : ℝ => 2 * t) / (fun t : ℝ => 1 + t ^ 2) := rfl
    rw [← efg] at hd
    exact hd
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun x _ => (hder x).continuousAt.continuousWithinAt
  · exact fun x _ => (hder x).differentiableAt.differentiableWithinAt
  · intro x hx
    simp only [interior_Icc, Set.mem_Ioo] at hx
    rw [(hder x).deriv]
    apply div_nonneg
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2.le) (add_nonneg zero_le_one hx.1.le)]
    · positivity

/-- Sound bound for the arctan second derivative `s₂ t = -2t / (1 + t^2)^2`:
`|s₂ t| ≤ 2R / ((1 + R^2) * (1 + r2))` for `t ∈ [a, b]`, `r2 ≤ t^2 ≤ R2`,
`|t| ≤ R ≤ 1`.  (Since `2u/(1+u^2)` is monotone on `[0, 1]` and
`1/(1+u^2)` is antitone in `u^2`.) -/
theorem atn_second_bound {a b t : ℝ} (ht : t ∈ Set.Icc a b) {r2 R2 : ℝ}
    (hr2 : ∀ s : ℝ, s ∈ Set.Icc a b → r2 ≤ s ^ 2)
    (hR2 : ∀ s : ℝ, s ∈ Set.Icc a b → s ^ 2 ≤ R2)
    (hr20 : 0 ≤ r2)
    {R : ℝ} (hR : ∀ s : ℝ, s ∈ Set.Icc a b → |s| ≤ R) (hR1 : R ≤ 1) :
    |(-2 * t / (1 + t ^ 2) ^ 2 : ℝ)| ≤ 2 * R / ((1 + R ^ 2) * (1 + r2)) := by
  have ht2 := hr2 t ht
  have hR2t := hR2 t ht
  have hRt := hR t ht
  have hpos1 : (0:ℝ) < 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hposR : (0:ℝ) < 1 + R ^ 2 := by nlinarith [sq_nonneg R]
  have hposr : (0:ℝ) < 1 + r2 := by nlinarith
  have hRge : 0 ≤ R := le_trans (abs_nonneg t) hRt
  have hmemt : |t| ∈ Set.Icc (0:ℝ) 1 := Set.mem_Icc.mpr ⟨abs_nonneg t, le_trans hRt hR1⟩
  have hmemR : R ∈ Set.Icc (0:ℝ) 1 := Set.mem_Icc.mpr ⟨hRge, hR1⟩
  have hmono := two_mul_div_one_add_sq_monotoneOn hmemt hmemR hRt
  have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
  have h2 : 2 * |t| / (1 + t ^ 2) ≤ 2 * R / (1 + R ^ 2) := by
    rw [← hsq]
    exact hmono
  have h3 : (1:ℝ) / (1 + t ^ 2) ≤ 1 / (1 + r2) :=
    one_div_le_one_div_of_le hposr (add_le_add (le_refl 1) ht2)
  have h2nn : (0:ℝ) ≤ 2 * R / (1 + R ^ 2) := by positivity
  have h3nn : (0:ℝ) ≤ 1 / (1 + t ^ 2) := by positivity
  calc |(-2 * t / (1 + t ^ 2) ^ 2 : ℝ)|
      = (2 * |t| / (1 + t ^ 2)) * (1 / (1 + t ^ 2)) := by
        rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
          abs_of_nonneg (pow_nonneg hpos1.le 2)]
        have hne1 : (1:ℝ) + t ^ 2 ≠ 0 := by positivity
        field_simp
        try ring
    _ ≤ (2 * R / (1 + R ^ 2)) * (1 / (1 + r2)) := mul_le_mul h2 h3 h3nn h2nn
    _ = 2 * R / ((1 + R ^ 2) * (1 + r2)) := by rw [div_mul_div_comm, mul_one]

/-! ## The arctan unary box -/

/-- Rational form of `atanLo` (for interval endpoints). -/
def atanLoQ (q : ℚ) : ℚ :=
  q - q ^ 3 / 3 + q ^ 5 / 5 - q ^ 7 / 7 + q ^ 9 / 9 - q ^ 11 / 11 + q ^ 13 / 13
    - q ^ 15 / 15 + q ^ 17 / 17 - q ^ 19 / 19

/-- Rational form of `atanHi` (for interval endpoints). -/
def atanHiQ (q : ℚ) : ℚ :=
  q - q ^ 3 / 3 + q ^ 5 / 5 - q ^ 7 / 7 + q ^ 9 / 9 - q ^ 11 / 11 + q ^ 13 / 13
    - q ^ 15 / 15 + q ^ 17 / 17

theorem atanLoQ_cast (q : ℚ) : ((atanLoQ q : ℚ) : ℝ) = atanLo (q : ℝ) := by
  unfold atanLoQ atanLo
  push_cast
  ring

theorem atanHiQ_cast (q : ℚ) : ((atanHiQ q : ℚ) : ℝ) = atanHi (q : ℝ) := by
  unfold atanHiQ atanHi
  push_cast
  ring

/-- Lower endpoint of the arctan value enclosure over `[I.lo, I.hi]`. -/
def atnValueLo (I : QInterval) : ℚ := if I.lo ≤ 0 then atanHiQ I.lo else atanLoQ I.lo

/-- Upper endpoint of the arctan value enclosure over `[I.lo, I.hi]`. -/
def atnValueHi (I : QInterval) : ℚ := if I.hi ≤ 0 then atanLoQ I.hi else atanHiQ I.hi

/-- The arctan C² certificate on a rational interval `I` (with `|t| ≤ 1` on `I`).
`r2 R2 R` are rational parameters bounding `t^2` from below/above and `|t|`
from above, discharged by the caller on concrete intervals. -/
noncomputable def atnUnaryBox (I : QInterval) (r2 R2 R : ℚ)
    (hr2 : ∀ s : ℝ, s ∈ Set.Icc ((I.lo:ℝ)) ((I.hi:ℝ)) → (r2:ℝ) ≤ s ^ 2)
    (hR2 : ∀ s : ℝ, s ∈ Set.Icc ((I.lo:ℝ)) ((I.hi:ℝ)) → s ^ 2 ≤ (R2:ℝ))
    (hr20 : (0:ℚ) ≤ r2)
    (hR : ∀ s : ℝ, s ∈ Set.Icc ((I.lo:ℝ)) ((I.hi:ℝ)) → |s| ≤ (R:ℝ))
    (hR1 : (R:ℝ) ≤ 1) :
    UnaryBox Real.arctan I where
  firstFun := fun t => 1 / (1 + t ^ 2)
  secondFun := fun t => -2 * t / (1 + t ^ 2) ^ 2
  value := roundOut ⟨atnValueLo I, atnValueHi I⟩
  first := roundOut ⟨(1 + max (I.lo ^ 2) (I.hi ^ 2))⁻¹,
                     (1 + (if I.lo ≤ 0 ∧ 0 ≤ I.hi then (0:ℚ) else min (I.lo ^ 2) (I.hi ^ 2)))⁻¹⟩
  second := roundOut ⟨-(2 * R / ((1 + R ^ 2) * (1 + r2))),
                      2 * R / ((1 + R ^ 2) * (1 + r2))⟩
  smooth := fun t _ => Real.contDiff_arctan.contDiffAt
  first_eq := fun t _ => by
    simpa [one_div] using (Real.hasDerivAt_arctan t).deriv
  second_eq := fun t _ => by
    have e1 : deriv Real.arctan =ᶠ[𝓝 t] (fun s : ℝ => 1 / (1 + s ^ 2)) := by
      filter_upwards with s
      exact congrFun Real.deriv_arctan s
    rw [e1.deriv_eq]
    have e2 : (fun s : ℝ => 1 / (1 + s ^ 2)) = fun s : ℝ => (1 + s ^ 2)⁻¹ :=
      funext fun s => one_div (1 + s ^ 2)
    rw [e2]
    have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (0 + 2 * t) t := by
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        have h3 := hasDerivAt_pow 2 t
        rwa [show (2:ℕ) * t ^ (2 - 1) = 2 * t by norm_num] at h3
      exact ((hasDerivAt_const t (1:ℝ)).add h2)
    have h := h1.inv (by positivity : (1:ℝ) + t ^ 2 ≠ 0)
    have h0 : HasDerivAt (fun s : ℝ => (1 + s ^ 2)⁻¹) (-(0 + 2 * t) / (1 + t ^ 2) ^ 2) t := by
      have efg : (fun s : ℝ => (1 + s ^ 2)⁻¹) = fun s : ℝ => ((fun s : ℝ => 1 + s ^ 2) s)⁻¹ := rfl
      rw [← efg]
      exact h
    rw [h0.deriv]
    ring
  value_mem := by
    intro t ht
    apply mem_roundOut
    constructor
    · by_cases hl : I.lo ≤ 0
      · simp only [atnValueLo, hl, if_true, atanLoQ_cast, atanHiQ_cast]
        by_cases ht0 : (t:ℝ) ≤ 0
        · exact atanHi_le_arctan_nonpos ht.1 ht0
        · exact atanHi_le_arctan_nonpos_left (Rat.cast_nonpos.mpr hl) (le_of_not_ge ht0)
      · simp only [atnValueLo, hl, if_false, atanLoQ_cast]
        exact atanLo_le_arctan_of_le (Rat.cast_nonneg.mpr (le_of_not_ge hl)) ht.1
    · by_cases hu : I.hi ≤ 0
      · simp only [atnValueHi, hu, if_true, atanLoQ_cast]
        exact arctan_le_atanLo_nonpos ht.2 (Rat.cast_nonpos.mpr hu)
      · simp only [atnValueHi, hu, if_false, atanHiQ_cast]
        exact arctan_le_atanHi_of_le (Rat.cast_nonneg.mpr (le_of_not_ge hu)) ht.2
  first_mem := by
    intro t ht
    apply mem_roundOut
    have hsq : t ^ 2 ∈ Set.Icc (sqLo ((I.lo:ℝ)) ((I.hi:ℝ))) (sqHi ((I.lo:ℝ)) ((I.hi:ℝ))) :=
      sq_mem_Icc ht.1 ht.2
    have hsqL : (sqLo ((I.lo:ℝ)) ((I.hi:ℝ)))
        = (↑(if I.lo ≤ 0 ∧ 0 ≤ I.hi then (0:ℚ) else min (I.lo ^ 2) (I.hi ^ 2))) := by
      unfold sqLo
      by_cases h : (I.lo:ℝ) ≤ 0 ∧ 0 ≤ (I.hi:ℝ)
      · rw [if_pos h]
        have h' : I.lo ≤ 0 ∧ 0 ≤ I.hi :=
          ⟨Rat.cast_nonpos.mp h.1, Rat.cast_nonneg.mp h.2⟩
        simp only [if_pos h', Rat.cast_zero]
      · rw [if_neg h]
        have h' : ¬(I.lo ≤ 0 ∧ 0 ≤ I.hi) :=
          fun hh => h ⟨Rat.cast_nonpos.mpr hh.1, Rat.cast_nonneg.mpr hh.2⟩
        simp only [if_neg h']
        push_cast
        try rfl
    simp only [QInterval.mem]
    constructor
    · push_cast
      rw [one_div]
      have hle : (1:ℝ) + t ^ 2 ≤ 1 + max (((I.lo:ℝ)) ^ 2) (((I.hi:ℝ)) ^ 2) :=
        add_le_add (le_refl 1) hsq.2
      exact inv_anti₀ (by nlinarith [sq_nonneg t] : (0:ℝ) < 1 + t ^ 2) hle
    · push_cast
      rw [one_div]
      have hm_le : (1:ℝ)
          + (↑(if I.lo ≤ 0 ∧ 0 ≤ I.hi then (0:ℚ) else min (I.lo ^ 2) (I.hi ^ 2)))
          ≤ 1 + t ^ 2 := by
        rw [← hsqL]
        exact add_le_add (le_refl 1) hsq.1
      have hpos2 : (0:ℝ)
          < 1 + (↑(if I.lo ≤ 0 ∧ 0 ≤ I.hi then (0:ℚ) else min (I.lo ^ 2) (I.hi ^ 2))) := by
        rw [← hsqL]
        have hsp : (0:ℝ) ≤ sqLo ((I.lo:ℝ)) ((I.hi:ℝ)) := sqLo_nonneg
        nlinarith
      exact inv_anti₀ hpos2 hm_le

  second_mem := by
    intro t ht
    apply mem_roundOut
    simp only [QInterval.mem]
    push_cast
    exact abs_le.mp (atn_second_bound (Set.mem_Icc.mpr ⟨ht.1, ht.2⟩)
      hr2 hR2 (Rat.cast_nonneg.mpr hr20) hR hR1)

/-! ## Coordinate partials for the Fin-6 coordinate functions -/

theorem partial16_coord (i j : Fin 6) (x : Fin 6 → ℝ) :
    partial1 j (fun y => y i) x = if j = i then 1 else 0 := by
  rw [partial1_eq_deriv_update (by fun_prop) j]
  by_cases hj : j = i
  · rw [hj]
    simp only [Function.update_self, deriv_id'', ite_true]
  · simp only [hj, ite_false]
    rw [show (fun t : ℝ => Function.update x j t i) = (fun _ : ℝ => x i) from
      funext fun t => Function.update_of_ne (fun h => hj h.symm) t x]
    exact deriv_const (x j) (x i)

theorem partial26_coord (j i k : Fin 6) (x : Fin 6 → ℝ) :
    partial2 j i (fun y => y k) x = 0 := by
  have h1 : (fun y : Fin 6 → ℝ => partial1 i (fun y => y k) y)
      = fun y : Fin 6 → ℝ => (if i = k then 1 else 0 : ℝ) := by
    funext y
    exact partial16_coord k i y
  rw [partial2, h1]
  simp only [partial1, fderiv_const_apply, ContinuousLinearMap.zero_apply]

/-! ## The f1 constants and their rational enclosures -/

/-- HOL `sol0 = 3 * acs (&1 / &3) - pi`. -/
noncomputable def sol0r : ℝ := 3 * Real.arccos ((1:ℝ) / 3) - Real.pi

theorem sol0r_eq : sol0r = Real.pi / 2 - 3 * Real.arctan ((Real.sqrt 8)⁻¹) := by
  rw [sol0r, Real.arccos_eq_pi_div_two_sub_arcsin]
  have hθ : Real.arcsin ((1:ℝ)/3) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arcsin.mpr (by norm_num),
     Real.arcsin_lt_pi_div_two.mpr (by norm_num)⟩
  have hsin : Real.sin (Real.arcsin ((1:ℝ)/3)) = (1:ℝ)/3 :=
    Real.sin_arcsin (by norm_num) (by norm_num)
  have hcos : Real.cos (Real.arcsin ((1:ℝ)/3)) = Real.sqrt 8 / 3 := by
    rw [Real.cos_arcsin]
    have h9 : Real.sqrt (9:ℝ) = 3 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
      norm_num
    have e1 : (1:ℝ) - (1/3) ^ 2 = (8:ℝ) / 9 := by norm_num
    rw [e1, show Real.sqrt ((8:ℝ)/9) = Real.sqrt 8 / 3 by
      rw [Real.sqrt_div (by norm_num), h9]]
  have htan : Real.tan (Real.arcsin ((1:ℝ)/3)) = (Real.sqrt 8)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, hsin, hcos]
    field_simp
  have harctan : Real.arctan (Real.tan (Real.arcsin ((1:ℝ)/3))) = Real.arcsin ((1:ℝ)/3) :=
    Real.arctan_tan hθ.1 hθ.2
  rw [← htan, harctan]
  ring

/-- π enclosure (from `Real.pi_gt_d20` / `Real.pi_lt_d20`). -/
theorem pi_mem : QInterval.mem ⟨((314159265358979323846 : ℚ) / 10^20),
    ((314159265358979323847 : ℚ) / 10^20)⟩ Real.pi := by
  have h1 : ((314159265358979323846 / 10^20 : ℚ) : ℝ) < Real.pi := by
    have h := Real.pi_gt_d20
    norm_num at h ⊢
    exact h
  have h2 : Real.pi < ((314159265358979323847 / 10^20 : ℚ) : ℝ) := by
    have h := Real.pi_lt_d20
    norm_num at h ⊢
    exact h
  constructor
  · show ((314159265358979323846 / 10^20 : ℚ) : ℝ) ≤ Real.pi
    exact le_of_lt h1
  · show Real.pi ≤ ((314159265358979323847 / 10^20 : ℚ) : ℝ)
    exact le_of_lt h2

/-- √2 enclosure. -/
theorem sqrt2_mem : QInterval.mem ⟨((14142135623730950 : ℚ) / 10^16),
    ((14142135623730952 : ℚ) / 10^16)⟩ (Real.sqrt 2) := by
  constructor
  · show ((14142135623730950 / 10^16 : ℚ) : ℝ) ≤ Real.sqrt 2
    rw [Real.le_sqrt (show (0:ℝ) ≤ ((14142135623730950 / 10^16 : ℚ) : ℝ) by positivity)
      (show (0:ℝ) ≤ (2:ℝ) by norm_num)]
    norm_num
  · show Real.sqrt 2 ≤ ((14142135623730952 / 10^16 : ℚ) : ℝ)
    have h2 : (2:ℝ) ≤ ((14142135623730952 / 10^16 : ℚ) : ℝ) ^ 2 := by norm_num
    have h3 := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq (show (0:ℝ) ≤ ((14142135623730952 / 10^16 : ℚ) : ℝ) by positivity)] at h3
    exact h3

/-- √8 enclosure. -/
theorem sqrt8_mem : QInterval.mem ⟨((28284271247461900 : ℚ) / 10^16),
    ((28284271247461902 : ℚ) / 10^16)⟩ (Real.sqrt 8) := by
  constructor
  · show ((28284271247461900 / 10^16 : ℚ) : ℝ) ≤ Real.sqrt 8
    rw [Real.le_sqrt (show (0:ℝ) ≤ ((28284271247461900 / 10^16 : ℚ) : ℝ) by positivity)
      (show (0:ℝ) ≤ (8:ℝ) by norm_num)]
    norm_num
  · show Real.sqrt 8 ≤ ((28284271247461902 / 10^16 : ℚ) : ℝ)
    have h2 : (8:ℝ) ≤ ((28284271247461902 / 10^16 : ℚ) : ℝ) ^ 2 := by norm_num
    have h3 := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq (show (0:ℝ) ≤ ((28284271247461902 / 10^16 : ℚ) : ℝ) by positivity)] at h3
    exact h3

/-- `1/√8` enclosure from the √8 one (both positive). -/
theorem inv_sqrt8_mem : QInterval.mem ⟨(10^16 / (28284271247461902 : ℚ)),
    (10^16 / (28284271247461900 : ℚ))⟩ ((Real.sqrt 8)⁻¹) := by
  have h8 := sqrt8_mem
  simp only [QInterval.mem] at h8
  constructor
  · show ((10^16 / (28284271247461902 : ℚ) : ℚ) : ℝ) ≤ (Real.sqrt 8)⁻¹
    have h8hi := h8.2
    have h := inv_anti₀ (show (0:ℝ) < Real.sqrt 8 by positivity) h8hi
    simpa using h
  · show (Real.sqrt 8)⁻¹ ≤ ((10^16 / (28284271247461900 : ℚ) : ℚ) : ℝ)
    have h8lo := h8.1
    have h := inv_anti₀
      (show (0:ℝ) < ((28284271247461900 / 10^16 : ℚ) : ℝ) by norm_num) h8lo
    simpa using h

theorem arctan_inv_sqrt8_mem : QInterval.mem
    ⟨atanLoQ (10^16 / (28284271247461902 : ℚ)), atanHiQ (10^16 / (28284271247461900 : ℚ))⟩
    (Real.arctan ((Real.sqrt 8)⁻¹)) := by
  have h1 := inv_sqrt8_mem
  constructor
  · have hlo := atanLo_le_arctan_of_le (by positivity) h1.1
    rwa [atanLoQ_cast]
  · have hhi := arctan_le_atanHi_of_le (by positivity) h1.2
    rwa [atanHiQ_cast]

/-- `sol0r` enclosure via `sol0r = π/2 − 3·arctan(1/√8)`. -/
theorem sol0r_mem : QInterval.mem
    ⟨((121409621406436400210237719588433102233788450814209929423056555411796724812877335915869189840573471532949897571370491944749071315685684027625163265732320295708012958473465265236922177418253521755660513634621181035499151025899619677175242729887239208680760799047278475377 : ℚ) / 220229989381075599284311338037011406743383560767888937034516259567559829285294744364441019711621268395469142407407328334248034111591057427931598543268586476868001225203980331597303939645079898365821897451537638198418822743037521762599100744114971509900000000000000000000),
    ((5061252747198240602244696575608178521245434399878818948715012375918740681836149597117688886520483772256259238524312330003746137118954315943287692556596672548857703134127164189884181424712910195903042262040366434877396505469337041410689379594726296508726735861969043270744400059858053172940891925617891679837441569797592606531489081 : ℚ) / 9180818002866829050617951155749399374836768638830528970259386410196234127555010293013616747934926958219215519358827672689843271629580986699995840360442313656710424609208967010041006480539709560359887136079579856435883956610472351071360430794474074625293048743136279353618488062595505263620976378104241964245964600000000000000000000)⟩ sol0r := by
  rw [sol0r_eq]
  have hpi := pi_mem
  have hat := arctan_inv_sqrt8_mem
  simp only [QInterval.mem] at hpi hat
  push_cast at hpi hat
  constructor
  · show (((121409621406436400210237719588433102233788450814209929423056555411796724812877335915869189840573471532949897571370491944749071315685684027625163265732320295708012958473465265236922177418253521755660513634621181035499151025899619677175242729887239208680760799047278475377/220229989381075599284311338037011406743383560767888937034516259567559829285294744364441019711621268395469142407407328334248034111591057427931598543268586476868001225203980331597303939645079898365821897451537638198418822743037521762599100744114971509900000000000000000000) : ℚ) : ℝ) ≤ Real.pi / 2 - 3 * Real.arctan ((Real.sqrt 8)⁻¹)
    have eQ : (121409621406436400210237719588433102233788450814209929423056555411796724812877335915869189840573471532949897571370491944749071315685684027625163265732320295708012958473465265236922177418253521755660513634621181035499151025899619677175242729887239208680760799047278475377/220229989381075599284311338037011406743383560767888937034516259567559829285294744364441019711621268395469142407407328334248034111591057427931598543268586476868001225203980331597303939645079898365821897451537638198418822743037521762599100744114971509900000000000000000000 : ℚ) = (((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * atanHiQ (10^16 / (28284271247461900 : ℚ)) : ℚ) := by
      norm_num [atanLoQ, atanHiQ]
    have eR : ((121409621406436400210237719588433102233788450814209929423056555411796724812877335915869189840573471532949897571370491944749071315685684027625163265732320295708012958473465265236922177418253521755660513634621181035499151025899619677175242729887239208680760799047278475377/220229989381075599284311338037011406743383560767888937034516259567559829285294744364441019711621268395469142407407328334248034111591057427931598543268586476868001225203980331597303939645079898365821897451537638198418822743037521762599100744114971509900000000000000000000 : ℚ) : ℝ) = ((((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * atanHiQ (10^16 / (28284271247461900 : ℚ)) : ℚ) : ℝ) := by rw [eQ]
    rw [eR]
    push_cast
    linarith
  · show Real.pi / 2 - 3 * Real.arctan ((Real.sqrt 8)⁻¹)
      ≤ (((5061252747198240602244696575608178521245434399878818948715012375918740681836149597117688886520483772256259238524312330003746137118954315943287692556596672548857703134127164189884181424712910195903042262040366434877396505469337041410689379594726296508726735861969043270744400059858053172940891925617891679837441569797592606531489081/9180818002866829050617951155749399374836768638830528970259386410196234127555010293013616747934926958219215519358827672689843271629580986699995840360442313656710424609208967010041006480539709560359887136079579856435883956610472351071360430794474074625293048743136279353618488062595505263620976378104241964245964600000000000000000000) : ℚ) : ℝ)
    have eQ : (5061252747198240602244696575608178521245434399878818948715012375918740681836149597117688886520483772256259238524312330003746137118954315943287692556596672548857703134127164189884181424712910195903042262040366434877396505469337041410689379594726296508726735861969043270744400059858053172940891925617891679837441569797592606531489081/9180818002866829050617951155749399374836768638830528970259386410196234127555010293013616747934926958219215519358827672689843271629580986699995840360442313656710424609208967010041006480539709560359887136079579856435883956610472351071360430794474074625293048743136279353618488062595505263620976378104241964245964600000000000000000000 : ℚ) = (((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * atanLoQ (10^16 / (28284271247461902 : ℚ)) : ℚ) := by
      norm_num [atanLoQ, atanHiQ]
    have eR : ((5061252747198240602244696575608178521245434399878818948715012375918740681836149597117688886520483772256259238524312330003746137118954315943287692556596672548857703134127164189884181424712910195903042262040366434877396505469337041410689379594726296508726735861969043270744400059858053172940891925617891679837441569797592606531489081/9180818002866829050617951155749399374836768638830528970259386410196234127555010293013616747934926958219215519358827672689843271629580986699995840360442313656710424609208967010041006480539709560359887136079579856435883956610472351071360430794474074625293048743136279353618488062595505263620976378104241964245964600000000000000000000 : ℚ) : ℝ) = ((((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * atanLoQ (10^16 / (28284271247461902 : ℚ)) : ℚ) : ℝ) := by rw [eQ]
    rw [eR]
    push_cast
    linarith

/-- `1/π` enclosure from the π one. -/
theorem inv_pi_mem : QInterval.mem ⟨(10^20 / (314159265358979323847 : ℚ)),
    (10^20 / (314159265358979323846 : ℚ))⟩ ((Real.pi)⁻¹) := by
  have hpi := pi_mem
  simp only [QInterval.mem] at hpi
  constructor
  · show ((10^20 / (314159265358979323847 : ℚ) : ℚ) : ℝ) ≤ (Real.pi)⁻¹
    have h := inv_anti₀ (show (0:ℝ) < Real.pi by positivity) hpi.2
    simpa using h
  · show (Real.pi)⁻¹ ≤ ((10^20 / (314159265358979323846 : ℚ) : ℚ) : ℝ)
    have h := inv_anti₀
      (show (0:ℝ) < ((314159265358979323846 / 10^20 : ℚ) : ℝ) by norm_num) hpi.1
    simpa using h

/-- `const1 = sol0 / π = sol0 * (1 * π⁻¹)`. -/
noncomputable def const1r : ℝ := sol0r * ((1:ℝ) * (Real.pi)⁻¹)

/-- EXPR-form of the sol0 enclosure (bridged from the literal statement). -/
theorem sol0r_memE : QInterval.mem
    ⟨(((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ)))), (((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ))))⟩ sol0r := by
  have h := sol0r_mem
  simp only [QInterval.mem] at h
  have e1 : ((((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ)))) : ℚ) = ((((121409621406436400210237719588433102233788450814209929423056555411796724812877335915869189840573471532949897571370491944749071315685684027625163265732320295708012958473465265236922177418253521755660513634621181035499151025899619677175242729887239208680760799047278475377 : ℚ) / 220229989381075599284311338037011406743383560767888937034516259567559829285294744364441019711621268395469142407407328334248034111591057427931598543268586476868001225203980331597303939645079898365821897451537638198418822743037521762599100744114971509900000000000000000000)) : ℚ) := by
    norm_num [atanLoQ, atanHiQ]
  have e2 : ((((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ)))) : ℚ) = ((((5061252747198240602244696575608178521245434399878818948715012375918740681836149597117688886520483772256259238524312330003746137118954315943287692556596672548857703134127164189884181424712910195903042262040366434877396505469337041410689379594726296508726735861969043270744400059858053172940891925617891679837441569797592606531489081 : ℚ) / 9180818002866829050617951155749399374836768638830528970259386410196234127555010293013616747934926958219215519358827672689843271629580986699995840360442313656710424609208967010041006480539709560359887136079579856435883956610472351071360430794474074625293048743136279353618488062595505263620976378104241964245964600000000000000000000)) : ℚ) := by
    norm_num [atanLoQ, atanHiQ]
  constructor
  · rw [e1]
    exact h.1
  · rw [e2]
    exact h.2

theorem const1r_mem : QInterval.mem
    ⟨((121409621406436400210237719588433102233788450814209929423056555411796724812877335915869189840573471532949897571370491944749071315685684027625163265732320295708012958473465265236922177418253521755660513634621181035499151025899619677175242729887239208680760799047278475377 : ℚ) / 691872916739745278594442846375464475826796301172889509458269144625360179720838443304495394805032006436773169656414401648650732539334586806997306094789620019901981137107049221431577157503896794788213874999346625378307353260576599171729933687204853634987512605535706665853),
     ((5061252747198240602244696575608178521245434399878818948715012375918740681836149597117688886520483772256259238524312330003746137118954315943287692556596672548857703134127164189884181424712910195903042262040366434877396505469337041410689379594726296508726735861969043270744400059858053172940891925617891679837441569797592606531489081 : ℚ) / 28842390391751347464451017130690340461509523535495677534448167639044665960476836080057997846785253988674959527072940522978834165737782527609449658885559179568957479950407612941171239779712327579135843732849299977374237915451532593107471220787502424877967945049171117639824409959504127040781541808609828307038673375814142793420518516)⟩ const1r := by
  have hs := sol0r_memE
  have hi := inv_pi_mem
  simp only [QInterval.mem] at hs hi
  have e_lo : (((121409621406436400210237719588433102233788450814209929423056555411796724812877335915869189840573471532949897571370491944749071315685684027625163265732320295708012958473465265236922177418253521755660513634621181035499151025899619677175242729887239208680760799047278475377 : ℚ) / 691872916739745278594442846375464475826796301172889509458269144625360179720838443304495394805032006436773169656414401648650732539334586806997306094789620019901981137107049221431577157503896794788213874999346625378307353260576599171729933687204853634987512605535706665853) : ℚ) = ((((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ)))) * ((10^20 / (314159265358979323847 : ℚ))) : ℚ) := by
    norm_num [atanLoQ, atanHiQ]
  have e_hi : (((5061252747198240602244696575608178521245434399878818948715012375918740681836149597117688886520483772256259238524312330003746137118954315943287692556596672548857703134127164189884181424712910195903042262040366434877396505469337041410689379594726296508726735861969043270744400059858053172940891925617891679837441569797592606531489081 : ℚ) / 28842390391751347464451017130690340461509523535495677534448167639044665960476836080057997846785253988674959527072940522978834165737782527609449658885559179568957479950407612941171239779712327579135843732849299977374237915451532593107471220787502424877967945049171117639824409959504127040781541808609828307038673375814142793420518516) : ℚ) = ((((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ)))) * ((10^20 / (314159265358979323846 : ℚ))) : ℚ) := by
    norm_num [atanLoQ, atanHiQ]
  rw [const1r]
  have hs0 : (0:ℝ) ≤ sol0r := le_trans (by exact_mod_cast (show (0:ℚ) ≤ ((((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ)))) : ℚ) by norm_num [atanLoQ, atanHiQ])) hs.1
  constructor
  · rw [e_lo]
    have := mul_le_mul hs.1 hi.1
      (by exact_mod_cast (show (0:ℚ) ≤ (((10^20 / (314159265358979323847 : ℚ))) : ℚ) by norm_num)) hs0
    simpa [one_mul] using this
  · rw [e_hi]
    have := mul_le_mul hs.2 hi.2
      (by positivity)
      (by exact_mod_cast (show (0:ℚ) ≤ ((((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ)))) : ℚ) by norm_num [atanLoQ, atanHiQ]))
    simpa [one_mul] using this

/-- `tau0 = 4·π − 20·sol0`. -/
noncomputable def tau0r : ℝ := 4 * Real.pi - 20 * sol0r

theorem tau0r_pos : (0:ℝ) < tau0r := by
  rw [tau0r]
  have hs := sol0r_memE
  have hpi := pi_mem
  simp only [QInterval.mem] at hs hpi
  have key1 : (0:ℝ) < 4 * (((314159265358979323846 : ℚ) / 10^20 : ℚ) : ℝ) - 20 * ((((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ))) : ℚ) : ℝ) := by
    exact_mod_cast (show (0:ℚ) < (4 * ((314159265358979323846 : ℚ) / 10^20) - 20 * (((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ)))) : ℚ) by norm_num [atanLoQ, atanHiQ])
  have h1 := mul_le_mul_of_nonneg_left hpi.1 (show (0:ℝ) ≤ (4:ℝ) by norm_num)
  have h2 := mul_le_mul_of_nonneg_left hs.2 (show (0:ℝ) ≤ (20:ℝ) by norm_num)
  linarith
/-- `mm1 = sol0 * √8 * (4π − 20·sol0)⁻¹`. -/
noncomputable def mm1r : ℝ := sol0r * Real.sqrt 8 * (4 * Real.pi - 20 * sol0r)⁻¹

/-- EXPR-form tau0 enclosure. -/
theorem tau0r_memE : QInterval.mem
    ⟨(4 * ((314159265358979323846 : ℚ) / 10^20) - 20 * (((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ))))), (4 * ((314159265358979323847 : ℚ) / 10^20) - 20 * (((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ)))))⟩ (4 * Real.pi - 20 * sol0r) := by
  have hs := sol0r_memE
  have hpi := pi_mem
  simp only [QInterval.mem] at hs hpi
  constructor
  · have key1 : ((4 * ((314159265358979323846 : ℚ) / 10^20) - 20 * (((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ)))) : ℚ) : ℝ) = 4 * (((314159265358979323846 : ℚ) / 10^20 : ℚ) : ℝ) - 20 * ((((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ))) : ℚ) : ℝ) := by
      push_cast
      ring
    rw [key1]
    have h1 := mul_le_mul_of_nonneg_left hpi.1 (show (0:ℝ) ≤ (4:ℝ) by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hs.2 (show (0:ℝ) ≤ (20:ℝ) by norm_num)
    linarith
  · have key2 : ((4 * ((314159265358979323847 : ℚ) / 10^20) - 20 * (((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ)))) : ℚ) : ℝ) = 4 * (((314159265358979323847 : ℚ) / 10^20 : ℚ) : ℝ) - 20 * ((((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ))) : ℚ) : ℝ) := by
      push_cast
      ring
    rw [key2]
    have h1 := mul_le_mul_of_nonneg_left hpi.2 (show (0:ℝ) ≤ (4:ℝ) by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hs.1 (show (0:ℝ) ≤ (20:ℝ) by norm_num)
    linarith


theorem mm1r_mem : QInterval.mem
    ⟨((34339826639113038793282444604470758699720514011668185312335413954892541711783467947742473786804567336577486874705790933853273006734806488728007765029933502509304471734419697995128001915406751320996089269879069257473818471750602230022261744540826721192351912610673269877876165128956363 : ℚ) / 33929923883025311017301699373319585863141618840735944937194547026550622262580705490059778240865859508809472719824776769962150384362466667548595906451207416544766537895889158098786508165051674403964522730496288080324639252431400314341488015107463036633483444119725715587200000000000000),
     ((71576922776858379620746998371185897562085893850918743857815809185748476961084499686683981509655309884109696995672016300382694591127174662684402500835179828658403625847358602665324403162387372126055649048681091467133806643433693560596853827910532873495069682765414334067464947962075796068628871199488170105506716814684433053355514316982430938246031 : ℚ) / 70722533115202889064550685052988957105647030722031655817462115189019251025921761889391068283656702547873266689027577459202069602860218957860223922051516336493379285595435839835006653122955531992412648452949356059745107762096947721080486456277418846686685314786518025722048193204277223521541643610407398157029310536523595215261462220000000000000000)⟩ mm1r := by
  have hs := sol0r_memE
  have h8 := sqrt8_mem
  have ht := tau0r_memE
  simp only [QInterval.mem] at hs h8 ht
  have hs0 : (0:ℝ) ≤ sol0r := le_trans
    (by exact_mod_cast (show (0:ℚ) ≤ ((((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ)))) : ℚ) by norm_num [atanLoQ, atanHiQ])
      : (0:ℝ) ≤ ((((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ))) : ℚ) : ℝ)) hs.1
  have hs8 : (0:ℝ) ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
  have ht0 : (0:ℝ) ≤ 4 * Real.pi - 20 * sol0r := le_of_lt (by
    rw [show (4 * Real.pi - 20 * sol0r : ℝ) = tau0r from rfl]; exact tau0r_pos)
  have ht0pos : (0:ℝ) < 4 * Real.pi - 20 * sol0r := by
    rw [show (4 * Real.pi - 20 * sol0r : ℝ) = tau0r from rfl]; exact tau0r_pos
  have hthinn : (0:ℝ) ≤ ((4 * ((314159265358979323847 : ℚ) / 10^20) - 20 * (((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ)))) : ℚ) : ℝ)⁻¹ :=
    inv_nonneg.mpr (le_of_lt (by
      exact_mod_cast (show (0:ℚ) < (4 * ((314159265358979323847 : ℚ) / 10^20) - 20 * (((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ)))) : ℚ) by norm_num [atanLoQ, atanHiQ])))
  have htlo_pos : (0:ℝ) < ((4 * ((314159265358979323846 : ℚ) / 10^20) - 20 * (((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ)))) : ℚ) : ℝ) := by
    exact_mod_cast (show (0:ℚ) < (4 * ((314159265358979323846 : ℚ) / 10^20) - 20 * (((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ)))) : ℚ) by norm_num [atanLoQ, atanHiQ])
  have e_lo : (((34339826639113038793282444604470758699720514011668185312335413954892541711783467947742473786804567336577486874705790933853273006734806488728007765029933502509304471734419697995128001915406751320996089269879069257473818471750602230022261744540826721192351912610673269877876165128956363 : ℚ) / 33929923883025311017301699373319585863141618840735944937194547026550622262580705490059778240865859508809472719824776769962150384362466667548595906451207416544766537895889158098786508165051674403964522730496288080324639252431400314341488015107463036633483444119725715587200000000000000) : ℚ) = ((((((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ)))) * (((28284271247461900 : ℚ) / 10^16))) * (4 * ((314159265358979323847 : ℚ) / 10^20) - 20 * (((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ)))))⁻¹) : ℚ) := by
    norm_num [atanLoQ, atanHiQ]
  have e_hi : (((71576922776858379620746998371185897562085893850918743857815809185748476961084499686683981509655309884109696995672016300382694591127174662684402500835179828658403625847358602665324403162387372126055649048681091467133806643433693560596853827910532873495069682765414334067464947962075796068628871199488170105506716814684433053355514316982430938246031 : ℚ) / 70722533115202889064550685052988957105647030722031655817462115189019251025921761889391068283656702547873266689027577459202069602860218957860223922051516336493379285595435839835006653122955531992412648452949356059745107762096947721080486456277418846686685314786518025722048193204277223521541643610407398157029310536523595215261462220000000000000000) : ℚ) = ((((((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ)))) * (((28284271247461902 : ℚ) / 10^16))) * (4 * ((314159265358979323846 : ℚ) / 10^20) - 20 * (((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ)))))⁻¹) : ℚ) := by
    norm_num [atanLoQ, atanHiQ]
  rw [mm1r]
  constructor
  · rw [e_lo]
    have h1 := mul_le_mul hs.1 h8.1
      (by exact_mod_cast (show (0:ℚ) ≤ ((((28284271247461900 : ℚ) / 10^16)) : ℚ) by norm_num)
        : (0:ℝ) ≤ ((((28284271247461900 : ℚ) / 10^16) : ℚ) : ℝ)) hs0
    have h2 := inv_anti₀ ht0pos ht.2
    have := mul_le_mul h1 h2 hthinn (mul_nonneg hs0 hs8)
    simpa [mul_assoc] using this
  · rw [e_hi]
    have h1 := mul_le_mul hs.2 h8.2 hs8
      (by exact_mod_cast (show (0:ℚ) ≤ ((((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ)))) : ℚ) by norm_num [atanLoQ, atanHiQ])
        : (0:ℝ) ≤ ((((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ))) : ℚ) : ℝ))
    have h2 := inv_anti₀ htlo_pos ht.1
    have := mul_le_mul h1 h2 (inv_nonneg.mpr ht0)
      (mul_nonneg
        (by exact_mod_cast (show (0:ℚ) ≤ (((((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ))))) : ℚ) by norm_num [atanLoQ, atanHiQ])
          : (0:ℝ) ≤ (((((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ)))) : ℚ) : ℝ))
        (by exact_mod_cast (show (0:ℚ) ≤ ((((28284271247461902 : ℚ) / 10^16)) : ℚ) by norm_num)
          : (0:ℝ) ≤ ((((28284271247461902 : ℚ) / 10^16) : ℚ) : ℝ)))
    simpa [mul_assoc] using this


/-- `mm2 = (6·sol0 − π) * √2 * (6·(4π − 20·sol0))⁻¹`. -/
noncomputable def mm2r : ℝ := (6 * sol0r - Real.pi) * Real.sqrt 2 * (6 * (4 * Real.pi - 20 * sol0r))⁻¹

theorem mm2r_mem : QInterval.mem
    ⟨((3449249125427482700915246815924313430645667307420676158703447316007969969569212109809500779975046761705685183587847678600082270705278565797021900628307132591433949062819388850320537133384489667542888244280978885493179024771075896494305789762830142927901632265331962578055038465751057 : ℚ) / 135719695532101244069206797493278343452566475362943779748778188106202489050322821960239112963463438035237890879299107079848601537449866670194383625804829666179066151583556632395146032660206697615858090921985152321298557009725601257365952060429852146533933776478902862348800000000000000),
     ((89868916785034370062931612425852035601126491118633146457264069529313420236213764022023435555666049601438093447930530142663991421645095194734562717771363462325218662753877187115505353379124964386749125376807668634189360663144731084392892135592155188600155370620313674994744421884959026377082956267207532172581162450030373072264001916913393750431 : ℚ) / 3536126655760144453227534252649447855282351536101582790873105759450962551296088094469553414182835127393663334451378872960103480143010947893011196102575816824668964279771791991750332656147776599620632422647467802987255388104847386054024322813870942334334265739325901286102409660213861176077082180520369907851465526826179760763073111000000000000000)⟩ mm2r := by
  have hs := sol0r_memE
  have h2m := sqrt2_mem
  have hpi := pi_mem
  have ht := tau0r_memE
  simp only [QInterval.mem] at hs h2m hpi ht
  have hs6 : ((6 * (((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ)))) - ((314159265358979323847 : ℚ) / 10^20) : ℚ) : ℝ) ≤ 6 * sol0r - Real.pi ∧
      (6 * sol0r - Real.pi) ≤ ((6 * (((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ)))) - ((314159265358979323846 : ℚ) / 10^20) : ℚ) : ℝ) := by
    constructor
    · have key : ((6 * (((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ)))) - ((314159265358979323847 : ℚ) / 10^20) : ℚ) : ℝ) = 6 * ((((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ))) : ℚ) : ℝ) - (((314159265358979323847 : ℚ) / 10^20 : ℚ) : ℝ) := by
        push_cast
        ring
      rw [key]
      have h1 := mul_le_mul_of_nonneg_left hs.1 (show (0:ℝ) ≤ (6:ℝ) by norm_num)
      have h2 := mul_le_mul_of_nonneg_left hpi.2 (show (0:ℝ) ≤ (1:ℝ) by norm_num)
      linarith
    · have key : ((6 * (((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ)))) - ((314159265358979323846 : ℚ) / 10^20) : ℚ) : ℝ) = 6 * ((((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ))) : ℚ) : ℝ) - (((314159265358979323846 : ℚ) / 10^20 : ℚ) : ℝ) := by
        push_cast
        ring
      rw [key]
      have h1 := mul_le_mul_of_nonneg_left hs.2 (show (0:ℝ) ≤ (6:ℝ) by norm_num)
      have h2 := mul_le_mul_of_nonneg_left hpi.1 (show (0:ℝ) ≤ (1:ℝ) by norm_num)
      linarith
  have hden : ((6 * (4 * ((314159265358979323846 : ℚ) / 10^20) - 20 * (((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ))))) : ℚ) : ℝ) ≤ 6 * (4 * Real.pi - 20 * sol0r) ∧
      (6 * (4 * Real.pi - 20 * sol0r)) ≤ ((6 * (4 * ((314159265358979323847 : ℚ) / 10^20) - 20 * (((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ))))) : ℚ) : ℝ) := by
    constructor
    · have key : ((6 * (4 * ((314159265358979323846 : ℚ) / 10^20) - 20 * (((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ))))) : ℚ) : ℝ) = 6 * ((4 * ((314159265358979323846 : ℚ) / 10^20) - 20 * (((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ)))) : ℚ) : ℝ) := by
        push_cast
        ring
      rw [key]
      have := mul_le_mul_of_nonneg_left ht.1 (show (0:ℝ) ≤ (6:ℝ) by norm_num)
      linarith
    · have key : ((6 * (4 * ((314159265358979323847 : ℚ) / 10^20) - 20 * (((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ))))) : ℚ) : ℝ) = 6 * ((4 * ((314159265358979323847 : ℚ) / 10^20) - 20 * (((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ)))) : ℚ) : ℝ) := by
        push_cast
        ring
      rw [key]
      have := mul_le_mul_of_nonneg_left ht.2 (show (0:ℝ) ≤ (6:ℝ) by norm_num)
      linarith
  have hs6pos : (0:ℝ) < 6 * sol0r - Real.pi := by
    have key : (0:ℝ) < 6 * ((((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ))) : ℚ) : ℝ) - (((314159265358979323847 : ℚ) / 10^20 : ℚ) : ℝ) := by
      exact_mod_cast (show (0:ℚ) < (6 * (((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ)))) - ((314159265358979323847 : ℚ) / 10^20) : ℚ) by norm_num [atanLoQ, atanHiQ])
    have h1 := mul_le_mul_of_nonneg_left hs.1 (show (0:ℝ) ≤ (6:ℝ) by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hpi.2 (show (0:ℝ) ≤ (1:ℝ) by norm_num)
    linarith
  have ht0 : (0:ℝ) ≤ 6 * (4 * Real.pi - 20 * sol0r) := by
    have h := tau0r_pos
    rw [show (4 * Real.pi - 20 * sol0r : ℝ) = tau0r from rfl]
    linarith
  have ht0pos : (0:ℝ) < 6 * (4 * Real.pi - 20 * sol0r) := by
    have h := tau0r_pos
    rw [show (4 * Real.pi - 20 * sol0r : ℝ) = tau0r from rfl]
    linarith
  have hsthi_inv : (0:ℝ) ≤ ((6 * (4 * ((314159265358979323847 : ℚ) / 10^20) - 20 * (((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ))))) : ℚ) : ℝ)⁻¹ :=
    inv_nonneg.mpr (le_of_lt (by
      exact_mod_cast (show (0:ℚ) < (6 * (4 * ((314159265358979323847 : ℚ) / 10^20) - 20 * (((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ))))) : ℚ) by norm_num [atanLoQ, atanHiQ])))
  have hstlo_pos : (0:ℝ) < ((6 * (4 * ((314159265358979323846 : ℚ) / 10^20) - 20 * (((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ))))) : ℚ) : ℝ) := by
    exact_mod_cast (show (0:ℚ) < (6 * (4 * ((314159265358979323846 : ℚ) / 10^20) - 20 * (((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ))))) : ℚ) by norm_num [atanLoQ, atanHiQ])
  have e_lo : (((3449249125427482700915246815924313430645667307420676158703447316007969969569212109809500779975046761705685183587847678600082270705278565797021900628307132591433949062819388850320537133384489667542888244280978885493179024771075896494305789762830142927901632265331962578055038465751057 : ℚ) / 135719695532101244069206797493278343452566475362943779748778188106202489050322821960239112963463438035237890879299107079848601537449866670194383625804829666179066151583556632395146032660206697615858090921985152321298557009725601257365952060429852146533933776478902862348800000000000000) : ℚ) = ((((6 * (((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ)))) - ((314159265358979323847 : ℚ) / 10^20)) * (((14142135623730950 : ℚ) / 10^16))) * (6 * (4 * ((314159265358979323847 : ℚ) / 10^20) - 20 * (((314159265358979323846 : ℚ) / 10^20) / 2 - 3 * (atanHiQ (10^16 / (28284271247461900 : ℚ))))))⁻¹) : ℚ) := by
    norm_num [atanLoQ, atanHiQ]
  have e_hi : (((89868916785034370062931612425852035601126491118633146457264069529313420236213764022023435555666049601438093447930530142663991421645095194734562717771363462325218662753877187115505353379124964386749125376807668634189360663144731084392892135592155188600155370620313674994744421884959026377082956267207532172581162450030373072264001916913393750431 : ℚ) / 3536126655760144453227534252649447855282351536101582790873105759450962551296088094469553414182835127393663334451378872960103480143010947893011196102575816824668964279771791991750332656147776599620632422647467802987255388104847386054024322813870942334334265739325901286102409660213861176077082180520369907851465526826179760763073111000000000000000) : ℚ) = ((((6 * (((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ)))) - ((314159265358979323846 : ℚ) / 10^20)) * (((14142135623730952 : ℚ) / 10^16))) * (6 * (4 * ((314159265358979323846 : ℚ) / 10^20) - 20 * (((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ))))))⁻¹) : ℚ) := by
    norm_num [atanLoQ, atanHiQ]
  rw [mm2r]
  constructor
  · rw [e_lo]
    have h1 := mul_le_mul hs6.1 h2m.1
      (by exact_mod_cast (show (0:ℚ) ≤ ((((14142135623730950 : ℚ) / 10^16)) : ℚ) by norm_num)
        : (0:ℝ) ≤ ((((14142135623730950 : ℚ) / 10^16) : ℚ) : ℝ)) hs6pos.le
    have h2 := inv_anti₀ ht0pos hden.2
    have := mul_le_mul h1 h2 hsthi_inv (mul_nonneg hs6pos.le (Real.sqrt_nonneg 2))
    simpa [mul_assoc] using this
  · rw [e_hi]
    have h1 := mul_le_mul hs6.2 h2m.2
      (by positivity)
      (by exact_mod_cast (show (0:ℚ) ≤ ((6 * (((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ)))) - ((314159265358979323846 : ℚ) / 10^20)) : ℚ) by norm_num [atanLoQ, atanHiQ])
        : (0:ℝ) ≤ ((6 * (((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ)))) - ((314159265358979323846 : ℚ) / 10^20) : ℚ) : ℝ))
    have h2 := inv_anti₀ hstlo_pos hden.1
    have := mul_le_mul h1 h2 (inv_nonneg.mpr ht0)
      (mul_nonneg
        (by exact_mod_cast (show (0:ℚ) ≤ (((6 * ((((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ))))) - ((314159265358979323846 : ℚ) / 10^20))) : ℚ) by norm_num [atanLoQ, atanHiQ])
          : (0:ℝ) ≤ (((6 * ((((314159265358979323847 : ℚ) / 10^20) / 2 - 3 * (atanLoQ (10^16 / (28284271247461902 : ℚ))))) - ((314159265358979323846 : ℚ) / 10^20)) : ℚ) : ℝ))
        (by exact_mod_cast (show (0:ℚ) ≤ ((((14142135623730952 : ℚ) / 10^16)) : ℚ) by norm_num)
          : (0:ℝ) ≤ ((((14142135623730952 : ℚ) / 10^16) : ℚ) : ℝ)))
    simpa [mul_assoc] using this


/-! ## The Fin-6 strict-HOL second-order jet -/

/-- The strict-HOL second-order jet in six variables: centre value `v`,
centre gradient `g` (6 channels), whole-box lower-triangular Hessian `e`
(21 channels, `j ≤ i`), as in HOL `second_bounded`. -/
structure HOL2Jet6 (D : Set (Fin 6 → ℝ)) (c : Fin 6 → ℝ) (wQ : Fin 6 → ℚ)
    (f : (Fin 6 → ℝ) → ℝ) where
  v : QInterval
  g : Fin 6 → QInterval
  e : (i j : Fin 6) → j ≤ i → QInterval
  hc : c ∈ D
  diff2c : ∀ x ∈ D, ContDiffAt ℝ 2 f x
  v_mem : v.mem (f c)
  g_mem : ∀ i, (g i).mem (partial1 i f c)
  e_mem : ∀ x ∈ D, ∀ i j (hij : j ≤ i), (e i j hij).mem (partial2 j i f x)

variable {D : Set (Fin 6 → ℝ)} {c : Fin 6 → ℝ} {wQ : Fin 6 → ℚ}
variable {f : (Fin 6 → ℝ) → ℝ}

/-- Symmetric Hessian accessor (one canonical form per index pair). -/
def eL6 (J : HOL2Jet6 D c wQ f) (i j : Fin 6) : QInterval :=
  if h : j ≤ i then J.e i j h else J.e j i (le_of_lt (lt_of_not_ge h))

theorem eL6_comm (J : HOL2Jet6 D c wQ f) (i j : Fin 6) :
    eL6 J i j = eL6 J j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- HOL `sum2_wdf`: `Σ_i w_i · |df_i|` (exact rational, explicit 6 terms). -/
def sum2q6 (J : HOL2Jet6 D c wQ f) : ℚ :=
  wQ 0 * (J.g 0).iabs + wQ 1 * (J.g 1).iabs + wQ 2 * (J.g 2).iabs
    + wQ 3 * (J.g 3).iabs + wQ 4 * (J.g 4).iabs + wQ 5 * (J.g 5).iabs

/-- HOL `eval_m_taylor_error` (exact triangular shape, 21 channels). -/
def errq6 (J : HOL2Jet6 D c wQ f) : ℚ :=
  wQ 0 * (wQ 0 * (eL6 J 0 0).iabs)
    + wQ 1 * (wQ 1 * (eL6 J 1 1).iabs + 2 * (wQ 0 * (eL6 J 1 0).iabs))
    + wQ 2 * (wQ 2 * (eL6 J 2 2).iabs
        + 2 * (wQ 0 * (eL6 J 2 0).iabs + wQ 1 * (eL6 J 2 1).iabs))
    + wQ 3 * (wQ 3 * (eL6 J 3 3).iabs
        + 2 * (wQ 0 * (eL6 J 3 0).iabs + wQ 1 * (eL6 J 3 1).iabs
          + wQ 2 * (eL6 J 3 2).iabs))
    + wQ 4 * (wQ 4 * (eL6 J 4 4).iabs
        + 2 * (wQ 0 * (eL6 J 4 0).iabs + wQ 1 * (eL6 J 4 1).iabs
          + wQ 2 * (eL6 J 4 2).iabs + wQ 3 * (eL6 J 4 3).iabs))
    + wQ 5 * (wQ 5 * (eL6 J 5 5).iabs
        + 2 * (wQ 0 * (eL6 J 5 0).iabs + wQ 1 * (eL6 J 5 1).iabs
          + wQ 2 * (eL6 J 5 2).iabs + wQ 3 * (eL6 J 5 3).iabs
          + wQ 4 * (eL6 J 5 4).iabs))

/-- HOL `eval_m_taylor_bound`: the box-wide value enclosure. -/
def VBq6 (J : HOL2Jet6 D c wQ f) : QInterval :=
  ⟨J.v.lo - (sum2q6 J + errq6 J / 2), J.v.hi + (sum2q6 J + errq6 J / 2)⟩

/-- HOL `eval_m_taylor_partial_bound`: the box-wide partial enclosures. -/
def PBq6 (J : HOL2Jet6 D c wQ f) (i : Fin 6) : QInterval :=
  ⟨(J.g i).lo - ∑ k, wQ k * (eL6 J i k).iabs,
   (J.g i).hi + ∑ k, wQ k * (eL6 J i k).iabs⟩

/-- Soundness of `VBq6`: HOL's box value bound, the landed `taylor6_upper` /
`taylor6_lower` applied with the jet's own channels. -/
theorem mem_VBq6 (J : HOL2Jet6 D c wQ f)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    {x : Fin 6 → ℝ} (hx : x ∈ D) :
    (VBq6 J).mem (f x) := by
  have hg : ∀ i, |partial1 i f c| ≤ ((J.g i).iabs : ℝ) :=
    fun i => QInterval.abs_le_iabs (J.g_mem i)
  have he : ∀ y ∈ D, ∀ i j, |partial2 j i f y| ≤ ((eL6 J i j).iabs : ℝ) := by
    intro y hy i j
    by_cases h : j ≤ i
    · simp only [eL6, dif_pos h]
      exact QInterval.abs_le_iabs (J.e_mem y hy i j h)
    · simp only [eL6, dif_neg h]
      rw [partial2_comm (J.diff2c y hy) j i]
      exact QInterval.abs_le_iabs (J.e_mem y hy j i (le_of_lt (lt_of_not_ge h)))
  have hup := taylor6_upper (f := f) (D := D) (c := c) (w := fun i => (wQ i : ℝ))
      (fc := (J.v.hi : ℝ)) (g := fun i => ((J.g i).iabs : ℝ))
      (e := fun i j => ((eL6 J i j).iabs : ℝ))
      J.hc hconv J.diff2c hw J.v_mem.2 hg he x hx
  have hdn := taylor6_lower (f := f) (D := D) (c := c) (w := fun i => (wQ i : ℝ))
      (fc := (J.v.lo : ℝ)) (g := fun i => ((J.g i).iabs : ℝ))
      (e := fun i j => ((eL6 J i j).iabs : ℝ))
      J.hc hconv J.diff2c hw J.v_mem.1 hg he x hx
  have hcast : ((sum2q6 J + errq6 J / 2 : ℚ) : ℝ)
      = (∑ i, (wQ i : ℝ) * ((J.g i).iabs : ℝ)
        + (1 / 2 : ℝ) * ∑ i, ∑ j, (wQ i : ℝ) * (wQ j : ℝ) * ((eL6 J i j).iabs : ℝ)) := by
    simp only [sum2q6, errq6, Fin.sum_univ_six]
    rw [eL6_comm J 0 1, eL6_comm J 0 2, eL6_comm J 0 3, eL6_comm J 0 4, eL6_comm J 0 5,
      eL6_comm J 1 2, eL6_comm J 1 3, eL6_comm J 1 4, eL6_comm J 1 5, eL6_comm J 2 3,
      eL6_comm J 2 4, eL6_comm J 2 5, eL6_comm J 3 4, eL6_comm J 3 5, eL6_comm J 4 5]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · have hlo : ((VBq6 J).lo : ℝ)
        = (J.v.lo : ℝ) - ((sum2q6 J + errq6 J / 2 : ℚ) : ℝ) := by
      simp only [VBq6, QInterval.lo]
      push_cast
      ring
    rw [hlo, hcast]
    exact hdn
  · have hhi : ((VBq6 J).hi : ℝ)
        = (J.v.hi : ℝ) + ((sum2q6 J + errq6 J / 2 : ℚ) : ℝ) := by
      simp only [VBq6, QInterval.hi]
      push_cast
      ring
    rw [hhi, hcast, ← add_assoc]
    exact hup

/-- Soundness of `PBq6`: HOL's box partial bound via first-order Taylor
(`taylor26_lower`/`taylor26_upper`) on `partial1 i f`. -/
theorem mem_PBQ6 (J : HOL2Jet6 D c wQ f)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    {x : Fin 6 → ℝ} (hx : x ∈ D) (i : Fin 6) :
    (PBq6 J i).mem (partial1 i f x) := by
  have h1 : ∀ y ∈ D, ContDiffAt ℝ 1 (fun z => partial1 i f z) y :=
    fun y hy => contDiffAt_partial1 (J.diff2c y hy) i
  have heg : ∀ y ∈ D, ∀ k, |partial1 k (fun z => partial1 i f z) y| ≤ ((eL6 J i k).iabs : ℝ) := by
    intro y hy k
    have h2 : partial1 k (fun z => partial1 i f z) y = partial2 k i f y := rfl
    rw [h2]
    by_cases h : k ≤ i
    · simp only [eL6, dif_pos h]
      exact QInterval.abs_le_iabs (J.e_mem y hy i k h)
    · simp only [eL6, dif_neg h]
      rw [partial2_comm (J.diff2c y hy) k i]
      exact QInterval.abs_le_iabs (J.e_mem y hy k i (le_of_lt (lt_of_not_ge h)))
  have hdn := taylor26_lower (f := fun y => partial1 i f y) (D := D)
      (c := c) (w := fun i => (wQ i : ℝ)) (fc := ((J.g i).lo : ℝ))
      (g := fun k => ((eL6 J i k).iabs : ℝ)) J.hc hconv h1 hw (J.g_mem i).1 heg x hx
  have hup := taylor26_upper (f := fun y => partial1 i f y) (D := D)
      (c := c) (w := fun i => (wQ i : ℝ)) (fc := ((J.g i).hi : ℝ))
      (g := fun k => ((eL6 J i k).iabs : ℝ)) J.hc hconv h1 hw (J.g_mem i).2 heg x hx
  have hlo : (((J.g i).lo : ℚ) : ℝ) - ∑ k, (wQ k : ℝ) * ((eL6 J i k).iabs : ℝ)
      = ((PBq6 J i).lo : ℝ) := by
    simp only [PBq6, QInterval.lo, Fin.sum_univ_six]
    push_cast
    ring
  have hhi : (((J.g i).hi : ℚ) : ℝ) + ∑ k, (wQ k : ℝ) * ((eL6 J i k).iabs : ℝ)
      = ((PBq6 J i).hi : ℝ) := by
    simp only [PBq6, QInterval.hi, Fin.sum_univ_six]
    push_cast
    ring
  exact ⟨by rw [← hlo]; exact hdn, by rw [← hhi]; exact hup⟩

/-! ### Base jets -/

/-- Rational constant jet (channels rounded outward). -/
def hRat6 (q : ℚ) (D : Set (Fin 6 → ℝ)) (c : Fin 6 → ℝ) (wQ : Fin 6 → ℚ)
    (hc : c ∈ D) : HOL2Jet6 D c wQ (fun _ : Fin 6 → ℝ => ((q : ℚ) : ℝ)) where
  v := roundOut (QInterval.const q)
  g := fun _ => roundOut (QInterval.const 0)
  e := fun _ _ _ => roundOut (QInterval.const 0)
  hc := hc
  diff2c := fun _ _ => contDiffAt_const
  v_mem := mem_roundOut (QInterval.mem_const (q := q))
  g_mem := fun i => mem_roundOut (by
    have h0 : partial1 i (fun _ : Fin 6 → ℝ => ((q : ℚ) : ℝ)) c = 0 := by
      simp [partial1]
    rw [h0]
    simpa using (QInterval.mem_const (q := (0 : ℚ))))
  e_mem := fun x hx i j hij => mem_roundOut (by
    have h0 : partial2 j i (fun _ : Fin 6 → ℝ => ((q : ℚ) : ℝ)) x = 0 := by
      simp [partial2, partial1]
    rw [h0]
    simpa using (QInterval.mem_const (q := (0 : ℚ))))

/-- Constant jet with a rational enclosure. -/
def hCst6 (a : ℝ) (V : QInterval) (hmem : V.mem a) (D : Set (Fin 6 → ℝ))
    (c : Fin 6 → ℝ) (wQ : Fin 6 → ℚ) (hc : c ∈ D) :
    HOL2Jet6 D c wQ (fun _ : Fin 6 → ℝ => a) where
  v := roundOut V
  g := fun _ => roundOut (QInterval.const 0)
  e := fun _ _ _ => roundOut (QInterval.const 0)
  hc := hc
  diff2c := fun _ _ => contDiffAt_const
  v_mem := mem_roundOut hmem
  g_mem := fun i => mem_roundOut (by
    have h0 : partial1 i (fun _ : Fin 6 → ℝ => a) c = 0 := by simp [partial1]
    rw [h0]
    simpa using (QInterval.mem_const (q := (0 : ℚ))))
  e_mem := fun x hx i j hij => mem_roundOut (by
    have h0 : partial2 j i (fun _ : Fin 6 → ℝ => a) x = 0 := by simp [partial2, partial1]
    rw [h0]
    simpa using (QInterval.mem_const (q := (0 : ℚ))))

/-- Coordinate jet: value the centre coordinate, gradient the unit vector. -/
def hCoord6 (i : Fin 6) (cQ : Fin 6 → ℚ) (D : Set (Fin 6 → ℝ))
    (hcdef : c = fun k => ((cQ k : ℚ) : ℝ)) (hc : c ∈ D) :
    HOL2Jet6 D c wQ fun x => x i where
  v := roundOut (QInterval.const (cQ i))
  g := fun j => roundOut (if j = i then QInterval.const 1 else QInterval.const 0)
  e := fun _ _ _ => roundOut (QInterval.const 0)
  hc := hc
  diff2c := fun _ _ => by fun_prop
  v_mem := mem_roundOut (by
    have h : c i = ((cQ i : ℚ) : ℝ) := by rw [hcdef]
    rw [h]
    exact QInterval.mem_const)
  g_mem := fun j => mem_roundOut (by
    rw [partial16_coord i j c]
    by_cases hj : j = i
    · simp only [if_pos hj]
      simpa using (QInterval.mem_const (q := (1 : ℚ)))
    · simp only [if_neg hj]
      simpa using (QInterval.mem_const (q := (0 : ℚ))))
  e_mem := fun x hx j k hjk => mem_roundOut (by
    rw [partial26_coord k j i x]
    simpa using (QInterval.mem_const (q := (0 : ℚ))))

/-- Negation. -/
def hNeg6 (J : HOL2Jet6 D c wQ f) : HOL2Jet6 D c wQ (fun x => -f x) where
  v := roundOut J.v.neg
  g := fun i => roundOut (J.g i).neg
  e := fun i j hij => roundOut (J.e i j hij).neg
  hc := J.hc
  diff2c := fun x hx => (J.diff2c x hx).neg
  v_mem := mem_roundOut (QInterval.mem_neg J.v_mem)
  g_mem := fun i => mem_roundOut (by
    have h1 : partial1 i (fun x => -f x) c = -partial1 i f c :=
      partial1_neg6 i f c
    rw [h1]
    exact QInterval.mem_neg (J.g_mem i))
  e_mem := fun x hx i j hij => mem_roundOut (by
    have h2 : partial2 j i (fun y => -f y) x = -partial2 j i f x :=
      partial2_neg6 j i f x
    rw [h2]
    exact QInterval.mem_neg (J.e_mem x hx i j hij))

/-- Addition. -/
def hAdd6 (Ja : HOL2Jet6 D c wQ f) (Jb : HOL2Jet6 D c wQ g) :
    HOL2Jet6 D c wQ (fun x => f x + g x) where
  v := roundOut (Ja.v.add Jb.v)
  g := fun i => roundOut ((Ja.g i).add (Jb.g i))
  e := fun i j hij => roundOut ((Ja.e i j hij).add (Jb.e i j hij))
  hc := Ja.hc
  diff2c := fun x hx => (Ja.diff2c x hx).add (Jb.diff2c x hx)
  v_mem := mem_roundOut (QInterval.mem_add Ja.v_mem Jb.v_mem)
  g_mem := fun i => mem_roundOut (by
    have h1 : ContDiffAt ℝ 1 f c := (Ja.diff2c c Ja.hc).of_le (by norm_num)
    have h2 : ContDiffAt ℝ 1 g c := (Jb.diff2c c Jb.hc).of_le (by norm_num)
    rw [partial1_add h1 h2]
    exact QInterval.mem_add (Ja.g_mem i) (Jb.g_mem i))
  e_mem := fun x hx i j hij => mem_roundOut (by
    rw [partial2_add (Ja.diff2c x hx) (Jb.diff2c x hx)]
    exact QInterval.mem_add (Ja.e_mem x hx i j hij) (Jb.e_mem x hx i j hij))

/-- Subtraction. -/
def hSub6 (Ja : HOL2Jet6 D c wQ f) (Jb : HOL2Jet6 D c wQ g) :
    HOL2Jet6 D c wQ (fun x => f x - g x) where
  v := roundOut (Ja.v.sub Jb.v)
  g := fun i => roundOut ((Ja.g i).sub (Jb.g i))
  e := fun i j hij => roundOut ((Ja.e i j hij).sub (Jb.e i j hij))
  hc := Ja.hc
  diff2c := fun x hx => (Ja.diff2c x hx).sub (Jb.diff2c x hx)
  v_mem := mem_roundOut (QInterval.mem_sub Ja.v_mem Jb.v_mem)
  g_mem := fun i => mem_roundOut (by
    have h1 : ContDiffAt ℝ 1 f c := (Ja.diff2c c Ja.hc).of_le (by norm_num)
    have h2 : ContDiffAt ℝ 1 g c := (Jb.diff2c c Jb.hc).of_le (by norm_num)
    rw [partial1_sub h1 h2]
    exact QInterval.mem_sub (Ja.g_mem i) (Jb.g_mem i))
  e_mem := fun x hx i j hij => mem_roundOut (by
    rw [partial2_sub (Ja.diff2c x hx) (Jb.diff2c x hx)]
    exact QInterval.mem_sub (Ja.e_mem x hx i j hij) (Jb.e_mem x hx i j hij))

/-- Multiplication — HOL `eval_m_taylor_mul`, in `partial2_mul`'s grouping. -/
def hMul6 (Ja : HOL2Jet6 D c wQ f) (Jb : HOL2Jet6 D c wQ g)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ)) :
    HOL2Jet6 D c wQ (fun x => f x * g x) where
  v := roundOut (Ja.v.mul Jb.v)
  g := fun i => roundOut ((Ja.v.mul (Jb.g i)).add (Jb.v.mul (Ja.g i)))
  e := fun i j hij =>
    roundOut ((((VBq6 Ja).mul (Jb.e i j hij)).add
      ((PBq6 Jb i).mul (PBq6 Ja j))).add
        (((VBq6 Jb).mul (Ja.e i j hij)).add
          ((PBq6 Ja i).mul (PBq6 Jb j))))
  hc := Ja.hc
  diff2c := fun x hx => (Ja.diff2c x hx).mul (Jb.diff2c x hx)
  v_mem := mem_roundOut (QInterval.mem_mul Ja.v_mem Jb.v_mem)
  g_mem := fun i => mem_roundOut (by
    have h1 : ContDiffAt ℝ 1 f c := (Ja.diff2c c Ja.hc).of_le (by norm_num)
    have h2 : ContDiffAt ℝ 1 g c := (Jb.diff2c c Jb.hc).of_le (by norm_num)
    rw [partial1_mul h1 h2]
    exact QInterval.mem_add
      (QInterval.mem_mul Ja.v_mem (Jb.g_mem i))
      (QInterval.mem_mul Jb.v_mem (Ja.g_mem i)))
  e_mem := fun x hx i j hij => mem_roundOut (by
    rw [partial2_mul (Ja.diff2c x hx) (Jb.diff2c x hx)]
    have hfa : (f x) ∈ Set.Icc ((VBq6 Ja).lo : ℝ) ((VBq6 Ja).hi : ℝ) :=
      mem_VBq6 Ja hconv hw hx
    have hfb : (g x) ∈ Set.Icc ((VBq6 Jb).lo : ℝ) ((VBq6 Jb).hi : ℝ) :=
      mem_VBq6 Jb hconv hw hx
    have hpa : partial1 i f x ∈ Set.Icc ((PBq6 Ja i).lo : ℝ) ((PBq6 Ja i).hi : ℝ) :=
      mem_PBQ6 Ja hconv hw hx i
    have hpb : partial1 i g x ∈ Set.Icc ((PBq6 Jb i).lo : ℝ) ((PBq6 Jb i).hi : ℝ) :=
      mem_PBQ6 Jb hconv hw hx i
    have hpaj : partial1 j f x ∈ Set.Icc ((PBq6 Ja j).lo : ℝ) ((PBq6 Ja j).hi : ℝ) :=
      mem_PBQ6 Ja hconv hw hx j
    have hpbj : partial1 j g x ∈ Set.Icc ((PBq6 Jb j).lo : ℝ) ((PBq6 Jb j).hi : ℝ) :=
      mem_PBQ6 Jb hconv hw hx j
    have hea := Ja.e_mem x hx i j hij
    have heb := Jb.e_mem x hx i j hij
    exact QInterval.mem_add
      (QInterval.mem_add (QInterval.mem_mul hfa heb) (QInterval.mem_mul hpb hpaj))
      (QInterval.mem_add (QInterval.mem_mul hfb hea) (QInterval.mem_mul hpa hpbj)))

/-- Unary composition (HOL's `u ∘ f` second-order rule).  The unary boxes may
sit on any intervals `Iv ⊇ Ja.v` and `Ib ⊇ VBq6 Ja` (endpoint equality is
never needed — the emitter uses the mirrored literals with these inclusions). -/
def hComp6 (u : ℝ → ℝ) {f : (Fin 6 → ℝ) → ℝ}
    (Ja : HOL2Jet6 D c wQ f)
    {Iv : QInterval} (hvincl : ∀ x : ℝ, Ja.v.mem x → Iv.mem x)
    (U : UnaryBox u Iv)
    {Ib : QInterval} (hbincl : ∀ x : ℝ, (VBq6 Ja).mem x → Ib.mem x)
    (UB : UnaryBox u Ib)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ)) :
    HOL2Jet6 D c wQ (u ∘ f) where
  v := roundOut U.value
  g := fun i => roundOut (U.first.mul (Ja.g i))
  e := fun i j hij =>
    roundOut ((((UB.second).mul (PBq6 Ja j)).mul (PBq6 Ja i)).add
      (UB.first.mul (Ja.e i j hij)))
  hc := Ja.hc
  diff2c := fun x hx =>
    (UB.smooth (f x) (hbincl (f x) (mem_VBq6 Ja hconv hw hx))).comp x (Ja.diff2c x hx)
  v_mem := mem_roundOut (U.value_mem (f c) (hvincl (f c) Ja.v_mem))
  g_mem := fun i => mem_roundOut (by
    have huc : ContDiffAt ℝ 1 u (f c) :=
      (U.smooth (f c) (hvincl (f c) Ja.v_mem)).of_le (by norm_num)
    have hfc : ContDiffAt ℝ 1 f c := (Ja.diff2c c Ja.hc).of_le (by norm_num)
    rw [partial1_comp huc hfc, U.first_eq (f c) (hvincl (f c) Ja.v_mem)]
    exact QInterval.mem_mul (U.first_mem (f c) (hvincl (f c) Ja.v_mem)) (Ja.g_mem i))
  e_mem := fun x hx i j hij => mem_roundOut (by
    have hfx0 : f x ∈ Set.Icc ((VBq6 Ja).lo : ℝ) ((VBq6 Ja).hi : ℝ) :=
      mem_VBq6 Ja hconv hw hx
    have hfx : f x ∈ Set.Icc ((Ib).lo : ℝ) ((Ib).hi : ℝ) :=
      hbincl (f x) hfx0
    have hux : ContDiffAt ℝ 2 u (f x) := UB.smooth (f x) hfx
    rw [partial2_comp hux (Ja.diff2c x hx),
      UB.first_eq (f x) hfx, UB.second_eq (f x) hfx]
    have hpi : partial1 i f x ∈ Set.Icc ((PBq6 Ja i).lo : ℝ) ((PBq6 Ja i).hi : ℝ) :=
      mem_PBQ6 Ja hconv hw hx i
    have hpj : partial1 j f x ∈ Set.Icc ((PBq6 Ja j).lo : ℝ) ((PBq6 Ja j).hi : ℝ) :=
      mem_PBQ6 Ja hconv hw hx j
    have hea := Ja.e_mem x hx i j hij
    exact QInterval.mem_add
      (QInterval.mem_mul (QInterval.mem_mul (UB.second_mem (f x) hfx) hpj) hpi)
      (QInterval.mem_mul (UB.first_mem (f x) hfx) hea))

/-! ### Box side lemmas -/

/-- The coordinate box is closed under segments from its centre. -/
theorem q6Box_seg {loQ hiQ cQ : Fin 6 → ℚ} {lo hi c : Fin 6 → ℝ}
    (hlo : lo = fun i => ((loQ i : ℚ) : ℝ)) (hhi : hi = fun i => ((hiQ i : ℚ) : ℝ))
    (hc : c = fun i => ((cQ i : ℚ) : ℝ))
    (hcc : ∀ i, loQ i ≤ cQ i ∧ cQ i ≤ hiQ i) :
    ∀ x ∈ Box lo hi, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (fun i => c i + t * (x i - c i)) ∈ Box lo hi := by
  intro x hx t ht i
  have hxi := hx i
  have hcci := hcc i
  rw [hlo, hhi] at hxi ⊢
  rw [hc]
  constructor
  · have hx1 : ((loQ i : ℚ) : ℝ) ≤ x i := hxi.1
    have hx2 : x i ≤ ((hiQ i : ℚ) : ℝ) := hxi.2
    have hl : ((loQ i : ℚ) : ℝ) ≤ ((cQ i : ℚ) : ℝ) := by exact_mod_cast hcci.1
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hl),
      mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hx1)]
  · have hx1 : ((loQ i : ℚ) : ℝ) ≤ x i := hxi.1
    have hx2 : x i ≤ ((hiQ i : ℚ) : ℝ) := hxi.2
    have hh : ((cQ i : ℚ) : ℝ) ≤ ((hiQ i : ℚ) : ℝ) := by exact_mod_cast hcci.2
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hh),
      mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hx2)]

/-! ### The pass terminal -/

/-- The pass slack: HOL `eval_m_taylor_upper_bound < 0` negated. -/
def slack6 (J : HOL2Jet6 D c wQ f) : ℝ :=
  (J.v.lo : ℝ) - ((sum2q6 J + errq6 J / 2 : ℚ) : ℝ)

/-- **Pass terminal.**  If the slack is positive, `f` is positive on the
whole box — the exact shape of HOL's `check_cell` pass. -/
theorem pos_of_slack6 (J : HOL2Jet6 D c wQ f)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    (hslack : 0 < slack6 J) :
    ∀ x ∈ D, 0 < f x := by
  have hg : ∀ i, |partial1 i f c| ≤ ((J.g i).iabs : ℝ) :=
    fun i => QInterval.abs_le_iabs (J.g_mem i)
  have he : ∀ y ∈ D, ∀ i j, |partial2 j i f y| ≤ ((eL6 J i j).iabs : ℝ) := by
    intro y hy i j
    by_cases h : j ≤ i
    · simp only [eL6, dif_pos h]
      exact QInterval.abs_le_iabs (J.e_mem y hy i j h)
    · simp only [eL6, dif_neg h]
      rw [partial2_comm (J.diff2c y hy) j i]
      exact QInterval.abs_le_iabs (J.e_mem y hy j i (le_of_lt (lt_of_not_ge h)))
  intro x hx
  have h := taylor6_lower (f := f) (D := D) (c := c) (w := fun i => (wQ i : ℝ))
      (fc := (J.v.lo : ℝ)) (g := fun i => ((J.g i).iabs : ℝ))
      (e := fun i j => ((eL6 J i j).iabs : ℝ))
      J.hc hconv J.diff2c hw J.v_mem.1 hg he x hx
  have hcast : ((sum2q6 J + errq6 J / 2 : ℚ) : ℝ)
      = (∑ i, (wQ i : ℝ) * ((J.g i).iabs : ℝ)
        + (1 / 2 : ℝ) * ∑ i, ∑ j, (wQ i : ℝ) * (wQ j : ℝ) * ((eL6 J i j).iabs : ℝ)) := by
    simp only [sum2q6, errq6, Fin.sum_univ_six]
    rw [eL6_comm J 0 1, eL6_comm J 0 2, eL6_comm J 0 3, eL6_comm J 0 4, eL6_comm J 0 5,
      eL6_comm J 1 2, eL6_comm J 1 3, eL6_comm J 1 4, eL6_comm J 1 5, eL6_comm J 2 3,
      eL6_comm J 2 4, eL6_comm J 2 5, eL6_comm J 3 4, eL6_comm J 3 5, eL6_comm J 4 5]
    push_cast
    ring
  have hs : slack6 J = (J.v.lo : ℝ) - ((sum2q6 J + errq6 J / 2 : ℚ) : ℝ) := rfl
  linarith

#print axioms two_mul_div_one_add_sq_monotoneOn
#print axioms atn_second_bound
#print axioms atnUnaryBox
#print axioms atanLo_le_arctan_of_nonneg
#print axioms arctan_le_atanHi_of_nonneg
#print axioms pi_mem
#print axioms sqrt2_mem
#print axioms sqrt8_mem
#print axioms inv_sqrt8_mem
#print axioms arctan_inv_sqrt8_mem
#print axioms sol0r_eq
#print axioms sol0r_mem
#print axioms inv_pi_mem
#print axioms const1r_mem
#print axioms tau0r_pos
#print axioms mm1r_mem
#print axioms partial16_coord
#print axioms partial26_coord
#print axioms mem_VBq6
#print axioms mem_PBQ6
#print axioms hRat6
#print axioms hCst6
#print axioms hCoord6
#print axioms hNeg6
#print axioms hAdd6
#print axioms hSub6
#print axioms hMul6
#print axioms hComp6
#print axioms q6Box_seg
#print axioms pos_of_slack6

/-! ## Wide arctan unary box (range reduction; lane `atn-box-wide-w1` 2026-11-30)

`atnUnaryBox` above needs `R ≤ 1` (its Taylor value endpoints and the
monotonicity branch of the second bound both live on `|t| ≤ 1`).  The wide
variant below lifts that restriction:

  * value channel — exact range reduction `arctan t = π/2 − arctan(t⁻¹)`
    (Mathlib `Real.arctan_inv_of_pos`) at interval endpoints with `|q| > 1`;
    the endpoints stay on the Taylor channels for `|q| ≤ 1`, so on any
    interval contained in `[−1, 1]` the wide value coincides with the narrow
    one;
  * first channel — unchanged (the `1/(1+u)` monotonicity envelope is
    interval-universal);
  * second channel — `atnWideB`: on `R ≤ 1` the tight
    `2R/((1+R²)(1+r2))` capped by the universal `13/20`; on `R > 1` the two
    universally sound bounds `1/(1+r2)` (factor `2|t|/(1+t²) ≤ 1`) and
    `13/20` (true supremum `3√3/8 ≈ 0.6495` at `|t| = 1/√3`, squared form
    `4u/(1+u)^4 ≤ 27/64`).

Pure addition: no existing declaration is touched.
-/

/-- Rational half-π lower endpoint (`π/2 ≥ (314159265358979323846/10^20)/2`,
from `pi_mem`). -/
def qHalfPiLo : ℚ := (314159265358979323846 : ℚ) / (2 * 10 ^ 20)

/-- Rational half-π upper endpoint (`π/2 ≤ (314159265358979323847/10^20)/2`,
from `pi_mem`). -/
def qHalfPiHi : ℚ := (314159265358979323847 : ℚ) / (2 * 10 ^ 20)

theorem half_pi_mem : QInterval.mem ⟨qHalfPiLo, qHalfPiHi⟩ (Real.pi / 2) := by
  have hpi := pi_mem
  simp only [QInterval.mem] at hpi
  have c1 : ((qHalfPiLo : ℚ) : ℝ) * 2
      = (((314159265358979323846 : ℚ) / 10 ^ 20 : ℚ) : ℝ) := by
    unfold qHalfPiLo
    push_cast
    ring
  have c2 : ((qHalfPiHi : ℚ) : ℝ) * 2
      = (((314159265358979323847 : ℚ) / 10 ^ 20 : ℚ) : ℝ) := by
    unfold qHalfPiHi
    push_cast
    ring
  have pmul : (2:ℝ) * (Real.pi / 2) = Real.pi := by ring
  constructor
  · show ((qHalfPiLo : ℚ) : ℝ) ≤ Real.pi / 2
    have k := mul_le_mul_of_nonneg_left hpi.1 (by norm_num : (0:ℝ) ≤ 2)
    linarith
  · show Real.pi / 2 ≤ ((qHalfPiHi : ℚ) : ℝ)
    have k := mul_le_mul_of_nonneg_left hpi.2 (by norm_num : (0:ℝ) ≤ 2)
    linarith

theorem rat_cast_inv_real (q : ℚ) : ((1 / q : ℚ) : ℝ) = (q : ℝ)⁻¹ := by
  rw [one_div, Rat.cast_inv]

theorem rat_cast_neg_inv_real (q : ℚ) : ((-1 / q : ℚ) : ℝ) = (-(q : ℝ))⁻¹ := by
  rw [neg_div, one_div, Rat.cast_neg, Rat.cast_inv, inv_neg]

/-- Pointwise range-reduced lower arctan enclosure (tight on all of ℚ). -/
def atnPtLo (q : ℚ) : ℚ :=
  if 1 ≤ q then qHalfPiLo - atanHiQ (1 / q)
  else if 0 ≤ q then atanLoQ q
  else if -1 ≤ q then atanHiQ q
  else atanLoQ (-1 / q) - qHalfPiHi

/-- Pointwise range-reduced upper arctan enclosure (tight on all of ℚ). -/
def atnPtHi (q : ℚ) : ℚ :=
  if 1 ≤ q then qHalfPiHi - atanLoQ (1 / q)
  else if 0 ≤ q then atanHiQ q
  else if -1 ≤ q then atanLoQ q
  else atanHiQ (-1 / q) - qHalfPiLo

theorem atnPtLo_ge1 {q : ℚ} (hq : (1:ℚ) ≤ q) :
    ((qHalfPiLo - atanHiQ (1 / q) : ℚ) : ℝ) ≤ Real.arctan (q : ℝ) := by
  have hqpos : (0:ℝ) < (q : ℝ) := by
    have k := Rat.cast_lt (K := ℝ) |>.mpr (lt_of_lt_of_le (by norm_num : (0:ℚ) < 1) hq)
    push_cast at k
    exact k
  have hred : Real.arctan ((q : ℝ)⁻¹) = Real.pi / 2 - Real.arctan (q : ℝ) :=
    Real.arctan_inv_of_pos hqpos
  have hpi := half_pi_mem
  simp only [QInterval.mem] at hpi
  have hb : Real.arctan ((1 / q : ℚ) : ℝ) ≤ ((atanHiQ (1 / q) : ℚ) : ℝ) := by
    have h1 : Real.arctan ((1 / q : ℚ) : ℝ) ≤ atanHi ((1 / q : ℚ) : ℝ) :=
      arctan_le_atanHi_of_le (by positivity) le_rfl
    rw [← atanHiQ_cast] at h1
    exact h1
  calc ((qHalfPiLo - atanHiQ (1 / q) : ℚ) : ℝ)
      = ((qHalfPiLo : ℚ) : ℝ) - ((atanHiQ (1 / q) : ℚ) : ℝ) := by push_cast; ring
    _ ≤ Real.pi / 2 - Real.arctan ((1 / q : ℚ) : ℝ) := by linarith
    _ = Real.pi / 2 - Real.arctan ((q : ℝ)⁻¹) := by rw [rat_cast_inv_real]
    _ = Real.arctan (q : ℝ) := by linarith

theorem atnPtLo_lt_neg1 {q : ℚ} (hq : q < -(1:ℚ)) :
    ((atanLoQ (-1 / q) - qHalfPiHi : ℚ) : ℝ) ≤ Real.arctan (q : ℝ) := by
  have hqneg : (q : ℝ) < 0 := by
    have k := Rat.cast_lt (K := ℝ) |>.mpr hq
    push_cast at k
    linarith
  have hsneg : (0:ℝ) < (-(q : ℝ)) := by linarith
  have hred : Real.arctan ((-(q : ℝ))⁻¹) = Real.pi / 2 - Real.arctan (-(q : ℝ)) :=
    Real.arctan_inv_of_pos hsneg
  have hneg : Real.arctan (q : ℝ) = -Real.arctan (-(q : ℝ)) := by
    rw [Real.arctan_neg, neg_neg]
  have hpi := half_pi_mem
  simp only [QInterval.mem] at hpi
  have hnn : (0:ℝ) ≤ ((-1 / q : ℚ) : ℝ) := by
    rw [rat_cast_neg_inv_real]
    exact inv_nonneg.mpr (neg_nonneg.mpr (le_of_lt hqneg))
  have hlo : ((atanLoQ (-1 / q) : ℚ) : ℝ) ≤ Real.arctan ((-1 / q : ℚ) : ℝ) := by
    have h1 : atanLo ((-1 / q : ℚ) : ℝ) ≤ Real.arctan ((-1 / q : ℚ) : ℝ) :=
      atanLo_le_arctan_of_nonneg hnn
    rwa [← atanLoQ_cast] at h1
  rw [hneg]
  have hl := hlo
  rw [rat_cast_neg_inv_real] at hl
  calc ((atanLoQ (-1 / q) - qHalfPiHi : ℚ) : ℝ)
      = ((atanLoQ (-1 / q) : ℚ) : ℝ) - ((qHalfPiHi : ℚ) : ℝ) := by push_cast; ring
    _ ≤ -Real.arctan (-(q : ℝ)) := by linarith

theorem atnPtHi_ge1 {q : ℚ} (hq : (1:ℚ) ≤ q) :
    Real.arctan (q : ℝ) ≤ ((qHalfPiHi - atanLoQ (1 / q) : ℚ) : ℝ) := by
  have hqpos : (0:ℝ) < (q : ℝ) := by
    have k := Rat.cast_lt (K := ℝ) |>.mpr (lt_of_lt_of_le (by norm_num : (0:ℚ) < 1) hq)
    push_cast at k
    exact k
  have hred : Real.arctan ((q : ℝ)⁻¹) = Real.pi / 2 - Real.arctan (q : ℝ) :=
    Real.arctan_inv_of_pos hqpos
  have hpi := half_pi_mem
  simp only [QInterval.mem] at hpi
  have hlo : ((atanLoQ (1 / q) : ℚ) : ℝ) ≤ Real.arctan ((1 / q : ℚ) : ℝ) := by
    have h1 : atanLo ((1 / q : ℚ) : ℝ) ≤ Real.arctan ((1 / q : ℚ) : ℝ) :=
      atanLo_le_arctan_of_nonneg (by positivity)
    rwa [← atanLoQ_cast] at h1
  have hred2 : Real.arctan (q : ℝ) = Real.pi / 2 - Real.arctan ((q : ℝ)⁻¹) := by
    linarith
  rw [hred2]
  have hl := hlo
  rw [rat_cast_inv_real] at hl
  calc Real.pi / 2 - Real.arctan ((q : ℝ)⁻¹)
      ≤ ((qHalfPiHi : ℚ) : ℝ) - ((atanLoQ (1 / q) : ℚ) : ℝ) := by linarith
    _ = ((qHalfPiHi - atanLoQ (1 / q) : ℚ) : ℝ) := by push_cast; ring

theorem atnPtHi_lt_neg1 {q : ℚ} (hq : q < -(1:ℚ)) :
    Real.arctan (q : ℝ) ≤ ((atanHiQ (-1 / q) - qHalfPiLo : ℚ) : ℝ) := by
  have hqneg : (q : ℝ) < 0 := by
    have k := Rat.cast_lt (K := ℝ) |>.mpr hq
    push_cast at k
    linarith
  have hsneg : (0:ℝ) < (-(q : ℝ)) := by linarith
  have hred : Real.arctan ((-(q : ℝ))⁻¹) = Real.pi / 2 - Real.arctan (-(q : ℝ)) :=
    Real.arctan_inv_of_pos hsneg
  have hneg : Real.arctan (q : ℝ) = -Real.arctan (-(q : ℝ)) := by
    rw [Real.arctan_neg, neg_neg]
  have hpi := half_pi_mem
  simp only [QInterval.mem] at hpi
  have hnnq : (0:ℝ) ≤ ((-1 / q : ℚ) : ℝ) := by
    rw [rat_cast_neg_inv_real]
    exact inv_nonneg.mpr (neg_nonneg.mpr (le_of_lt hqneg))
  have hhi : Real.arctan ((-1 / q : ℚ) : ℝ) ≤ ((atanHiQ (-1 / q) : ℚ) : ℝ) := by
    have h1 : Real.arctan ((-1 / q : ℚ) : ℝ) ≤ atanHi ((-1 / q : ℚ) : ℝ) :=
      arctan_le_atanHi_of_le hnnq le_rfl
    rw [← atanHiQ_cast] at h1
    exact h1
  rw [hneg]
  have hh := hhi
  rw [rat_cast_neg_inv_real] at hh
  calc -Real.arctan (-(q : ℝ))
      = Real.arctan ((-(q : ℝ))⁻¹) - Real.pi / 2 := by linarith
    _ ≤ ((atanHiQ (-1 / q) : ℚ) : ℝ) - ((qHalfPiLo : ℚ) : ℝ) := by linarith
    _ = ((atanHiQ (-1 / q) - qHalfPiLo : ℚ) : ℝ) := by push_cast; ring

theorem atnPtLo_le_arctan (q : ℚ) : ((atnPtLo q : ℚ) : ℝ) ≤ Real.arctan (q : ℝ) := by
  simp only [atnPtLo]
  split_ifs with h1 h2 h3
  · exact atnPtLo_ge1 h1
  · rw [atanLoQ_cast]
    exact atanLo_le_arctan_of_nonneg (Rat.cast_nonneg.mpr h2)
  · rw [atanHiQ_cast]
    exact atanHi_le_arctan_nonpos (le_refl _) (Rat.cast_nonpos.mpr (le_of_not_ge h2))
  · exact atnPtLo_lt_neg1 (not_le.mp h3)

theorem arctan_le_atnPtHi (q : ℚ) : Real.arctan (q : ℝ) ≤ ((atnPtHi q : ℚ) : ℝ) := by
  simp only [atnPtHi]
  split_ifs with h1 h2 h3
  · exact atnPtHi_ge1 h1
  · rw [atanHiQ_cast]
    exact arctan_le_atanHi_of_le (Rat.cast_nonneg.mpr h2) (le_refl _)
  · rw [atanLoQ_cast]
    exact arctan_le_atanLo_of_nonpos (Rat.cast_nonpos.mpr (le_of_not_ge h2))
  · exact atnPtHi_lt_neg1 (not_le.mp h3)

/-- Lower endpoint of the range-reduced arctan value enclosure over `I`. -/
def atnValueLoWide (I : QInterval) : ℚ := atnPtLo I.lo

/-- Upper endpoint of the range-reduced arctan value enclosure over `I`. -/
def atnValueHiWide (I : QInterval) : ℚ := atnPtHi I.hi

/-- Universal second-derivative bound `1/(1+r2)`: the factor
`2|t|/(1+t²) ≤ 1` needs no `|t| ≤ 1` restriction. -/
theorem atn_second_abs_le_inv {t : ℝ} {r2 : ℝ} (hr2 : r2 ≤ t ^ 2) (hr20 : 0 ≤ r2) :
    |(-2 * t / (1 + t ^ 2) ^ 2 : ℝ)| ≤ 1 / (1 + r2) := by
  have hpos1 : (0:ℝ) < 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hposr : (0:ℝ) < 1 + r2 := by nlinarith
  have hsplit : |(-2 * t / (1 + t ^ 2) ^ 2 : ℝ)|
      = (2 * |t| / (1 + t ^ 2)) * (1 / (1 + t ^ 2)) := by
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
      abs_of_nonneg (pow_nonneg hpos1.le 2)]
    have hne1 : (1:ℝ) + t ^ 2 ≠ 0 := by positivity
    field_simp
  have hf1 : (2 * |t| / (1 + t ^ 2 : ℝ)) ≤ 1 := by
    rw [div_le_iff₀ hpos1, ← sq_abs t]
    nlinarith [sq_nonneg (|t| - 1)]
  have hf2 : (1:ℝ) / (1 + t ^ 2) ≤ 1 / (1 + r2) := by
    rw [one_div, one_div]
    exact inv_anti₀ hposr (add_le_add (le_refl 1) hr2)
  calc |(-2 * t / (1 + t ^ 2) ^ 2 : ℝ)|
      = (2 * |t| / (1 + t ^ 2)) * (1 / (1 + t ^ 2)) := hsplit
    _ ≤ (1:ℝ) * (1 / (1 + t ^ 2)) := mul_le_mul_of_nonneg_right hf1 (by positivity)
    _ ≤ (1:ℝ) * (1 / (1 + r2)) := mul_le_mul_of_nonneg_left hf2 (by norm_num)
    _ = 1 / (1 + r2) := by ring

/-- Pointwise square cap: `s₂(t)² ≤ 27/64` for every `t` — in `u = t² ≥ 0` it
reads `256u ≤ 27(1+u)^4`, i.e. `(3u−1)²(3u²+14u+27) ≥ 0`. -/
theorem atn_second_sq_le (t : ℝ) :
    (-2 * t / (1 + t ^ 2) ^ 2 : ℝ) ^ 2 ≤ (27 / 64 : ℝ) := by
  have hpos1 : (0:ℝ) < 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have key : (0:ℝ) ≤ 27 * (1 + t ^ 2) ^ 4 - 256 * t ^ 2 := by
    have e : 27 * (1 + t ^ 2) ^ 4 - 256 * t ^ 2
        = (3 * t ^ 2 - 1) ^ 2 * (3 * t ^ 4 + 14 * t ^ 2 + 27) := by ring
    rw [e]
    exact mul_nonneg (sq_nonneg _) (by positivity)
  have h4 := pow_pos hpos1 4
  have hx : (-2 * t / (1 + t ^ 2) ^ 2 : ℝ) ^ 2 = 4 * t ^ 2 / (1 + t ^ 2) ^ 4 := by
    field_simp
    ring
  rw [hx]
  exact (div_le_iff₀ h4).mpr (by linarith)

/-- Universal cap `|s₂ t| ≤ 13/20` (true supremum `3√3/8 ≈ 0.6495`). -/
theorem atn_second_abs_le_rat (t : ℝ) :
    |(-2 * t / (1 + t ^ 2) ^ 2 : ℝ)| ≤ (13 / 20 : ℝ) :=
  abs_le.mpr (abs_le_of_sq_le_sq'
    (le_trans (atn_second_sq_le t) (by norm_num : (27 / 64 : ℝ) ≤ (13 / 20 : ℝ) ^ 2))
    (by norm_num))

/-- The second-channel bound of the wide box: on `R ≤ 1` the tight
`2R/((1+R²)(1+r2))` capped by the universal `13/20`; on `R > 1` the two
universally sound bounds `1/(1+r2)` and `13/20`. -/
def atnWideB (r2 R : ℚ) : ℚ :=
  if R ≤ 1 then min (2 * R / ((1 + R ^ 2) * (1 + r2))) (13 / 20)
  else min (1 / (1 + r2)) (13 / 20)

/-- The arctan C² certificate on a rational interval `I` **without** the
`|t| ≤ 1` restriction (lane `atn-box-wide-w1`).  Parameter roles as in
`atnUnaryBox` (`hR1` dropped): value channel range-reduced and tight on any
interval, first channel unchanged, second channel `atnWideB r2 R`. -/
noncomputable def atnUnaryBoxWide (I : QInterval) (r2 R2 R : ℚ)
    (hr2 : ∀ s : ℝ, s ∈ Set.Icc ((I.lo:ℝ)) ((I.hi:ℝ)) → (r2:ℝ) ≤ s ^ 2)
    (hR2 : ∀ s : ℝ, s ∈ Set.Icc ((I.lo:ℝ)) ((I.hi:ℝ)) → s ^ 2 ≤ (R2:ℝ))
    (hr20 : (0:ℚ) ≤ r2)
    (hR : ∀ s : ℝ, s ∈ Set.Icc ((I.lo:ℝ)) ((I.hi:ℝ)) → |s| ≤ (R:ℝ)) :
    UnaryBox Real.arctan I where
  firstFun := fun t => 1 / (1 + t ^ 2)
  secondFun := fun t => -2 * t / (1 + t ^ 2) ^ 2
  value := roundOut ⟨atnValueLoWide I, atnValueHiWide I⟩
  first := roundOut ⟨(1 + max (I.lo ^ 2) (I.hi ^ 2))⁻¹,
                     (1 + (if I.lo ≤ 0 ∧ 0 ≤ I.hi then (0:ℚ) else min (I.lo ^ 2) (I.hi ^ 2)))⁻¹⟩
  second := roundOut ⟨-atnWideB r2 R, atnWideB r2 R⟩
  smooth := fun t _ => Real.contDiff_arctan.contDiffAt
  first_eq := fun t _ => by
    simpa [one_div] using (Real.hasDerivAt_arctan t).deriv
  second_eq := fun t _ => by
    have e1 : deriv Real.arctan =ᶠ[𝓝 t] (fun s : ℝ => 1 / (1 + s ^ 2)) := by
      filter_upwards with s
      exact congrFun Real.deriv_arctan s
    rw [e1.deriv_eq]
    have e2 : (fun s : ℝ => 1 / (1 + s ^ 2)) = fun s : ℝ => (1 + s ^ 2)⁻¹ :=
      funext fun s => one_div (1 + s ^ 2)
    rw [e2]
    have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (0 + 2 * t) t := by
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        have h3 := hasDerivAt_pow 2 t
        rwa [show (2:ℕ) * t ^ (2 - 1) = 2 * t by norm_num] at h3
      exact ((hasDerivAt_const t (1:ℝ)).add h2)
    have h := h1.inv (by positivity : (1:ℝ) + t ^ 2 ≠ 0)
    have h0 : HasDerivAt (fun s : ℝ => (1 + s ^ 2)⁻¹) (-(0 + 2 * t) / (1 + t ^ 2) ^ 2) t := by
      have efg : (fun s : ℝ => (1 + s ^ 2)⁻¹) = fun s : ℝ => ((fun s : ℝ => 1 + s ^ 2) s)⁻¹ := rfl
      rw [← efg]
      exact h
    rw [h0.deriv]
    ring
  value_mem := by
    intro t ht
    apply mem_roundOut
    simp only [atnValueLoWide, atnValueHiWide, QInterval.mem]
    constructor
    · exact le_trans (atnPtLo_le_arctan I.lo) (Real.arctan_mono ht.1)
    · exact le_trans (Real.arctan_mono ht.2) (arctan_le_atnPtHi I.hi)
  first_mem := by
    intro t ht
    apply mem_roundOut
    have hsq : t ^ 2 ∈ Set.Icc (sqLo ((I.lo:ℝ)) ((I.hi:ℝ))) (sqHi ((I.lo:ℝ)) ((I.hi:ℝ))) :=
      sq_mem_Icc ht.1 ht.2
    have hsqL : (sqLo ((I.lo:ℝ)) ((I.hi:ℝ)))
        = (↑(if I.lo ≤ 0 ∧ 0 ≤ I.hi then (0:ℚ) else min (I.lo ^ 2) (I.hi ^ 2))) := by
      unfold sqLo
      by_cases h : (I.lo:ℝ) ≤ 0 ∧ 0 ≤ (I.hi:ℝ)
      · rw [if_pos h]
        have h' : I.lo ≤ 0 ∧ 0 ≤ I.hi :=
          ⟨Rat.cast_nonpos.mp h.1, Rat.cast_nonneg.mp h.2⟩
        simp only [if_pos h', Rat.cast_zero]
      · rw [if_neg h]
        have h' : ¬(I.lo ≤ 0 ∧ 0 ≤ I.hi) :=
          fun hh => h ⟨Rat.cast_nonpos.mpr hh.1, Rat.cast_nonneg.mpr hh.2⟩
        simp only [if_neg h']
        push_cast
        try rfl
    simp only [QInterval.mem]
    constructor
    · push_cast
      rw [one_div]
      have hle : (1:ℝ) + t ^ 2 ≤ 1 + max (((I.lo:ℝ)) ^ 2) (((I.hi:ℝ)) ^ 2) :=
        add_le_add (le_refl 1) hsq.2
      exact inv_anti₀ (by nlinarith [sq_nonneg t] : (0:ℝ) < 1 + t ^ 2) hle
    · push_cast
      rw [one_div]
      have hm_le : (1:ℝ)
          + (↑(if I.lo ≤ 0 ∧ 0 ≤ I.hi then (0:ℚ) else min (I.lo ^ 2) (I.hi ^ 2)))
          ≤ 1 + t ^ 2 := by
        rw [← hsqL]
        exact add_le_add (le_refl 1) hsq.1
      have hpos2 : (0:ℝ)
          < 1 + (↑(if I.lo ≤ 0 ∧ 0 ≤ I.hi then (0:ℚ) else min (I.lo ^ 2) (I.hi ^ 2))) := by
        rw [← hsqL]
        have hsp : (0:ℝ) ≤ sqLo ((I.lo:ℝ)) ((I.hi:ℝ)) := sqLo_nonneg
        nlinarith
      exact inv_anti₀ hpos2 hm_le

  second_mem := by
    intro t ht
    apply mem_roundOut
    simp only [QInterval.mem]
    push_cast
    have hc13 : ((13 / 20 : ℚ) : ℝ) = (13 / 20 : ℝ) := by norm_num
    have hb2 : |(-2 * t / (1 + t ^ 2) ^ 2 : ℝ)| ≤ ((13 / 20 : ℚ) : ℝ) := by
      rw [hc13]
      exact atn_second_abs_le_rat t
    by_cases hR1 : (R:ℚ) ≤ 1
    · have eB : ((atnWideB r2 R : ℚ) : ℝ)
          = min ((2 * R / ((1 + R ^ 2) * (1 + r2)) : ℚ) : ℝ) (((13 / 20 : ℚ) : ℝ)) := by
        unfold atnWideB
        rw [if_pos hR1]
        exact Rat.cast_min _ _
      have hR1r : (R:ℝ) ≤ (1:ℝ) := by
        have k := Rat.cast_le (K := ℝ) |>.mpr hR1
        rwa [Rat.cast_one] at k
      have hb1 : |(-2 * t / (1 + t ^ 2) ^ 2 : ℝ)|
          ≤ ((2 * R / ((1 + R ^ 2) * (1 + r2)) : ℚ) : ℝ) := by
        push_cast
        exact atn_second_bound (Set.mem_Icc.mpr ⟨ht.1, ht.2⟩) hr2 hR2
          (Rat.cast_nonneg.mpr hr20) hR hR1r
      rw [eB]
      exact abs_le.mp (le_min hb1 hb2)
    · have eB : ((atnWideB r2 R : ℚ) : ℝ)
          = min ((1 / (1 + r2) : ℚ) : ℝ) (((13 / 20 : ℚ) : ℝ)) := by
        unfold atnWideB
        rw [if_neg hR1]
        exact Rat.cast_min _ _
      have hb1 : |(-2 * t / (1 + t ^ 2) ^ 2 : ℝ)| ≤ ((1 / (1 + r2) : ℚ) : ℝ) := by
        push_cast
        exact atn_second_abs_le_inv (hr2 t ht) (Rat.cast_nonneg.mpr hr20)
      rw [eB]
      exact abs_le.mp (le_min hb1 hb2)

#print axioms half_pi_mem
#print axioms atnPtLo_le_arctan
#print axioms arctan_le_atnPtHi
#print axioms atn_second_abs_le_inv
#print axioms atn_second_abs_le_rat
#print axioms atnUnaryBoxWide

end HOL26
end Kepler.Text.TaylorSecond
