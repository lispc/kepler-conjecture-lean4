/-
Kepler.Text.TaylorSecond.NLI6.LP829Family.StmtBridge829 — lane `lp-829-wave1-close-w2`
(2026-12-09).

Complete 6D-to-5D `x4*` hypersurface collapse statement bridge for LP #99 (`8293089898`):

  `(main829_pos, x4lb_pos, den2_pos, den3_pos, p3d_corner0..7_pos) → lpIneqStatement_099`.

Architecture (per w1 REPORT §3):
1. General ±`1/2` Möbius `arctan` shifts (valid for arbitrary sign of numerator `p`,
   requiring only `q > 0` and `2*q ± p > 0`);
2. Box/Heron positivity (`upsX > 0`, `ups234 > 0`, `deltaX4 > 0` on `t ∈ [2, 3969/625]`);
3. Corner-lifting for `targetP3d`: quadratic concavity in `x4` (`-ρ1*y1 < 0`) +
   affinity in `x5, x6` lifts the 8 certified corners to all of
   `[2, 3969/625] × [90601/10000, 1521/100] × [4, 3969/625]`;
4. Monotonicity of `taumX4_atn` along `t ∈ [x4*, x4]` via a single generic
   `hasDerivAt_dih_atn` helper + `monotoneOn_of_deriv_nonneg`;
5. Exact collapse identity `taumX4_atn x4* + 13/500 = targetMain829 ![y1,y2,y3,y5,y6]`
   via `dih1_collapse`, `d5star_affine`, `scout_id2`, and the ±`1/2` Möbius shifts
   (enabled by `targetDen2 > 0` and `targetDen3 > 0`);
6. Final assembly `bank_bridge_099` discharging `lpIneqStatement_099`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.IneqClosureDefs
import Kepler.Text.TaylorSecond.NLI6.LP829Family.ArctanShift
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Align829

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace LP829Family

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero QR.toQ)

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## 1. General ±`1/2` Möbius `arctan` shifts (no sign assumption on `p`) -/

private theorem tan_sub_gen {x y : ℝ} (hcx : Real.cos x ≠ 0) (hcy : Real.cos y ≠ 0) :
    Real.tan (x - y) = (Real.tan x - Real.tan y) / (1 + Real.tan x * Real.tan y) := by
  have hsx : Real.sin x = Real.tan x * Real.cos x := by
    have h := Real.tan_eq_sin_div_cos x; rw [eq_div_iff hcx] at h; exact h.symm
  have hsy : Real.sin y = Real.tan y * Real.cos y := by
    have h := Real.tan_eq_sin_div_cos y; rw [eq_div_iff hcy] at h; exact h.symm
  rw [Real.tan_eq_sin_div_cos (x - y), Real.sin_sub, Real.cos_sub, hsx, hsy,
    Real.tan_eq_sin_div_cos x, Real.tan_eq_sin_div_cos y]
  field_simp

private theorem tan_add_gen {x y : ℝ} (hcx : Real.cos x ≠ 0) (hcy : Real.cos y ≠ 0) :
    Real.tan (x + y) = (Real.tan x + Real.tan y) / (1 - Real.tan x * Real.tan y) := by
  have hsx : Real.sin x = Real.tan x * Real.cos x := by
    have h := Real.tan_eq_sin_div_cos x; rw [eq_div_iff hcx] at h; exact h.symm
  have hsy : Real.sin y = Real.tan y * Real.cos y := by
    have h := Real.tan_eq_sin_div_cos y; rw [eq_div_iff hcy] at h; exact h.symm
  rw [Real.tan_eq_sin_div_cos (x + y), Real.sin_add, Real.cos_add, hsx, hsy,
    Real.tan_eq_sin_div_cos x, Real.tan_eq_sin_div_cos y]
  field_simp

/-- General `+1/2` Möbius shift: requires only `q > 0` and `2*q + p > 0`. -/
theorem arctan_mobius_half_any {p q : ℝ} (hq : 0 < q) (hden : 0 < 2 * q + p) :
    Real.arctan (p / q) =
      Real.arctan (1 / 2 : ℝ) + Real.arctan ((2 * p - q) * (2 * q + p)⁻¹) := by
  set α := Real.arctan (p / q)
  set β := Real.arctan (1 / 2 : ℝ)
  have hαhi : α < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hβlo : 0 < β := Real.arctan_pos.mpr (by norm_num)
  have hcomp2 : Real.arctan 2 + Real.arctan (2⁻¹ : ℝ) = Real.pi / 2 :=
    arctan_complement (by norm_num)
  have hβcomp : Real.pi / 2 - β = Real.arctan 2 := by
    have h2 : (2⁻¹ : ℝ) = 1 / 2 := by norm_num
    rw [h2] at hcomp2; linarith
  have harg : (-2 : ℝ) < p / q := by
    rw [lt_div_iff₀ hq]; linarith
  have hrange_lo : -(Real.pi / 2) < α - β := by
    have h5 : Real.arctan (-2) < α := Real.arctan_strictMono harg
    rw [Real.arctan_neg] at h5
    linarith [hβcomp]
  have hrange_hi : α - β < Real.pi / 2 := by linarith
  have hcx : Real.cos α ≠ 0 := ne_of_gt (Real.cos_arctan_pos _)
  have hcy : Real.cos β ≠ 0 := ne_of_gt (Real.cos_arctan_pos _)
  have htan : Real.tan (α - β) = (2 * p - q) * (2 * q + p)⁻¹ := by
    rw [tan_sub_gen hcx hcy, Real.tan_arctan, Real.tan_arctan]
    have hqne : q ≠ 0 := ne_of_gt hq
    have hdne : 2 * q + p ≠ 0 := ne_of_gt hden
    field_simp
  have hkey : Real.arctan ((2 * p - q) * (2 * q + p)⁻¹) = α - β := by
    rw [← htan]; exact Real.arctan_tan hrange_lo hrange_hi
  linarith

/-- General `−1/2` Möbius shift: requires only `q > 0` and `2*q - p > 0`. -/
theorem arctan_mobius_half_neg_any {p q : ℝ} (hq : 0 < q) (hden : 0 < 2 * q - p) :
    Real.arctan (p / q) =
      -Real.arctan (1 / 2 : ℝ) + Real.arctan ((2 * p + q) * (2 * q - p)⁻¹) := by
  set α := Real.arctan (p / q)
  set β := Real.arctan (1 / 2 : ℝ)
  have hαlo : -(Real.pi / 2) < α := (Real.arctan_mem_Ioo _).1
  have hβlo : 0 < β := Real.arctan_pos.mpr (by norm_num)
  have hcomp2 : Real.arctan 2 + Real.arctan (2⁻¹ : ℝ) = Real.pi / 2 :=
    arctan_complement (by norm_num)
  have hβcomp : Real.pi / 2 - β = Real.arctan 2 := by
    have h2 : (2⁻¹ : ℝ) = 1 / 2 := by norm_num
    rw [h2] at hcomp2; linarith
  have harg : p / q < 2 := by
    rw [div_lt_iff₀ hq]; linarith
  have hrange_hi : α + β < Real.pi / 2 := by
    have h5 : α < Real.arctan 2 := Real.arctan_strictMono harg
    linarith [hβcomp]
  have hrange_lo : -(Real.pi / 2) < α + β := by linarith
  have hcx : Real.cos α ≠ 0 := ne_of_gt (Real.cos_arctan_pos _)
  have hcy : Real.cos β ≠ 0 := ne_of_gt (Real.cos_arctan_pos _)
  have htan : Real.tan (α + β) = (2 * p + q) * (2 * q - p)⁻¹ := by
    rw [tan_add_gen hcx hcy, Real.tan_arctan, Real.tan_arctan]
    have hqne : q ≠ 0 := ne_of_gt hq
    have hdne : 2 * q - p ≠ 0 := ne_of_gt hden
    field_simp
  have hkey : Real.arctan ((2 * p + q) * (2 * q - p)⁻¹) = α + β := by
    rw [← htan]; exact Real.arctan_tan hrange_lo hrange_hi
  linarith

/-! ## 2. Box helpers, Heron positivity, and `deltaX4 > 0` -/

private theorem upsX_heron (a b c : ℝ) :
    upsX (a * a) (b * b) (c * c) = (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by
  unfold upsX; ring

private theorem upsX_pos_126 {y1 y2 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) := by
  rw [upsX_heron]
  have ha : 0 < y1 + y2 + y6 := by linarith
  have hb : 0 < y1 + y2 - y6 := by linarith
  have hc : 0 < y1 - y2 + y6 := by linarith
  have hd : 0 < -y1 + y2 + y6 := by linarith
  positivity

private theorem upsX_pos_135 {y1 y3 y5 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10) :
    0 < upsX (y1 * y1) (y3 * y3) (y5 * y5) := by
  rw [upsX_heron]
  have ha : 0 < y1 + y3 + y5 := by linarith
  have hb : 0 < y1 + y3 - y5 := by linarith
  have hc : 0 < y1 - y3 + y5 := by linarith
  have hd : 0 < -y1 + y3 + y5 := by linarith
  positivity

private theorem upsX_pos_234 {y2 y3 t : ℝ}
    (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (ht : 2 ≤ t ∧ t ≤ 3969 / 625) :
    0 < upsX (y2 * y2) (y3 * y3) t := by
  set r := Real.sqrt t
  have hr2 : r * r = t := Real.mul_self_sqrt (by linarith)
  rw [← hr2, upsX_heron]
  have hr_lo : (141 / 100 : ℝ) < r := by
    have hsq : (141 / 100 : ℝ) ^ 2 < t := by norm_num; linarith
    have h1 := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ (141 / 100) ^ 2) hsq
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141 / 100)] at h1
  have hr_hi : r ≤ 63 / 25 := by
    have hsq : t ≤ (63 / 25 : ℝ) ^ 2 := by norm_num; linarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 63 / 25)] at h1
  have ha : 0 < y2 + y3 + r := by linarith
  have hb : 0 < y2 + y3 - r := by linarith
  have hc : 0 < y2 - y3 + r := by linarith
  have hd : 0 < -y2 + y3 + r := by linarith
  positivity

private theorem deltaX4_pos_box {x1 x2 x3 t x5 x6 : ℝ}
    (h1 : 4 ≤ x1 ∧ x1 ≤ 3969 / 625) (h2 : 4 ≤ x2 ∧ x2 ≤ 3969 / 625)
    (h3 : 4 ≤ x3 ∧ x3 ≤ 3969 / 625) (ht : 2 ≤ t ∧ t ≤ 3969 / 625)
    (h5 : 90601 / 10000 ≤ x5 ∧ x5 ≤ 1521 / 100) (h6 : 4 ≤ x6 ∧ x6 ≤ 3969 / 625) :
    0 < deltaX4 x1 x2 x3 t x5 x6 := by
  have hdecomp : deltaX4 x1 x2 x3 t x5 x6 =
      deltaX4 x1 4 4 (3969 / 625) (90601 / 10000) x6
      + (x1 + x5 - x3) * (x2 - 4)
      + (x1 + x6 - 4) * (x3 - 4)
      + (x1 + 4 - x6) * (x5 - 90601 / 10000)
      + 2 * x1 * (3969 / 625 - t) := by
    unfold deltaX4; ring
  have hbase : 0 < deltaX4 x1 4 4 (3969 / 625) (90601 / 10000) x6 := by
    unfold deltaX4
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x1 - 4) (by linarith : (0 : ℝ) ≤ 3969 / 625 - x1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ x6 - 4) (by linarith : (0 : ℝ) ≤ x1 - 4),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 3969 / 625 - x6) (by linarith : (0 : ℝ) ≤ 3969 / 625 - x1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ x6 - 4) (by linarith : (0 : ℝ) ≤ 3969 / 625 - x1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 3969 / 625 - x6) (by linarith : (0 : ℝ) ≤ x1 - 4)]
  have ht1 : 0 ≤ (x1 + x5 - x3) * (x2 - 4) := mul_nonneg (by linarith) (by linarith)
  have ht2 : 0 ≤ (x1 + x6 - 4) * (x3 - 4) := mul_nonneg (by linarith) (by linarith)
  have ht3 : 0 ≤ (x1 + 4 - x6) * (x5 - 90601 / 10000) := mul_nonneg (by linarith) (by linarith)
  have ht4 : 0 ≤ 2 * x1 * (3969 / 625 - t) := mul_nonneg (by linarith) (by linarith)
  linarith

private theorem sq_mem_box252 {z : ℝ} (h : 2 ≤ z ∧ z ≤ 63 / 25) :
    4 ≤ z * z ∧ z * z ≤ 3969 / 625 := by
  constructor
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ z - 2) (by linarith : (0 : ℝ) ≤ z + 2)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 63 / 25 - z) (by linarith : (0 : ℝ) ≤ 63 / 25 + z)]

private theorem sq_mem_box39 {z : ℝ} (h : 301 / 100 ≤ z ∧ z ≤ 39 / 10) :
    90601 / 10000 ≤ z * z ∧ z * z ≤ 1521 / 100 := by
  constructor
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ z - 301 / 100) (by linarith : (0 : ℝ) ≤ z + 301 / 100)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 39 / 10 - z) (by linarith : (0 : ℝ) ≤ 39 / 10 + z)]

private theorem mem_rootBox5D {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10)
    (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    rootBox5D.mem ![y1, y2, y3, y5, y6] := by
  intro i
  fin_cases i <;> simp only [rootBox5D, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num <;>
    first | exact h1 | exact h2 | exact h3 | exact h5 | exact h6

private theorem mem_rootBox3D {y1 y2 y3 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) :
    rootBox3D.mem ![y1, y2, y3] := by
  intro i
  fin_cases i <;> simp only [rootBox3D, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num <;>
    first | exact h1 | exact h2 | exact h3

private theorem cLy_pos : 0 < const1 * (25 / 13 : ℝ) := by
  have hm := mem_cLy
  simp only [QInterval.mem, QI.toQI] at hm
  have hlo : (0 : ℝ) < (qCLy.lo.toQ : ℝ) := by
    have hb : dZero.lt qCLy.lo = true := by decide +kernel
    have hq := (Wt0Jet.toQ_lt _ _).mp hb
    rw [Wt0Jet.toQ_dZero] at hq
    exact_mod_cast hq
  linarith [hm.1]

/-! ## 3. Corner lifting for `targetP3d` (concave in `x4`, affine in `x5, x6`) -/

private theorem affine_pos {a b x fa fb fx : ℝ} (hab : a < b)
    (hx : a ≤ x ∧ x ≤ b) (hfa : 0 < fa) (hfb : 0 < fb)
    (hlin : (b - a) * fx = (b - x) * fa + (x - a) * fb) : 0 < fx := by
  have hba : 0 < b - a := by linarith
  have h1 : 0 ≤ (b - x) * fa := mul_nonneg (by linarith) (le_of_lt hfa)
  have h2 : 0 ≤ (x - a) * fb := mul_nonneg (by linarith) (le_of_lt hfb)
  have hpos : 0 < (b - x) * fa + (x - a) * fb := by
    rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · have : 0 < (b - a) * fa := mul_pos hba hfa; linarith
    · have : 0 < (x - a) * fb := mul_pos (by linarith) hfb; linarith
  nlinarith

private theorem concave_quad_pos {a b x fa fb fx c2 : ℝ} (hab : a < b)
    (hx : a ≤ x ∧ x ≤ b) (hfa : 0 < fa) (hfb : 0 < fb) (hc2 : 0 ≤ c2)
    (hquad : (b - a) * fx = (b - x) * fa + (x - a) * fb + (b - a) * c2 * (x - a) * (b - x)) :
    0 < fx := by
  have hba : 0 < b - a := by linarith
  have hrem : 0 ≤ (b - a) * c2 * (x - a) * (b - x) := by
    have h1 : 0 ≤ (b - a) * c2 := mul_nonneg (le_of_lt hba) hc2
    have h2 : 0 ≤ (b - a) * c2 * (x - a) := mul_nonneg h1 (by linarith)
    exact mul_nonneg h2 (by linarith)
  have h1 : 0 ≤ (b - x) * fa := mul_nonneg (by linarith) (le_of_lt hfa)
  have h2 : 0 ≤ (x - a) * fb := mul_nonneg (by linarith) (le_of_lt hfb)
  have hpos : 0 < (b - x) * fa + (x - a) * fb := by
    rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · have : 0 < (b - a) * fa := mul_pos hba hfa; linarith
    · have : 0 < (x - a) * fb := mul_pos (by linarith) hfb; linarith
  nlinarith

private theorem targetP3d_affine_x6 (x4 x5 a b x6 : ℝ) (y : Fin 3 → ℝ) :
    (b - a) * targetP3d x4 x5 x6 y =
      (b - x6) * targetP3d x4 x5 a y + (x6 - a) * targetP3d x4 x5 b y := by
  unfold targetP3d; ring

private theorem targetP3d_affine_x5 (x4 a b x5 x6 : ℝ) (y : Fin 3 → ℝ) :
    (b - a) * targetP3d x4 x5 x6 y =
      (b - x5) * targetP3d x4 a x6 y + (x5 - a) * targetP3d x4 b x6 y := by
  unfold targetP3d; ring

private theorem targetP3d_concave_x4 (a b x4 x5 x6 : ℝ) (y : Fin 3 → ℝ) :
    (b - a) * targetP3d x4 x5 x6 y =
      (b - x4) * targetP3d a x5 x6 y + (x4 - a) * targetP3d b x5 x6 y +
      (b - a) * ((1 + const1 * (25 / 13 : ℝ) * (y 0 - 2)) * y 0) * (x4 - a) * (b - x4) := by
  unfold targetP3d; ring

/-- Lift the 8 certified corners of `targetP3d` to every `(x4,x5,x6)` in
`[2, 3969/625] × [90601/10000, 1521/100] × [4, 3969/625]`. -/
private theorem targetP3d_pos_all {y : Fin 3 → ℝ} (hy0 : 2 ≤ y 0)
    {x4 x5 x6 : ℝ}
    (h4 : 2 ≤ x4 ∧ x4 ≤ 3969 / 625)
    (h5 : 90601 / 10000 ≤ x5 ∧ x5 ≤ 1521 / 100)
    (h6 : 4 ≤ x6 ∧ x6 ≤ 3969 / 625)
    (hc0 : 0 < targetP3d (2 / 1) (90601 / 10000) (4 / 1) y)
    (hc1 : 0 < targetP3d (2 / 1) (90601 / 10000) (3969 / 625) y)
    (hc2 : 0 < targetP3d (2 / 1) (1521 / 100) (4 / 1) y)
    (hc3 : 0 < targetP3d (2 / 1) (1521 / 100) (3969 / 625) y)
    (hc4 : 0 < targetP3d (3969 / 625) (90601 / 10000) (4 / 1) y)
    (hc5 : 0 < targetP3d (3969 / 625) (90601 / 10000) (3969 / 625) y)
    (hc6 : 0 < targetP3d (3969 / 625) (1521 / 100) (4 / 1) y)
    (hc7 : 0 < targetP3d (3969 / 625) (1521 / 100) (3969 / 625) y) :
    0 < targetP3d x4 x5 x6 y := by
  have h2eq : (2 / 1 : ℝ) = 2 := by norm_num
  have h4eq : (4 / 1 : ℝ) = 4 := by norm_num
  rw [h2eq] at hc0 hc1 hc2 hc3
  rw [h4eq] at hc0 hc2 hc4 hc6
  have ha0 : 0 < targetP3d 2 (90601 / 10000) x6 y :=
    affine_pos (by norm_num) h6 hc0 hc1 (targetP3d_affine_x6 _ _ _ _ _ y)
  have ha1 : 0 < targetP3d 2 (1521 / 100) x6 y :=
    affine_pos (by norm_num) h6 hc2 hc3 (targetP3d_affine_x6 _ _ _ _ _ y)
  have ha2 : 0 < targetP3d (3969 / 625) (90601 / 10000) x6 y :=
    affine_pos (by norm_num) h6 hc4 hc5 (targetP3d_affine_x6 _ _ _ _ _ y)
  have ha3 : 0 < targetP3d (3969 / 625) (1521 / 100) x6 y :=
    affine_pos (by norm_num) h6 hc6 hc7 (targetP3d_affine_x6 _ _ _ _ _ y)
  have hb0 : 0 < targetP3d 2 x5 x6 y :=
    affine_pos (by norm_num) h5 ha0 ha1 (targetP3d_affine_x5 _ _ _ _ _ y)
  have hb1 : 0 < targetP3d (3969 / 625) x5 x6 y :=
    affine_pos (by norm_num) h5 ha2 ha3 (targetP3d_affine_x5 _ _ _ _ _ y)
  have hcLy := cLy_pos
  have hc2_nn : 0 ≤ (1 + const1 * (25 / 13 : ℝ) * (y 0 - 2)) * y 0 := by
    have hr : 0 ≤ 1 + const1 * (25 / 13 : ℝ) * (y 0 - 2) := by
      have : 0 ≤ const1 * (25 / 13 : ℝ) * (y 0 - 2) := mul_nonneg (le_of_lt hcLy) (by linarith)
      linarith
    exact mul_nonneg hr (by linarith)
  exact concave_quad_pos (by norm_num) h4 hb0 hb1 hc2_nn (targetP3d_concave_x4 _ _ _ _ _ y)

/-! ## 4. Analytic `HasDerivAt` chain and `x4`-monotonicity of `taum` -/

private theorem hasDerivAt_dih_atn {a t N' D' : ℝ} {N D : ℝ → ℝ}
    (ha : 0 < a) (hDpos : 0 < D t)
    (hN : HasDerivAt N N' t) (hD : HasDerivAt D D' t) :
    HasDerivAt (fun s => Real.pi / 2 + Real.arctan (-(N s) / Real.sqrt (4 * a * D s)))
      (((-2 * N' * D t + N t * D') * Real.sqrt a) /
        ((4 * a * D t + (N t) ^ 2) * Real.sqrt (D t))) t := by
  have h4aD_pos : 0 < 4 * a * D t := by positivity
  have hS_pos : 0 < Real.sqrt (4 * a * D t) := Real.sqrt_pos.mpr h4aD_pos
  have hS_ne : Real.sqrt (4 * a * D t) ≠ 0 := ne_of_gt hS_pos
  have hD_ne : D t ≠ 0 := ne_of_gt hDpos
  have h4aD : HasDerivAt (fun s => 4 * a * D s) (4 * a * D') t := by
    simpa only [mul_assoc] using hD.const_mul (4 * a)
  have hS : HasDerivAt (fun s => Real.sqrt (4 * a * D s))
      ((4 * a * D') / (2 * Real.sqrt (4 * a * D t))) t := by
    have h1 : HasDerivAt (fun s => Real.sqrt (4 * a * D s))
        ((1 / (2 * Real.sqrt (4 * a * D t))) * (4 * a * D')) t :=
      (Real.hasDerivAt_sqrt (ne_of_gt h4aD_pos)).comp t h4aD
    exact h1.congr_deriv (by ring)
  have hu : HasDerivAt (fun s => -(N s) / Real.sqrt (4 * a * D s))
      (((-N') * Real.sqrt (4 * a * D t) - (-(N t)) * ((4 * a * D') / (2 * Real.sqrt (4 * a * D t)))) /
        (Real.sqrt (4 * a * D t)) ^ 2) t :=
    hN.neg.div hS hS_ne
  have hat : HasDerivAt (fun s => Real.arctan (-(N s) / Real.sqrt (4 * a * D s)))
      ((1 / (1 + (-(N t) / Real.sqrt (4 * a * D t)) ^ 2)) *
        (((-N') * Real.sqrt (4 * a * D t) - (-(N t)) * ((4 * a * D') / (2 * Real.sqrt (4 * a * D t)))) /
          (Real.sqrt (4 * a * D t)) ^ 2)) t :=
    (Real.hasDerivAt_arctan _).comp t hu
  have htot : HasDerivAt (fun s => Real.pi / 2 + Real.arctan (-(N s) / Real.sqrt (4 * a * D s)))
      ((1 / (1 + (-(N t) / Real.sqrt (4 * a * D t)) ^ 2)) *
        (((-N') * Real.sqrt (4 * a * D t) - (-(N t)) * ((4 * a * D') / (2 * Real.sqrt (4 * a * D t)))) /
          (Real.sqrt (4 * a * D t)) ^ 2)) t :=
    hat.const_add (Real.pi / 2)
  refine htot.congr_deriv ?_
  have hS2 : Real.sqrt (4 * a * D t) ^ 2 = 4 * a * D t := Real.sq_sqrt (le_of_lt h4aD_pos)
  have hSsplit : Real.sqrt (4 * a * D t) = 2 * Real.sqrt a * Real.sqrt (D t) := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * a),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hsa2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
  have hsD2 : Real.sqrt (D t) ^ 2 = D t := Real.sq_sqrt (le_of_lt hDpos)
  have hden_ne : 4 * a * D t + N t ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hsa_ne : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
  have hsD_ne : Real.sqrt (D t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hDpos)
  rw [div_pow, hS2, hSsplit]
  field_simp [hden_ne, hsa_ne, hsD_ne]
  rw [hsa2, hsD2]
  ring

private theorem hasDerivAt_deltaX_x4 (x1 x2 x3 x5 x6 t : ℝ) :
    HasDerivAt (fun s => deltaX x1 x2 x3 s x5 x6) (deltaX4 x1 x2 x3 t x5 x6) t := by
  have hfun : (fun s => deltaX x1 x2 x3 s x5 x6) =
      fun s => (-x1) * s ^ 2 + deltaX4 x1 x2 x3 0 x5 x6 * s + deltaX x1 x2 x3 0 x5 x6 := by
    funext s; unfold deltaX deltaX4; ring
  rw [hfun]
  have h1 : HasDerivAt (fun s => (-x1) * s ^ 2) ((-x1) * (2 * t)) t := by
    simpa [pow_one] using (hasDerivAt_pow 2 t).const_mul (-x1)
  have h2 : HasDerivAt (fun s => deltaX4 x1 x2 x3 0 x5 x6 * s) (deltaX4 x1 x2 x3 0 x5 x6) t := by
    simpa using (hasDerivAt_id t).const_mul (deltaX4 x1 x2 x3 0 x5 x6)
  have h3 := (h1.add h2).add_const (deltaX x1 x2 x3 0 x5 x6)
  exact h3.congr_deriv (by unfold deltaX4; ring)

private theorem hasDerivAt_deltaX4_x4 (x1 x2 x3 x5 x6 t : ℝ) :
    HasDerivAt (fun s => deltaX4 x1 x2 x3 s x5 x6) (-2 * x1) t := by
  have hfun : (fun s => deltaX4 x1 x2 x3 s x5 x6) =
      fun s => (-2 * x1) * s + deltaX4 x1 x2 x3 0 x5 x6 := by
    funext s; unfold deltaX4; ring
  rw [hfun]
  have h1 : HasDerivAt (fun s => (-2 * x1) * s) (-2 * x1) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 * x1)
  exact h1.add_const (deltaX4 x1 x2 x3 0 x5 x6)

private theorem hasDerivAt_deltaX5_x4 (x1 x2 x3 x5 x6 t : ℝ) :
    HasDerivAt (fun s => deltaX4 x2 x3 x1 x5 x6 s) (x1 + x2 - x6) t := by
  have hfun : (fun s => deltaX4 x2 x3 x1 x5 x6 s) =
      fun s => (x1 + x2 - x6) * s + deltaX4 x2 x3 x1 x5 x6 0 := by
    funext s; unfold deltaX4; ring
  rw [hfun]
  have h1 : HasDerivAt (fun s => (x1 + x2 - x6) * s) (x1 + x2 - x6) t := by
    simpa using (hasDerivAt_id t).const_mul (x1 + x2 - x6)
  exact h1.add_const (deltaX4 x2 x3 x1 x5 x6 0)

private theorem hasDerivAt_deltaX6_x4 (x1 x2 x3 x5 x6 t : ℝ) :
    HasDerivAt (fun s => deltaX4 x3 x1 x2 x6 s x5) (x1 + x3 - x5) t := by
  have hfun : (fun s => deltaX4 x3 x1 x2 x6 s x5) =
      fun s => (x1 + x3 - x5) * s + deltaX4 x3 x1 x2 x6 0 x5 := by
    funext s; unfold deltaX4; ring
  rw [hfun]
  have h1 : HasDerivAt (fun s => (x1 + x3 - x5) * s) (x1 + x3 - x5) t := by
    simpa using (hasDerivAt_id t).const_mul (x1 + x3 - x5)
  exact h1.add_const (deltaX4 x3 x1 x2 x6 0 x5)

private noncomputable def taumX4Atn (y1 y2 y3 y5 y6 t : ℝ) : ℝ :=
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
  let cLy := const1 * (25 / 13 : ℝ)
  let rho1 := 1 + cLy * (y1 - 2)
  let rho2 := 1 + cLy * (y2 - 2)
  let rho3 := 1 + cLy * (y3 - 2)
  let d1 := Real.pi / 2 + Real.arctan (-(deltaX4 x1 x2 x3 t x5 x6) / Real.sqrt (4 * x1 * deltaX x1 x2 x3 t x5 x6))
  let d2 := Real.pi / 2 + Real.arctan (-(deltaX4 x2 x3 x1 x5 x6 t) / Real.sqrt (4 * x2 * deltaX x1 x2 x3 t x5 x6))
  let d3 := Real.pi / 2 + Real.arctan (-(deltaX4 x3 x1 x2 x6 t x5) / Real.sqrt (4 * x3 * deltaX x1 x2 x3 t x5 x6))
  rho1 * d1 + rho2 * d2 + rho3 * d3 - (1 + const1) * Real.pi

private theorem hasDerivAt_taumX4Atn {y1 y2 y3 y5 y6 t : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hD : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) t (y5 * y5) (y6 * y6))
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hu234 : 0 < upsX (y2 * y2) (y3 * y3) t) :
    HasDerivAt (taumX4Atn y1 y2 y3 y5 y6)
      (targetP3d t (y5 * y5) (y6 * y6) ![y1, y2, y3] /
        (upsX (y2 * y2) (y3 * y3) t * Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) t (y5 * y5) (y6 * y6)))) t := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3; set x5 := y5 * y5; set x6 := y6 * y6
  have hx1 : 0 < x1 := mul_pos hy1 hy1
  have hx2 : 0 < x2 := mul_pos hy2 hy2
  have hx3 : 0 < x3 := mul_pos hy3 hy3
  have hsq1 : Real.sqrt x1 = y1 := Real.sqrt_mul_self (le_of_lt hy1)
  have hsq2 : Real.sqrt x2 = y2 := Real.sqrt_mul_self (le_of_lt hy2)
  have hsq3 : Real.sqrt x3 = y3 := Real.sqrt_mul_self (le_of_lt hy3)
  have hD' := hasDerivAt_deltaX_x4 x1 x2 x3 x5 x6 t
  have hd1 := hasDerivAt_dih_atn (D := fun s => deltaX x1 x2 x3 s x5 x6) hx1 hD
    (hasDerivAt_deltaX4_x4 x1 x2 x3 x5 x6 t) hD'
  have hd2 := hasDerivAt_dih_atn (D := fun s => deltaX x1 x2 x3 s x5 x6) hx2 hD
    (hasDerivAt_deltaX5_x4 x1 x2 x3 x5 x6 t) hD'
  have hd3 := hasDerivAt_dih_atn (D := fun s => deltaX x1 x2 x3 s x5 x6) hx3 hD
    (hasDerivAt_deltaX6_x4 x1 x2 x3 x5 x6 t) hD'
  set rho1 := 1 + const1 * (25 / 13 : ℝ) * (y1 - 2)
  set rho2 := 1 + const1 * (25 / 13 : ℝ) * (y2 - 2)
  set rho3 := 1 + const1 * (25 / 13 : ℝ) * (y3 - 2)
  have hsum := ((hd1.const_mul rho1).add (hd2.const_mul rho2)).add (hd3.const_mul rho3)
  have htot := hsum.sub_const ((1 + const1) * Real.pi)
  refine htot.congr_deriv ?_
  -- simplify each of the 3 terms using exact polynomial identities
  have hid1 : 4 * x1 * deltaX x1 x2 x3 t x5 x6 + deltaX4 x1 x2 x3 t x5 x6 ^ 2 =
      upsX x1 x2 x6 * upsX x1 x3 x5 := by unfold deltaX deltaX4 upsX; ring
  have hid2 : 4 * x2 * deltaX x1 x2 x3 t x5 x6 + deltaX4 x2 x3 x1 x5 x6 t ^ 2 =
      upsX x1 x2 x6 * upsX x2 x3 t := by unfold deltaX deltaX4 upsX; ring
  have hid3 : 4 * x3 * deltaX x1 x2 x3 t x5 x6 + deltaX4 x3 x1 x2 x6 t x5 ^ 2 =
      upsX x1 x3 x5 * upsX x2 x3 t := by unfold deltaX deltaX4 upsX; ring
  have hnum1 : -2 * (-2 * x1) * deltaX x1 x2 x3 t x5 x6 +
      deltaX4 x1 x2 x3 t x5 x6 * deltaX4 x1 x2 x3 t x5 x6 =
      upsX x1 x2 x6 * upsX x1 x3 x5 := by unfold deltaX deltaX4 upsX; ring
  have hnum2 : -2 * (x1 + x2 - x6) * deltaX x1 x2 x3 t x5 x6 +
      deltaX4 x2 x3 x1 x5 x6 t * deltaX4 x1 x2 x3 t x5 x6 =
      -(upsX x1 x2 x6 * deltaX4 x3 x1 x2 x6 t x5) := by unfold deltaX deltaX4 upsX; ring
  have hnum3 : -2 * (x1 + x3 - x5) * deltaX x1 x2 x3 t x5 x6 +
      deltaX4 x3 x1 x2 x6 t x5 * deltaX4 x1 x2 x3 t x5 x6 =
      -(upsX x1 x3 x5 * deltaX4 x2 x3 x1 x5 x6 t) := by unfold deltaX deltaX4 upsX; ring
  have hPeq : targetP3d t x5 x6 ![y1, y2, y3] =
      rho1 * y1 * upsX x2 x3 t -
      rho2 * y2 * deltaX4 x3 x1 x2 x6 t x5 -
      rho3 * y3 * deltaX4 x2 x3 x1 x5 x6 t := by
    unfold targetP3d upsX deltaX4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
      Matrix.cons_val_fin_one, x1, x2, x3, rho1, rho2, rho3]
    ring
  rw [hsq1, hsq2, hsq3, hid1, hid2, hid3, hnum1, hnum2, hnum3, hPeq]
  have h126ne : upsX x1 x2 x6 ≠ 0 := ne_of_gt hu126
  have h135ne : upsX x1 x3 x5 ≠ 0 := ne_of_gt hu135
  have h234ne : upsX x2 x3 t ≠ 0 := ne_of_gt hu234
  have hsDne : Real.sqrt (deltaX x1 x2 x3 t x5 x6) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  field_simp [h126ne, h135ne, h234ne, hsDne]
  ring

private theorem taumX4Atn_eq_taum {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hD : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    taumX4Atn y1 y2 y3 y5 y6 (y4 * y4) = taum y1 y2 y3 y4 y5 y6 := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  have hD2 : deltaX x2 x3 x1 x5 x6 x4 = deltaX x1 x2 x3 x4 x5 x6 := by unfold deltaX; ring
  have hD3 : deltaX x3 x1 x2 x6 x4 x5 = deltaX x1 x2 x3 x4 x5 x6 := by unfold deltaX; ring
  have h1 : dihY y1 y2 y3 y4 y5 y6 =
      Real.pi / 2 + Real.arctan (-(deltaX4 x1 x2 x3 x4 x5 x6) / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) := by
    unfold dihY dihXf
    rw [T11Pilot.atn2_eq_arctan (Real.sqrt_pos.mpr (by positivity))]
  have h2 : dihY y2 y3 y1 y5 y6 y4 =
      Real.pi / 2 + Real.arctan (-(deltaX4 x2 x3 x1 x5 x6 x4) / Real.sqrt (4 * x2 * deltaX x1 x2 x3 x4 x5 x6)) := by
    unfold dihY dihXf
    rw [hD2, T11Pilot.atn2_eq_arctan (Real.sqrt_pos.mpr (by positivity))]
  have h3 : dihY y3 y1 y2 y6 y4 y5 =
      Real.pi / 2 + Real.arctan (-(deltaX4 x3 x1 x2 x6 x4 x5) / Real.sqrt (4 * x3 * deltaX x1 x2 x3 x4 x5 x6)) := by
    unfold dihY dihXf
    rw [hD3, T11Pilot.atn2_eq_arctan (Real.sqrt_pos.mpr (by positivity))]
  unfold taum solY lnazim ly taumX4Atn
  rw [h1, h2, h3]
  norm_num
  ring

/-! ## 5. Exact collapse identity at `x4 = x4*` -/

private theorem scout_id3 (x1 x2 x3 x5 x6 : ℝ) :
    2 * x1 * deltaX4 x3 x1 x2 x6 0 x5 + (x1 + x3 - x5) * deltaX4 x1 x2 x3 0 x5 x6
      = upsX x1 x3 x5 * (x1 + x2 - x6) := by
  unfold deltaX4 upsX; ring

private theorem d6star_affine (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 x3 x1 x2 x6 x4 x5 =
      deltaX4 x3 x1 x2 x6 0 x5 + (x1 + x3 - x5) * x4 := by
  unfold deltaX4; ring

private theorem taumX4Atn_collapse_eq {y1 y2 y3 y5 y6 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hden2 : 0 < targetDen2 ![y1, y2, y3, y5, y6])
    (hden3 : 0 < targetDen3 ![y1, y2, y3, y5, y6]) :
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
    let c : ℝ := 833 / 1000
    let x4s := (deltaX4 x1 x2 x3 0 x5 x6 -
      Real.sqrt (upsX x1 x2 x6 * upsX x1 x3 x5 / (c + 1))) / (2 * x1)
    taumX4Atn y1 y2 y3 y5 y6 x4s + 13 / 500 = targetMain829 ![y1, y2, y3, y5, y6] := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3; set x5 := y5 * y5; set x6 := y6 * y6
  set c : ℝ := 833 / 1000
  set u126 := upsX x1 x2 x6
  set u135 := upsX x1 x3 x5
  set s126 := Real.sqrt u126
  set s135 := Real.sqrt u135
  set scp1 := Real.sqrt (1833 / 1000 : ℝ)
  set sc := Real.sqrt (833 / 1000 : ℝ)
  set d4s := Real.sqrt (u126 * u135 / (c + 1))
  set x4s := (deltaX4 x1 x2 x3 0 x5 x6 - d4s) / (2 * x1)
  have hx1 : 0 < x1 := mul_pos hy1 hy1
  have hs126 : 0 < s126 := Real.sqrt_pos.mpr hu126
  have hs135 : 0 < s135 := Real.sqrt_pos.mpr hu135
  have hscp1 : 0 < scp1 := Real.sqrt_pos.mpr (by norm_num)
  have hsc : 0 < sc := Real.sqrt_pos.mpr (by norm_num)
  have hd4s_pos : 0 < d4s := Real.sqrt_pos.mpr (by positivity)
  have hd4s_eq : deltaX4 x1 x2 x3 x4s x5 x6 = d4s := by
    have haff : deltaX4 x1 x2 x3 x4s x5 x6 = deltaX4 x1 x2 x3 0 x5 x6 - 2 * x1 * x4s := by
      unfold deltaX4; ring
    rw [haff]
    have hx1ne : x1 ≠ 0 := ne_of_gt hx1
    show deltaX4 x1 x2 x3 0 x5 x6 - 2 * x1 * ((deltaX4 x1 x2 x3 0 x5 x6 - d4s) / (2 * x1)) = d4s
    field_simp [hx1ne]; ring
  have hd4s_split : d4s = s126 * s135 / scp1 := by
    have hcp1 : c + 1 = 1833 / 1000 := by norm_num [c]
    rw [show d4s = Real.sqrt (u126 * u135 / (1833 / 1000 : ℝ)) by rw [← hcp1],
      Real.sqrt_div (by positivity), Real.sqrt_mul (le_of_lt hu126)]
  have hdisc : 4 * x1 * deltaX x1 x2 x3 x4s x5 x6 + deltaX4 x1 x2 x3 x4s x5 x6 ^ 2 = u126 * u135 := by
    simp only [u126, u135, deltaX, deltaX4, upsX]; ring
  have h4x1D : 4 * x1 * deltaX x1 x2 x3 x4s x5 x6 = c * d4s ^ 2 := by
    have hsq : d4s ^ 2 = u126 * u135 / (c + 1) := Real.sq_sqrt (by positivity)
    rw [hd4s_eq] at hdisc
    have hcp1ne : c + 1 ≠ 0 := by norm_num [c]
    have hU : u126 * u135 = (c + 1) * d4s ^ 2 := by rw [hsq]; field_simp [hcp1ne]
    linarith
  have hDpos : 0 < deltaX x1 x2 x3 x4s x5 x6 := by
    have : 0 < c * d4s ^ 2 := by positivity
    nlinarith
  -- 1. dih1 at x4s
  have hdih1 : Real.pi / 2 +
      Real.arctan (-(deltaX4 x1 x2 x3 x4s x5 x6) / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4s x5 x6)) =
      Real.arctan sc := by
    have h := dih1_collapse x1 x2 x3 x4s x5 x6 c hx1 (by norm_num [c])
      (by rw [hd4s_eq]; exact hd4s_pos) (by rw [hd4s_eq]; exact h4x1D)
    unfold dihXf at h
    rw [T11Pilot.atn2_eq_arctan (Real.sqrt_pos.mpr (by rw [h4x1D]; positivity))] at h
    exact h
  -- 2. sqrt(4 * x2 * D) and sqrt(4 * x3 * D)
  have hs4x2D : Real.sqrt (4 * x2 * deltaX x1 x2 x3 x4s x5 x6) = (y2 / y1) * sc * d4s := by
    have heq : 4 * x2 * deltaX x1 x2 x3 x4s x5 x6 = ((y2 / y1) * sc * d4s) ^ 2 := by
      have hsc2 : sc ^ 2 = c := Real.sq_sqrt (by norm_num)
      have hy1ne : y1 ≠ 0 := ne_of_gt hy1
      have : deltaX x1 x2 x3 x4s x5 x6 = c * d4s ^ 2 / (4 * x1) := by
        have : (4 * x1 : ℝ) ≠ 0 := by positivity
        field_simp [this]; linarith [h4x1D]
      rw [this, show x1 = y1 * y1 from rfl, show x2 = y2 * y2 from rfl]
      field_simp [hy1ne]
      rw [← hsc2]
    rw [heq, Real.sqrt_sq (by positivity)]
  have hs4x3D : Real.sqrt (4 * x3 * deltaX x1 x2 x3 x4s x5 x6) = (y3 / y1) * sc * d4s := by
    have heq : 4 * x3 * deltaX x1 x2 x3 x4s x5 x6 = ((y3 / y1) * sc * d4s) ^ 2 := by
      have hsc2 : sc ^ 2 = c := Real.sq_sqrt (by norm_num)
      have hy1ne : y1 ≠ 0 := ne_of_gt hy1
      have : deltaX x1 x2 x3 x4s x5 x6 = c * d4s ^ 2 / (4 * x1) := by
        have : (4 * x1 : ℝ) ≠ 0 := by positivity
        field_simp [this]; linarith [h4x1D]
      rw [this, show x1 = y1 * y1 from rfl, show x3 = y3 * y3 from rfl]
      field_simp [hy1ne]
      rw [← hsc2]
    rw [heq, Real.sqrt_sq (by positivity)]
  -- 3. Factorized -2*x1*d5(x4s) and -2*x1*d6(x4s)
  set p126 := x1 + x2 - x6
  set p135 := x1 + x3 - x5
  set w2 := (2 * sc) * (y1 * y2)
  set w3 := (2 * sc) * (y1 * y3)
  set q2 := scp1 * (p135 * s126)
  set q3 := scp1 * (p126 * s135)
  have hd5_fac : -(2 * x1 * deltaX4 x2 x3 x1 x5 x6 x4s) =
      (d4s / s135) * (p126 * s135 - q2) := by
    rw [d5star_affine x1 x2 x3 x4s x5 x6]
    have hmul : 2 * x1 * x4s = deltaX4 x1 x2 x3 0 x5 x6 - d4s := by
      have hx1ne : x1 ≠ 0 := ne_of_gt hx1
      show 2 * x1 * ((deltaX4 x1 x2 x3 0 x5 x6 - d4s) / (2 * x1)) = _
      field_simp [hx1ne]
    have h2 : 2 * x1 * (deltaX4 x2 x3 x1 x5 x6 0 + p126 * x4s) =
        u126 * p135 - p126 * d4s := by
      have hs := scout_id2 x1 x2 x3 x5 x6
      linear_combination hs + p126 * hmul
    rw [h2, hd4s_split]
    have hs126_2 : s126 * s126 = u126 := Real.mul_self_sqrt (le_of_lt hu126)
    have hs135_ne : s135 ≠ 0 := ne_of_gt hs135
    have hscp1_ne : scp1 ≠ 0 := ne_of_gt hscp1
    field_simp [hs135_ne, hscp1_ne]
    rw [← hs126_2]; dsimp only [q2]; ring
  have hd6_fac : -(2 * x1 * deltaX4 x3 x1 x2 x6 x4s x5) =
      (d4s / s126) * (p135 * s126 - q3) := by
    rw [d6star_affine x1 x2 x3 x4s x5 x6]
    have hmul : 2 * x1 * x4s = deltaX4 x1 x2 x3 0 x5 x6 - d4s := by
      have hx1ne : x1 ≠ 0 := ne_of_gt hx1
      show 2 * x1 * ((deltaX4 x1 x2 x3 0 x5 x6 - d4s) / (2 * x1)) = _
      field_simp [hx1ne]
    have h2 : 2 * x1 * (deltaX4 x3 x1 x2 x6 0 x5 + p135 * x4s) =
        u135 * p126 - p135 * d4s := by
      have hs := scout_id3 x1 x2 x3 x5 x6
      linear_combination hs + p135 * hmul
    rw [h2, hd4s_split]
    have hs135_2 : s135 * s135 = u135 := Real.mul_self_sqrt (le_of_lt hu135)
    have hs126_ne : s126 ≠ 0 := ne_of_gt hs126
    have hscp1_ne : scp1 ≠ 0 := ne_of_gt hscp1
    field_simp [hs126_ne, hscp1_ne]
    rw [← hs135_2]; dsimp only [q3]; ring
  -- 4. Identify arctan arguments for dih2 and dih3 and apply ±1/2 Mobius shifts
  have harg2 : -(deltaX4 x2 x3 x1 x5 x6 x4s) / Real.sqrt (4 * x2 * deltaX x1 x2 x3 x4s x5 x6) =
      (p126 * s135 - q2) / (w2 * s135) := by
    rw [hs4x2D]
    have h1 : -(deltaX4 x2 x3 x1 x5 x6 x4s) = -(2 * x1 * deltaX4 x2 x3 x1 x5 x6 x4s) / (2 * x1) := by
      have : (2 * x1 : ℝ) ≠ 0 := by positivity
      field_simp [this]
    rw [h1, hd5_fac]
    have hy1ne : y1 ≠ 0 := ne_of_gt hy1
    have hy2ne : y2 ≠ 0 := ne_of_gt hy2
    have hscne : sc ≠ 0 := ne_of_gt hsc
    have hd4ne : d4s ≠ 0 := ne_of_gt hd4s_pos
    have hs135ne : s135 ≠ 0 := ne_of_gt hs135
    show (d4s / s135 * (p126 * s135 - q2) / (2 * (y1 * y1))) / (y2 / y1 * sc * d4s) =
      (p126 * s135 - q2) / (2 * sc * (y1 * y2) * s135)
    field_simp [hy1ne, hy2ne, hscne, hd4ne, hs135ne]
  have harg3 : -(deltaX4 x3 x1 x2 x6 x4s x5) / Real.sqrt (4 * x3 * deltaX x1 x2 x3 x4s x5 x6) =
      (p135 * s126 - q3) / (w3 * s126) := by
    rw [hs4x3D]
    have h1 : -(deltaX4 x3 x1 x2 x6 x4s x5) = -(2 * x1 * deltaX4 x3 x1 x2 x6 x4s x5) / (2 * x1) := by
      have : (2 * x1 : ℝ) ≠ 0 := by positivity
      field_simp [this]
    rw [h1, hd6_fac]
    have hy1ne : y1 ≠ 0 := ne_of_gt hy1
    have hy3ne : y3 ≠ 0 := ne_of_gt hy3
    have hscne : sc ≠ 0 := ne_of_gt hsc
    have hd4ne : d4s ≠ 0 := ne_of_gt hd4s_pos
    have hs126ne : s126 ≠ 0 := ne_of_gt hs126
    show (d4s / s126 * (p135 * s126 - q3) / (2 * (y1 * y1))) / (y3 / y1 * sc * d4s) =
      (p135 * s126 - q3) / (2 * sc * (y1 * y3) * s126)
    field_simp [hy1ne, hy3ne, hscne, hd4ne, hs126ne]
  -- 5. Positivity of Mobius denominators from targetDen2 > 0, targetDen3 > 0
  have hu1 : x1 * (2 * (x2 + x6) - x1) - (x2 - x6) * (x2 - x6) = u126 := by
    simp only [u126, upsX]; ring
  have hu2 : x1 * (2 * (x3 + x5) - x1) - (x3 - x5) * (x3 - x5) = u135 := by
    simp only [u135, upsX]; ring
  have hden2_pos : 0 < 2 * (w2 * s135) + (p126 * s135 - q2) := by
    have htd : targetDen2 ![y1, y2, y3, y5, y6] =
        (2 * (w2 * s135) + (p126 * s135 - q2)) * s135 := by
      have hs135_2 : s135 * s135 = u135 := Real.mul_self_sqrt (le_of_lt hu135)
      unfold targetDen2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
        Matrix.cons_val_fin_one]
      show (p126 + 2 * w2) * (x1 * (2 * (x3 + x5) - x1) - (x3 - x5) * (x3 - x5)) -
          scp1 * (p135 * Real.sqrt (x1 * (2 * (x2 + x6) - x1) - (x2 - x6) * (x2 - x6))) *
          Real.sqrt (x1 * (2 * (x3 + x5) - x1) - (x3 - x5) * (x3 - x5)) = _
      rw [hu1, hu2]
      linear_combination -(p126 + 2 * w2) * hs135_2
    rw [htd] at hden2
    nlinarith
  have hden3_pos : 0 < 2 * (w3 * s126) - (p135 * s126 - q3) := by
    have htd : targetDen3 ![y1, y2, y3, y5, y6] =
        (2 * (w3 * s126) - (p135 * s126 - q3)) * s126 := by
      have hs126_2 : s126 * s126 = u126 := Real.mul_self_sqrt (le_of_lt hu126)
      unfold targetDen3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
        Matrix.cons_val_fin_one]
      show (2 * w3 - p135) * (x1 * (2 * (x2 + x6) - x1) - (x2 - x6) * (x2 - x6)) +
          scp1 * (p126 * Real.sqrt (x1 * (2 * (x3 + x5) - x1) - (x3 - x5) * (x3 - x5))) *
          Real.sqrt (x1 * (2 * (x2 + x6) - x1) - (x2 - x6) * (x2 - x6)) = _
      rw [hu1, hu2]
      linear_combination -(2 * w3 - p135) * hs126_2
    rw [htd] at hden3
    nlinarith
  have hmob2 := arctan_mobius_half_any (p := p126 * s135 - q2) (q := w2 * s135)
    (by positivity) hden2_pos
  have hmob3 := arctan_mobius_half_neg_any (p := p135 * s126 - q3) (q := w3 * s126)
    (by positivity) hden3_pos
  -- 6. Match targetMain829 verbatim
  have hnum2_eq : 2 * (p126 * s135 - q2) - w2 * s135 = (2 * p126 - w2) * s135 - 2 * q2 := by ring
  have hden2_eq : 2 * (w2 * s135) + (p126 * s135 - q2) = (p126 + 2 * w2) * s135 - q2 := by ring
  have hnum3_eq : 2 * (p135 * s126 - q3) + w3 * s126 = (2 * p135 + w3) * s126 - 2 * q3 := by ring
  have hden3_eq : 2 * (w3 * s126) - (p135 * s126 - q3) = (2 * w3 - p135) * s126 + q3 := by ring
  rw [hnum2_eq, hden2_eq] at hmob2
  rw [hnum3_eq, hden3_eq] at hmob3
  unfold taumX4Atn targetMain829
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
    Matrix.cons_val_fin_one]
  rw [hdih1, harg2, harg3, hmob2, hmob3, hu1, hu2]
  ring

/-! ## 6. Final statement bridge `bank_bridge_099` -/

/-- **Main statement bridge for LP #99 (`8293089898`)**:
combines the 5D Branch-S cover (`main829_pos`), `x4* > 2` cover (`x4lb_pos`),
Möbius denominator covers (`den2_pos`, `den3_pos`), and 8-corner derivative-P
covers (`hc0..hc7`) to discharge `lpIneqStatement_099` verbatim. -/
theorem bank_bridge_099
    (hmain : ∀ x, rootBox5D.mem x → 0 < targetMain829 x)
    (hx4lb : ∀ x, rootBox5D.mem x → 0 < targetX4lb829 x)
    (hden2 : ∀ x, rootBox5D.mem x → 0 < targetDen2 x)
    (hden3 : ∀ x, rootBox5D.mem x → 0 < targetDen3 x)
    (hc0 : ∀ x, rootBox3D.mem x → 0 < targetP3d (2 / 1) (90601 / 10000) (4 / 1) x)
    (hc1 : ∀ x, rootBox3D.mem x → 0 < targetP3d (2 / 1) (90601 / 10000) (3969 / 625) x)
    (hc2 : ∀ x, rootBox3D.mem x → 0 < targetP3d (2 / 1) (1521 / 100) (4 / 1) x)
    (hc3 : ∀ x, rootBox3D.mem x → 0 < targetP3d (2 / 1) (1521 / 100) (3969 / 625) x)
    (hc4 : ∀ x, rootBox3D.mem x → 0 < targetP3d (3969 / 625) (90601 / 10000) (4 / 1) x)
    (hc5 : ∀ x, rootBox3D.mem x → 0 < targetP3d (3969 / 625) (90601 / 10000) (3969 / 625) x)
    (hc6 : ∀ x, rootBox3D.mem x → 0 < targetP3d (3969 / 625) (1521 / 100) (4 / 1) x)
    (hc7 : ∀ x, rootBox3D.mem x → 0 < targetP3d (3969 / 625) (1521 / 100) (3969 / 625) x) :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      ((2 : ℝ) ≤ y1 ∧ y1 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y2 ∧ y2 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y3 ∧ y3 ≤ ((2 : ℝ) * h0)) →
      ((2 : ℝ) ≤ y4 ∧ y4 ≤ ((2 : ℝ) * h0)) →
      ((3.01 : ℝ) ≤ y5 ∧ y5 ≤ (3.9 : ℝ)) →
      ((2 : ℝ) ≤ y6 ∧ y6 ≤ ((2 : ℝ) * h0)) →
      ((((4 : ℝ) * (yOfX x1DeltaX y1 y2 y3 y4 y5 y6)) <
          ((0.833 : ℝ) * (yOfX delta4SquaredX y1 y2 y3 y4 y5 y6))) ∨
        ((taum y1 y2 y3 y4 y5 y6) > (-(0.026 : ℝ)))) := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1.1, by linarith [h1.2, h2h0]⟩
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2.1, by linarith [h2.2, h2h0]⟩
  have hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3.1, by linarith [h3.2, h2h0]⟩
  have hb4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25 := ⟨h4.1, by linarith [h4.2, h2h0]⟩
  have hb5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10 := by norm_num at h5 ⊢; exact h5
  have hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25 := ⟨h6.1, by linarith [h6.2, h2h0]⟩
  -- Case split on the first disjunct
  by_cases hbranch : (4 : ℝ) * (yOfX x1DeltaX y1 y2 y3 y4 y5 y6) <
      (0.833 : ℝ) * (yOfX delta4SquaredX y1 y2 y3 y4 y5 y6)
  · exact Or.inl hbranch
  · right
    push_neg at hbranch
    set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
    set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
    have hx1b := sq_mem_box252 hb1
    have hx2b := sq_mem_box252 hb2
    have hx3b := sq_mem_box252 hb3
    have hx4b := sq_mem_box252 hb4
    have hx5b := sq_mem_box39 hb5
    have hx6b := sq_mem_box252 hb6
    have hy1 : 0 < y1 := by linarith [hb1.1]
    have hy2 : 0 < y2 := by linarith [hb2.1]
    have hy3 : 0 < y3 := by linarith [hb3.1]
    have hx1pos : 0 < x1 := by linarith [hx1b.1]
    have hu126 : 0 < upsX x1 x2 x6 := upsX_pos_126 hb1 hb2 hb6
    have hu135 : 0 < upsX x1 x3 x5 := upsX_pos_135 hb1 hb3 hb5
    have hm5 : rootBox5D.mem ![y1, y2, y3, y5, y6] := mem_rootBox5D hb1 hb2 hb3 hb5 hb6
    have hm3 : rootBox3D.mem ![y1, y2, y3] := mem_rootBox3D hb1 hb2 hb3
    -- 1. Collapse point x4s and its bounds: 2 < x4s ≤ x4 ≤ 3969/625
    set c : ℝ := 833 / 1000
    set U := upsX x1 x2 x6 * upsX x1 x3 x5
    set d4s := Real.sqrt (U / (c + 1))
    set x4s := (deltaX4 x1 x2 x3 0 x5 x6 - d4s) / (2 * x1)
    have hUpos : 0 < U := mul_pos hu126 hu135
    have hd4s_pos : 0 < d4s := Real.sqrt_pos.mpr (by positivity)
    have hd4s_sq : d4s ^ 2 = U / (c + 1) := Real.sq_sqrt (by positivity)
    have hlb : 0 < targetX4lb829 ![y1, y2, y3, y5, y6] := hx4lb _ hm5
    have hlb_eq : targetX4lb829 ![y1, y2, y3, y5, y6] =
        (c + 1) * deltaX4 x1 x2 x3 2 x5 x6 ^ 2 - U := by
      simp only [targetX4lb829, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.head_cons, x1, x2, x3, x5, x6, c, U, deltaX4, upsX]
      norm_num; ring
    have hd4_at2_pos : 0 < deltaX4 x1 x2 x3 2 x5 x6 :=
      deltaX4_pos_box hx1b hx2b hx3b ⟨le_rfl, by norm_num⟩ hx5b hx6b
    have hx4s_gt_2 : 2 < x4s := by
      rw [hlb_eq] at hlb
      have hlt : d4s ^ 2 < deltaX4 x1 x2 x3 2 x5 x6 ^ 2 := by
        rw [hd4s_sq, div_lt_iff₀ (by norm_num [c] : (0 : ℝ) < c + 1)]
        linarith
      have hd4lt : d4s < deltaX4 x1 x2 x3 2 x5 x6 := by
        nlinarith [hd4s_pos, hd4_at2_pos]
      have haff2 : deltaX4 x1 x2 x3 2 x5 x6 = deltaX4 x1 x2 x3 0 x5 x6 - 4 * x1 := by
        unfold deltaX4; ring
      rw [show x4s = (deltaX4 x1 x2 x3 0 x5 x6 - d4s) / (2 * x1) from rfl,
        lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * x1)]
      linarith
    have hx4s_le_x4 : x4s ≤ x4 := by
      unfold yOfX x1DeltaX delta4SquaredX at hbranch
      have h0833 : (0.833 : ℝ) = c := by norm_num [c]
      rw [h0833] at hbranch
      have hdisc : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 = U := by
        simp only [U, deltaX, deltaX4, upsX]; ring
      have hle_sq : deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 ≤ d4s ^ 2 := by
        rw [hd4s_sq, le_div_iff₀ (by norm_num [c] : (0 : ℝ) < c + 1)]
        linarith
      have hd4_x4_pos : 0 < deltaX4 x1 x2 x3 x4 x5 x6 :=
        deltaX4_pos_box hx1b hx2b hx3b ⟨by linarith [hx4b.1], hx4b.2⟩ hx5b hx6b
      have hd4le : deltaX4 x1 x2 x3 x4 x5 x6 ≤ d4s := by nlinarith
      have haff4 : deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x2 x3 0 x5 x6 - 2 * x1 * x4 := by
        unfold deltaX4; ring
      rw [show x4s = (deltaX4 x1 x2 x3 0 x5 x6 - d4s) / (2 * x1) from rfl,
        div_le_iff₀ (by positivity : (0 : ℝ) < 2 * x1)]
      linarith
    -- 2. Positivity of Δ(t), ups234(t), and targetP3d(t) on every t ∈ [x4s, x4]
    have hD_seg : ∀ t ∈ Set.Icc x4s x4, 0 < deltaX x1 x2 x3 t x5 x6 := by
      intro t ht
      have ht_box : 2 ≤ t ∧ t ≤ 3969 / 625 := ⟨by linarith [ht.1, hx4s_gt_2], by linarith [ht.2, hx4b.2]⟩
      have hd4_t_pos : 0 < deltaX4 x1 x2 x3 t x5 x6 :=
        deltaX4_pos_box hx1b hx2b hx3b ht_box hx5b hx6b
      have hd4_t_le : deltaX4 x1 x2 x3 t x5 x6 ≤ d4s := by
        have haff : deltaX4 x1 x2 x3 t x5 x6 = deltaX4 x1 x2 x3 0 x5 x6 - 2 * x1 * t := by
          unfold deltaX4; ring
        have h2x1 : deltaX4 x1 x2 x3 0 x5 x6 - d4s ≤ 2 * x1 * t := by
          have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * x1)).mp ht.1
          linarith
        linarith
      have hdisc_t : 4 * x1 * deltaX x1 x2 x3 t x5 x6 + deltaX4 x1 x2 x3 t x5 x6 ^ 2 = U := by
        simp only [U, deltaX, deltaX4, upsX]; ring
      have hsq_le : deltaX4 x1 x2 x3 t x5 x6 ^ 2 ≤ d4s ^ 2 := by nlinarith
      have h4pos : 0 < 4 * x1 * deltaX x1 x2 x3 t x5 x6 := by
        have hcp1 : (0 : ℝ) < c + 1 := by norm_num [c]
        have hU_gt : d4s ^ 2 < U := by
          rw [hd4s_sq, div_lt_iff₀ hcp1]; nlinarith [show (0 : ℝ) < c by norm_num [c]]
        linarith
      nlinarith
    have hderiv_seg : ∀ t ∈ Set.Icc x4s x4,
        HasDerivAt (taumX4Atn y1 y2 y3 y5 y6)
          (targetP3d t x5 x6 ![y1, y2, y3] /
            (upsX x2 x3 t * Real.sqrt (deltaX x1 x2 x3 t x5 x6))) t := by
      intro t ht
      have ht_box : 2 ≤ t ∧ t ≤ 3969 / 625 := ⟨by linarith [ht.1, hx4s_gt_2], by linarith [ht.2, hx4b.2]⟩
      exact hasDerivAt_taumX4Atn hy1 hy2 hy3 (hD_seg t ht) hu126 hu135 (upsX_pos_234 hb2 hb3 ht_box)
    -- 3. Monotonicity on [x4s, x4]
    have hmono : MonotoneOn (taumX4Atn y1 y2 y3 y5 y6) (Set.Icc x4s x4) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc x4s x4)
      · exact fun t ht => (hderiv_seg t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv_seg t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have htm : t ∈ Set.Icc x4s x4 := interior_subset ht
        have ht_box : 2 ≤ t ∧ t ≤ 3969 / 625 := ⟨by linarith [htm.1, hx4s_gt_2], by linarith [htm.2, hx4b.2]⟩
        rw [(hderiv_seg t htm).deriv]
        have hP : 0 < targetP3d t x5 x6 ![y1, y2, y3] :=
          targetP3d_pos_all (by simp [hb1.1]) ht_box hx5b hx6b
            (hc0 _ hm3) (hc1 _ hm3) (hc2 _ hm3) (hc3 _ hm3)
            (hc4 _ hm3) (hc5 _ hm3) (hc6 _ hm3) (hc7 _ hm3)
        have hu234 := upsX_pos_234 hb2 hb3 ht_box
        have hsD := Real.sqrt_pos.mpr (hD_seg t htm)
        exact le_of_lt (div_pos hP (mul_pos hu234 hsD))
    have htaum_ge : taumX4Atn y1 y2 y3 y5 y6 x4s ≤ taumX4Atn y1 y2 y3 y5 y6 x4 :=
      hmono ⟨le_rfl, hx4s_le_x4⟩ ⟨hx4s_le_x4, le_rfl⟩ hx4s_le_x4
    -- 4. Identify endpoints and apply main 5D certificate
    have hEnd : taumX4Atn y1 y2 y3 y5 y6 x4 = taum y1 y2 y3 y4 y5 y6 :=
      taumX4Atn_eq_taum hy1 hy2 hy3 (hD_seg x4 ⟨hx4s_le_x4, le_rfl⟩)
    have hStart : taumX4Atn y1 y2 y3 y5 y6 x4s + 13 / 500 =
        targetMain829 ![y1, y2, y3, y5, y6] :=
      taumX4Atn_collapse_eq hy1 hy2 hy3 hu126 hu135 (hden2 _ hm5) (hden3 _ hm5)
    have hMainPos : 0 < targetMain829 ![y1, y2, y3, y5, y6] := hmain _ hm5
    have h026 : (0.026 : ℝ) = 13 / 500 := by norm_num
    linarith

#print axioms arctan_mobius_half_any
#print axioms arctan_mobius_half_neg_any
#print axioms bank_bridge_099

end LP829Family
end NLI6
end Kepler.Text.TaylorSecond
