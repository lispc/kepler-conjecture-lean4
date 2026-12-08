/-
Kepler.Text.TaylorSecond.NLI6.LP829Family.ArctanShift — lane `lp-829-wave1-close-w1`
(2026-12-09).

Analytic core for the `8293089898` 6D-to-5D `x4*` hypersurface collapse bridge
(scout `LP829-5D-GO`, Wave 1).  Self-contained (imports only SphereKit + T11Pilot.Common):

* `arctan_complement` : `arctan t + arctan (t⁻¹) = π/2` for `t > 0`;
* `arctan_mobius_half` / `arctan_mobius_half_neg` : the ±`1/2` Möbius shifts used by
  the packed Branch-S DAG, with the exact single branch condition `(2q ± p) > 0` —
  so validity reduces to `den2 > 0` / `den3 > 0` (the two new 5D certificates);
* `d5star_affine` / `scout_id2` : the spherical-trig factorization identities;
* `dih1_collapse` : at `x4 = x4*`, `dihXf x1 x2 x3 x4* x5 x6 = arctan (sqrt c)`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.SphereKit
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.Common

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace LP829Family

open Kepler.Text

set_option autoImplicit false

/-! ## 0. tan-subtraction helper -/

private theorem tan_sub_aux {x y : ℝ} (hcx : Real.cos x ≠ 0) (hcy : Real.cos y ≠ 0)
    (hcne : Real.cos (x - y) ≠ 0) :
    Real.tan (x - y) = (Real.tan x - Real.tan y) / (1 + Real.tan x * Real.tan y) := by
  have hsx : Real.sin x = Real.tan x * Real.cos x := by
    have h := Real.tan_eq_sin_div_cos x
    rw [eq_div_iff hcx] at h
    exact h.symm
  have hsy : Real.sin y = Real.tan y * Real.cos y := by
    have h := Real.tan_eq_sin_div_cos y
    rw [eq_div_iff hcy] at h
    exact h.symm
  rw [Real.tan_eq_sin_div_cos (x - y), Real.sin_sub, Real.cos_sub, hsx, hsy,
    Real.tan_eq_sin_div_cos x, Real.tan_eq_sin_div_cos y]
  field_simp

private theorem tan_add_aux {x y : ℝ} (hcx : Real.cos x ≠ 0) (hcy : Real.cos y ≠ 0)
    (hcne : Real.cos (x + y) ≠ 0) :
    Real.tan (x + y) = (Real.tan x + Real.tan y) / (1 - Real.tan x * Real.tan y) := by
  have hsx : Real.sin x = Real.tan x * Real.cos x := by
    have h := Real.tan_eq_sin_div_cos x
    rw [eq_div_iff hcx] at h
    exact h.symm
  have hsy : Real.sin y = Real.tan y * Real.cos y := by
    have h := Real.tan_eq_sin_div_cos y
    rw [eq_div_iff hcy] at h
    exact h.symm
  rw [Real.tan_eq_sin_div_cos (x + y), Real.sin_add, Real.cos_add, hsx, hsy,
    Real.tan_eq_sin_div_cos x, Real.tan_eq_sin_div_cos y]
  field_simp

/-! ## 1. `arctan` complement -/

theorem arctan_complement {t : ℝ} (ht : 0 < t) :
    Real.arctan t + Real.arctan (t⁻¹) = Real.pi / 2 := by
  have hθlo : 0 < Real.arctan t := (Real.arctan_pos.mpr ht)
  have hθhi : Real.arctan t < Real.pi / 2 := Real.arctan_lt_pi_div_two t
  have hc : Real.cos (Real.arctan t) ≠ 0 := ne_of_gt (Real.cos_arctan_pos t)
  have hsin : Real.sin (Real.arctan t) = t * Real.cos (Real.arctan t) := by
    have h := Real.tan_eq_sin_div_cos (Real.arctan t)
    rw [Real.tan_arctan t] at h
    rw [eq_div_iff hc] at h
    exact h.symm
  have hθ' : -(Real.pi / 2) < Real.pi / 2 - Real.arctan t ∧
      Real.pi / 2 - Real.arctan t < Real.pi / 2 := by
    constructor
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  have htan' : Real.tan (Real.pi / 2 - Real.arctan t) = t⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, hsin]
    field_simp
  have hkey : Real.arctan (t⁻¹) = Real.pi / 2 - Real.arctan t := by
    rw [← htan']
    exact Real.arctan_tan (by linarith [Real.pi_pos]) hθ'.2
  linarith [hkey]

/-! ## 2. The ±`1/2` Möbius shifts (single branch condition each) -/

/-- `+1/2` shift: `arctan (p/q) = arctan (1/2) + arctan ((2p-q)/(2q+p))`;
the only branch condition is `0 < 2*q + p`. -/
theorem arctan_mobius_half {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hden : 0 < 2 * q + p) :
    Real.arctan (p * q⁻¹) =
      Real.arctan (1 / 2) + Real.arctan ((2 * p - q) * (2 * q + p)⁻¹) := by
  have hαlo : 0 < Real.arctan (p * q⁻¹) := (Real.arctan_pos.mpr (by positivity))
  have hαhi : Real.arctan (p * q⁻¹) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hβlo : 0 < Real.arctan (1 / 2) := (Real.arctan_pos.mpr (by norm_num))
  have hβhi : Real.arctan (1 / 2) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  set α := Real.arctan (p * q⁻¹) with hα
  set β := Real.arctan (1 / 2) with hβ
  have hcomp2 : Real.arctan 2 + Real.arctan (2⁻¹) = Real.pi / 2 := arctan_complement (by norm_num)
  have hβcomp : Real.pi / 2 - β = Real.arctan 2 := by
    have h2 : (2⁻¹ : ℝ) = 1 / 2 := by norm_num
    rw [h2] at hcomp2
    linarith
  have hpq : 0 < q⁻¹ := inv_pos.mpr hq
  have harglt : (-2 : ℝ) < p * q⁻¹ := by
    have h1 : (2:ℝ) * (p * q⁻¹) + 4 = (2:ℝ) * (2 * q + p) * q⁻¹ := by
      field_simp
      ring
    have h2 : 0 < (2:ℝ) * (2 * q + p) * q⁻¹ :=
      mul_pos (mul_pos (by norm_num : (0:ℝ) < (2:ℝ)) hden) hpq
    linarith
  have hrange : -(Real.pi / 2) < α - β := by
    have h5 : Real.arctan (-2) < α := Real.arctan_strictMono harglt
    have h6 : Real.arctan (-2) = -Real.arctan 2 := Real.arctan_neg 2
    have h7 : 0 < Real.arctan 2 := (Real.arctan_pos.mpr (by norm_num))
    linarith [hβcomp, h5, h6, h7]
  have hrange_hi : α - β < Real.pi / 2 := by linarith
  have hcx : Real.cos α ≠ 0 := ne_of_gt (Real.cos_arctan_pos (p * q⁻¹))
  have hcy : Real.cos β ≠ 0 := ne_of_gt (Real.cos_arctan_pos (1 / 2))
  have hcne : Real.cos (α - β) ≠ 0 :=
    ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨hrange, hrange_hi⟩)
  have htan_shift : Real.tan (α - β) = (2 * p - q) * (2 * q + p)⁻¹ := by
    rw [tan_sub_aux hcx hcy hcne, Real.tan_arctan (p * q⁻¹), Real.tan_arctan (1 / 2)]
    field_simp
  have hkey : Real.arctan ((2 * p - q) * (2 * q + p)⁻¹) = α - β := by
    rw [← htan_shift]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) hrange_hi
  rw [hkey]
  linarith

/-- `−1/2` shift: `arctan (p/q) = -arctan (1/2) + arctan ((2p+q)/(2q-p))`;
the only branch condition is `0 < 2*q - p`. -/
theorem arctan_mobius_half_neg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hden : 0 < 2 * q - p) :
    Real.arctan (p * q⁻¹) =
      -Real.arctan (1 / 2) + Real.arctan ((2 * p + q) * (2 * q - p)⁻¹) := by
  have hαlo : 0 < Real.arctan (p * q⁻¹) := (Real.arctan_pos.mpr (by positivity))
  have hαhi : Real.arctan (p * q⁻¹) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hβlo : 0 < Real.arctan (1 / 2) := (Real.arctan_pos.mpr (by norm_num))
  have hβhi : Real.arctan (1 / 2) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  set α := Real.arctan (p * q⁻¹) with hα
  set β := Real.arctan (1 / 2) with hβ
  have hcomp2 : Real.arctan 2 + Real.arctan (2⁻¹) = Real.pi / 2 := arctan_complement (by norm_num)
  have hβcomp : Real.pi / 2 - β = Real.arctan 2 := by
    have h2 : (2⁻¹ : ℝ) = 1 / 2 := by norm_num
    rw [h2] at hcomp2
    linarith
  have hkey2 : q⁻¹ * (2 * q - p) = 2 - p * q⁻¹ := by
    field_simp
  have harglt : p * q⁻¹ < 2 := by
    have hpq : 0 < q⁻¹ := inv_pos.mpr hq
    have h2 : 0 < q⁻¹ * (2 * q - p) := mul_pos hpq hden
    rw [hkey2] at h2
    linarith
  have hrange_hi : α + β < Real.pi / 2 := by
    have h5 : α < Real.arctan 2 := Real.arctan_strictMono harglt
    linarith [hβcomp, h5]
  have hrange_lo : -(Real.pi / 2) < α + β := by linarith
  have hcx : Real.cos α ≠ 0 := ne_of_gt (Real.cos_arctan_pos (p * q⁻¹))
  have hcy : Real.cos β ≠ 0 := ne_of_gt (Real.cos_arctan_pos (1 / 2))
  have hcne : Real.cos (α + β) ≠ 0 :=
    ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨hrange_lo, hrange_hi⟩)
  have htan_shift : Real.tan (α + β) = (2 * p + q) * (2 * q - p)⁻¹ := by
    rw [tan_add_aux hcx hcy hcne, Real.tan_arctan (p * q⁻¹), Real.tan_arctan (1 / 2)]
    have hpq : (0:ℝ) < q⁻¹ := inv_pos.mpr hq
    have hdne : (2:ℝ) * q - p ≠ 0 := ne_of_gt hden
    field_simp
  have hkey : Real.arctan ((2 * p + q) * (2 * q - p)⁻¹) = α + β := by
    rw [← htan_shift]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) hrange_hi
  rw [hkey]
  linarith

/-! ## 3. Spherical-trig factorization identities -/

/-- `δ5` (the `δ4` of the edge-2 permutation) is affine in `x4` with slope `p126`. -/
theorem d5star_affine (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 x2 x3 x1 x5 x6 x4 =
      deltaX4 x2 x3 x1 x5 x6 0 + (x1 + x2 - x6) * x4 := by
  unfold deltaX4
  ring

/-- Scout identity (breakthrough 2, edge-2 form):
`2 * x1 * δ5|_{x4=0} + p126 * B = upsX(x1,x2,x6) * p135`. -/
theorem scout_id2 (x1 x2 x3 x5 x6 : ℝ) :
    2 * x1 * deltaX4 x2 x3 x1 x5 x6 0 + (x1 + x2 - x6) * deltaX4 x1 x2 x3 0 x5 x6
      = upsX x1 x2 x6 * (x1 + x3 - x5) := by
  unfold deltaX4 upsX
  ring

/-! ## 4. The `dih1` collapse at `x4 = x4*` -/

/-- At the collapse point `4 * x1 * Δ = c * δ4²` (with `δ4 > 0`), the first
dihedral angle becomes the constant `arctan (sqrt c)`. -/
theorem dih1_collapse (x1 x2 x3 x4s x5 x6 c : ℝ)
    (hx1 : 0 < x1) (hc : 0 < c) (hd4 : 0 < deltaX4 x1 x2 x3 x4s x5 x6)
    (hid : 4 * x1 * deltaX x1 x2 x3 x4s x5 x6 = c * deltaX4 x1 x2 x3 x4s x5 x6 ^ 2) :
    dihXf x1 x2 x3 x4s x5 x6 = Real.arctan (Real.sqrt c) := by
  have hsc : Real.sqrt c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  have hsq : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4s x5 x6)
      = Real.sqrt c * deltaX4 x1 x2 x3 x4s x5 x6 := by
    rw [hid]
    rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ (c:ℝ))]
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hd4]
  unfold dihXf
  rw [T11Pilot.atn2_eq_arctan (Real.sqrt_pos.mpr (by rw [hid]; positivity)), hsq]
  have hdiv : -(deltaX4 x1 x2 x3 x4s x5 x6) / (Real.sqrt c * deltaX4 x1 x2 x3 x4s x5 x6)
      = -(Real.sqrt c)⁻¹ := by
    have hdne : deltaX4 x1 x2 x3 x4s x5 x6 ≠ 0 := ne_of_gt hd4
    rw [div_eq_iff (mul_ne_zero hsc hdne), neg_mul, ← mul_assoc, inv_mul_cancel₀ hsc,
      one_mul]
  rw [hdiv, Real.arctan_neg]
  have hcomp := arctan_complement (Real.sqrt_pos.mpr hc)
  linarith

#print axioms arctan_complement
#print axioms arctan_mobius_half
#print axioms arctan_mobius_half_neg
#print axioms d5star_affine
#print axioms scout_id2
#print axioms dih1_collapse

end LP829Family
end NLI6
end Kepler.Text.TaylorSecond
