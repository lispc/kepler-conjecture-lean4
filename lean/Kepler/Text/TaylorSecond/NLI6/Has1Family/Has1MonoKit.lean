/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1MonoKit — lane
`t11-has1-wave0-mono-and-111-w1` (2026-12-09).

Shared monotonicity base for the T11-triple33 `has-1` slab route (scout
`t11-has1-slabmono-scout-w1`, judgment HAS1-SLAB-GO).  For every long-edge slot
`k ∈ {4,5,6}` of `taum` it packages:

* §1 the `HasDerivAt` chain — copied from the landed `LP829Family.StmtBridge829`
  §3/§4 (private there, byte-equivalent here); the derivative numerator is the
  landed `targetP3d`, the denominator `upsX _ _ _ * sqrt(deltaX ...)`;
* §2 corner lifting for `targetP3d` over arbitrary boxes (public copies);
* §3 the cyclic `S3` symmetry `taum_sigma` and the slot transports: the y5/y6
  slot derivative identities are the y4 chain instantiated at the permuted
  point and transported by `taum_sigma`;
* §4 eulerAX anti-monotonicity in each of `x4,x5,x6` (coefficient `-sqrt x_i/2`);
* §5 segment monotonicity `monoSeg_y4/y5/y6` (positive `targetP3d` certs plus
  `deltaX > 0` along the segment give `MonotoneOn`) and the one-shot
  `flatten_y4/y5/y6`;
* §6 `upsX` positivity on the T11 box by exact rational bounds.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Align829
import Kepler.Text.LocalAuto1

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace Has1Family

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero QR.toQ)
open Kepler.Text.TaylorSecond.NLI6.LP829Family
open Kepler.Text.TaylorCert.Packed

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-! ## 1. The `HasDerivAt` chain (copied from `StmtBridge829` §3/§4; public here) -/

theorem hasDerivAt_dih_atn' {a t N' D' : ℝ} {N D : ℝ → ℝ}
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

theorem hasDerivAt_deltaX_at4 (x1 x2 x3 x5 x6 t : ℝ) :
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

theorem hasDerivAt_deltaX4_at4 (x1 x2 x3 x5 x6 t : ℝ) :
    HasDerivAt (fun s => deltaX4 x1 x2 x3 s x5 x6) (-2 * x1) t := by
  have hfun : (fun s => deltaX4 x1 x2 x3 s x5 x6) =
      fun s => (-2 * x1) * s + deltaX4 x1 x2 x3 0 x5 x6 := by
    funext s; unfold deltaX4; ring
  rw [hfun]
  have h1 : HasDerivAt (fun s => (-2 * x1) * s) (-2 * x1) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 * x1)
  exact h1.add_const (deltaX4 x1 x2 x3 0 x5 x6)

theorem hasDerivAt_deltaX5_at4 (x1 x2 x3 x5 x6 t : ℝ) :
    HasDerivAt (fun s => deltaX4 x2 x3 x1 x5 x6 s) (x1 + x2 - x6) t := by
  have hfun : (fun s => deltaX4 x2 x3 x1 x5 x6 s) =
      fun s => (x1 + x2 - x6) * s + deltaX4 x2 x3 x1 x5 x6 0 := by
    funext s; unfold deltaX4; ring
  rw [hfun]
  have h1 : HasDerivAt (fun s => (x1 + x2 - x6) * s) (x1 + x2 - x6) t := by
    simpa using (hasDerivAt_id t).const_mul (x1 + x2 - x6)
  exact h1.add_const (deltaX4 x2 x3 x1 x5 x6 0)

theorem hasDerivAt_deltaX6_at4 (x1 x2 x3 x5 x6 t : ℝ) :
    HasDerivAt (fun s => deltaX4 x3 x1 x2 x6 s x5) (x1 + x3 - x5) t := by
  have hfun : (fun s => deltaX4 x3 x1 x2 x6 s x5) =
      fun s => (x1 + x3 - x5) * s + deltaX4 x3 x1 x2 x6 0 x5 := by
    funext s; unfold deltaX4; ring
  rw [hfun]
  have h1 : HasDerivAt (fun s => (x1 + x3 - x5) * s) (x1 + x3 - x5) t := by
    simpa using (hasDerivAt_id t).const_mul (x1 + x3 - x5)
  exact h1.add_const (deltaX4 x3 x1 x2 x6 0 x5)

/-- The `taum`-along-`y4` function in the explicit `arctan` form (argument is
the raw `x4` value). -/
noncomputable def taumX4Atn (y1 y2 y3 y5 y6 t : ℝ) : ℝ :=
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
  let cLy := const1 * (25 / 13 : ℝ)
  let rho1 := 1 + cLy * (y1 - 2)
  let rho2 := 1 + cLy * (y2 - 2)
  let rho3 := 1 + cLy * (y3 - 2)
  let d1 := Real.pi / 2 + Real.arctan (-(deltaX4 x1 x2 x3 t x5 x6) / Real.sqrt (4 * x1 * deltaX x1 x2 x3 t x5 x6))
  let d2 := Real.pi / 2 + Real.arctan (-(deltaX4 x2 x3 x1 x5 x6 t) / Real.sqrt (4 * x2 * deltaX x1 x2 x3 t x5 x6))
  let d3 := Real.pi / 2 + Real.arctan (-(deltaX4 x3 x1 x2 x6 t x5) / Real.sqrt (4 * x3 * deltaX x1 x2 x3 t x5 x6))
  rho1 * d1 + rho2 * d2 + rho3 * d3 - (1 + const1) * Real.pi

theorem hasDerivAt_taumX4Atn {y1 y2 y3 y5 y6 t : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hD : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) t (y5 * y5) (y6 * y6))
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hu234 : 0 < upsX (y2 * y2) (y3 * y3) t) :
    HasDerivAt (taumX4Atn y1 y2 y3 y5 y6)
      (targetP3d t (y5 * y5) (y6 * y6) ![y1, y2, y3] /
        (upsX (y2 * y2) (y3 * y3) t * Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) t (y5 * y5) (y6 * y6)))) t := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x5 := y5 * y5; set x6 := y6 * y6
  have hx1 : 0 < x1 := mul_pos hy1 hy1
  have hx2 : 0 < x2 := mul_pos hy2 hy2
  have hx3 : 0 < x3 := mul_pos hy3 hy3
  have hsq1 : Real.sqrt x1 = y1 := Real.sqrt_mul_self (le_of_lt hy1)
  have hsq2 : Real.sqrt x2 = y2 := Real.sqrt_mul_self (le_of_lt hy2)
  have hsq3 : Real.sqrt x3 = y3 := Real.sqrt_mul_self (le_of_lt hy3)
  have hD' := hasDerivAt_deltaX_at4 x1 x2 x3 x5 x6 t
  have hd1 := hasDerivAt_dih_atn' (D := fun s => deltaX x1 x2 x3 s x5 x6) hx1 hD
    (hasDerivAt_deltaX4_at4 x1 x2 x3 x5 x6 t) hD'
  have hd2 := hasDerivAt_dih_atn' (D := fun s => deltaX x1 x2 x3 s x5 x6) hx2 hD
    (hasDerivAt_deltaX5_at4 x1 x2 x3 x5 x6 t) hD'
  have hd3 := hasDerivAt_dih_atn' (D := fun s => deltaX x1 x2 x3 s x5 x6) hx3 hD
    (hasDerivAt_deltaX6_at4 x1 x2 x3 x5 x6 t) hD'
  set rho1 := 1 + const1 * (25 / 13 : ℝ) * (y1 - 2)
  set rho2 := 1 + const1 * (25 / 13 : ℝ) * (y2 - 2)
  set rho3 := 1 + const1 * (25 / 13 : ℝ) * (y3 - 2)
  have hsum := ((hd1.const_mul rho1).add (hd2.const_mul rho2)).add (hd3.const_mul rho3)
  have htot := hsum.sub_const ((1 + const1) * Real.pi)
  refine htot.congr_deriv ?_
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

theorem taumX4Atn_eq_taum {y1 y2 y3 y4 y5 y6 : ℝ}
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

/-! ## 2. Corner lifting for `targetP3d` over arbitrary boxes -/

theorem affine_pos' {a b x fa fb fx : ℝ} (hab : a < b)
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

theorem concave_quad_pos' {a b x fa fb fx c2 : ℝ} (hab : a < b)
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

theorem targetP3d_affine_x6' (x4 x5 a b x6 : ℝ) (y : Fin 3 → ℝ) :
    (b - a) * targetP3d x4 x5 x6 y =
      (b - x6) * targetP3d x4 x5 a y + (x6 - a) * targetP3d x4 x5 b y := by
  unfold targetP3d; ring

theorem targetP3d_affine_x5' (x4 a b x5 x6 : ℝ) (y : Fin 3 → ℝ) :
    (b - a) * targetP3d x4 x5 x6 y =
      (b - x5) * targetP3d x4 a x6 y + (x5 - a) * targetP3d x4 b x6 y := by
  unfold targetP3d; ring

theorem targetP3d_concave_x4' (a b x4 x5 x6 : ℝ) (y : Fin 3 → ℝ) :
    (b - a) * targetP3d x4 x5 x6 y =
      (b - x4) * targetP3d a x5 x6 y + (x4 - a) * targetP3d b x5 x6 y +
      (b - a) * ((1 + const1 * (25 / 13 : ℝ) * (y 0 - 2)) * y 0) * (x4 - a) * (b - x4) := by
  unfold targetP3d; ring

theorem cLy_pos' : 0 < const1 * (25 / 13 : ℝ) := by
  have hm1 : (((qCLy.toQI).lo : ℚ) : ℝ) ≤ const1 * (25 / 13 : ℝ) := mem_cLy.1
  have hlo : (0 : ℝ) < (((qCLy.toQI).lo : ℚ) : ℝ) := by
    have hb : dZero.lt qCLy.lo = true := by decide +kernel
    have hq := (Wt0Jet.toQ_lt _ _).mp hb
    rw [Wt0Jet.toQ_dZero] at hq
    have hcast : (((qCLy.toQI).lo : ℚ) : ℝ) = (qCLy.lo.toQ : ℝ) := rfl
    rw [hcast]
    exact_mod_cast hq
  linarith

/-- Lift 8 certified corners `(a/b4, a/b5, a/b6)` to every point of the box
`[a4,b4] × [a5,b5] × [a6,b6]`. -/
theorem targetP3d_pos_corners {y : Fin 3 → ℝ} {x4 x5 x6 : ℝ}
    {a4 b4 a5 b5 a6 b6 : ℝ}
    (hs4 : a4 < b4) (hs5 : a5 < b5) (hs6 : a6 < b6) (hy0 : 2 ≤ y 0)
    (hx4 : a4 ≤ x4 ∧ x4 ≤ b4) (hx5 : a5 ≤ x5 ∧ x5 ≤ b5) (hx6 : a6 ≤ x6 ∧ x6 ≤ b6)
    (hc0 : 0 < targetP3d a4 a5 a6 y) (hc1 : 0 < targetP3d a4 a5 b6 y)
    (hc2 : 0 < targetP3d a4 b5 a6 y) (hc3 : 0 < targetP3d a4 b5 b6 y)
    (hc4 : 0 < targetP3d b4 a5 a6 y) (hc5 : 0 < targetP3d b4 a5 b6 y)
    (hc6 : 0 < targetP3d b4 b5 a6 y) (hc7 : 0 < targetP3d b4 b5 b6 y) :
    0 < targetP3d x4 x5 x6 y := by
  have ha6 : 0 < targetP3d a4 a5 x6 y :=
    affine_pos' (a := a6) (b := b6) hs6 hx6 hc0 hc1 (targetP3d_affine_x6' _ _ _ _ _ y)
  have ha1 : 0 < targetP3d a4 b5 x6 y :=
    affine_pos' (a := a6) (b := b6) hs6 hx6 hc2 hc3 (targetP3d_affine_x6' _ _ _ _ _ y)
  have hb0 : 0 < targetP3d b4 a5 x6 y :=
    affine_pos' (a := a6) (b := b6) hs6 hx6 hc4 hc5 (targetP3d_affine_x6' _ _ _ _ _ y)
  have hb1 : 0 < targetP3d b4 b5 x6 y :=
    affine_pos' (a := a6) (b := b6) hs6 hx6 hc6 hc7 (targetP3d_affine_x6' _ _ _ _ _ y)
  have ha5 : 0 < targetP3d a4 x5 x6 y :=
    affine_pos' (a := a5) (b := b5) hs5 hx5 ha6 ha1 (targetP3d_affine_x5' _ _ _ _ _ y)
  have hb5 : 0 < targetP3d b4 x5 x6 y :=
    affine_pos' (a := a5) (b := b5) hs5 hx5 hb0 hb1 (targetP3d_affine_x5' _ _ _ _ _ y)
  have hcLy := cLy_pos'
  have hc2_nn : 0 ≤ (1 + const1 * (25 / 13 : ℝ) * (y 0 - 2)) * y 0 := by
    have hr : 0 ≤ 1 + const1 * (25 / 13 : ℝ) * (y 0 - 2) := by
      have h1 : 0 ≤ const1 * (25 / 13 : ℝ) := le_of_lt hcLy
      have h2 : 0 ≤ y 0 - 2 := by linarith
      have := mul_nonneg h1 h2
      linarith
    have hy0' : 0 ≤ y 0 := by linarith
    exact mul_nonneg hr hy0'
  exact concave_quad_pos' (a := a4) (b := b4) hs4 hx4 ha5 hb5 hc2_nn
    (targetP3d_concave_x4' _ _ _ _ _ y)

/-! ## 3. `taum` cyclic symmetry and the y5/y6 slot transports -/

/-- The cyclic `S3` symmetry `σ = (123)(456)` of `taum`: the `solY`/`lnazim`
sums reorder and the atoms (`dihY`, `ly`) are preserved by the relabeling. -/
theorem taum_sigma (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y2 y3 y1 y5 y6 y4 = taum y1 y2 y3 y4 y5 y6 := by
  unfold taum solY lnazim ly dihY
  norm_num
  ring

theorem deltaX_sigma (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x2 x3 x1 x5 x6 x4 = deltaX x1 x2 x3 x4 x5 x6 := by
  unfold deltaX; ring

theorem deltaX_sigma2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x3 x1 x2 x6 x4 x5 = deltaX x1 x2 x3 x4 x5 x6 := by
  unfold deltaX; ring

/-! ## 4. eulerAX anti-monotonicity in each long slot -/

theorem eulerAX_anti_y4 (x1 x2 x3 x5 x6 : ℝ) (hx1 : 0 ≤ x1) {u v : ℝ} (huv : u ≤ v) :
    eulerAX_t11 x1 x2 x3 v x5 x6 ≤ eulerAX_t11 x1 x2 x3 u x5 x6 := by
  unfold eulerAX_t11
  have hsplit : Real.sqrt x1 * (x2 + x3 - u) / 2 =
      Real.sqrt x1 * (x2 + x3 - v) / 2 + (v - u) * (Real.sqrt x1 / 2) := by
    field_simp
    ring
  rw [hsplit]
  have hs : 0 ≤ Real.sqrt x1 ∧ 0 ≤ Real.sqrt x2 ∧ 0 ≤ Real.sqrt x3 :=
    ⟨Real.sqrt_nonneg x1, Real.sqrt_nonneg x2, Real.sqrt_nonneg x3⟩
  nlinarith

theorem eulerAX_anti_y5 (x1 x2 x3 x4 x6 : ℝ) (hx2 : 0 ≤ x2) {u v : ℝ} (huv : u ≤ v) :
    eulerAX_t11 x1 x2 x3 x4 v x6 ≤ eulerAX_t11 x1 x2 x3 x4 u x6 := by
  unfold eulerAX_t11
  have hsplit : Real.sqrt x2 * (x1 + x3 - u) / 2 =
      Real.sqrt x2 * (x1 + x3 - v) / 2 + (v - u) * (Real.sqrt x2 / 2) := by
    field_simp
    ring
  rw [hsplit]
  have hs : 0 ≤ Real.sqrt x1 ∧ 0 ≤ Real.sqrt x2 ∧ 0 ≤ Real.sqrt x3 :=
    ⟨Real.sqrt_nonneg x1, Real.sqrt_nonneg x2, Real.sqrt_nonneg x3⟩
  nlinarith

theorem eulerAX_anti_y6 (x1 x2 x3 x4 x5 : ℝ) (hx3 : 0 ≤ x3) {u v : ℝ} (huv : u ≤ v) :
    eulerAX_t11 x1 x2 x3 x4 x5 v ≤ eulerAX_t11 x1 x2 x3 x4 x5 u := by
  unfold eulerAX_t11
  have hsplit : Real.sqrt x3 * (x1 + x2 - u) / 2 =
      Real.sqrt x3 * (x1 + x2 - v) / 2 + (v - u) * (Real.sqrt x3 / 2) := by
    field_simp
    ring
  rw [hsplit]
  have hs : 0 ≤ Real.sqrt x1 ∧ 0 ≤ Real.sqrt x2 ∧ 0 ≤ Real.sqrt x3 :=
    ⟨Real.sqrt_nonneg x1, Real.sqrt_nonneg x2, Real.sqrt_nonneg x3⟩
  nlinarith

/-! ## 5. Segment monotonicity and one-shot flattening -/

/-- `upsX (a*a) (b*b) (c*c) > 0` on the T11 box: `(a-b)^2 < c^2 < (a+b)^2`. -/
theorem upsX_pos_t11 {a b c : ℝ} (ha : 2 ≤ a) (hah : a ≤ 2.52)
    (hb : 2 ≤ b) (hbh : b ≤ 2.52) (hc : 3.01 ≤ c) (hch : c ≤ 3.915) :
    0 < upsX (a * a) (b * b) (c * c) := by
  have hk1 : (a - b) ^ 2 < c * c := by
    have h1 : (a - b) ^ 2 ≤ (2.52 - 2) ^ 2 := by
      apply sq_le_sq'
      · linarith
      · linarith
    have h2 : (2.52 - 2) ^ 2 < (3.01 : ℝ) ^ 2 := by norm_num
    have h3 : (3.01 : ℝ) ^ 2 ≤ c * c := by
      simpa [pow_two] using sq_le_sq' (a := (3.01 : ℝ)) (b := c) (by linarith) hc
    linarith
  have hk2 : c * c < (a + b) ^ 2 := by
    have h1 : (a + b) ^ 2 ≥ (4 : ℝ) ^ 2 := by
      apply sq_le_sq' <;> linarith
    have h2 : (3.915 : ℝ) ^ 2 < (4 : ℝ) ^ 2 := by norm_num
    have h3 : c * c ≤ (3.915 : ℝ) ^ 2 := by
      simpa [pow_two] using sq_le_sq' (a := c) (b := (3.915 : ℝ)) (by linarith) hch
    linarith
  have hkey : upsX (a * a) (b * b) (c * c)
      = 4 * (a * a) * (b * b) - ((a * a) + (b * b) - c * c) ^ 2 := by
    unfold upsX; ring
  have habs : ((a * a) + (b * b) - c * c) ^ 2 < (2 * a * b) ^ 2 := by
    have e1 : (2 * a * b) ^ 2 = (2 * a * b) * (2 * a * b) := by ring
    have hlo : -(2 * a * b) < (a * a) + (b * b) - c * c := by
      have hsq : (a + b) ^ 2 = a * a + 2 * a * b + b * b := by ring
      linarith
    have hhi : (a * a) + (b * b) - c * c < 2 * a * b := by
      have hsq : (a - b) ^ 2 = a * a - 2 * a * b + b * b := by ring
      linarith
    rw [show (2 * a * b) ^ 2 = (2 * a * b) * (2 * a * b) by ring]
    nlinarith [hlo, hhi, show (0 : ℝ) < 2 * a * b by nlinarith]
  rw [hkey]
  have h4 : 0 < 4 * (a * a) * (b * b) := by nlinarith
  nlinarith

theorem hasDerivAt_sq' (t : ℝ) : HasDerivAt (fun s : ℝ => s * s) (2 * t) t := by
  have h : HasDerivAt (fun s : ℝ => (1 : ℝ) * s ^ 2) ((1 : ℝ) * (↑2 * t ^ (2 - 1))) t :=
    (hasDerivAt_pow 2 t).const_mul (1 : ℝ)
  simpa [pow_one, one_mul, mul_one, pow_two] using h

/-- MonotoneOn of `taum` along slot 4 on `[a,b]` (raw `y`-values), given
positive `targetP3d` and `deltaX` certificates along the segment. -/
theorem monoSeg_y4 {y1 y2 y3 y5 y6 a b : ℝ}
    (hy1 : 2 ≤ y1) (hy1h : y1 ≤ 2.52) (hy2 : 2 ≤ y2) (hy2h : y2 ≤ 2.52)
    (hy3 : 2 ≤ y3) (hy3h : y3 ≤ 2.52)
    (hy5 : 3.01 ≤ y5) (hy5h : y5 ≤ 3.915) (hy6 : 3.01 ≤ y6) (hy6h : y6 ≤ 3.915)
    (ha : 3.01 ≤ a) (hab : a ≤ b) (hbh : b ≤ 3.915)
    (hD : ∀ t, a ≤ t → t ≤ b →
      0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (y5 * y5) (y6 * y6))
    (hP : ∀ t, a ≤ t → t ≤ b →
      0 < targetP3d (t * t) (y5 * y5) (y6 * y6) ![y1, y2, y3]) :
    MonotoneOn (fun t => taum y1 y2 y3 t y5 y6) (Set.Icc a b) := by
  have hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) :=
    upsX_pos_t11 hy1 hy1h hy2 hy2h hy6 hy6h
  have hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5) :=
    upsX_pos_t11 hy1 hy1h hy3 hy3h hy5 hy5h
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s => taumX4Atn y1 y2 y3 y5 y6 (s * s))
        ((targetP3d (t * t) (y5 * y5) (y6 * y6) ![y1, y2, y3] /
          (upsX (y2 * y2) (y3 * y3) (t * t) *
            Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (y5 * y5) (y6 * y6)))) * (2 * t)) t := by
    intro t ht
    have htlo : 3.01 ≤ t := le_trans ha ht.1
    have hthi : t ≤ 3.915 := le_trans ht.2 hbh
    have hb := hasDerivAt_taumX4Atn (by linarith) (by linarith) (by linarith)
      (hD t ht.1 ht.2) hu126 hu135
      (upsX_pos_t11 (c := t) hy2 hy2h hy3 hy3h htlo hthi)
    have hcomp : HasDerivAt (fun s : ℝ => taumX4Atn y1 y2 y3 y5 y6 (s * s))
        ((targetP3d (t * t) (y5 * y5) (y6 * y6) ![y1, y2, y3] /
          (upsX (y2 * y2) (y3 * y3) (t * t) *
            Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (y5 * y5) (y6 * y6)))) * (2 * t)) t :=
      HasDerivAt.comp t (h := fun s : ℝ => s * s) hb (hasDerivAt_sq' t)
    exact hcomp
  have heq : ∀ t ∈ Set.Icc a b,
      taumX4Atn y1 y2 y3 y5 y6 (t * t) = taum y1 y2 y3 t y5 y6 := by
    intro t ht
    exact taumX4Atn_eq_taum (by linarith) (by linarith) (by linarith)
      (hD t ht.1 ht.2)
  have hmonoG : MonotoneOn (fun s => taumX4Atn y1 y2 y3 y5 y6 (s * s)) (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · intro t ht
      exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.le⟩
      rw [(hderiv t ht').deriv]
      have hP' := hP t ht'.1 ht'.2
      have hD' := hD t ht'.1 ht'.2
      have hu234 := upsX_pos_t11 (c := t) hy2 hy2h hy3 hy3h (by linarith [ht'.1, ha]) (by linarith [ht'.2, hbh])
      have hsD := Real.sqrt_pos.mpr hD'
      have ht0 : 0 < t := by linarith [ht'.1]
      exact le_of_lt (mul_pos (div_pos hP' (mul_pos hu234 hsD)) (by linarith : (0 : ℝ) < 2 * t))
  refine hmonoG.congr ?_
  intro t ht
  exact heq t ht

/-- MonotoneOn of `taum` along slot 5 on `[a,b]` (raw `y`-values). -/
theorem monoSeg_y5 {y1 y2 y3 y4 y6 a b : ℝ}
    (hy1 : 2 ≤ y1) (hy1h : y1 ≤ 2.52) (hy2 : 2 ≤ y2) (hy2h : y2 ≤ 2.52)
    (hy3 : 2 ≤ y3) (hy3h : y3 ≤ 2.52)
    (hy4 : 3.01 ≤ y4) (hy4h : y4 ≤ 3.915) (hy6 : 3.01 ≤ y6) (hy6h : y6 ≤ 3.915)
    (ha : 3.01 ≤ a) (hab : a ≤ b) (hbh : b ≤ 3.915)
    (hD : ∀ t, a ≤ t → t ≤ b →
      0 < deltaX (y2 * y2) (y3 * y3) (y1 * y1) (t * t) (y6 * y6) (y4 * y4))
    (hP : ∀ t, a ≤ t → t ≤ b →
      0 < targetP3d (t * t) (y6 * y6) (y4 * y4) ![y2, y3, y1]) :
    MonotoneOn (fun t => taum y1 y2 y3 y4 t y6) (Set.Icc a b) := by
  have hu126 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4) :=
    upsX_pos_t11 hy2 hy2h hy3 hy3h hy4 hy4h
  have hu135 : 0 < upsX (y2 * y2) (y1 * y1) (y6 * y6) :=
    upsX_pos_t11 hy2 hy2h hy1 hy1h hy6 hy6h
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s => taumX4Atn y2 y3 y1 y6 y4 (s * s))
        ((targetP3d (t * t) (y6 * y6) (y4 * y4) ![y2, y3, y1] /
          (upsX (y3 * y3) (y1 * y1) (t * t) *
            Real.sqrt (deltaX (y2 * y2) (y3 * y3) (y1 * y1) (t * t) (y6 * y6) (y4 * y4)))) * (2 * t)) t := by
    intro t ht
    have htlo : 3.01 ≤ t := le_trans ha ht.1
    have hthi : t ≤ 3.915 := le_trans ht.2 hbh
    have ht2 : 3.01 ≤ t * t ∧ t * t ≤ 3.915 * 3.915 := by
      constructor
      · nlinarith [htlo]
      · nlinarith [hthi]
    have hb := hasDerivAt_taumX4Atn (y1 := y2) (y2 := y3) (y3 := y1) (y5 := y6) (y6 := y4)
      (by linarith) (by linarith) (by linarith)
      (hD t ht.1 ht.2) hu126 hu135
      (upsX_pos_t11 (c := t) hy3 hy3h hy1 hy1h htlo hthi)
    have hcomp : HasDerivAt (fun s : ℝ => taumX4Atn y2 y3 y1 y6 y4 (s * s))
        ((targetP3d (t * t) (y6 * y6) (y4 * y4) ![y2, y3, y1] /
          (upsX (y3 * y3) (y1 * y1) (t * t) *
            Real.sqrt (deltaX (y2 * y2) (y3 * y3) (y1 * y1) (t * t) (y6 * y6) (y4 * y4)))) * (2 * t)) t :=
      HasDerivAt.comp t (h := fun s : ℝ => s * s) hb (hasDerivAt_sq' t)
    exact hcomp
  have heq : ∀ t ∈ Set.Icc a b,
      taumX4Atn y2 y3 y1 y6 y4 (t * t) = taum y1 y2 y3 y4 t y6 := by
    intro t ht
    have htlo : 3.01 ≤ t := le_trans ha ht.1
    have hthi : t ≤ 3.915 := le_trans ht.2 hbh
    have hG := taumX4Atn_eq_taum (y1 := y2) (y2 := y3) (y3 := y1) (y5 := y6) (y6 := y4)
      (by linarith) (by linarith) (by linarith) (hD t ht.1 ht.2)
    rw [hG, taum_sigma]
  have hmonoG : MonotoneOn (fun s => taumX4Atn y2 y3 y1 y6 y4 (s * s)) (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · intro t ht
      exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.le⟩
      rw [(hderiv t ht').deriv]
      have hP' := hP t ht'.1 ht'.2
      have hD' := hD t ht'.1 ht'.2
      have hu234 := upsX_pos_t11 (c := t) hy3 hy3h hy1 hy1h (by linarith [ht'.1, ha]) (by linarith [ht'.2, hbh])
      have hsD := Real.sqrt_pos.mpr hD'
      have ht0 : 0 < t := by linarith [ht'.1]
      exact le_of_lt (mul_pos (div_pos hP' (mul_pos hu234 hsD)) (by linarith : (0 : ℝ) < 2 * t))
  refine hmonoG.congr ?_
  intro t ht
  exact heq t ht

/-- MonotoneOn of `taum` along slot 6 on `[a,b]` (raw `y`-values). -/
theorem monoSeg_y6 {y1 y2 y3 y4 y5 a b : ℝ}
    (hy1 : 2 ≤ y1) (hy1h : y1 ≤ 2.52) (hy2 : 2 ≤ y2) (hy2h : y2 ≤ 2.52)
    (hy3 : 2 ≤ y3) (hy3h : y3 ≤ 2.52)
    (hy4 : 3.01 ≤ y4) (hy4h : y4 ≤ 3.915) (hy5 : 3.01 ≤ y5) (hy5h : y5 ≤ 3.915)
    (ha : 3.01 ≤ a) (hab : a ≤ b) (hbh : b ≤ 3.915)
    (hD : ∀ t, a ≤ t → t ≤ b →
      0 < deltaX (y3 * y3) (y1 * y1) (y2 * y2) (t * t) (y4 * y4) (y5 * y5))
    (hP : ∀ t, a ≤ t → t ≤ b →
      0 < targetP3d (t * t) (y4 * y4) (y5 * y5) ![y3, y1, y2]) :
    MonotoneOn (fun t => taum y1 y2 y3 y4 y5 t) (Set.Icc a b) := by
  have hu126 : 0 < upsX (y3 * y3) (y1 * y1) (y5 * y5) :=
    upsX_pos_t11 hy3 hy3h hy1 hy1h hy5 hy5h
  have hu135 : 0 < upsX (y3 * y3) (y2 * y2) (y4 * y4) :=
    upsX_pos_t11 hy3 hy3h hy2 hy2h hy4 hy4h
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s => taumX4Atn y3 y1 y2 y4 y5 (s * s))
        ((targetP3d (t * t) (y4 * y4) (y5 * y5) ![y3, y1, y2] /
          (upsX (y1 * y1) (y2 * y2) (t * t) *
            Real.sqrt (deltaX (y3 * y3) (y1 * y1) (y2 * y2) (t * t) (y4 * y4) (y5 * y5)))) * (2 * t)) t := by
    intro t ht
    have htlo : 3.01 ≤ t := le_trans ha ht.1
    have hthi : t ≤ 3.915 := le_trans ht.2 hbh
    have ht2 : 3.01 ≤ t * t ∧ t * t ≤ 3.915 * 3.915 := by
      constructor
      · nlinarith [htlo]
      · nlinarith [hthi]
    have hb := hasDerivAt_taumX4Atn (y1 := y3) (y2 := y1) (y3 := y2) (y5 := y4) (y6 := y5)
      (by linarith) (by linarith) (by linarith)
      (hD t ht.1 ht.2) hu126 hu135
      (upsX_pos_t11 (c := t) hy1 hy1h hy2 hy2h htlo hthi)
    have hcomp : HasDerivAt (fun s : ℝ => taumX4Atn y3 y1 y2 y4 y5 (s * s))
        ((targetP3d (t * t) (y4 * y4) (y5 * y5) ![y3, y1, y2] /
          (upsX (y1 * y1) (y2 * y2) (t * t) *
            Real.sqrt (deltaX (y3 * y3) (y1 * y1) (y2 * y2) (t * t) (y4 * y4) (y5 * y5)))) * (2 * t)) t :=
      HasDerivAt.comp t (h := fun s : ℝ => s * s) hb (hasDerivAt_sq' t)
    exact hcomp
  have heq : ∀ t ∈ Set.Icc a b,
      taumX4Atn y3 y1 y2 y4 y5 (t * t) = taum y1 y2 y3 y4 y5 t := by
    intro t ht
    have htlo : 3.01 ≤ t := le_trans ha ht.1
    have hthi : t ≤ 3.915 := le_trans ht.2 hbh
    have hG := taumX4Atn_eq_taum (y1 := y3) (y2 := y1) (y3 := y2) (y5 := y4) (y6 := y5)
      (by linarith) (by linarith) (by linarith) (hD t ht.1 ht.2)
    rw [hG]
    exact (taum_sigma y3 y1 y2 t y4 y5).symm
  have hmonoG : MonotoneOn (fun s => taumX4Atn y3 y1 y2 y4 y5 (s * s)) (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · intro t ht
      exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.le⟩
      rw [(hderiv t ht').deriv]
      have hP' := hP t ht'.1 ht'.2
      have hD' := hD t ht'.1 ht'.2
      have hu234 := upsX_pos_t11 (c := t) hy1 hy1h hy2 hy2h (by linarith [ht'.1, ha]) (by linarith [ht'.2, hbh])
      have hsD := Real.sqrt_pos.mpr hD'
      have ht0 : 0 < t := by linarith [ht'.1]
      exact le_of_lt (mul_pos (div_pos hP' (mul_pos hu234 hsD)) (by linarith : (0 : ℝ) < 2 * t))
  refine hmonoG.congr ?_
  intro t ht
  exact heq t ht

/-- One-shot flattening along slot 4. -/
theorem flatten_y4 {y1 y2 y3 y4 y5 y6 a b : ℝ}
    (hy1 : 2 ≤ y1) (hy1h : y1 ≤ 2.52) (hy2 : 2 ≤ y2) (hy2h : y2 ≤ 2.52)
    (hy3 : 2 ≤ y3) (hy3h : y3 ≤ 2.52)
    (hy5 : 3.01 ≤ y5) (hy5h : y5 ≤ 3.915) (hy6 : 3.01 ≤ y6) (hy6h : y6 ≤ 3.915)
    (ha : 3.01 ≤ a) (hab : a ≤ b) (hbh : b ≤ 3.915)
    (hD : ∀ t, a ≤ t → t ≤ b →
      0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (y5 * y5) (y6 * y6))
    (hP : ∀ t, a ≤ t → t ≤ b →
      0 < targetP3d (t * t) (y5 * y5) (y6 * y6) ![y1, y2, y3]) :
    taum y1 y2 y3 a y5 y6 ≤ taum y1 y2 y3 b y5 y6 :=
  monoSeg_y4 hy1 hy1h hy2 hy2h hy3 hy3h hy5 hy5h hy6 hy6h ha hab hbh hD hP
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- One-shot flattening along slot 5. -/
theorem flatten_y5 {y1 y2 y3 y4 y5 y6 a b : ℝ}
    (hy1 : 2 ≤ y1) (hy1h : y1 ≤ 2.52) (hy2 : 2 ≤ y2) (hy2h : y2 ≤ 2.52)
    (hy3 : 2 ≤ y3) (hy3h : y3 ≤ 2.52)
    (hy4 : 3.01 ≤ y4) (hy4h : y4 ≤ 3.915) (hy6 : 3.01 ≤ y6) (hy6h : y6 ≤ 3.915)
    (ha : 3.01 ≤ a) (hab : a ≤ b) (hbh : b ≤ 3.915)
    (hD : ∀ t, a ≤ t → t ≤ b →
      0 < deltaX (y2 * y2) (y3 * y3) (y1 * y1) (t * t) (y6 * y6) (y4 * y4))
    (hP : ∀ t, a ≤ t → t ≤ b →
      0 < targetP3d (t * t) (y6 * y6) (y4 * y4) ![y2, y3, y1]) :
    taum y1 y2 y3 y4 a y6 ≤ taum y1 y2 y3 y4 b y6 :=
  monoSeg_y5 hy1 hy1h hy2 hy2h hy3 hy3h hy4 hy4h hy6 hy6h ha hab hbh hD hP
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- One-shot flattening along slot 6. -/
theorem flatten_y6 {y1 y2 y3 y4 y5 y6 a b : ℝ}
    (hy1 : 2 ≤ y1) (hy1h : y1 ≤ 2.52) (hy2 : 2 ≤ y2) (hy2h : y2 ≤ 2.52)
    (hy3 : 2 ≤ y3) (hy3h : y3 ≤ 2.52)
    (hy4 : 3.01 ≤ y4) (hy4h : y4 ≤ 3.915) (hy5 : 3.01 ≤ y5) (hy5h : y5 ≤ 3.915)
    (ha : 3.01 ≤ a) (hab : a ≤ b) (hbh : b ≤ 3.915)
    (hD : ∀ t, a ≤ t → t ≤ b →
      0 < deltaX (y3 * y3) (y1 * y1) (y2 * y2) (t * t) (y4 * y4) (y5 * y5))
    (hP : ∀ t, a ≤ t → t ≤ b →
      0 < targetP3d (t * t) (y4 * y4) (y5 * y5) ![y3, y1, y2]) :
    taum y1 y2 y3 y4 y5 a ≤ taum y1 y2 y3 y4 y5 b :=
  monoSeg_y6 hy1 hy1h hy2 hy2h hy3 hy3h hy4 hy4h hy5 hy5h ha hab hbh hD hP
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

#print axioms taum_sigma
#print axioms taumX4Atn_eq_taum
#print axioms monoSeg_y4
#print axioms flatten_y6

end Has1Family
end NLI6
end Kepler.Text.TaylorSecond
