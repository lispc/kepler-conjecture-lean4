/-
Kepler.Text.TaylorSecond.NLI6.Taum350B.Base — lane `lp350-routeB-w1` (2026-12-10).

Shared definitions and algebraic bridges for Route B proof of LP #111 (`3508342905`):
1. `targetFun4D`, `deltaPinX`, `deltaPinY`, `wingDom`.
2. `P_anti_y4` : `deltaPinY` is antitone in `y4` on `[3.01, 3.36]` for `y2, y3 ∈ [2, 2.52]`.
3. `upsX_pos_heron`, `upsX_pos_box_336`, `upsX_44_xrr`, `upsX_44_xrr_pos`.
4. `dy1Target` and `slotDerivY1_eq_dy1Target` : exact algebraic bridge from
   `TaumSlotKitDirty.slotDerivY1` to the semi-factored 1-sqrt 1-atan DAG target.

Trust: standard three only; zero new axioms.
-/
import Kepler.Text.SphereKit
import Kepler.Nli.Kc.Kit.TaumSlotKitDirty

namespace Kepler.Text.TaylorSecond.NLI6.Taum350B

open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Text.TaylorSecond.NLI6.T11Pilot (atn2_eq_arctan)

set_option autoImplicit false

/-- The 4D x-space certificate target (`taum + 0.7573*dihY - 1.503`). -/
noncomputable def targetFun4D (x : Fin 6 → ℝ) : ℝ :=
  Kepler.Nli.Kc.taumComboTarget (7573 / 10000 : ℝ) (-1503 / 1000 : ℝ) (0 / 1 : ℝ) x

/-- The pinned-delta polynomial in x-space (`deltaX (3969/625) x1 x2 x3 4 4`). -/
noncomputable def deltaPinX (x : Fin 6 → ℝ) : ℝ :=
  deltaX ((3969 : ℝ) / 625) (x 1) (x 2) (x 3) 4 4

/-- The pinned-delta polynomial in y-space (`deltaX (3969/625) (y2^2) (y3^2) (y4^2) 4 4`). -/
noncomputable def deltaPinY (y : Fin 6 → ℝ) : ℝ :=
  deltaX ((3969 : ℝ) / 625) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) 4 4

/-- The Z2 wing fundamental domain `x 1 ≤ x 2` (same in y-space and x-space for positive coords). -/
def wingDom (x : Fin 6 → ℝ) : Prop := x 1 ≤ x 2

/-! ## 1. Antitonicity of `P(y2, y3, y4)` in `y4` on `[3.01, 3.36]` -/

/-- `P(y2, y3, y4) = deltaX (3969/625) (y2^2) (y3^2) (y4^2) 4 4` is decreasing in `y4`
for `y2, y3 ∈ [2, 63/25]` and `301/100 ≤ t ≤ y4 ≤ 84/25`. -/
theorem P_anti_y4 {y2 y3 t y4 : ℝ}
    (h2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ 63 / 25)
    (ht : (301 : ℝ) / 100 ≤ t)
    (hty : t ≤ y4)
    (_hy4 : y4 ≤ 84 / 25) :
    deltaX ((3969 : ℝ) / 625) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 ≤
      deltaX ((3969 : ℝ) / 625) (y2 * y2) (y3 * y3) (t * t) 4 4 := by
  set b : ℝ := y2 * y2
  set c : ℝ := y3 * y3
  set d1 : ℝ := t * t
  set d2 : ℝ := y4 * y4
  have hb : (4 : ℝ) ≤ b ∧ b ≤ 3969 / 625 := ⟨by nlinarith [h2.1], by nlinarith [h2.1, h2.2]⟩
  have hc : (4 : ℝ) ≤ c ∧ c ≤ 3969 / 625 := ⟨by nlinarith [h3.1], by nlinarith [h3.1, h3.2]⟩
  have hd1 : (90601 : ℝ) / 10000 ≤ d1 := by nlinarith
  have hdd : d1 ≤ d2 := by nlinarith
  have hdiff : deltaX ((3969 : ℝ) / 625) b c d1 4 4 - deltaX ((3969 : ℝ) / 625) b c d2 4 4
      = (d2 - d1) * ((3969 : ℝ) / 625 * (d1 + d2 - 1031 / 625 - b - c) - 4 * b - 4 * c + b * c + 16) := by
    unfold deltaX
    ring
  have hM : (0 : ℝ) ≤ (3969 : ℝ) / 625 * (d1 + d2 - 1031 / 625 - b - c) - 4 * b - 4 * c + b * c + 16 := by
    have hbc : (0 : ℝ) ≤ (3969 / 625 - b) * (3969 / 625 - c) :=
      mul_nonneg (by linarith [hb.2]) (by linarith [hc.2])
    nlinarith [hb.1, hb.2, hc.1, hc.2, hd1, hdd, hbc]
  have hprod : (0 : ℝ) ≤ (d2 - d1) * ((3969 : ℝ) / 625 * (d1 + d2 - 1031 / 625 - b - c) - 4 * b - 4 * c + b * c + 16) :=
    mul_nonneg (by linarith) hM
  linarith

/-! ## 2. `upsX` positivity via Heron factorization & `upsX 4 4 (xrr ...)` -/

theorem upsX_heron (a b c : ℝ) :
    upsX (a * a) (b * b) (c * c) = (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by
  unfold upsX
  ring

/-- `upsX (a*a) (b*b) (c*c) > 0` for `a, b ∈ [2, 63/25]` and `c ∈ [2, 84/25]`. -/
theorem upsX_pos_box_336 {a b c : ℝ}
    (ha : (2 : ℝ) ≤ a ∧ a ≤ 63 / 25)
    (hb : (2 : ℝ) ≤ b ∧ b ≤ 63 / 25)
    (hc : (2 : ℝ) ≤ c ∧ c ≤ 84 / 25) :
    0 < upsX (a * a) (b * b) (c * c) := by
  rw [upsX_heron]
  have h1 : 0 < a + b + c := by linarith [ha.1, hb.1, hc.1]
  have h2 : 0 < a + b - c := by linarith [ha.1, hb.1, hc.2]
  have h3 : 0 < a - b + c := by linarith [ha.1, hb.2, hc.1]
  have h4 : 0 < -a + b + c := by linarith [ha.2, hb.1, hc.1]
  positivity

theorem upsX_44_xrr {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    upsX 4 4 (xrr a b c) = 16 * upsX (a * a) (b * b) (c * c) / (a * b) ^ 2 := by
  unfold upsX xrr
  field_simp
  ring

theorem upsX_44_xrr_pos {a b c : ℝ}
    (ha : (2 : ℝ) ≤ a ∧ a ≤ 63 / 25)
    (hb : (2 : ℝ) ≤ b ∧ b ≤ 63 / 25)
    (hc : (2 : ℝ) ≤ c ∧ c ≤ 84 / 25) :
    0 < upsX 4 4 (xrr a b c) := by
  have ha0 : a ≠ 0 := by linarith [ha.1]
  have hb0 : b ≠ 0 := by linarith [hb.1]
  rw [upsX_44_xrr ha0 hb0]
  have hu := upsX_pos_box_336 ha hb hc
  positivity

/-! ## 3. Semi-factored `dy1Target` and algebraic bridge from `slotDerivY1` -/

/-- `P = y1 * y2 * y3`. -/
noncomputable def dyP (y : Fin 6 → ℝ) : ℝ := y 0 * y 1 * y 2
/-- `Z4 = 4 * y1 * (y4^2 - (y2 - y3)^2)`. -/
noncomputable def dyZ4 (y : Fin 6 → ℝ) : ℝ :=
  4 * y 0 * (y 3 * y 3 - (y 1 - y 2) * (y 1 - y 2))
/-- `Z5 = 4 * y2 * (y5^2 - (y1 - y3)^2)`. -/
noncomputable def dyZ5 (y : Fin 6 → ℝ) : ℝ :=
  4 * y 1 * (y 4 * y 4 - (y 0 - y 2) * (y 0 - y 2))
/-- `Z6 = 4 * y3 * (y6^2 - (y1 - y2)^2)`. -/
noncomputable def dyZ6 (y : Fin 6 → ℝ) : ℝ :=
  4 * y 2 * (y 5 * y 5 - (y 0 - y 1) * (y 0 - y 1))

/-- Cleared-denominator `N5 = (y1*y2*y3)^2 * num1(rho y2, rho y3, rho y1 + a, v, w, u) / 4`. -/
noncomputable def dyN5 (y : Fin 6 → ℝ) : ℝ :=
  let e1 := rho (y 0) + (7573 : ℝ) / 10000
  let e2 := rho (y 1)
  let e3 := rho (y 2)
  let P := dyP y
  let Z4 := dyZ4 y
  let Z5 := dyZ5 y
  let Z6 := dyZ6 y
  Z5 * (16 * P * e2 + (Z6 - 8 * P) * e3 + (Z4 - 8 * P) * e1)
    - (e2 * (Z5 * Z5) + 8 * P * (Z6 - Z4) * (e3 - e1))

/-- Cleared-denominator `N6 = (y1*y2*y3)^2 * num1(rho y3, rho y1 + a, rho y2, w, u, v) / 4`. -/
noncomputable def dyN6 (y : Fin 6 → ℝ) : ℝ :=
  let e1 := rho (y 0) + (7573 : ℝ) / 10000
  let e2 := rho (y 1)
  let e3 := rho (y 2)
  let P := dyP y
  let Z4 := dyZ4 y
  let Z5 := dyZ5 y
  let Z6 := dyZ6 y
  Z6 * (16 * P * e3 + (Z4 - 8 * P) * e1 + (Z5 - 8 * P) * e2)
    - (e3 * (Z6 * Z6) + 8 * P * (Z4 - Z5) * (e1 - e2))

/-- Semi-factored `y1`-derivative target in y-space (1 sqrt, 1 atan). -/
noncomputable def dy1Target (y : Fin 6 → ℝ) : ℝ :=
  let x1 := y 0 * y 0
  let x2 := y 1 * y 1
  let x3 := y 2 * y 2
  let x4 := y 3 * y 3
  let x5 := y 4 * y 4
  let x6 := y 5 * y 5
  let sD := Real.sqrt (deltaX x1 x2 x3 x4 x5 x6)
  let dih1 := Real.pi / 2 + Real.arctan (-(deltaX4 x1 x2 x3 x4 x5 x6) * ((y 0 * 2 * sD)⁻¹))
  let u5 := upsX x1 x3 x5
  let u6 := upsX x1 x2 x6
  (25 / 13 : ℝ) * const1 * dih1
    - ((16 * y 0 * sD)⁻¹) *
      (dyN5 y * (x1 - x3 + x5) * (y 1 * u5)⁻¹ + dyN6 y * (x1 - x2 + x6) * (y 2 * u6)⁻¹)

private theorem delta16_add_d4_sq (u v w : ℝ) :
    4 * 4 * deltaX 4 4 4 u v w + deltaX4 4 4 4 u v w ^ 2 = upsX 4 4 v * upsX 4 4 w := by
  unfold deltaX deltaX4 upsX
  ring

set_option maxHeartbeats 1200000 in
private theorem dxG_sum_eq_num1 (u v w vp wp e1 e2 e3 : ℝ)
    (hu : upsX 4 4 u ≠ 0) (hv : upsX 4 4 v ≠ 0) (hw : upsX 4 4 w ≠ 0) :
    e1 * ((2 * 4 * deltaX4 4 4 4 u v w * dP2' u v w vp wp
        - 4 * 4 * deltaX 4 4 4 u v w * dQ56' u v w vp wp) / (upsX 4 4 v * upsX 4 4 w))
    + e2 * ((2 * 4 * deltaX4 4 4 4 v w u * dP2' u v w vp wp
        - 4 * 4 * deltaX 4 4 4 u v w * dQ45' u v w vp wp) / (upsX 4 4 w * upsX 4 4 u))
    + e3 * ((2 * 4 * deltaX4 4 4 4 w u v * dP2' u w v wp vp
        - 4 * 4 * deltaX 4 4 4 u v w * dQ46' u w v wp vp) / (upsX 4 4 u * upsX 4 4 v))
    = 2 * num1 e2 e3 e1 v w u * vp / upsX 4 4 v
      + 2 * num1 e3 e1 e2 w u v * wp / upsX 4 4 w := by
  field_simp [hu, hv, hw]
  unfold deltaX deltaX4 upsX dP2' dQ56' dQ45' dQ46' num1
  ring

private theorem dyN5_eq_num1 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1 : y1 ≠ 0) (h2 : y2 ≠ 0) (h3 : y3 ≠ 0) :
    dyN5 ![y1, y2, y3, y4, y5, y6] =
      (y1 * y2 * y3) ^ 2 *
        num1 (rho y2) (rho y3) (rho y1 + (7573 : ℝ) / 10000)
          (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4) / 4 := by
  unfold dyN5 dyP dyZ4 dyZ5 dyZ6 num1 xrr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

private theorem dyN6_eq_num1 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1 : y1 ≠ 0) (h2 : y2 ≠ 0) (h3 : y3 ≠ 0) :
    dyN6 ![y1, y2, y3, y4, y5, y6] =
      (y1 * y2 * y3) ^ 2 *
        num1 (rho y3) (rho y1 + (7573 : ℝ) / 10000) (rho y2)
          (xrr y1 y2 y6) (xrr y2 y3 y4) (xrr y1 y3 y5) / 4 := by
  unfold dyN6 dyP dyZ4 dyZ5 dyZ6 num1 xrr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

set_option maxHeartbeats 2400000 in
/-- Exact algebraic identity: `slotDerivY1 (7573/10000) y1..y6 = dy1Target ![y1..y6]`. -/
theorem slotDerivY1_eq_dy1Target (y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu4 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hu5 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hu6 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6)) :
    slotDerivY1 ((7573 : ℝ) / 10000) y1 y2 y3 y4 y5 y6 =
      dy1Target ![y1, y2, y3, y4, y5, y6] := by
  have hy1' : y1 ≠ 0 := ne_of_gt hy1
  have hy2' : y2 ≠ 0 := ne_of_gt hy2
  have hy3' : y3 ≠ 0 := ne_of_gt hy3
  set u := xrr y2 y3 y4
  set v := xrr y1 y3 y5
  set w := xrr y1 y2 y6
  set vp := dxrrFst y1 y3 y5
  set wp := dxrrFst y1 y2 y6
  set e1 := rho y1 + (7573 : ℝ) / 10000
  set e2 := rho y2
  set e3 := rho y3
  have hcyc2 : deltaX 4 4 4 v w u = deltaX 4 4 4 u v w := by unfold deltaX; ring
  have hcyc3 : deltaX 4 4 4 w u v = deltaX 4 4 4 u v w := by unfold deltaX; ring
  have hD : deltaX 4 4 4 u v w = 64 * deltaY y1 y2 y3 y4 y5 y6 / (y1 * y2 * y3) ^ 2 :=
    delta_x_xrr_p22 y1 y2 y3 y4 y5 y6 hy1' hy2' hy3'
  have hsqrt16 : Real.sqrt (4 * 4 * deltaX 4 4 4 u v w)
      = 32 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) / (y1 * y2 * y3) := by
    rw [hD]
    have hsq : 4 * 4 * (64 * deltaY y1 y2 y3 y4 y5 y6 / (y1 * y2 * y3) ^ 2)
        = (32 / (y1 * y2 * y3)) ^ 2 * deltaY y1 y2 y3 y4 y5 y6 := by
      field_simp; ring
    rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring
  have hsdPos : 0 < Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := Real.sqrt_pos.mpr hd
  have hsqrt16Pos : 0 < Real.sqrt (4 * 4 * deltaX 4 4 4 u v w) := by
    rw [hsqrt16]; positivity
  have huU : upsX 4 4 u ≠ 0 := by
    rw [upsX_44_xrr hy2' hy3']; positivity
  have huV : upsX 4 4 v ≠ 0 := by
    rw [upsX_44_xrr hy1' hy3']; positivity
  have huW : upsX 4 4 w ≠ 0 := by
    rw [upsX_44_xrr hy1' hy2']; positivity
  -- Step 1: dihXf 4 4 4 u v w = dih1 (atan form)
  have hdih : dihXf 4 4 4 u v w =
      Real.pi / 2 + Real.arctan
        (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
          ((y1 * 2 * Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)))⁻¹)) := by
    rw [← dihY_xrr_444 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hd]
    unfold dihY dihXf
    have h4sq : Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
        = y1 * 2 * Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) := by
      have heq : 4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
          = (y1 * 2) ^ 2 * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by ring
      rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hposA : 0 < y1 * 2 * Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) := by
      have : deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) = deltaY y1 y2 y3 y4 y5 y6 := rfl
      rw [this]; positivity
    rw [h4sq, atn2_eq_arctan hposA]
    simp only [div_eq_mul_inv]
  -- Step 2: simplify the 3 dxG terms
  have h14 : 4 * 4 * deltaX 4 4 4 u v w + deltaX4 4 4 4 u v w ^ 2 = upsX 4 4 v * upsX 4 4 w :=
    delta16_add_d4_sq u v w
  have h24 : 4 * 4 * deltaX 4 4 4 v w u + deltaX4 4 4 4 v w u ^ 2 = upsX 4 4 w * upsX 4 4 u :=
    delta16_add_d4_sq v w u
  have h34 : 4 * 4 * deltaX 4 4 4 w u v + deltaX4 4 4 4 w u v ^ 2 = upsX 4 4 u * upsX 4 4 v :=
    delta16_add_d4_sq w u v
  have hdxSum :
      e1 * dxG (deltaX 4 4 4 u v w) (deltaX4 4 4 4 u v w) (dP2' u v w vp wp) (dQ56' u v w vp wp)
      + e2 * dxG (deltaX 4 4 4 v w u) (deltaX4 4 4 4 v w u) (dP2' u v w vp wp) (dQ45' u v w vp wp)
      + e3 * dxG (deltaX 4 4 4 w u v) (deltaX4 4 4 4 w u v) (dP2' u w v wp vp) (dQ46' u w v wp vp)
      = (2 * num1 e2 e3 e1 v w u * vp / upsX 4 4 v
          + 2 * num1 e3 e1 e2 w u v * wp / upsX 4 4 w)
        / Real.sqrt (4 * 4 * deltaX 4 4 4 u v w) := by
    unfold dxG
    rw [h14, h24, h34, hcyc2, hcyc3]
    have hfac := dxG_sum_eq_num1 u v w vp wp e1 e2 e3 huU huV huW
    rw [← hfac]
    have hS : Real.sqrt (4 * 4 * deltaX 4 4 4 u v w) ≠ 0 := ne_of_gt hsqrt16Pos
    field_simp
  -- Step 3: substitute N5, N6, upsX_44_xrr, dxrrFst, hsqrt16
  unfold slotDerivY1 dy1Target
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  change (25 / 13) * const1 * dihXf 4 4 4 u v w
      + e1 * dxG (deltaX 4 4 4 u v w) (deltaX4 4 4 4 u v w) (dP2' u v w vp wp) (dQ56' u v w vp wp)
      + e2 * dxG (deltaX 4 4 4 v w u) (deltaX4 4 4 4 v w u) (dP2' u v w vp wp) (dQ45' u v w vp wp)
      + e3 * dxG (deltaX 4 4 4 w u v) (deltaX4 4 4 4 w u v) (dP2' u w v wp vp) (dQ46' u w v wp vp) = _
  rw [show (25 / 13) * const1 * dihXf 4 4 4 u v w
      + e1 * dxG (deltaX 4 4 4 u v w) (deltaX4 4 4 4 u v w) (dP2' u v w vp wp) (dQ56' u v w vp wp)
      + e2 * dxG (deltaX 4 4 4 v w u) (deltaX4 4 4 4 v w u) (dP2' u v w vp wp) (dQ45' u v w vp wp)
      + e3 * dxG (deltaX 4 4 4 w u v) (deltaX4 4 4 4 w u v) (dP2' u w v wp vp) (dQ46' u w v wp vp)
    = (25 / 13) * const1 * dihXf 4 4 4 u v w
      + (e1 * dxG (deltaX 4 4 4 u v w) (deltaX4 4 4 4 u v w) (dP2' u v w vp wp) (dQ56' u v w vp wp)
        + e2 * dxG (deltaX 4 4 4 v w u) (deltaX4 4 4 4 v w u) (dP2' u v w vp wp) (dQ45' u v w vp wp)
        + e3 * dxG (deltaX 4 4 4 w u v) (deltaX4 4 4 4 w u v) (dP2' u w v wp vp) (dQ46' u w v wp vp)) by ring]
  rw [hdxSum, hdih, hsqrt16]
  have hN5 := dyN5_eq_num1 y1 y2 y3 y4 y5 y6 hy1' hy2' hy3'
  have hN6 := dyN6_eq_num1 y1 y2 y3 y4 y5 y6 hy1' hy2' hy3'
  have hVeq : upsX 4 4 v = 16 * upsX (y1 * y1) (y3 * y3) (y5 * y5) / (y1 * y3) ^ 2 :=
    upsX_44_xrr hy1' hy3'
  have hWeq : upsX 4 4 w = 16 * upsX (y1 * y1) (y2 * y2) (y6 * y6) / (y1 * y2) ^ 2 :=
    upsX_44_xrr hy1' hy2'
  have hvp : vp = 4 * (y3 * y3 - y1 * y1 - y5 * y5) / (y1 * y1 * y3) := rfl
  have hwp : wp = 4 * (y2 * y2 - y1 * y1 - y6 * y6) / (y1 * y1 * y2) := rfl
  have hsdY : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)
      = Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) := rfl
  rw [hN5, hN6, hVeq, hWeq, hvp, hwp, hsdY]
  have hu5' : upsX (y1 * y1) (y3 * y3) (y5 * y5) ≠ 0 := ne_of_gt hu5
  have hu6' : upsX (y1 * y1) (y2 * y2) (y6 * y6) ≠ 0 := ne_of_gt hu6
  have hsd' : Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) ≠ 0 :=
    ne_of_gt hsdPos
  have he1' : e1 = rho y1 + (7573 : ℝ) / 10000 := rfl
  have he2' : e2 = rho y2 := rfl
  have he3' : e3 = rho y3 := rfl
  have hu' : u = xrr y2 y3 y4 := rfl
  have hv' : v = xrr y1 y3 y5 := rfl
  have hw' : w = xrr y1 y2 y6 := rfl
  rw [he1', he2', he3', hu', hv', hw']
  field_simp [hy1', hy2', hy3', hu5', hu6', hsd']
  ring

#print axioms P_anti_y4
#print axioms upsX_pos_box_336
#print axioms upsX_44_xrr_pos
#print axioms slotDerivY1_eq_dy1Target

end Kepler.Text.TaylorSecond.NLI6.Taum350B
