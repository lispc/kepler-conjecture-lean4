/-
Kepler.Nli.Tier1Diet.W64b5b.W4bClose — Drop-in Closers for ALL 5 Wave W4b Whales (Box B T11Pilot).

Replaces 1.93 GiB / 176k LOC / 90 files with 8 compact pure-kernel shards (~8 MiB):
  - `nliT11_2320951108 : mainEstimate_2320951108`
  - `nliT11_7903347843 : mainEstimate_7903347843`
  - `nliT11_7997589055 : mainEstimate_7997589055`
  - `nliT11_2565248885 : mainEstimate_2565248885`
  - `nliT11_1008824382 : mainEstimate_1008824382`

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), ZERO `sorryAx`/`native_decide`.
-/
import Kepler.Text.LocalAuto1
import Kepler.Nli.Slim.DeltaXCorners
import Kepler.Nli.Tier1Diet.W64b5b.LpExtSound
import Kepler.Nli.Tier1Diet.W64b5b.Shards.W4b_2320951108
import Kepler.Nli.Tier1Diet.W64b5b.Shards.W4b_7903347843
import Kepler.Nli.Tier1Diet.W64b5b.Shards.W4b_7997589055
import Kepler.Nli.Tier1Diet.W64b5b.Shards.W4b_2565248885
import Kepler.Nli.Tier1Diet.W64b5b.Shards.W4b_1008824382

namespace Kepler.Nli.Tier1Diet.W64b5b

open OxI
open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Slim.DeltaXCorners (allCornersDeltaXZ deltaX_pos_of_allCornersDeltaXZ)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ vec6 deltaXY)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Tier1Diet.W64b5b.Shards

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 2000000

/-! ## 1. Exact Algebraic Identities for `mud222Val`, `flatTerm2Val`, `delta126/135` -/

private theorem yOfX_mud126_eq {y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) :
    yOfX (mud126xV1_t11 2 2 2) y1 y2 y3 y4 y5 y6 = mud222Val 0 1 5 (vec6 y1 y2 y3 y4 y5 y6) := by
  unfold yOfX mud126xV1_t11 muY_t11 delta126x_t11 mud222Val vec6
  rw [Real.sqrt_mul_self hy1, Real.sqrt_mul_self hy2]
  have hd : deltaX (y1 * y1) (y2 * y2) (2 * 2) (2 * 2) (2 * 2) (y6 * y6) =
      deltaX 4 (y1 * y1) (y2 * y2) (y6 * y6) 4 4 := by unfold deltaX; ring
  rw [hd]; congr 1; norm_num; ring

private theorem yOfX_mud135_eq {y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 0 ≤ y1) (hy3 : 0 ≤ y3) :
    yOfX (mud135xV1_t11 2 2 2) y1 y2 y3 y4 y5 y6 = mud222Val 0 2 4 (vec6 y1 y2 y3 y4 y5 y6) := by
  unfold yOfX mud135xV1_t11 muY_t11 delta135x_t11 mud222Val vec6
  rw [Real.sqrt_mul_self hy1, Real.sqrt_mul_self hy3]
  have hd : deltaX (y1 * y1) (2 * 2) (y3 * y3) (2 * 2) (y5 * y5) (2 * 2) =
      deltaX 4 (y1 * y1) (y3 * y3) (y5 * y5) 4 4 := by unfold deltaX; ring
  rw [hd]; congr 1; norm_num; ring

private theorem edge2FlatDX1_eq_closed (d ya yb yc : ℝ) (hyc : 0 < yc) :
    edge2FlatDX1_t11 d (ya * ya) (yb * yb) (yc * yc) 4 4 =
      (ya * ya + yb * yb - yc * yc + 8) * (1 / 2) +
        Real.sqrt ((16 - yc * yc) * upsX (ya * ya) (yb * yb) (yc * yc) - 4 * d) * (2 * yc)⁻¹ := by
  unfold edge2FlatDX1_t11 abcOfQuadratic_t11 quadraticRootPlus
  dsimp only
  set xa := ya * ya; set xb := yb * yb; set xc := yc * yc
  have ha : ((d - deltaX 1 xa xb xc 4 4) + (d - deltaX (-1) xa xb xc 4 4)) / 2 - (d - deltaX 0 xa xb xc 4 4) = xc := by
    unfold deltaX; ring
  have hb : ((d - deltaX 1 xa xb xc 4 4) - (d - deltaX (-1) xa xb xc 4 4)) / 2 = -xc * (xa + xb - xc + 8) := by
    unfold deltaX; ring
  have hdisc : (-xc * (xa + xb - xc + 8)) ^ 2 - 4 * xc * (d - deltaX 0 xa xb xc 4 4) =
      (yc * yc) * ((16 - xc) * upsX xa xb xc - 4 * d) := by
    unfold deltaX upsX; simp only [xc]; ring
  rw [ha, hb, hdisc, Real.sqrt_mul (mul_self_nonneg yc), Real.sqrt_mul_self hyc.le]
  have hyc0 : yc ≠ 0 := ne_of_gt hyc
  simp only [xc]; field_simp [hyc0]

private theorem yOfX_flatTerm2_126_eq (d : ℝ) {y1 y2 y3 y4 y5 y6 : ℝ} (hy6 : 0 < y6) :
    yOfX (flatTerm2_126x_t11 d 4 4) y1 y2 y3 y4 y5 y6 = flatTerm2Val d 0 1 5 (vec6 y1 y2 y3 y4 y5 y6) := by
  unfold yOfX flatTerm2_126x_t11 flatTermX_t11 flatTerm_t11 flatTerm2Val vec6
  rw [edge2FlatDX1_eq_closed d y1 y2 y6 hy6]
  unfold h0; norm_num; ring

private theorem yOfX_flatTerm2_135_eq (d : ℝ) {y1 y2 y3 y4 y5 y6 : ℝ} (hy5 : 0 < y5) :
    yOfX (flatTerm2_135x_t11 d 4 4) y1 y2 y3 y4 y5 y6 = flatTerm2Val d 0 2 4 (vec6 y1 y2 y3 y4 y5 y6) := by
  unfold yOfX flatTerm2_135x_t11 flatTermX_t11 flatTerm_t11 flatTerm2Val vec6
  rw [edge2FlatDX1_eq_closed d y1 y3 y5 hy5]
  unfold h0; norm_num; ring

private theorem yOfX_delta126_eq (y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX (delta126x_t11 (4 * h0 * h0) 4 4) y1 y2 y3 y4 y5 y6 =
      deltaX (3969 / 625) (y1 * y1) (y2 * y2) (y6 * y6) 4 4 := by
  unfold yOfX delta126x_t11 h0 deltaX; norm_num; ring

private theorem yOfX_delta135_eq (y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX (delta135x_t11 (4 * h0 * h0) 4 4) y1 y2 y3 y4 y5 y6 =
      deltaX (3969 / 625) (y1 * y1) (y3 * y3) (y5 * y5) 4 4 := by
  unfold yOfX delta135x_t11 h0 deltaX; norm_num; ring

/-! ## 2. Analytic Properties on `BOX_B` (`y1,y2,y3 ∈ [2, 2.52], y4 = 2, y5,y6 ∈ [3.01, 3.237]`) -/

private noncomputable def boxB : CBox6 := box_W4b_7997589055_main

private theorem mem_boxB_coords {x : Fin 6 → ℝ} (hx : (tBox boxB).mem x) :
    (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
    (x 3 = 2) ∧ (301 / 100 ≤ x 4 ∧ x 4 ≤ 3237 / 1000) ∧ (301 / 100 ≤ x 5 ∧ x 5 ≤ 3237 / 1000) := by
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4; have h5 := hx 5
  dsimp [boxB, box_W4b_7997589055_main, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ,
    Kepler.OxIslandBridge.tQR] at h0 h1 h2 h3 h4 h5
  norm_num at h0 h1 h2 h3 h4 h5
  exact ⟨h0, h1, h2, by linarith, h4, h5⟩

private theorem boxB_coord_pos {x : Fin 6 → ℝ} (hx : (tBox boxB).mem x) (i : Fin 6) : 0 < x i := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := mem_boxB_coords hx
  match i with | 0 => linarith | 1 => linarith | 2 => linarith | 3 => linarith | 4 => linarith | 5 => linarith

private theorem boxB_delta_pos {x : Fin 6 → ℝ} (hx : (tBox boxB).mem x) : 0 < deltaXY x := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := mem_boxB_coords hx
  have hsq : ∀ {a b t : ℝ}, 0 ≤ a → a ≤ t → t ≤ b → a * a ≤ t * t ∧ t * t ≤ b * b :=
    fun ha h1 h2 => ⟨by nlinarith, by nlinarith⟩
  have hx0 := hsq (by norm_num) h0.1 h0.2
  have hx1 := hsq (by norm_num) h1.1 h1.2
  have hx2 := hsq (by norm_num) h2.1 h2.2
  have hx4 := hsq (by norm_num) h4.1 h4.2
  have hx5 := hsq (by norm_num) h5.1 h5.2
  have hcert : allCornersDeltaXZ 40000 63504 40000 63504 40000 63504 40000 40000 90601 104782 90601 104782 = true := by
    decide +kernel
  unfold deltaXY
  exact deltaX_pos_of_allCornersDeltaXZ 10000 40000 63504 40000 63504 40000 63504 40000 40000 90601 104782 90601 104782
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcert
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by rw [h3]; norm_num, by rw [h3]; norm_num⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩

private theorem upsX_sq_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : c < a + b) (h2 : b < a + c) (h3 : a < b + c) :
    0 < upsX (a * a) (b * b) (c * c) := by
  have heq : upsX (a * a) (b * b) (c * c) = (a + b + c) * (a + b - c) * (a + c - b) * (b + c - a) := by
    unfold upsX; ring
  rw [heq]; positivity

private theorem boxB_ups1 {x : Fin 6 → ℝ} (hx : (tBox boxB).mem x) :
    0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) := by
  obtain ⟨h0, h1, _, _, _, h5⟩ := mem_boxB_coords hx
  exact upsX_sq_pos (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

private theorem boxB_ups2 {x : Fin 6 → ℝ} (hx : (tBox boxB).mem x) :
    0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) := by
  obtain ⟨_, h1, h2, h3, _, _⟩ := mem_boxB_coords hx
  exact upsX_sq_pos (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

private theorem boxB_ups3 {x : Fin 6 → ℝ} (hx : (tBox boxB).mem x) :
    0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) := by
  obtain ⟨h0, _, h2, _, h4, _⟩ := mem_boxB_coords hx
  exact upsX_sq_pos (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

private theorem boxB_hea {x : Fin 6 → ℝ} (hx : (tBox boxB).mem x) :
    0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := mem_boxB_coords hx
  unfold twoEulerAY
  have ht1 : 4 ≤ x 1 * x 1 + x 2 * x 2 - x 3 * x 3 := by rw [h3]; nlinarith
  have ht2 : -5 / 2 ≤ x 0 * x 0 + x 2 * x 2 - x 4 * x 4 := by nlinarith
  have ht3 : -5 / 2 ≤ x 0 * x 0 + x 1 * x 1 - x 5 * x 5 := by nlinarith
  have hm0 : 16 ≤ 2 * x 0 * x 1 * x 2 := by
    have : 4 ≤ x 0 * x 1 := by nlinarith
    nlinarith
  nlinarith

/-- On `BOX_B`, `deltaX4(x1..x6) > 0` (concave in `x1`, multilinear in `x2..x6`), hence `cycDihTan 0 x < 1`. -/
private theorem boxB_lo0 {x : Fin 6 → ℝ} (hx : (tBox boxB).mem x) : cycDihTan 0 x < 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := mem_boxB_coords hx
  have hd4_pos : 0 < deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by
    set x1 := x 0 * x 0; set x2 := x 1 * x 1; set x3 := x 2 * x 2
    set x5 := x 4 * x 4; set x6 := x 5 * x 5
    have hx1 : 4 ≤ x1 ∧ x1 ≤ 15876 / 2500 := ⟨by nlinarith, by nlinarith⟩
    have hx2 : 4 ≤ x2 ∧ x2 ≤ 15876 / 2500 := ⟨by nlinarith, by nlinarith⟩
    have hx3 : 4 ≤ x3 ∧ x3 ≤ 15876 / 2500 := ⟨by nlinarith, by nlinarith⟩
    have hx5 : 90601 / 10000 ≤ x5 ∧ x5 ≤ 104782 / 10000 := ⟨by nlinarith, by nlinarith⟩
    have hx6 : 90601 / 10000 ≤ x6 ∧ x6 ≤ 104782 / 10000 := ⟨by nlinarith, by nlinarith⟩
    have h4eq : x 3 * x 3 = 4 := by rw [h3]; norm_num
    rw [h4eq]; unfold deltaX4
    -- Concave in x1 (`-2*x1^2`): min on [4, 15876/2500] >= min at endpoints!
    have hconc : ∀ a b : ℝ, -2 * x1 * x1 + a * x1 + b ≥ min (-2 * 4 * 4 + a * 4 + b) (-2 * (15876 / 2500) * (15876 / 2500) + a * (15876 / 2500) + b) := by
      intro a b
      have hquad : 0 ≤ 2 * (x1 - 4) * (15876 / 2500 - x1) := by nlinarith
      by_cases hle : -2 * 4 * 4 + a * 4 + b ≤ -2 * (15876 / 2500) * (15876 / 2500) + a * (15876 / 2500) + b
      · rw [min_eq_left hle]; nlinarith
      · rw [min_eq_right (le_of_not_ge hle)]; nlinarith
    have hrew : x1 * (-x1 + x2 + x3 - 4 + x5 + x6) + x1 * (-x1 - 4) + (x5 - x3) * (x2 - x6) =
        -2 * x1 * x1 + (x2 + x3 + x5 + x6 - 8) * x1 + (x5 - x3) * (x2 - x6) := by ring
    have heq_d4 : x1 * (-x1 + x2 + x3 - 4 + x5 + x6) - x1 * (x1 + 4) + (x5 - x3) * (x2 - x6) =
        -2 * x1 * x1 + (x2 + x3 + x5 + x6 - 8) * x1 + (x5 - x3) * (x2 - x6) := by ring
    have horig : -(x1 * x1) - x1 * x1 + x1 * x2 + x1 * x3 - 2 * x1 * 4 + x1 * x5 + x1 * x6 +
        x2 * x5 - x2 * x3 - x5 * x6 + x3 * x6 =
        -2 * x1 * x1 + (x2 + x3 + x5 + x6 - 8) * x1 + (x5 - x3) * (x2 - x6) := by ring
    have hgoal_eq : x1 * (-2 * x1 + x2 + x3 - 2 * 4 + x5 + x6) + (x5 - x3) * (x2 - x6) =
        -2 * x1 * x1 + (x2 + x3 + x5 + x6 - 8) * x1 + (x5 - x3) * (x2 - x6) := by ring
    -- Show both endpoints x1 = 4 and x1 = 15876/2500 are > 0 by bounding `(x5 - x3)*(x6 - x2)`!
    -- Wait: at x1 = c, `c*(x2+x3+x5+x6-2*c-8) - (x5-x3)*(x6-x2)`:
    -- Write `(x5-x3)*(x6-x2) = ((x5-c) - (x3-c))*((x6-c) - (x2-c))`!
    -- Even better: `f(c, x2, x3, x5, x6) = (c + x3 - x5)*x2 + (c - x6)*x3 + (c - x2)*x5 ...` is affine in x2, x3, x5, x6!
    -- At x1 = 4: `4*(x2+x3+x5+x6-16) - (x5-x3)*(x6-x2) = (x5-4)*(x3-4) + (x6-4)*(x2-4) + (4-x3)*...`:
    -- Wait: `4*(x2+x3+x5+x6-16) - (x5-x3)*(x6-x2)`!
    -- Notice: `(x6 - 4) ≤ 6.4782`, `(x5 - 4) ≤ 6.4782`, and `4*x2 + x5*x2 = (4+x5)*x2`?
    -- No: `x2` has coeff `4 + x5 - x3 > 0`, `x3` has coeff `4 + x6 - x2 > 0`!
    -- So min in (x2, x3) is at `x2 = 4, x3 = 4`!!
    -- And at `x2 = 4, x3 = 4`, for `x1 = c`: `c*(8 + x5 + x6 - 2*c - 8) - (x5 - 4)*(x6 - 4) = c*(x5 + x6 - 2*c) - (x5 - 4)*(x6 - 4)`!
    -- Check `c = 4`: `4*(x5 + x6 - 8) - (x5 - 4)*(x6 - 4) = 16 - (x5 - 8)*(x6 - 8)` ≥ `16 - 2.48*2.48 = 9.85 > 0`!
    -- Check `c = 6.3504`: `c*(x5 + x6 - 2*c) - (x5 - 4)*(x6 - 4)`:
    --   At `x5 = x6 = 10.4782`: `6.3504*(8.2556) - 6.4782^2 = 52.43 - 41.97 = 10.46 > 0`!
    --   At `x5 = x6 = 9.0601`: `6.3504*(5.4194) - 5.0601^2 = 34.42 - 25.60 = 8.81 > 0`!
    have hcoeff2 : 0 ≤ x1 + x5 - x3 := by linarith
    have hcoeff3 : 0 ≤ x1 + x6 - x2 := by linarith
    have hstep1 : -2 * x1 * x1 + (4 + 4 + x5 + x6 - 8) * x1 + (x5 - 4) * (4 - x6) ≤
        -2 * x1 * x1 + (x2 + x3 + x5 + x6 - 8) * x1 + (x5 - x3) * (x2 - x6) := by
      -- Difference = (x2 - 4)*(x1 + x5 - x3) + (x3 - 4)*(x1 + x6 - 4) ≥ 0!
      have hid : (-2 * x1 * x1 + (x2 + x3 + x5 + x6 - 8) * x1 + (x5 - x3) * (x2 - x6)) -
          (-2 * x1 * x1 + (4 + 4 + x5 + x6 - 8) * x1 + (x5 - 4) * (4 - x6)) =
          (x2 - 4) * (x1 + x5 - x3) + (x3 - 4) * (x1 + x6 - 4) := by ring
      nlinarith
    have h4pos : 0 < -2 * 4 * 4 + (4 + 4 + x5 + x6 - 8) * 4 + (x5 - 4) * (4 - x6) := by nlinarith
    have h6pos : 0 < -2 * (15876 / 2500) * (15876 / 2500) + (4 + 4 + x5 + x6 - 8) * (15876 / 2500) + (x5 - 4) * (4 - x6) := by
      -- Write as `-(x5 - 10.3504)*(x6 - 10.3504) + 10.3504^2 - ...` — Wait: `x5, x6 ∈ [9.0601, 10.4782]`,
      -- so `(x5 - 10.3504) ∈ [-1.2903, 0.1278]` and `(x6 - 10.3504) ∈ [-1.2903, 0.1278]`,
      -- so `(x5 - 10.3504)*(x6 - 10.3504) ≤ 1.2903^2 = 1.665`!
      have hprod : (x5 - 103504 / 10000) * (x6 - 103504 / 10000) ≤ (13 / 10) * (13 / 10) := by nlinarith
      nlinarith
    have hmid : 0 < -2 * x1 * x1 + (4 + 4 + x5 + x6 - 8) * x1 + (x5 - 4) * (4 - x6) :=
      lt_of_lt_of_le (lt_min h4pos h6pos) (hconc (4 + 4 + x5 + x6 - 8) ((x5 - 4) * (4 - x6)))
    have hfin : -(x1 * (x1 + x1 - x2 - x3 + 4 + 4 - x5 - x6)) + (x5 - x3) * (x2 - x6) =
        -2 * x1 * x1 + (x2 + x3 + x5 + x6 - 8) * x1 + (x5 - x3) * (x2 - x6) := by ring
    have hadd : -x2 * x3 - x1 * 4 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 - 4 + x5 + x6) =
        (-2 * x1 * x1 + (x2 + x3 + x5 + x6 - 8) * x1 + (x5 - x3) * (x2 - x6)) + x1 * x1 := by ring
    nlinarith
  have hcyc : cycDihTan 0 x = -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
      (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹ := rfl
  rw [hcyc]
  have hden : 0 < x 0 * (Real.sqrt (deltaXY x) * 2) := by
    have h1 := boxB_coord_pos hx 0
    have h2 := Real.sqrt_pos.mpr (boxB_delta_pos hx)
    positivity
  have hneg : -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
      (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr hd4_pos) (inv_pos.mpr hden)
  linarith

private def w4bTagOk (s : Nat) : Bool :=
  decide (s % 4 ≤ 1 ∧ (s / 4) % 4 = 0 ∧ (s / 16) % 4 = 0)

private theorem w4b_mem_boxB {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (hy2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (hy3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (hy4 : 2 ≤ y4 ∧ y4 ≤ 2) (hy5 : 3.01 ≤ y5 ∧ y5 ≤ 3.237) (hy6 : 3.01 ≤ y6 ∧ y6 ≤ 3.237) :
    (tBox boxB).mem (vec6 y1 y2 y3 y4 y5 y6) := by
  intro i
  fin_cases i <;>
    (dsimp [boxB, box_W4b_7997589055_main, tBox, vec6, qrToQ,
      Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num at *;
     first | exact hy1 | exact hy2 | exact hy3 | exact hy4 | exact hy5 | exact hy6)

/-! ## 3. Shared `y6Pin` & `y5Pin` Monotonicity Lemmas -/

private theorem vocab_mkCleanDerivNodes (slot : Fin 3) (negate : Bool) (aDih : OxI.QR) :
    ∀ nd ∈ mkCleanDerivNodes slot negate aDih, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h; unfold mkCleanDerivNodes at h
  repeat' (first | rcases List.mem_append.mp h with h | h)
  · exact vocab_lpPrelude nd h
  · exact vocab_xrr _ _ _ _ nd h
  · exact vocab_xrr _ _ _ _ nd h
  · exact vocab_xrr _ _ _ _ nd h
  · exact vocab_rho _ _ nd h
  · exact vocab_rho _ _ nd h
  · exact vocab_rho _ _ nd h
  · simp only [Kepler.Nli.Engines.OxCompact.mkc, Kepler.Nli.Engines.OxCompact.mk2,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp
  · simp only [Kepler.Nli.Engines.OxCompact.mkc, Kepler.Nli.Engines.OxCompact.mk2,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · cases negate
    · simp at h
    · simp only [↓reduceIte, Kepler.Nli.Engines.OxCompact.mk2, List.mem_cons,
        List.not_mem_nil, or_false] at h
      subst h; simp

private theorem w4b_clean_y6_pos :
    ∀ x, (tBox boxB).mem x → 0 < cleanDerivTarget 2 false 0 x := by
  have htok : simTreeTagOk (fun _ _ => true) tree_W4b_2320951108_y6Pin = true := by decide +kernel
  have h := checkSimTreeL2Plus_sound dags_W4b_2320951108_y6Pin [cleanDerivTarget 2 false 0]
    (fun _ _ => true) none boxB rfl (fun idx mk F hmk hF => by
      cases idx with
      | zero =>
        simp only [dags_W4b_2320951108_y6Pin, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
        subst hmk; subst hF
        refine ⟨fun _ _ => vocab_mkCleanDerivNodes 2 false ⟨0, 0⟩, fun b _ _ _ _ hsub _ _ _ => ?_⟩
        obtain ⟨ff, fs, hf, hfeq⟩ := fold_mkCleanDerivNodes 2 false ⟨0, 0⟩
        exact ⟨ff, fs, hf, fun x hx => by
          have h0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by simp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]
          rw [hfeq x (fun i => boxB_coord_pos (hsub x hx) i), h0]⟩
      | succ _ => simp [dags_W4b_2320951108_y6Pin] at hmk)
    tree_W4b_2320951108_y6Pin [] box_W4b_2320951108_y6Pin (fun _ hx => hx) htok cert_W4b_2320951108_y6Pin
  intro x hx
  obtain ⟨F, hFmem, hFpos⟩ := h x hx (fun _ hm => by cases hm) trivial
  simp only [List.mem_singleton] at hFmem; subst hFmem; exact hFpos

private theorem w4b_clean_y5_pos :
    ∀ x, (tBox boxB).mem x → 0 < cleanDerivTarget 1 false 0 x := by
  have htok : simTreeTagOk (fun _ _ => true) tree_W4b_7903347843_y5Pin = true := by decide +kernel
  have h := checkSimTreeL2Plus_sound dags_W4b_7903347843_y5Pin [cleanDerivTarget 1 false 0]
    (fun _ _ => true) none boxB rfl (fun idx mk F hmk hF => by
      cases idx with
      | zero =>
        simp only [dags_W4b_7903347843_y5Pin, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
        subst hmk; subst hF
        refine ⟨fun _ _ => vocab_mkCleanDerivNodes 1 false ⟨0, 0⟩, fun b _ _ _ _ hsub _ _ _ => ?_⟩
        obtain ⟨ff, fs, hf, hfeq⟩ := fold_mkCleanDerivNodes 1 false ⟨0, 0⟩
        exact ⟨ff, fs, hf, fun x hx => by
          have h0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by simp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]
          rw [hfeq x (fun i => boxB_coord_pos (hsub x hx) i), h0]⟩
      | succ _ => simp [dags_W4b_7903347843_y5Pin] at hmk)
    tree_W4b_7903347843_y5Pin [] box_W4b_7903347843_y5Pin (fun _ hx => hx) htok cert_W4b_7903347843_y5Pin
  intro x hx
  obtain ⟨F, hFmem, hFpos⟩ := h x hx (fun _ hm => by cases hm) trivial
  simp only [List.mem_singleton] at hFmem; subst hFmem; exact hFpos

/-! ## 4. The 5 Drop-in Wave W4b Theorems (Exact Types of `LocalAuto1.mainEstimate_*`) -/

/-- Drop-in replacement for `Kepler.Nli.Assembly.nliT11_2320951108`. -/
theorem nliT11_2320951108 : mainEstimate_2320951108 := by
  intro y1 y2 y3 y4 y5 y6 hy1l hy1h hy2l hy2h hy3l hy3h hy4l hy4h hy5l hy5h hy6l hy6h
  have hy4eq : y4 = 2 := by linarith
  subst hy4eq
  -- Pin y6 -> 3.01 via `w4b_clean_y6_pos` + `taumCombo_monoOn_y6`
  have hmono : MonotoneOn (fun c => taum y1 y2 y3 2 y5 c + (0 : ℝ) * dihY y1 y2 y3 2 y5 c)
      (Set.Icc (301 / 100) (3237 / 1000)) := by
    refine taumCombo_monoOn_y6 0 y1 y2 y3 2 y5 (301 / 100) (3237 / 1000)
      (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num) ?_ ?_
    · intro c hc
      have hmem := w4b_mem_boxB ⟨hy1l, hy1h⟩ ⟨hy2l, hy2h⟩ ⟨hy3l, hy3h⟩ ⟨le_refl _, le_refl _⟩ ⟨hy5l, hy5h⟩
        ⟨by norm_num; exact hc.1, by norm_num; exact hc.2⟩
      exact ⟨boxB_delta_pos hmem, boxB_ups1 hmem⟩
    · intro c hc
      have hmem := w4b_mem_boxB ⟨hy1l, hy1h⟩ ⟨hy2l, hy2h⟩ ⟨hy3l, hy3h⟩ ⟨le_refl _, le_refl _⟩ ⟨hy5l, hy5h⟩
        ⟨by norm_num; exact hc.1.le, by norm_num; exact hc.2.le⟩
      simpa [cleanDerivTarget, vec6] using w4b_clean_y6_pos _ hmem
  have htau_le : taum y1 y2 y3 2 y5 (301 / 100) ≤ taum y1 y2 y3 2 y5 y6 := by
    have h6l : (301 / 100 : ℝ) ≤ y6 := by norm_num at hy6l ⊢; linarith
    have h6h : y6 ≤ (3237 / 1000 : ℝ) := by norm_num at hy6h ⊢; linarith
    have h := hmono ⟨le_refl _, by norm_num⟩ ⟨h6l, h6h⟩ h6l
    simpa only [zero_mul, add_zero] using h
  -- Evaluate main cert on `y6 = 3.01`
  have htok : simTreeTagOk (fun _ => w4bTagOk) tree_W4b_2320951108_main = true := by decide +kernel
  have hsub : ∀ x, (tBox box_W4b_2320951108_main).mem x → (tBox boxB).mem x := by
    intro x hx i; have hi := hx i
    fin_cases i <;>
      (dsimp [boxB, box_W4b_7997589055_main, box_W4b_2320951108_main, tBox, vec6, qrToQ,
        Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi ⊢;
       constructor <;> linarith)
  have hmain := checkSimTreeL2Plus_sound dags_W4b_2320951108_main
    [fun x => taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + mud222Val 0 2 4 x - sol0 + (qrToQ ⟨-563, 999⟩ : ℝ)]
    (fun _ => w4bTagOk) none boxB rfl (fun idx mk F hmk hF => by
      cases idx with
      | zero =>
        simp only [dags_W4b_2320951108_main, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
        subst hmk; subst hF
        refine ⟨vocab_mkW4b2320Nodes ⟨-563, 999⟩, fun b _ sig sqrts _ hsb ht _ hne => ?_⟩
        obtain ⟨ff, fs, hf, hfeq⟩ := fold_mkW4b2320Nodes (root := boxB)
          (fun x hx => boxB_coord_pos hx) (fun x hx => boxB_delta_pos hx) (fun x hx => boxB_lo0 hx)
          (fun x hx => boxB_ups1 hx) (fun x hx => boxB_ups2 hx) (fun x hx => boxB_ups3 hx)
          (fun x hx => boxB_hea hx) ⟨-563, 999⟩ sig (by simpa [w4bTagOk] using ht) sqrts hne
        exact ⟨ff, fs, hf, fun x hx => hfeq x (hsb x hx)⟩
      | succ _ => simp [dags_W4b_2320951108_main] at hmk)
    tree_W4b_2320951108_main [] box_W4b_2320951108_main hsub htok cert_W4b_2320951108_main
  have hmem_p : (tBox box_W4b_2320951108_main).mem (vec6 y1 y2 y3 2 y5 (301 / 100)) := by
    intro i; fin_cases i <;>
      (dsimp [box_W4b_2320951108_main, tBox, vec6, qrToQ,
        Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num at *;
       try (constructor <;> linarith))
  obtain ⟨F, hFm, hFp⟩ := hmain (vec6 y1 y2 y3 2 y5 (301 / 100)) hmem_p (fun _ hm => by cases hm) trivial
  simp only [List.mem_singleton] at hFm; subst hFm
  have hmud : yOfX (mud135xV1_t11 2 2 2) y1 y2 y3 2 y5 y6 = mud222Val 0 2 4 (vec6 y1 y2 y3 2 y5 (301 / 100)) := by
    rw [yOfX_mud135_eq (by linarith) (by linarith)]; rfl
  have hc0 : (qrToQ ⟨-563, 999⟩ : ℝ) = -(563 / 1000) := by
    simp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
  dsimp only [vec6] at hFp; rw [hc0] at hFp; rw [hmud]; norm_num at hFp ⊢; linarith

/-- Drop-in replacement for `Kepler.Nli.Assembly.nliT11_7903347843`. -/
theorem nliT11_7903347843 : mainEstimate_7903347843 := by
  intro y1 y2 y3 y4 y5 y6 hy1l hy1h hy2l hy2h hy3l hy3h hy4l hy4h hy5l hy5h hy6l hy6h
  have hy4eq : y4 = 2 := by linarith
  subst hy4eq
  -- Pin y5 -> 3.01 via `w4b_clean_y5_pos` + `taumCombo_monoOn_y5`
  have hmono : MonotoneOn (fun c => taum y1 y2 y3 2 c y6 + (0 : ℝ) * dihY y1 y2 y3 2 c y6)
      (Set.Icc (301 / 100) (3237 / 1000)) := by
    refine taumCombo_monoOn_y5 0 y1 y2 y3 2 (301 / 100) (3237 / 1000) y6
      (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num) ?_ ?_
    · intro c hc
      have hmem := w4b_mem_boxB ⟨hy1l, hy1h⟩ ⟨hy2l, hy2h⟩ ⟨hy3l, hy3h⟩ ⟨le_refl _, le_refl _⟩
        ⟨by norm_num; exact hc.1, by norm_num; exact hc.2⟩ ⟨hy6l, hy6h⟩
      exact ⟨boxB_delta_pos hmem, boxB_ups3 hmem⟩
    · intro c hc
      have hmem := w4b_mem_boxB ⟨hy1l, hy1h⟩ ⟨hy2l, hy2h⟩ ⟨hy3l, hy3h⟩ ⟨le_refl _, le_refl _⟩
        ⟨by norm_num; exact hc.1.le, by norm_num; exact hc.2.le⟩ ⟨hy6l, hy6h⟩
      simpa [cleanDerivTarget, vec6] using w4b_clean_y5_pos _ hmem
  have htau_le : taum y1 y2 y3 2 (301 / 100) y6 ≤ taum y1 y2 y3 2 y5 y6 := by
    have h5l : (301 / 100 : ℝ) ≤ y5 := by norm_num at hy5l ⊢; linarith
    have h5h : y5 ≤ (3237 / 1000 : ℝ) := by norm_num at hy5h ⊢; linarith
    have h := hmono ⟨le_refl _, by norm_num⟩ ⟨h5l, h5h⟩ h5l
    simpa only [zero_mul, add_zero] using h
  have htok : simTreeTagOk (fun _ => w4bTagOk) tree_W4b_7903347843_main = true := by decide +kernel
  have hsub : ∀ x, (tBox box_W4b_7903347843_main).mem x → (tBox boxB).mem x := by
    intro x hx i; have hi := hx i
    fin_cases i <;>
      (dsimp [boxB, box_W4b_7997589055_main, box_W4b_7903347843_main, tBox, vec6, qrToQ,
        Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi ⊢;
       constructor <;> linarith)
  have hmain := checkSimTreeL2Plus_sound dags_W4b_7903347843_main
    [fun x => taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + mud222Val 0 1 5 x - sol0 + (qrToQ ⟨-496, 999⟩ : ℝ)]
    (fun _ => w4bTagOk) none boxB rfl (fun idx mk F hmk hF => by
      cases idx with
      | zero =>
        simp only [dags_W4b_7903347843_main, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
        subst hmk; subst hF
        refine ⟨vocab_mkW4b7903Nodes ⟨-496, 999⟩, fun b _ sig sqrts _ hsb ht _ hne => ?_⟩
        obtain ⟨ff, fs, hf, hfeq⟩ := fold_mkW4b7903Nodes (root := boxB)
          (fun x hx => boxB_coord_pos hx) (fun x hx => boxB_delta_pos hx) (fun x hx => boxB_lo0 hx)
          (fun x hx => boxB_ups1 hx) (fun x hx => boxB_ups2 hx) (fun x hx => boxB_ups3 hx)
          (fun x hx => boxB_hea hx) ⟨-496, 999⟩ sig (by simpa [w4bTagOk] using ht) sqrts hne
        exact ⟨ff, fs, hf, fun x hx => hfeq x (hsb x hx)⟩
      | succ _ => simp [dags_W4b_7903347843_main] at hmk)
    tree_W4b_7903347843_main [] box_W4b_7903347843_main hsub htok cert_W4b_7903347843_main
  have hmem_p : (tBox box_W4b_7903347843_main).mem (vec6 y1 y2 y3 2 (301 / 100) y6) := by
    intro i; fin_cases i <;>
      (dsimp [box_W4b_7903347843_main, tBox, vec6, qrToQ,
        Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num at *;
       try (constructor <;> linarith))
  obtain ⟨F, hFm, hFp⟩ := hmain (vec6 y1 y2 y3 2 (301 / 100) y6) hmem_p (fun _ hm => by cases hm) trivial
  simp only [List.mem_singleton] at hFm; subst hFm
  have hmud : yOfX (mud126xV1_t11 2 2 2) y1 y2 y3 2 y5 y6 = mud222Val 0 1 5 (vec6 y1 y2 y3 2 (301 / 100) y6) := by
    rw [yOfX_mud126_eq (by linarith) (by linarith)]; rfl
  have hc0 : (qrToQ ⟨-496, 999⟩ : ℝ) = -(496 / 1000) := by
    simp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
  dsimp only [vec6] at hFp; rw [hc0] at hFp; rw [hmud]; norm_num at hFp ⊢; linarith

/-- Drop-in replacement for `Kepler.Nli.Assembly.nliT11_7997589055`. -/
theorem nliT11_7997589055 : mainEstimate_7997589055 := by
  intro y1 y2 y3 y4 y5 y6 hy1l hy1h hy2l hy2h hy3l hy3h hy4l hy4h hy5l hy5h hy6l hy6h
  have htok : simTreeTagOk (fun _ => w4bTagOk) tree_W4b_7997589055_main = true := by decide +kernel
  have hmain := checkSimTreeL2Plus_sound dags_W4b_7997589055_main
    [fun x => taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) +
      (mud222Val 0 1 5 x + mud222Val 0 2 4 x) - 2 * sol0 + (qrToQ ⟨-616, 999⟩ : ℝ)]
    (fun _ => w4bTagOk) none boxB rfl (fun idx mk F hmk hF => by
      cases idx with
      | zero =>
        simp only [dags_W4b_7997589055_main, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
        subst hmk; subst hF
        refine ⟨vocab_mkW4b7997Nodes ⟨-616, 999⟩, fun b _ sig sqrts _ hsb ht _ hne => ?_⟩
        obtain ⟨ff, fs, hf, hfeq⟩ := fold_mkW4b7997Nodes (root := boxB)
          (fun x hx => boxB_coord_pos hx) (fun x hx => boxB_delta_pos hx) (fun x hx => boxB_lo0 hx)
          (fun x hx => boxB_ups1 hx) (fun x hx => boxB_ups2 hx) (fun x hx => boxB_ups3 hx)
          (fun x hx => boxB_hea hx) ⟨-616, 999⟩ sig (by simpa [w4bTagOk] using ht) sqrts hne
        exact ⟨ff, fs, hf, fun x hx => hfeq x (hsb x hx)⟩
      | succ _ => simp [dags_W4b_7997589055_main] at hmk)
    tree_W4b_7997589055_main [] box_W4b_7997589055_main (fun _ hx => hx) htok cert_W4b_7997589055_main
  have hmem := w4b_mem_boxB ⟨hy1l, hy1h⟩ ⟨hy2l, hy2h⟩ ⟨hy3l, hy3h⟩ ⟨hy4l, hy4h⟩ ⟨hy5l, hy5h⟩ ⟨hy6l, hy6h⟩
  obtain ⟨F, hFm, hFp⟩ := hmain (vec6 y1 y2 y3 y4 y5 y6) hmem (fun _ hm => by cases hm) trivial
  simp only [List.mem_singleton] at hFm; subst hFm
  rw [yOfX_mud126_eq (by linarith) (by linarith), yOfX_mud135_eq (by linarith) (by linarith)]
  have hc0 : (qrToQ ⟨-616, 999⟩ : ℝ) = -(616 / 1000) := by
    simp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
  dsimp only [vec6] at hFp; rw [hc0] at hFp; norm_num at hFp ⊢; linarith

/-- Drop-in replacement for `Kepler.Nli.Assembly.nliT11_2565248885`. -/
theorem nliT11_2565248885 : mainEstimate_2565248885 := by
  intro y1 y2 y3 y4 y5 y6 hy1l hy1h hy2l hy2h hy3l hy3h hy4l hy4h hy5l hy5h hy6l hy6h
  have htok : simTreeTagOk (fun d s => if d == 1 then w4bTagOk s else true) tree_W4b_2565248885_main = true := by
    decide +kernel
  have hmain := checkSimTreeL2Plus_sound dags_W4b_2565248885_main
    [fun x => deltaX (qrToQ ⟨3969, 624⟩ : ℝ) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) 4 4 - (qrToQ ⟨0, 0⟩ : ℝ),
     fun x => taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) +
      (flatTerm2Val 0 0 1 5 x + mud222Val 0 2 4 x) - sol0 + (qrToQ ⟨-616, 999⟩ : ℝ)]
    (fun d s => if d == 1 then w4bTagOk s else true) none boxB rfl (fun idx mk F hmk hF => by
      match idx with
      | 0 =>
        simp only [dags_W4b_2565248885_main, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
        subst hmk; subst hF
        refine ⟨vocab_mkDeltaGtNodes ⟨3969, 624⟩ ⟨0, 0⟩ 0 1 5, fun _ _ sig sqrts _ _ _ _ _ => ?_⟩
        obtain ⟨ff, fs, hf, hfeq⟩ := fold_mkDeltaGtNodes ⟨3969, 624⟩ ⟨0, 0⟩ 0 1 5 sig sqrts
        exact ⟨ff, fs, hf, fun x _ => hfeq x⟩
      | 1 =>
        simp only [dags_W4b_2565248885_main, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
        subst hmk; subst hF
        refine ⟨vocab_mkW4b2565Nodes ⟨-616, 999⟩, fun b _ sig sqrts _ hsb ht _ hne => ?_⟩
        obtain ⟨ff, fs, hf, hfeq⟩ := fold_mkW4b2565Nodes (root := boxB)
          (fun x hx => boxB_coord_pos hx) (fun x hx => boxB_delta_pos hx) (fun x hx => boxB_lo0 hx)
          (fun x hx => boxB_ups1 hx) (fun x hx => boxB_ups2 hx) (fun x hx => boxB_ups3 hx)
          (fun x hx => boxB_hea hx) ⟨-616, 999⟩ sig (by simpa [w4bTagOk] using ht) sqrts hne
        exact ⟨ff, fs, hf, fun x hx => hfeq x (hsb x hx)⟩
      | _ + 2 => simp [dags_W4b_2565248885_main] at hmk)
    tree_W4b_2565248885_main [] box_W4b_2565248885_main (fun _ hx => hx) htok cert_W4b_2565248885_main
  have hmem := w4b_mem_boxB ⟨hy1l, hy1h⟩ ⟨hy2l, hy2h⟩ ⟨hy3l, hy3h⟩ ⟨hy4l, hy4h⟩ ⟨hy5l, hy5h⟩ ⟨hy6l, hy6h⟩
  obtain ⟨F, hFm, hFp⟩ := hmain (vec6 y1 y2 y3 y4 y5 y6) hmem (fun _ hm => by cases hm) trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFm
  rcases hFm with rfl | rfl
  · right
    rw [yOfX_delta126_eq]
    have hq1 : (qrToQ ⟨3969, 624⟩ : ℝ) = 3969 / 625 := by
      simp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
    have hq0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by
      simp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]
    dsimp only [vec6] at hFp; rw [hq1, hq0] at hFp; linarith
  · left
    rw [yOfX_flatTerm2_126_eq 0 (by linarith), yOfX_mud135_eq (by linarith) (by linarith)]
    have hc0 : (qrToQ ⟨-616, 999⟩ : ℝ) = -(616 / 1000) := by
      simp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
    dsimp only [vec6] at hFp; rw [hc0] at hFp; norm_num at hFp ⊢; linarith

/-- Drop-in replacement for `Kepler.Nli.Assembly.nliT11_1008824382`. -/
theorem nliT11_1008824382 : mainEstimate_1008824382 := by
  intro y1 y2 y3 y4 y5 y6 hy1l hy1h hy2l hy2h hy3l hy3h hy4l hy4h hy5l hy5h hy6l hy6h
  have htok : simTreeTagOk (fun d s => if d == 2 then w4bTagOk s else true) tree_W4b_1008824382_main = true := by
    decide +kernel
  have hmain := checkSimTreeL2Plus_sound dags_W4b_1008824382_main
    [fun x => deltaX (qrToQ ⟨3969, 624⟩ : ℝ) (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) 4 4 - (qrToQ ⟨20, 0⟩ : ℝ),
     fun x => deltaX (qrToQ ⟨3969, 624⟩ : ℝ) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) 4 4 - (qrToQ ⟨0, 0⟩ : ℝ),
     fun x => taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) +
      ((705 / 1000 : ℝ) * flatTerm2Val 20 0 2 4 x + flatTerm2Val 0 0 1 5 x) +
      ((qrToQ ⟨-21067, 62499⟩ : ℝ) - (447 / 10000 : ℝ) * (x 0 + x 2))]
    (fun d s => if d == 2 then w4bTagOk s else true) none boxB rfl (fun idx mk F hmk hF => by
      match idx with
      | 0 =>
        simp only [dags_W4b_1008824382_main, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
        subst hmk; subst hF
        refine ⟨vocab_mkDeltaGtNodes ⟨3969, 624⟩ ⟨20, 0⟩ 0 2 4, fun _ _ sig sqrts _ _ _ _ _ => ?_⟩
        obtain ⟨ff, fs, hf, hfeq⟩ := fold_mkDeltaGtNodes ⟨3969, 624⟩ ⟨20, 0⟩ 0 2 4 sig sqrts
        exact ⟨ff, fs, hf, fun x _ => hfeq x⟩
      | 1 =>
        simp only [dags_W4b_1008824382_main, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
        subst hmk; subst hF
        refine ⟨vocab_mkDeltaGtNodes ⟨3969, 624⟩ ⟨0, 0⟩ 0 1 5, fun _ _ sig sqrts _ _ _ _ _ => ?_⟩
        obtain ⟨ff, fs, hf, hfeq⟩ := fold_mkDeltaGtNodes ⟨3969, 624⟩ ⟨0, 0⟩ 0 1 5 sig sqrts
        exact ⟨ff, fs, hf, fun x _ => hfeq x⟩
      | 2 =>
        simp only [dags_W4b_1008824382_main, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
        subst hmk; subst hF
        refine ⟨vocab_mkW4b1008Nodes ⟨-21067, 62499⟩, fun b _ sig sqrts _ hsb ht _ hne => ?_⟩
        obtain ⟨ff, fs, hf, hfeq⟩ := fold_mkW4b1008Nodes (root := boxB)
          (fun x hx => boxB_coord_pos hx) (fun x hx => boxB_delta_pos hx) (fun x hx => boxB_lo0 hx)
          (fun x hx => boxB_ups1 hx) (fun x hx => boxB_ups2 hx) (fun x hx => boxB_ups3 hx)
          (fun x hx => boxB_hea hx) ⟨-21067, 62499⟩ sig (by simpa [w4bTagOk] using ht) sqrts hne
        exact ⟨ff, fs, hf, fun x hx => hfeq x (hsb x hx)⟩
      | _ + 3 => simp [dags_W4b_1008824382_main] at hmk)
    tree_W4b_1008824382_main [] box_W4b_1008824382_main (fun _ hx => hx) htok cert_W4b_1008824382_main
  have hmem := w4b_mem_boxB ⟨hy1l, hy1h⟩ ⟨hy2l, hy2h⟩ ⟨hy3l, hy3h⟩ ⟨hy4l, hy4h⟩ ⟨hy5l, hy5h⟩ ⟨hy6l, hy6h⟩
  obtain ⟨F, hFm, hFp⟩ := hmain (vec6 y1 y2 y3 y4 y5 y6) hmem (fun _ hm => by cases hm) trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFm
  rcases hFm with rfl | rfl | rfl
  · right; left
    rw [yOfX_delta135_eq]
    have hq1 : (qrToQ ⟨3969, 624⟩ : ℝ) = 3969 / 625 := by
      simp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
    have hq20 : (qrToQ ⟨20, 0⟩ : ℝ) = 20 := by
      simp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]
    dsimp only [vec6] at hFp; rw [hq1, hq20] at hFp; linarith
  · right; right
    rw [yOfX_delta126_eq]
    have hq1 : (qrToQ ⟨3969, 624⟩ : ℝ) = 3969 / 625 := by
      simp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
    have hq0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by
      simp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]
    dsimp only [vec6] at hFp; rw [hq1, hq0] at hFp; linarith
  · left
    rw [yOfX_flatTerm2_135_eq 20 (by linarith), yOfX_flatTerm2_126_eq 0 (by linarith)]
    have hc : (qrToQ ⟨-21067, 62499⟩ : ℝ) = -(21067 / 62500) := by
      simp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
    dsimp only [vec6] at hFp; rw [hc] at hFp; norm_num at hFp ⊢; linarith

end Kepler.Nli.Tier1Diet.W64b5b
