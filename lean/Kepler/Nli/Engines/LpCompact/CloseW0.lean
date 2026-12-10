/-
Kepler.Nli.Engines.LpCompact.CloseW0 — Wave W0 Closure of 5 LP NLI Theorems.

Closes ALL 5 Wave W0 LP NLI `sorry`s in `lean/Kepler/Nli/Assembly/Nli.lean`:
  1. `lpW0_3862621143_side : lpIneqStatement_098` (5-stage cascade 6D → 2D, 174 leaves; unblocks Kc Q4)
  2. `lpW0_4667071578 : lpIneqStatement_086` (`Z_2` + cascade 6D → 1D, 155 leaves; unblocks Kc Q4)
  3. `lpW0_181212899_1 : lpIneqStatement_048` (0-`atan` `-sin(L - pi/2)` CosElim, 823 leaves across S0..S6)
  4. `lpW0_181212899_3 : lpIneqStatement_046` (0-leaf boundary specialization `y4 = sqrt8` of `181212899_1`)
  5. `lpW0_181212899_5 : lpIneqStatement_044` (0-leaf boundary specialization `y4 = 2.52` of `181212899_1`)
     (Also eliminates inherited `sorryAx` from `nliLp_181212899_0/2/4` which delegate to `1/3/5`!)

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Assembly.LpIneqProps
import Kepler.Nli.Slim.DeltaXCorners
import Kepler.Nli.Engines.LpCompact.BridgesDirty
import Kepler.Nli.Engines.LpCompact.BridgesEulerCos
import Kepler.Nli.LpCompact.W0.Cert3862621143Side
import Kepler.Nli.LpCompact.W0.Cert4667071578
import Kepler.Nli.LpCompact.W0.Cert181212899S0
import Kepler.Nli.LpCompact.W0.Cert181212899S1
import Kepler.Nli.LpCompact.W0.Cert181212899S2
import Kepler.Nli.LpCompact.W0.Cert181212899S3
import Kepler.Nli.LpCompact.W0.Cert181212899S4
import Kepler.Nli.LpCompact.W0.Cert181212899S5
import Kepler.Nli.LpCompact.W0.Cert181212899S6

namespace Kepler.Nli.Engines.LpCompact

open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Slim.DeltaXCorners
open Kepler.Assembly (lpIneqStatement_044 lpIneqStatement_046 lpIneqStatement_048
  lpIneqStatement_086 lpIneqStatement_098)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ vec6 deltaXY)
open Kepler.Nli.LpCompact.W0

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-! ## 1. Reusable Elementary Analytic Box Helpers -/

private theorem upsX_pos_of_tri {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : c < a + b) (h2 : a < b + c) (h3 : b < a + c) :
    0 < upsX (a * a) (b * b) (c * c) := by
  have hfac : upsX (a * a) (b * b) (c * c) =
      (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by
    unfold upsX; ring
  rw [hfac]
  have p0 : 0 < a + b + c := by linarith
  have p1 : 0 < a + b - c := by linarith
  have p2 : 0 < a - b + c := by linarith
  have p3 : 0 < -a + b + c := by linarith
  positivity

private theorem sq_bounds_of_bounds {y lo hi : ℝ} (hlo : 0 ≤ lo) (h1 : lo ≤ y) (h2 : y ≤ hi) :
    lo * lo ≤ y * y ∧ y * y ≤ hi * hi := by
  constructor
  · nlinarith
  · nlinarith

private theorem deltaY_pos_of_252 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  unfold deltaY
  refine deltaX_pos_of_allCornersDeltaXZ 10000
    40000 63504 40000 63504 40000 63504 40000 63504 40000 63504 40000 63504
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    constructor <;> (try norm_num) <;> nlinarith

private theorem deltaY_pos_of_301 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  unfold deltaY
  refine deltaX_pos_of_allCornersDeltaXZ 10000
    40000 63504 40000 63504 40000 63504 40000 63504 63504 90601 40000 63504
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    constructor <;> (try norm_num) <;> nlinarith

private theorem deltaY_pos_of_s8 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ Real.sqrt 8)
    (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ Real.sqrt 8) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  have hs8sq : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hs8nn : (0 : ℝ) ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
  unfold deltaY
  refine deltaX_pos_of_allCornersDeltaXZ 10000
    40000 63504 40000 63504 40000 63504 63504 80000 63504 80000 40000 63504
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    constructor <;> (try norm_num) <;> nlinarith

/-- Universal 15-line proof of `|t| < 1` (`-1 < -deltaX4 / (2*y1*sqrt(Delta)) < 1`)
on ANY 6-tuple in `[2, 2.52]^6` (reusable across W0 and W1–W3). -/
private theorem abs_t_lt_one_of_252 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hd : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    -1 < -(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
        (y1 * (Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) * 2))⁻¹ ∧
    -(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
        (y1 * (Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) * 2))⁻¹ < 1 := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  have hx1 : 4 ≤ x1 ∧ x1 ≤ 63504 / 10000 := by constructor <;> nlinarith
  have hx2 : 4 ≤ x2 ∧ x2 ≤ 63504 / 10000 := by constructor <;> nlinarith
  have hx3 : 4 ≤ x3 ∧ x3 ≤ 63504 / 10000 := by constructor <;> nlinarith
  have hx4 : 4 ≤ x4 ∧ x4 ≤ 63504 / 10000 := by constructor <;> nlinarith
  have hx5 : 4 ≤ x5 ∧ x5 ≤ 63504 / 10000 := by constructor <;> nlinarith
  have hx6 : 4 ≤ x6 ∧ x6 ≤ 63504 / 10000 := by constructor <;> nlinarith
  set u1 := upsX x1 x2 x6
  set u2 := upsX x1 x3 x5
  set d4 := deltaX4 x1 x2 x3 x4 x5 x6
  -- Step 1: 16*x1 - x1^2 ≤ u1, u2 ≤ 25.4016*x1 - x1^2
  have hu1_eq : u1 = 2 * x1 * (x2 + x6) - x1 * x1 - (x2 - x6) * (x2 - x6) := by unfold u1 upsX; ring
  have hu2_eq : u2 = 2 * x1 * (x3 + x5) - x1 * x1 - (x3 - x5) * (x3 - x5) := by unfold u2 upsX; ring
  have hsq26 : (x2 - x6) * (x2 - x6) ≤ (23504 / 10000 : ℝ) * ((x2 - 4) + (x6 - 4)) := by
    have h1a : -(23504 / 10000 : ℝ) ≤ x2 - x6 := by linarith
    have h1b : x2 - x6 ≤ 23504 / 10000 := by linarith
    have h2a : x2 - x6 ≤ (x2 - 4) + (x6 - 4) := by linarith
    have h2b : -(x2 - x6) ≤ (x2 - 4) + (x6 - 4) := by linarith
    by_cases h : 0 ≤ x2 - x6 <;> nlinarith
  have hsq35 : (x3 - x5) * (x3 - x5) ≤ (23504 / 10000 : ℝ) * ((x3 - 4) + (x5 - 4)) := by
    have h1a : -(23504 / 10000 : ℝ) ≤ x3 - x5 := by linarith
    have h1b : x3 - x5 ≤ 23504 / 10000 := by linarith
    have h2a : x3 - x5 ≤ (x3 - 4) + (x5 - 4) := by linarith
    have h2b : -(x3 - x5) ≤ (x3 - 4) + (x5 - 4) := by linarith
    by_cases h : 0 ≤ x3 - x5 <;> nlinarith
  have hu1_lo : 16 * x1 - x1 * x1 ≤ u1 := by nlinarith [hu1_eq, hsq26]
  have hu2_lo : 16 * x1 - x1 * x1 ≤ u2 := by nlinarith [hu2_eq, hsq35]
  have hu1_hi : u1 ≤ (254016 / 10000 : ℝ) * x1 - x1 * x1 := by nlinarith [hu1_eq, sq_nonneg (x2 - x6)]
  have hu2_hi : u2 ≤ (254016 / 10000 : ℝ) * x1 - x1 * x1 := by nlinarith [hu2_eq, sq_nonneg (x3 - x5)]
  -- Step 2: 3 * |u1 - u2| < u1 + u2
  have hdiff_lt1 : 3 * (u1 - u2) < u1 + u2 := by nlinarith
  have hdiff_lt2 : 3 * (u2 - u1) < u1 + u2 := by nlinarith
  have hdiff_sq : 9 * (u1 - u2) ^ 2 < (u1 + u2) ^ 2 := by nlinarith
  -- Step 3: 3 * |d4| < u1 + u2 (pure linear bound via s = sum (6.3504 - x_i))
  have hd4_ub : 3 * d4 < u1 + u2 := by
    set s26 : ℝ := (63504 / 10000 - x2) + (63504 / 10000 - x6)
    set s35 : ℝ := (63504 / 10000 - x3) + (63504 / 10000 - x5)
    set a : ℝ := |x2 - x6|
    set b : ℝ := |x3 - x5|
    have ha_nn : 0 ≤ a := abs_nonneg _
    have hb_nn : 0 ≤ b := abs_nonneg _
    have ha_le : a ≤ 23504 / 10000 := by rw [abs_le]; constructor <;> linarith
    have hb_le : b ≤ 23504 / 10000 := by rw [abs_le]; constructor <;> linarith
    have ha_s : a ≤ s26 := by rw [abs_le]; dsimp only [s26]; constructor <;> linarith
    have hb_s : b ≤ s35 := by rw [abs_le]; dsimp only [s35]; constructor <;> linarith
    have ha_sq : (x2 - x6) * (x2 - x6) ≤ (23504 / 10000 : ℝ) * a := by
      have : (x2 - x6) * (x2 - x6) = a * a := by
        rw [show a = |x2 - x6| from rfl, ← sq, ← sq, sq_abs]
      nlinarith only [this, ha_nn, ha_le]
    have hb_sq : (x3 - x5) * (x3 - x5) ≤ (23504 / 10000 : ℝ) * b := by
      have : (x3 - x5) * (x3 - x5) = b * b := by
        rw [show b = |x3 - x5| from rfl, ← sq, ← sq, sq_abs]
      nlinarith only [this, hb_nn, hb_le]
    have hcross : 3 * (x5 - x3) * (x2 - x6) ≤ (3 / 2 : ℝ) * ((x3 - x5) * (x3 - x5) + (x2 - x6) * (x2 - x6)) := by
      nlinarith only [sq_nonneg ((x5 - x3) - (x2 - x6))]
    have hid3 : u1 + u2 - 3 * d4 =
        6 * x1 * x4 + x1 * x1 - x1 * (254016 / 10000 - (s26 + s35)) -
          ((x2 - x6) * (x2 - x6) + (x3 - x5) * (x3 - x5) + 3 * (x5 - x3) * (x2 - x6)) := by
      unfold u1 u2 d4 upsX deltaX4 s26 s35; ring
    have hquad_x1 : (103936 / 10000 : ℝ) ≤ 6 * x1 * x4 + x1 * x1 - (254016 / 10000 : ℝ) * x1 := by
      nlinarith only [hx1.1, hx4.1]
    have hxs : 4 * (s26 + s35) ≤ x1 * (s26 + s35) := by
      nlinarith only [hx1.1, ha_nn, hb_nn, ha_s, hb_s]
    linarith
  have hd4_eq : d4 = (x5 - x3) * (x2 - x6) + x1 * (x2 + x3 + x5 + x6 - x1 - 2 * x4) := by
    unfold d4 deltaX4; ring
  have hd4_lb : -25 < d4 := by
    have hcr : -(23504 / 10000 : ℝ) * (23504 / 10000) ≤ (x5 - x3) * (x2 - x6) := by
      have h1a : -(23504 / 10000 : ℝ) ≤ x5 - x3 := by linarith
      have h1b : x5 - x3 ≤ 23504 / 10000 := by linarith
      have h2a : -(23504 / 10000 : ℝ) ≤ x2 - x6 := by linarith
      have h2b : x2 - x6 ≤ 23504 / 10000 := by linarith
      by_cases h : 0 ≤ x5 - x3 <;> nlinarith only [h, h1a, h1b, h2a, h2b]
    nlinarith only [hd4_eq, hcr, hx1.1, hx1.2, hx2.1, hx3.1, hx4.2, hx5.1, hx6.1]
  have hd4_lb2 : -(u1 + u2) < 3 * d4 := by nlinarith only [hu1_lo, hu2_lo, hx1.1, hx1.2, hd4_lb]
  have hd4_sq : 9 * d4 ^ 2 < (u1 + u2) ^ 2 := by nlinarith only [hd4_ub, hd4_lb2]
  -- Step 4: u1 * u2 > 2 * d4^2 => 4 * x1 * deltaX > d4^2 => |t| < 1
  have hu12_gt : 2 * d4 ^ 2 < u1 * u2 := by nlinarith only [hdiff_sq, hd4_sq]
  have hid : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + d4 ^ 2 = u1 * u2 := by
    unfold u1 u2 d4 upsX deltaX deltaX4; ring
  have hsq_lt : d4 ^ 2 < (y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2)) ^ 2 := by
    have hsqrt_sq : Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) ^ 2 = deltaX x1 x2 x3 x4 x5 x6 :=
      Real.sq_sqrt (le_of_lt hd)
    have hrhs : (y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2)) ^ 2 =
        4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by
      calc (y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2)) ^ 2
          = 4 * (y1 * y1) * Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) ^ 2 := by ring
        _ = 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by rw [hsqrt_sq]
    linarith
  have hden_pos : 0 < y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2) := by
    have hy1_pos : 0 < y1 := by linarith
    have hs : 0 < Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) := Real.sqrt_pos.mpr hd
    positivity
  have hd4_lt : d4 < y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2) := by nlinarith only [hsq_lt, hden_pos]
  have hd4_gt : -(y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2)) < d4 := by nlinarith only [hsq_lt, hden_pos]
  have hinv_pos : 0 < (y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2))⁻¹ := inv_pos.mpr hden_pos
  have hmul_inv : y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2) *
      (y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2))⁻¹ = 1 :=
    mul_inv_cancel₀ (ne_of_gt hden_pos)
  constructor <;> nlinarith only [hd4_lt, hd4_gt, hinv_pos, hmul_inv]

private theorem lpDeltaCond_of_sub252 {root : CBox6}
    (hsub : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25) :
    LpDeltaCond root := by
  refine ⟨fun x hx i => by linarith [(hsub x hx i).1], fun x hx => ?_, fun x hx k hk => ?_, fun x hx k hk => ?_⟩
  · exact deltaY_pos_of_252 (hsub x hx 0) (hsub x hx 1) (hsub x hx 2) (hsub x hx 3) (hsub x hx 4) (hsub x hx 5)
  · have hb := hsub x hx
    have hd : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
      deltaY_pos_of_252 (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5)
    match k with
    | 0 => simpa [cycPerm, deltaXY] using (abs_t_lt_one_of_252 (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5) hd).2
    | 1 =>
      have hd1 : deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = deltaXY x := by
        unfold deltaXY deltaX; ring
      have h1 := (abs_t_lt_one_of_252 (hb 1) (hb 2) (hb 0) (hb 4) (hb 5) (hb 3) (by rw [hd1]; exact hd)).2
      simpa [cycPerm, hd1] using h1
    | 2 =>
      have hd2 : deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) = deltaXY x := by
        unfold deltaXY deltaX; ring
      have h2 := (abs_t_lt_one_of_252 (hb 2) (hb 0) (hb 1) (hb 5) (hb 3) (hb 4) (by rw [hd2]; exact hd)).2
      simpa [cycPerm, hd2] using h2
    | _ + 3 => omega
  · have hb := hsub x hx
    have hd : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
      deltaY_pos_of_252 (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5)
    match k with
    | 0 => simpa [cycPerm, deltaXY] using (abs_t_lt_one_of_252 (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5) hd).1
    | 1 =>
      have hd1 : deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = deltaXY x := by
        unfold deltaXY deltaX; ring
      have h1 := (abs_t_lt_one_of_252 (hb 1) (hb 2) (hb 0) (hb 4) (hb 5) (hb 3) (by rw [hd1]; exact hd)).1
      simpa [cycPerm, hd1] using h1
    | 2 =>
      have hd2 : deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) = deltaXY x := by
        unfold deltaXY deltaX; ring
      have h2 := (abs_t_lt_one_of_252 (hb 2) (hb 0) (hb 1) (hb 5) (hb 3) (hb 4) (by rw [hd2]; exact hd)).1
      simpa [cycPerm, hd2] using h2
    | _ + 3 => omega

private theorem twoEulerAY_pos_of_252 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < twoEulerAY y1 y2 y3 y4 y5 y6 := by
  unfold twoEulerAY
  have h12 : 4 ≤ y1 * y2 := by nlinarith
  have h123 : 8 ≤ y1 * (y2 * y3) := by nlinarith
  have ha1 : 1 ≤ y2 * y2 + y3 * y3 - y4 * y4 := by nlinarith
  have ha2 : 1 ≤ y1 * y1 + y3 * y3 - y5 * y5 := by nlinarith
  have ha3 : 1 ≤ y1 * y1 + y2 * y2 - y6 * y6 := by nlinarith
  nlinarith

private theorem sqrt8_le_hi : sqrt8 ≤ (2828427124747 : ℝ) / 1000000000000 := by
  unfold sqrt8
  rw [Real.sqrt_le_iff]
  constructor <;> norm_num

private theorem lo_le_sqrt8 : (2828427124746 : ℝ) / 1000000000000 ≤ sqrt8 := by
  unfold sqrt8
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-! ## 2. Wave W0 Theorem 1: `nliLp_3862621143_side` (`lpIneqStatement_098`) -/

theorem lpW0_3862621143_side : lpIneqStatement_098 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hh0 : (2 : ℝ) * h0 = 63 / 25 := by unfold h0; norm_num
  have h301 : (3.01 : ℝ) = 301 / 100 := by norm_num
  rw [hh0] at hy1 hy2 hy3 hy4 hy5 hy6
  rw [h301] at hy5
  -- Cast `a98` and `c98`
  have ha98 : (qrToQ a98 : ℝ) = -(453 / 1000 : ℝ) := by
    unfold a98 qrToQ; norm_num [Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]
  have hc98 : (qrToQ c98 : ℝ) = 777 / 2000 := by
    unfold c98 qrToQ; norm_num [Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]
  -- Stage 1: clean_y5(+) pins y5 = 63/25
  have hs1 := cleanDeriv_pos_of_tree 1 false a98 box98_s1 [] tree98_s1
    (fun x hx i => by
      have hi := hx i
      fin_cases i <;>
        (dsimp [box98_s1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; linarith))
    cert98_s1
  have hmono_y5 : MonotoneOn (fun c => taum y1 y2 y3 y4 c y6 + (-(453 / 1000 : ℝ)) * dihY y1 y2 y3 y4 c y6)
      (Set.Icc (63 / 25) (301 / 100)) := by
    refine taumCombo_monoOn_y5 (-(453 / 1000 : ℝ)) y1 y2 y3 y4 (63 / 25) (301 / 100) y6
      (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num) ?_ ?_
    · intro c hc
      exact ⟨deltaY_pos_of_301 hy1 hy2 hy3 hy4 hc hy6,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩
    · intro c hc
      have hmem : (tBox box98_s1).mem (vec6 y1 y2 y3 y4 c y6) := fun i => by
        fin_cases i <;>
          (dsimp [box98_s1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num;
           first | exact hy1 | exact hy2 | exact hy3 | exact hy4 | exact hy6 | exact ⟨le_of_lt hc.1, le_of_lt hc.2⟩)
      have hp := hs1 (vec6 y1 y2 y3 y4 c y6) hmem (fun _ h => by cases h)
      simpa [cleanDerivTarget, vec6, ha98] using hp
  have hle1 : taum y1 y2 y3 y4 (63 / 25) y6 + (-(453 / 1000 : ℝ)) * dihY y1 y2 y3 y4 (63 / 25) y6 ≤
      taum y1 y2 y3 y4 y5 y6 + (-(453 / 1000 : ℝ)) * dihY y1 y2 y3 y4 y5 y6 :=
    hmono_y5 ⟨le_refl _, by norm_num⟩ hy5 hy5.1
  -- Stage 2: clean_y6(+) pins y6 = 2
  have hs2 := cleanDeriv_pos_of_tree 2 false a98 box98_s2 [] tree98_s2
    (fun x hx i => by
      have hi := hx i
      fin_cases i <;>
        (dsimp [box98_s2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; linarith))
    cert98_s2
  have hmono_y6 : MonotoneOn (fun c => taum y1 y2 y3 y4 (63 / 25) c + (-(453 / 1000 : ℝ)) * dihY y1 y2 y3 y4 (63 / 25) c)
      (Set.Icc 2 (63 / 25)) := by
    refine taumCombo_monoOn_y6 (-(453 / 1000 : ℝ)) y1 y2 y3 y4 (63 / 25) 2 (63 / 25)
      (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num) ?_ ?_
    · intro c hc
      exact ⟨deltaY_pos_of_252 hy1 hy2 hy3 hy4 ⟨by norm_num, le_refl _⟩ hc,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩
    · intro c hc
      have hmem : (tBox box98_s2).mem (vec6 y1 y2 y3 y4 (63 / 25) c) := fun i => by
        fin_cases i <;>
          (dsimp [box98_s2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR];
           norm_num <;> (first | exact hy1 | exact hy2 | exact hy3 | exact hy4 | exact ⟨le_of_lt hc.1, le_of_lt hc.2⟩))
      have hp := hs2 (vec6 y1 y2 y3 y4 (63 / 25) c) hmem (fun _ h => by cases h)
      simpa [cleanDerivTarget, vec6, ha98] using hp
  have hle2 : taum y1 y2 y3 y4 (63 / 25) 2 + (-(453 / 1000 : ℝ)) * dihY y1 y2 y3 y4 (63 / 25) 2 ≤
      taum y1 y2 y3 y4 (63 / 25) y6 + (-(453 / 1000 : ℝ)) * dihY y1 y2 y3 y4 (63 / 25) y6 :=
    hmono_y6 ⟨le_refl _, by norm_num⟩ hy6 hy6.1
  -- Stage 3: dirty_y2(+) pins y2 = 2
  have hcond3 : LpDeltaCond box98_s3 := lpDeltaCond_of_sub252 fun x hx i => by
    have hi := hx i
    fin_cases i <;>
      (dsimp [box98_s3, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi;
       exact ⟨by linarith, by linarith⟩)
  have hs3 := dirtyDeriv_pos_of_tree 1 false a98 box98_s3 [] tree98_s3 hcond3 cert98_s3
  have hmono_y2 : MonotoneOn (fun c => taum y1 c y3 y4 (63 / 25) 2 + (-(453 / 1000 : ℝ)) * dihY y1 c y3 y4 (63 / 25) 2)
      (Set.Icc 2 (63 / 25)) := by
    refine taumCombo_monoOn_y2 (-(453 / 1000 : ℝ)) y1 2 (63 / 25) y3 y4 (63 / 25) 2
      (by linarith) (by linarith) (by norm_num) ?_ ?_
    · intro c hc
      exact ⟨deltaY_pos_of_252 hy1 hc hy3 hy4 ⟨by norm_num, le_refl _⟩ ⟨le_refl _, by norm_num⟩,
        upsX_pos_of_tri (by linarith [hc.1]) (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]),
        upsX_pos_of_tri (by linarith) (by linarith [hc.1]) (by norm_num) (by linarith [hc.1]) (by linarith [hc.1]) (by linarith [hc.2])⟩
    · intro c hc
      have hmem : (tBox box98_s3).mem (vec6 y1 c y3 y4 (63 / 25) 2) := fun i => by
        fin_cases i <;>
          (dsimp [box98_s3, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR];
           norm_num <;> (first | exact hy1 | exact hc | exact hy3 | exact hy4))
      have hp := hs3 (vec6 y1 c y3 y4 (63 / 25) 2) hmem (fun _ h => by cases h)
      simpa [dirtyDerivTarget, vec6, ha98] using hp
  have hle3 : taum y1 2 y3 y4 (63 / 25) 2 + (-(453 / 1000 : ℝ)) * dihY y1 2 y3 y4 (63 / 25) 2 ≤
      taum y1 y2 y3 y4 (63 / 25) 2 + (-(453 / 1000 : ℝ)) * dihY y1 y2 y3 y4 (63 / 25) 2 :=
    hmono_y2 ⟨le_refl _, by norm_num⟩ hy2 hy2.1
  -- Stage 4: dirty_y3(+) pins y3 = 2
  have hcond4 : LpDeltaCond box98_s4 := lpDeltaCond_of_sub252 fun x hx i => by
    have hi := hx i
    fin_cases i <;>
      (dsimp [box98_s4, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi;
       exact ⟨by linarith, by linarith⟩)
  have hs4 := dirtyDeriv_pos_of_tree 2 false a98 box98_s4 [] tree98_s4 hcond4 cert98_s4
  have hmono_y3 : MonotoneOn (fun c => taum y1 2 c y4 (63 / 25) 2 + (-(453 / 1000 : ℝ)) * dihY y1 2 c y4 (63 / 25) 2)
      (Set.Icc 2 (63 / 25)) := by
    refine taumCombo_monoOn_y3 (-(453 / 1000 : ℝ)) y1 2 2 (63 / 25) y4 (63 / 25) 2
      (by linarith) (by norm_num) (by norm_num) ?_ ?_
    · intro c hc
      exact ⟨deltaY_pos_of_252 hy1 ⟨le_refl _, by norm_num⟩ hc hy4 ⟨by norm_num, le_refl _⟩ ⟨le_refl _, by norm_num⟩,
        upsX_pos_of_tri (by linarith) (by linarith [hc.1]) (by norm_num) (by linarith [hc.1]) (by linarith [hc.1]) (by linarith [hc.2]),
        upsX_pos_of_tri (by norm_num) (by linarith [hc.1]) (by linarith) (by linarith [hc.1]) (by linarith [hc.1]) (by linarith [hc.2])⟩
    · intro c hc
      have hmem : (tBox box98_s4).mem (vec6 y1 2 c y4 (63 / 25) 2) := fun i => by
        fin_cases i <;>
          (dsimp [box98_s4, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR];
           norm_num <;> (first | exact hy1 | exact hc | exact hy4))
      have hp := hs4 (vec6 y1 2 c y4 (63 / 25) 2) hmem (fun _ h => by cases h)
      simpa [dirtyDerivTarget, vec6, ha98] using hp
  have hle4 : taum y1 2 2 y4 (63 / 25) 2 + (-(453 / 1000 : ℝ)) * dihY y1 2 2 y4 (63 / 25) 2 ≤
      taum y1 2 y3 y4 (63 / 25) 2 + (-(453 / 1000 : ℝ)) * dihY y1 2 y3 y4 (63 / 25) 2 :=
    hmono_y3 ⟨le_refl _, by norm_num⟩ hy3 hy3.1
  -- Stage 5: 2D EulerTaum certificate on (y1, 2, 2, y4, 63/25, 2)
  have hsub5 : ∀ x, (tBox box98_s5).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25 := fun x hx i => by
    have hi := hx i
    fin_cases i <;>
      (dsimp [box98_s5, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi;
       exact ⟨by linarith, by linarith⟩)
  have hs5 := eulerTaum_pos_of_tree a98 c98 cyZero box98_s5 [] tree98_s5
    (lpDeltaCond_of_sub252 hsub5)
    (fun x hx => upsX_pos_of_tri (by linarith [(hsub5 x hx 0).1]) (by linarith [(hsub5 x hx 1).1]) (by linarith [(hsub5 x hx 5).1])
      (by linarith [(hsub5 x hx 0).1, (hsub5 x hx 1).1, (hsub5 x hx 5).2])
      (by linarith [(hsub5 x hx 0).2, (hsub5 x hx 1).1, (hsub5 x hx 5).1])
      (by linarith [(hsub5 x hx 0).1, (hsub5 x hx 1).2, (hsub5 x hx 5).1]))
    (fun x hx => upsX_pos_of_tri (by linarith [(hsub5 x hx 1).1]) (by linarith [(hsub5 x hx 2).1]) (by linarith [(hsub5 x hx 3).1])
      (by linarith [(hsub5 x hx 1).1, (hsub5 x hx 2).1, (hsub5 x hx 3).2])
      (by linarith [(hsub5 x hx 1).2, (hsub5 x hx 2).1, (hsub5 x hx 3).1])
      (by linarith [(hsub5 x hx 1).1, (hsub5 x hx 2).2, (hsub5 x hx 3).1]))
    (fun x hx => upsX_pos_of_tri (by linarith [(hsub5 x hx 0).1]) (by linarith [(hsub5 x hx 2).1]) (by linarith [(hsub5 x hx 4).1])
      (by linarith [(hsub5 x hx 0).1, (hsub5 x hx 2).1, (hsub5 x hx 4).2])
      (by linarith [(hsub5 x hx 0).2, (hsub5 x hx 2).1, (hsub5 x hx 4).1])
      (by linarith [(hsub5 x hx 0).1, (hsub5 x hx 2).2, (hsub5 x hx 4).1]))
    (fun x hx => twoEulerAY_pos_of_252 (hsub5 x hx 0) (hsub5 x hx 1) (hsub5 x hx 2) (hsub5 x hx 3) (hsub5 x hx 4) (hsub5 x hx 5))
    cert98_s5
  have hmem5 : (tBox box98_s5).mem (vec6 y1 2 2 y4 (63 / 25) 2) := fun i => by
    fin_cases i <;>
      (dsimp [box98_s5, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR];
       norm_num <;> (first | exact hy1 | exact hy4))
  have hpos5 := hs5 (vec6 y1 2 2 y4 (63 / 25) 2) hmem5 (fun _ h => by cases h)
  have hcy0 : ∀ i : Fin 6, (qrToQ (cyZero i) : ℝ) = 0 := fun i => by
    fin_cases i <;> (dsimp [cyZero, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
  simp only [eulerTaumTarget, vec6, ha98, hc98, hcy0, mul_zero, Finset.sum_const_zero, add_zero] at hpos5
  have hlit1 : (0.453 : ℝ) = 453 / 1000 := by norm_num
  have hlit2 : (0.777 : ℝ) / 2 = 777 / 2000 := by norm_num
  have hlit0 : (0.0 : ℝ) = 0 := by norm_num
  rw [hlit1, hlit2, hlit0]
  linarith

/-! ## 3. Wave W0 Theorem 2: `nliLp_4667071578` (`lpIneqStatement_086`) -/

theorem lpW0_4667071578 : lpIneqStatement_086 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have h20 : (2.0 : ℝ) = 2 := by norm_num
  have h252 : (2.52 : ℝ) = 63 / 25 := by norm_num
  rw [h20, h252] at hy1 hy2 hy3 hy4 hy5 hy6
  have ha86 : (qrToQ a86 : ℝ) = -(507 / 1000 : ℝ) := by
    unfold a86 qrToQ; norm_num [Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]
  have hc86 : (qrToQ c86 : ℝ) = 181 / 250 := by
    unfold c86 qrToQ; norm_num [Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]
  -- Stage 1: clean_y5(+) on [2, 63/25]^6 pins BOTH y5 = 2 and (via Z_2 wing symmetry) y6 = 2!
  have hs1 := cleanDeriv_pos_of_tree 1 false a86 box86_s1 [] tree86_s1
    (fun x hx i => by
      have hi := hx i
      fin_cases i <;>
        (dsimp [box86_s1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; linarith))
    cert86_s1
  have hmono_y5_any : ∀ a1 a2 a3 a4 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) →
      (2 ≤ a3 ∧ a3 ≤ 63 / 25) → (2 ≤ a4 ∧ a4 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) →
      MonotoneOn (fun c => taum a1 a2 a3 a4 c a6 + (-(507 / 1000 : ℝ)) * dihY a1 a2 a3 a4 c a6) (Set.Icc 2 (63 / 25)) := by
    intro a1 a2 a3 a4 a6 ha1 ha2 ha3 ha4 ha6
    refine taumCombo_monoOn_y5 (-(507 / 1000 : ℝ)) a1 a2 a3 a4 2 (63 / 25) a6
      (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num) ?_ ?_
    · intro c hc
      exact ⟨deltaY_pos_of_252 ha1 ha2 ha3 ha4 hc ha6,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩
    · intro c hc
      have hmem : (tBox box86_s1).mem (vec6 a1 a2 a3 a4 c a6) := fun i => by
        fin_cases i <;>
          (dsimp [box86_s1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num;
           first | exact ha1 | exact ha2 | exact ha3 | exact ha4 | exact ha6 | exact ⟨le_of_lt hc.1, le_of_lt hc.2⟩)
      have hp := hs1 (vec6 a1 a2 a3 a4 c a6) hmem (fun _ h => by cases h)
      simpa [cleanDerivTarget, vec6, ha86] using hp
  have hle1a : taum y1 y2 y3 y4 2 y6 + (-(507 / 1000 : ℝ)) * dihY y1 y2 y3 y4 2 y6 ≤
      taum y1 y2 y3 y4 y5 y6 + (-(507 / 1000 : ℝ)) * dihY y1 y2 y3 y4 y5 y6 :=
    hmono_y5_any y1 y2 y3 y4 y6 hy1 hy2 hy3 hy4 hy6 ⟨le_refl _, by norm_num⟩ hy5 hy5.1
  have hle1b : taum y1 y2 y3 y4 2 2 + (-(507 / 1000 : ℝ)) * dihY y1 y2 y3 y4 2 2 ≤
      taum y1 y2 y3 y4 2 y6 + (-(507 / 1000 : ℝ)) * dihY y1 y2 y3 y4 2 y6 := by
    rw [taumCombo_wing _ y1 y2 y3 y4 2 2, taumCombo_wing _ y1 y2 y3 y4 2 y6]
    exact hmono_y5_any y1 y3 y2 y4 2 hy1 hy3 hy2 hy4 ⟨le_refl _, by norm_num⟩ ⟨le_refl _, by norm_num⟩ hy6 hy6.1
  -- Stage 2: dirty_y2(+) on [2, 63/25]^4 x {2}^2 pins BOTH y2 = 2 and (via Z_2 wing symmetry) y3 = 2!
  have hcond2 : LpDeltaCond box86_s2 := lpDeltaCond_of_sub252 fun x hx i => by
    have hi := hx i
    fin_cases i <;>
      (dsimp [box86_s2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi;
       exact ⟨by linarith, by linarith⟩)
  have hs2 := dirtyDeriv_pos_of_tree 1 false a86 box86_s2 [] tree86_s2 hcond2 cert86_s2
  have hmono_y2_any : ∀ a1 a3 a4 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → (2 ≤ a4 ∧ a4 ≤ 63 / 25) →
      MonotoneOn (fun c => taum a1 c a3 a4 2 2 + (-(507 / 1000 : ℝ)) * dihY a1 c a3 a4 2 2) (Set.Icc 2 (63 / 25)) := by
    intro a1 a3 a4 ha1 ha3 ha4
    refine taumCombo_monoOn_y2 (-(507 / 1000 : ℝ)) a1 2 (63 / 25) a3 a4 2 2
      (by linarith) (by linarith) (by norm_num) ?_ ?_
    · intro c hc
      exact ⟨deltaY_pos_of_252 ha1 hc ha3 ha4 ⟨le_refl _, by norm_num⟩ ⟨le_refl _, by norm_num⟩,
        upsX_pos_of_tri (by linarith [hc.1]) (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]),
        upsX_pos_of_tri (by linarith) (by linarith [hc.1]) (by norm_num) (by linarith [hc.1]) (by linarith [hc.1]) (by linarith [hc.2])⟩
    · intro c hc
      have hmem : (tBox box86_s2).mem (vec6 a1 c a3 a4 2 2) := fun i => by
        fin_cases i <;>
          (dsimp [box86_s2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR];
           norm_num <;> (first | exact ha1 | exact hc | exact ha3 | exact ha4))
      have hp := hs2 (vec6 a1 c a3 a4 2 2) hmem (fun _ h => by cases h)
      simpa [dirtyDerivTarget, vec6, ha86] using hp
  have hle2a : taum y1 2 y3 y4 2 2 + (-(507 / 1000 : ℝ)) * dihY y1 2 y3 y4 2 2 ≤
      taum y1 y2 y3 y4 2 2 + (-(507 / 1000 : ℝ)) * dihY y1 y2 y3 y4 2 2 :=
    hmono_y2_any y1 y3 y4 hy1 hy3 hy4 ⟨le_refl _, by norm_num⟩ hy2 hy2.1
  have hle2b : taum y1 2 2 y4 2 2 + (-(507 / 1000 : ℝ)) * dihY y1 2 2 y4 2 2 ≤
      taum y1 2 y3 y4 2 2 + (-(507 / 1000 : ℝ)) * dihY y1 2 y3 y4 2 2 := by
    rw [taumCombo_wing _ y1 2 2 y4 2 2, taumCombo_wing _ y1 2 y3 y4 2 2]
    exact hmono_y2_any y1 2 y4 hy1 ⟨le_refl _, by norm_num⟩ hy4 ⟨le_refl _, by norm_num⟩ hy3 hy3.1
  -- Stage 3: clean_y4(-) pins y4 = 63/25
  have hs3 := cleanDeriv_pos_of_tree 0 true a86 box86_s3 [] tree86_s3
    (fun x hx i => by
      have hi := hx i
      fin_cases i <;>
        (dsimp [box86_s3, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi; linarith))
    cert86_s3
  have hanti_y4 : AntitoneOn (fun c => taum y1 2 2 c 2 2 + (-(507 / 1000 : ℝ)) * dihY y1 2 2 c 2 2)
      (Set.Icc 2 (63 / 25)) := by
    refine taumCombo_antiOn_y4 (-(507 / 1000 : ℝ)) y1 2 2 2 (63 / 25) 2 2
      (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · intro c hc
      exact ⟨deltaY_pos_of_252 hy1 ⟨le_refl _, by norm_num⟩ ⟨le_refl _, by norm_num⟩ hc ⟨le_refl _, by norm_num⟩ ⟨le_refl _, by norm_num⟩,
        upsX_pos_of_tri (by norm_num) (by norm_num) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩
    · intro c hc
      have hmem : (tBox box86_s3).mem (vec6 y1 2 2 c 2 2) := fun i => by
        fin_cases i <;>
          (dsimp [box86_s3, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR];
           norm_num <;> (first | exact hy1 | exact ⟨le_of_lt hc.1, le_of_lt hc.2⟩))
      have hp := hs3 (vec6 y1 2 2 c 2 2) hmem (fun _ h => by cases h)
      simp [cleanDerivTarget, vec6, ha86] at hp
      linarith
  have hle3 : taum y1 2 2 (63 / 25) 2 2 + (-(507 / 1000 : ℝ)) * dihY y1 2 2 (63 / 25) 2 2 ≤
      taum y1 2 2 y4 2 2 + (-(507 / 1000 : ℝ)) * dihY y1 2 2 y4 2 2 :=
    hanti_y4 hy4 ⟨by norm_num, le_refl _⟩ hy4.2
  -- Stage 4: 1D EulerTaum certificate on (y1, 2, 2, 63/25, 2, 2)
  have hsub4 : ∀ x, (tBox box86_s4).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25 := fun x hx i => by
    have hi := hx i
    fin_cases i <;>
      (dsimp [box86_s4, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR] at hi ⊢; norm_num at hi;
       exact ⟨by linarith, by linarith⟩)
  have hs4 := eulerTaum_pos_of_tree a86 c86 cyZero86 box86_s4 [] tree86_s4
    (lpDeltaCond_of_sub252 hsub4)
    (fun x hx => upsX_pos_of_tri (by linarith [(hsub4 x hx 0).1]) (by linarith [(hsub4 x hx 1).1]) (by linarith [(hsub4 x hx 5).1])
      (by linarith [(hsub4 x hx 0).1, (hsub4 x hx 1).1, (hsub4 x hx 5).2])
      (by linarith [(hsub4 x hx 0).2, (hsub4 x hx 1).1, (hsub4 x hx 5).1])
      (by linarith [(hsub4 x hx 0).1, (hsub4 x hx 1).2, (hsub4 x hx 5).1]))
    (fun x hx => upsX_pos_of_tri (by linarith [(hsub4 x hx 1).1]) (by linarith [(hsub4 x hx 2).1]) (by linarith [(hsub4 x hx 3).1])
      (by linarith [(hsub4 x hx 1).1, (hsub4 x hx 2).1, (hsub4 x hx 3).2])
      (by linarith [(hsub4 x hx 1).2, (hsub4 x hx 2).1, (hsub4 x hx 3).1])
      (by linarith [(hsub4 x hx 1).1, (hsub4 x hx 2).2, (hsub4 x hx 3).1]))
    (fun x hx => upsX_pos_of_tri (by linarith [(hsub4 x hx 0).1]) (by linarith [(hsub4 x hx 2).1]) (by linarith [(hsub4 x hx 4).1])
      (by linarith [(hsub4 x hx 0).1, (hsub4 x hx 2).1, (hsub4 x hx 4).2])
      (by linarith [(hsub4 x hx 0).2, (hsub4 x hx 2).1, (hsub4 x hx 4).1])
      (by linarith [(hsub4 x hx 0).1, (hsub4 x hx 2).2, (hsub4 x hx 4).1]))
    (fun x hx => twoEulerAY_pos_of_252 (hsub4 x hx 0) (hsub4 x hx 1) (hsub4 x hx 2) (hsub4 x hx 3) (hsub4 x hx 4) (hsub4 x hx 5))
    cert86_s4
  have hmem4 : (tBox box86_s4).mem (vec6 y1 2 2 (63 / 25) 2 2) := fun i => by
    fin_cases i <;>
      (dsimp [box86_s4, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR];
       norm_num <;> (first | exact hy1))
  have hpos4 := hs4 (vec6 y1 2 2 (63 / 25) 2 2) hmem4 (fun _ h => by cases h)
  have hcy0 : ∀ i : Fin 6, (qrToQ (cyZero86 i) : ℝ) = 0 := fun i => by
    fin_cases i <;> (dsimp [cyZero86, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
  simp only [eulerTaumTarget, vec6, ha86, hc86, hcy0, mul_zero, Finset.sum_const_zero, add_zero] at hpos4
  have hlit1 : (0.507 : ℝ) = 507 / 1000 := by norm_num
  have hlit2 : (0.724 : ℝ) = 181 / 250 := by norm_num
  have hlit0 : (0.0 : ℝ) = 0 := by norm_num
  rw [hlit1, hlit2, hlit0]
  linarith

/-! ## 4. Wave W0 Theorems 3–5: `nliLp_181212899_1` (CosElim) + `181212899_3/5` (0-Leaf Boundary) -/

theorem lpW0_181212899_1 : lpIneqStatement_048 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have h20 : (2.0 : ℝ) = 2 := by norm_num
  have h252 : (2.52 : ℝ) = 63 / 25 := by norm_num
  rw [h20, h252] at hy1 hy2 hy3 hy6
  rw [h252] at hy4 hy5
  have hs8hi := sqrt8_le_hi
  have hy4_hi : y4 ≤ (2828427124747 : ℝ) / 1000000000000 := le_trans hy4.2 hs8hi
  have hy5_hi : y5 ≤ (2828427124747 : ℝ) / 1000000000000 := le_trans hy5.2 hs8hi
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  set L : ℝ := (5687 / 2500 : ℝ) +
    ((133 / 500 : ℝ) * y1 + (-(57 / 100 : ℝ)) * y2 + (-(59 / 200 : ℝ)) * y3 +
     (149 / 200 : ℝ) * y4 + (-(77 / 200 : ℝ)) * y5 + (-(67 / 250 : ℝ)) * y6)
  -- Dispatch `x` to the matching shard among `Cert181212899S0..S6`
  have hpos_cert : 0 < cosElimTarget 0 false (5687 / 2500)
      (vec6 (133 / 500) (-(57 / 100)) (-(59 / 200)) (149 / 200) (-(77 / 200)) (-(67 / 250)))
      (3 / 200000000000) x := by
    have hrun : ∀ (Lc0 : OxI.QR) (Ly : Fin 6 → OxI.QR) (rem : OxI.QR) (b : CBox6) (t : LpTree),
        (qrToQ Lc0 : ℝ) = 5687 / 2500 →
        (fun i => (qrToQ (Ly i) : ℝ)) = vec6 (133 / 500) (-(57 / 100)) (-(59 / 200)) (149 / 200) (-(77 / 200)) (-(67 / 250)) →
        (qrToQ rem : ℝ) = 3 / 200000000000 →
        checkLpTree (mkCosElimAdapter 0 false Lc0 Ly rem) [] b t = true →
        (tBox b).mem x →
        0 < cosElimTarget 0 false (5687 / 2500)
          (vec6 (133 / 500) (-(57 / 100)) (-(59 / 200)) (149 / 200) (-(77 / 200)) (-(67 / 250)))
          (3 / 200000000000) x := by
      intro Lc0 Ly rem b t hLc hLy hRm hchk hmem
      have hp := cosElim_pos_of_tree 0 false Lc0 Ly rem b [] t hchk x hmem (fun _ h => by cases h)
      rwa [hLc, hLy, hRm] at hp
    have hLy_cast : ∀ (Ly : Fin 6 → OxI.QR),
        Ly = vec6 ⟨133, 499⟩ ⟨-57, 99⟩ ⟨-59, 199⟩ ⟨149, 199⟩ ⟨-77, 199⟩ ⟨-67, 249⟩ →
        (fun i => (qrToQ (Ly i) : ℝ)) = vec6 (133 / 500) (-(57 / 100)) (-(59 / 200)) (149 / 200) (-(77 / 200)) (-(67 / 250)) := by
      intro Ly h; subst h; funext i
      fin_cases i <;> (dsimp [vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num)
    have hLc_cast : (qrToQ ⟨5687, 2499⟩ : ℝ) = 5687 / 2500 := by
      dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
    have hRm_cast : (qrToQ ⟨3, 199999999999⟩ : ℝ) = 3 / 200000000000 := by
      dsimp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num
    by_cases c0 : y1 ≤ 113 / 50
    · by_cases c1 : y2 ≤ 113 / 50
      · by_cases c5 : y6 ≤ 113 / 50
        · by_cases c2 : y3 ≤ 113 / 50
          · exact hrun Lc0_48_s0 Ly_48_s0 rem_48_s0 box48_s0 tree48_s0 hLc_cast (hLy_cast _ rfl) hRm_cast cert48_s0 fun i => by
              fin_cases i <;>
                (dsimp [x, box48_s0, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num;
                 first | exact ⟨hy1.1, c0⟩ | exact ⟨hy2.1, c1⟩ | exact ⟨hy3.1, c2⟩ | exact ⟨hy4.1, hy4_hi⟩ | exact ⟨hy5.1, hy5_hi⟩ | exact ⟨hy6.1, c5⟩)
          · exact hrun Lc0_48_s1 Ly_48_s1 rem_48_s1 box48_s1 tree48_s1 hLc_cast (hLy_cast _ rfl) hRm_cast cert48_s1 fun i => by
              fin_cases i <;>
                (dsimp [x, box48_s1, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num;
                 first | exact ⟨hy1.1, c0⟩ | exact ⟨hy2.1, c1⟩ | exact ⟨le_of_not_ge c2, hy3.2⟩ | exact ⟨hy4.1, hy4_hi⟩ | exact ⟨hy5.1, hy5_hi⟩ | exact ⟨hy6.1, c5⟩)
        · exact hrun Lc0_48_s2 Ly_48_s2 rem_48_s2 box48_s2 tree48_s2 hLc_cast (hLy_cast _ rfl) hRm_cast cert48_s2 fun i => by
            fin_cases i <;>
              (dsimp [x, box48_s2, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num;
               first | exact ⟨hy1.1, c0⟩ | exact ⟨hy2.1, c1⟩ | exact hy3 | exact ⟨hy4.1, hy4_hi⟩ | exact ⟨hy5.1, hy5_hi⟩ | exact ⟨le_of_not_ge c5, hy6.2⟩)
      · exact hrun Lc0_48_s3 Ly_48_s3 rem_48_s3 box48_s3 tree48_s3 hLc_cast (hLy_cast _ rfl) hRm_cast cert48_s3 fun i => by
          fin_cases i <;>
            (dsimp [x, box48_s3, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num;
             first | exact ⟨hy1.1, c0⟩ | exact ⟨le_of_not_ge c1, hy2.2⟩ | exact hy3 | exact ⟨hy4.1, hy4_hi⟩ | exact ⟨hy5.1, hy5_hi⟩ | exact hy6)
    · by_cases c1 : y2 ≤ 113 / 50
      · by_cases c5 : y6 ≤ 113 / 50
        · exact hrun Lc0_48_s4 Ly_48_s4 rem_48_s4 box48_s4 tree48_s4 hLc_cast (hLy_cast _ rfl) hRm_cast cert48_s4 fun i => by
            fin_cases i <;>
              (dsimp [x, box48_s4, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num;
               first | exact ⟨le_of_not_ge c0, hy1.2⟩ | exact ⟨hy2.1, c1⟩ | exact hy3 | exact ⟨hy4.1, hy4_hi⟩ | exact ⟨hy5.1, hy5_hi⟩ | exact ⟨hy6.1, c5⟩)
        · exact hrun Lc0_48_s5 Ly_48_s5 rem_48_s5 box48_s5 tree48_s5 hLc_cast (hLy_cast _ rfl) hRm_cast cert48_s5 fun i => by
            fin_cases i <;>
              (dsimp [x, box48_s5, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num;
               first | exact ⟨le_of_not_ge c0, hy1.2⟩ | exact ⟨hy2.1, c1⟩ | exact hy3 | exact ⟨hy4.1, hy4_hi⟩ | exact ⟨hy5.1, hy5_hi⟩ | exact ⟨le_of_not_ge c5, hy6.2⟩)
      · exact hrun Lc0_48_s6 Ly_48_s6 rem_48_s6 box48_s6 tree48_s6 hLc_cast (hLy_cast _ rfl) hRm_cast cert48_s6 fun i => by
          fin_cases i <;>
            (dsimp [x, box48_s6, tBox, vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, Kepler.OxIslandBridge.tQR]; norm_num;
             first | exact ⟨le_of_not_ge c0, hy1.2⟩ | exact ⟨le_of_not_ge c1, hy2.2⟩ | exact hy3 | exact ⟨hy4.1, hy4_hi⟩ | exact ⟨hy5.1, hy5_hi⟩ | exact hy6)
  -- Apply `dihY_gt_of_cosElim`
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hL_lo : (74 / 100 : ℝ) ≤ L := by dsimp only [L]; linarith
  have hL_hi : L ≤ (182 / 100 : ℝ) := by dsimp only [L]; linarith
  have hL_abs : |L - Real.pi / 2| ≤ 832 / 1000 := by
    rw [abs_le]; constructor <;> linarith
  have hrem_ok : |L - Real.pi / 2| ^ 13 / 6227020800 ≤ 3 / 200000000000 := by
    have hpow : |L - Real.pi / 2| ^ 13 ≤ (832 / 1000 : ℝ) ^ 13 :=
      pow_le_pow_left₀ (abs_nonneg _) hL_abs 13
    have hnum : (832 / 1000 : ℝ) ^ 13 / 6227020800 ≤ 3 / 200000000000 := by norm_num
    linarith
  have hcert_eq : (negSinPoly11 (L - Real.pi / 2) - 3 / 200000000000) *
      (Real.sqrt (upsX (y1 * y1) (y2 * y2) (y6 * y6)) * Real.sqrt (upsX (y1 * y1) (y3 * y3) (y5 * y5))) -
      deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
      cosElimTarget 0 false (5687 / 2500)
        (vec6 (133 / 500) (-(57 / 100)) (-(59 / 200)) (149 / 200) (-(77 / 200)) (-(67 / 250)))
        (3 / 200000000000) x := by
    unfold cosElimTarget
    simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Fin.sum_univ_six, x, vec6]
    have hL_eq : (5687 / 2500 : ℝ) +
        (y1 * (133 / 500) + y2 * -(57 / 100) + y3 * -(59 / 200) +
         y4 * (149 / 200) + y5 * -(77 / 200) + y6 * -(67 / 250)) = L := by dsimp only [L]; ring
    rw [hL_eq]
  have hgt := dihY_gt_of_cosElim (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6 := y6)
    (L := L) (rem := 3 / 200000000000)
    (by linarith) (deltaY_pos_of_s8 hy1 hy2 hy3 hy4 hy5 hy6)
    (upsX_pos_of_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
    (upsX_pos_of_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
    (by linarith) (by linarith) hrem_ok (by rw [hcert_eq]; exact hpos_cert)
  -- Convert `L < dihY` to verbatim `lpIneqStatement_048` float literals
  have hl0 : (0.0 : ℝ) = 0 := by norm_num
  have hl1 : (1.448 : ℝ) = 1448 / 1000 := by norm_num
  have hl2 : (0.266 : ℝ) = 133 / 500 := by norm_num
  have hl3 : (0.295 : ℝ) = 59 / 200 := by norm_num
  have hl4 : (0.57 : ℝ) = 57 / 100 := by norm_num
  have hl5 : (0.745 : ℝ) = 149 / 200 := by norm_num
  have hl6 : (0.268 : ℝ) = 67 / 250 := by norm_num
  have hl7 : (0.385 : ℝ) = 77 / 200 := by norm_num
  rw [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, h20, h252]
  dsimp only [L] at hgt
  linarith

/-- Wave W0 Theorem 4 (`181212899_3`): 0-leaf boundary specialization `y4 = sqrt8` of `181212899_1`. -/
theorem lpW0_181212899_3 : lpIneqStatement_046 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hy4eq : y4 = sqrt8 := le_antisymm hy4.2 hy4.1
  subst hy4eq
  have h252_le_s8 : (2.52 : ℝ) ≤ sqrt8 := by
    have := lo_le_sqrt8; norm_num at this ⊢; linarith
  exact lpW0_181212899_1 y1 y2 y3 sqrt8 y5 y6 hy1 hy2 hy3 ⟨h252_le_s8, le_refl _⟩ hy5 hy6

/-- Wave W0 Theorem 5 (`181212899_5`): 0-leaf boundary specialization `y4 = 2.52` of `181212899_1`. -/
theorem lpW0_181212899_5 : lpIneqStatement_044 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hy4eq : y4 = (2.52 : ℝ) := le_antisymm hy4.2 hy4.1
  subst hy4eq
  have h252_le_s8 : (2.52 : ℝ) ≤ sqrt8 := by
    have := lo_le_sqrt8; norm_num at this ⊢; linarith
  exact lpW0_181212899_1 y1 y2 y3 (2.52 : ℝ) y5 y6 hy1 hy2 hy3 ⟨le_refl _, h252_le_s8⟩ hy5 hy6

end Kepler.Nli.Engines.LpCompact
