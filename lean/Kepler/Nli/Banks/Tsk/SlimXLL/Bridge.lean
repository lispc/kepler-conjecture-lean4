/-
Kepler.Nli.Banks.Tsk.SlimXLL.Bridge — lane `slim-tskxll-w1`.

Pure Standard Three analytic bridge closing `Kepler.Text.bank_TSKAJXYXLLIPLS`
(HOL `TSKAJXY-XLLIPLS`, ineq.hl:304) via:
  1. Pure algebraic positivity of `deltaY`, `deltaX4_2`, and face `upsX` on the 6D box.
  2. Exact V4 symmetry of `gamma4fgcy` fixing `(y1, y4)` (`σ1 : 2↔3,5↔6`, `σ2 : 2↔5,3↔6`).
  3. 6D → 2D monotonicity reduction (`DerivCert.deriv_pos`, 7 K2T leaves) pinning
     `y2 = y3 = y5 = y6 = 2` via `monotoneOn_of_deriv_nonneg` + V4 symmetry.
  4. Rationalized `halfatn` + reciprocal `d2` bridge to `Slice2DCert.slice2D_pos` (45 K2T leaves).

ZERO imports from `Kepler.Interval.Cases.TskXLL*`.
Trust: pure Standard Three (`[propext, Classical.choice, Quot.sound]`), zero sorry/admit/axiom/native_decide.
-/
import Kepler.Text.PackingAuto21
import Kepler.Text.Gamma4Deriv8
import Kepler.Text.Gamma4Val
import Kepler.Text.TaylorSecond.NLI6.AtanHalf
import Kepler.Nli.Banks.Tsk.SlimXLL.DerivCert
import Kepler.Nli.Banks.Tsk.SlimXLL.Slice2DCert

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

namespace Kepler.Nli.Banks.Tsk.SlimXLL

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6 (Box6 arctan_halfatn halfatn)
open Kepler.Text.TaylorSecond.NLI6.T11Pilot (atn2_eq_arctan)

/-! ## 1. The `TSKAJXY-XLLIPLS` box and basic algebraic bounds -/

def xllInBox (y1 y2 y3 y4 y5 y6 : ℝ) : Prop :=
  2 * hplus ≤ y1 ∧ y1 ≤ Real.sqrt 8 ∧
    2 ≤ y2 ∧ y2 ≤ 2.01 ∧ 2 ≤ y3 ∧ y3 ≤ 2.01 ∧
    2 * hplus ≤ y4 ∧ y4 ≤ 2.8 ∧ 2 ≤ y5 ∧ y5 ≤ 2.01 ∧ 2 ≤ y6 ∧ y6 ≤ 2.01

theorem xll_two_hplus : 2 * hplus = (2.6508 : ℝ) := by
  unfold hplus; norm_num

theorem xll_sqrt8_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

theorem xll_sqrt8_le_hi : Real.sqrt 8 ≤ ((1767767 : ℚ) / 625000 : ℝ) := by
  have hpos : (0 : ℝ) ≤ (1767767 : ℚ) / 625000 := by norm_num
  rw [← Real.sqrt_sq hpos]
  apply Real.sqrt_le_sqrt
  norm_num

theorem xll_sqrt8_ge_280 : (2.8 : ℝ) ≤ Real.sqrt 8 := by
  have hpos : (0 : ℝ) ≤ 2.8 := by norm_num
  rw [← Real.sqrt_sq hpos]
  apply Real.sqrt_le_sqrt
  norm_num

theorem xll_sq_ranges {y1 y2 y3 y4 y5 y6 : ℝ} (hb : xllInBox y1 y2 y3 y4 y5 y6) :
    (7.02674064 : ℝ) ≤ y1 * y1 ∧ y1 * y1 ≤ 8 ∧
      (4 : ℝ) ≤ y2 * y2 ∧ y2 * y2 ≤ 4.0401 ∧
      (4 : ℝ) ≤ y3 * y3 ∧ y3 * y3 ≤ 4.0401 ∧
      (7.02674064 : ℝ) ≤ y4 * y4 ∧ y4 * y4 ≤ 7.84 ∧
      (4 : ℝ) ≤ y5 * y5 ∧ y5 * y5 ≤ 4.0401 ∧
      (4 : ℝ) ≤ y6 * y6 ∧ y6 * y6 ≤ 4.0401 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := hb
  rw [xll_two_hplus] at h1 h4
  have hs8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hs8p : (0 : ℝ) ≤ Real.sqrt 8 := Real.sqrt_nonneg _
  refine ⟨by nlinarith, ?_, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have h := mul_le_mul h1' h1' (by linarith) hs8p
  linarith

/-- Exact algebraic decomposition of `deltaX` around `x2 = x3 = x5 = x6 = 4`. -/
private theorem deltaX_decomp (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 =
      x1 * x4 * (16 - x1 - x4 + (x2 - 4) + (x3 - 4) + (x5 - 4) + (x6 - 4))
      + x1 * ((x2 - 4) - (x3 - 4)) * ((x5 - 4) - (x6 - 4))
      - x4 * ((x2 - 4) - (x6 - 4)) * ((x3 - 4) - (x5 - 4))
      - 4 * ((x2 - 4) + (x5 - 4) - (x3 - 4) - (x6 - 4)) ^ 2
      - ((x2 - 4) * (x5 - 4) - (x3 - 4) * (x6 - 4)) *
          ((x2 - 4) + (x5 - 4) - (x3 - 4) - (x6 - 4)) := by
  unfold deltaX; ring

/-- Pure-algebraic proof of `0 < deltaY` everywhere on the 6D box. -/
theorem xll_deltaY_pos {y1 y2 y3 y4 y5 y6 : ℝ} (hb : xllInBox y1 y2 y3 y4 y5 y6) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  obtain ⟨hx1, hx1', hx2, hx2', hx3, hx3', hx4, hx4', hx5, hx5', hx6, hx6'⟩ := xll_sq_ranges hb
  unfold deltaY
  rw [deltaX_decomp]
  set x1 := y1 * y1; set x4 := y4 * y4
  set e2 := y2 * y2 - 4; set e3 := y3 * y3 - 4; set e5 := y5 * y5 - 4; set e6 := y6 * y6 - 4
  have he2 : 0 ≤ e2 ∧ e2 ≤ 0.0401 := ⟨by linarith, by linarith⟩
  have he3 : 0 ≤ e3 ∧ e3 ≤ 0.0401 := ⟨by linarith, by linarith⟩
  have he5 : 0 ≤ e5 ∧ e5 ≤ 0.0401 := ⟨by linarith, by linarith⟩
  have he6 : 0 ≤ e6 ∧ e6 ≤ 0.0401 := ⟨by linarith, by linarith⟩
  have hmain : (7.8 : ℝ) ≤ x1 * x4 * (16 - x1 - x4 + e2 + e3 + e5 + e6) := by
    have h14 : (49 : ℝ) ≤ x1 * x4 := by nlinarith
    have hsum : (0.16 : ℝ) ≤ 16 - x1 - x4 + e2 + e3 + e5 + e6 := by linarith
    nlinarith
  have ht1 : -(0.02 : ℝ) ≤ x1 * (e2 - e3) * (e5 - e6) := by
    have ha : -(0.0401 : ℝ) ≤ e2 - e3 ∧ e2 - e3 ≤ 0.0401 := ⟨by linarith, by linarith⟩
    have hb' : -(0.0401 : ℝ) ≤ e5 - e6 ∧ e5 - e6 ≤ 0.0401 := ⟨by linarith, by linarith⟩
    have hp : -(0.002 : ℝ) ≤ (e2 - e3) * (e5 - e6) := by nlinarith
    nlinarith
  have ht2 : x4 * (e2 - e6) * (e3 - e5) ≤ (0.02 : ℝ) := by
    have ha : -(0.0401 : ℝ) ≤ e2 - e6 ∧ e2 - e6 ≤ 0.0401 := ⟨by linarith, by linarith⟩
    have hb' : -(0.0401 : ℝ) ≤ e3 - e5 ∧ e3 - e5 ≤ 0.0401 := ⟨by linarith, by linarith⟩
    have hp : (e2 - e6) * (e3 - e5) ≤ (0.002 : ℝ) := by nlinarith
    nlinarith
  have ht3 : 4 * (e2 + e5 - e3 - e6) ^ 2 ≤ (0.03 : ℝ) := by
    have hs : -(0.0802 : ℝ) ≤ e2 + e5 - e3 - e6 ∧ e2 + e5 - e3 - e6 ≤ 0.0802 :=
      ⟨by linarith, by linarith⟩
    nlinarith
  have ht4 : (e2 * e5 - e3 * e6) * (e2 + e5 - e3 - e6) ≤ (0.01 : ℝ) := by
    have hp1 : 0 ≤ e2 * e5 ∧ e2 * e5 ≤ 0.002 := ⟨by nlinarith, by nlinarith⟩
    have hp2 : 0 ≤ e3 * e6 ∧ e3 * e6 ≤ 0.002 := ⟨by nlinarith, by nlinarith⟩
    have hd : -(0.002 : ℝ) ≤ e2 * e5 - e3 * e6 ∧ e2 * e5 - e3 * e6 ≤ 0.002 :=
      ⟨by linarith, by linarith⟩
    have hs : -(0.0802 : ℝ) ≤ e2 + e5 - e3 - e6 ∧ e2 + e5 - e3 - e6 ≤ 0.0802 :=
      ⟨by linarith, by linarith⟩
    nlinarith
  linarith

/-- Pure-algebraic proof of `0 < deltaX4 (y2², y3², y1², y5², y6², y4²)` on the 6D box. -/
theorem xll_deltaX4_2_pos {y1 y2 y3 y4 y5 y6 : ℝ} (hb : xllInBox y1 y2 y3 y4 y5 y6) :
    0 < deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) := by
  obtain ⟨hx1, hx1', hx2, hx2', hx3, hx3', hx4, hx4', hx5, hx5', hx6, hx6'⟩ := xll_sq_ranges hb
  unfold deltaX4
  have h14 : (49 : ℝ) ≤ (y1 * y1) * (y4 * y4) := by nlinarith
  have h23 : -(0.4 : ℝ) ≤ (y1 * y1) * (y2 * y2 - y3 * y3) := by nlinarith
  have h26 : -(0.4 : ℝ) ≤ (y4 * y4) * (y2 * y2 - y6 * y6) := by nlinarith
  nlinarith

/-- Hence `d2 < π / 2` everywhere on the 6D box. -/
theorem xll_dih2_lt_pi_div_two {y1 y2 y3 y4 y5 y6 : ℝ} (hb : xllInBox y1 y2 y3 y4 y5 y6) :
    dihY y2 y3 y1 y5 y6 y4 < Real.pi / 2 := by
  have hd : 0 < deltaY y2 y3 y1 y5 y6 y4 := by
    rw [g4d_deltaY_p231564]; exact xll_deltaY_pos hb
  have hd4 : 0 < deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) :=
    xll_deltaX4_2_pos hb
  have hy2 : (0 : ℝ) < y2 * y2 := by nlinarith [hb.2.2.1]
  have hA : 0 < Real.sqrt (4 * (y2 * y2) * deltaX (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4)) :=
    Real.sqrt_pos.mpr (by unfold deltaY at hd; positivity)
  unfold dihY dihXf
  rw [atn2_eq_arctan hA]
  have hneg : -deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) /
      Real.sqrt (4 * (y2 * y2) * deltaX (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) hA
  have harc : Real.arctan (-deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) /
      Real.sqrt (4 * (y2 * y2) * deltaX (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4))) < 0 := by
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono hneg
  linarith

theorem xll_u126_pos {y1 y2 y3 y4 y5 y6 : ℝ} (hb : xllInBox y1 y2 y3 y4 y5 y6) :
    0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) := by
  obtain ⟨hx1, hx1', hx2, hx2', _, _, _, _, _, _, hx6, hx6'⟩ := xll_sq_ranges hb
  unfold upsX; nlinarith

theorem xll_u234_pos {y1 y2 y3 y4 y5 y6 : ℝ} (hb : xllInBox y1 y2 y3 y4 y5 y6) :
    0 < upsX (y2 * y2) (y3 * y3) (y4 * y4) := by
  obtain ⟨_, _, hx2, hx2', hx3, hx3', hx4, hx4', _, _, _, _⟩ := xll_sq_ranges hb
  unfold upsX; nlinarith

theorem xll_lmfun_zero {y : ℝ} (h : 2 * hplus ≤ y) : lmfun (y / 2) = 0 := by
  rw [xll_two_hplus] at h
  unfold lmfun h0
  rw [if_neg (by linarith)]

theorem xll_lmfun_short {y : ℝ} (h : y ≤ 2.01) :
    lmfun (y / 2) = (25 / 13 : ℝ) * (63 / 25 - y) := by
  unfold lmfun h0
  rw [if_pos (by linarith)]
  ring

theorem xll_lmfun_deriv_short {y : ℝ} (h : y ≤ 2.01) :
    HasDerivAt lmfun (-1 / (h0 - 1)) (y / 2) :=
  g4d_lmfun_hasDerivAt_of_lt (by unfold h0; linarith)

theorem xll_mm2_pos : (0 : ℝ) < mm2 := by
  obtain ⟨hs1, hs2⟩ := g4v_sol0_bounds
  have hpi1 : (3.141592 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi2 : Real.pi < (3.141593 : ℝ) := by linarith [Real.pi_lt_d6]
  have htau : (0 : ℝ) < tau0 := by unfold tau0; linarith
  have hnum : (0 : ℝ) < 6 * sol0 - Real.pi := by linarith
  unfold mm2
  positivity

private theorem sqrt_four_sq_mul {y d : ℝ} (hy : 0 < y) (_hd : 0 < d) :
    Real.sqrt (4 * (y * y) * d) = 2 * y * Real.sqrt d := by
  have h : 4 * (y * y) * d = (2 * y) ^ 2 * d := by ring
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]

/-! ## 2. Exact V4 symmetry of `gamma4fgcy` fixing `(y1, y4)` -/

private theorem dihXf_swap2356 (a b c d e f : ℝ) :
    dihXf a c b d f e = dihXf a b c d e f := by
  unfold dihXf
  have h1 : deltaX a c b d f e = deltaX a b c d e f := by unfold deltaX; ring
  have h2 : deltaX4 a c b d f e = deltaX4 a b c d e f := by unfold deltaX4; ring
  rw [h1, h2]

private theorem dihXf_swap2635 (a b c d e f : ℝ) :
    dihXf a f e d c b = dihXf a b c d e f := by
  unfold dihXf
  have h1 : deltaX a f e d c b = deltaX a b c d e f := by unfold deltaX; ring
  have h2 : deltaX4 a f e d c b = deltaX4 a b c d e f := by unfold deltaX4; ring
  rw [h1, h2]

private theorem dihXf_swap2536 (a b c d e f : ℝ) :
    dihXf a e f d b c = dihXf a b c d e f := by
  rw [← dihXf_swap2356, dihXf_swap2635]

private theorem dihY_swap2356 (a b c d e f : ℝ) :
    dihY a c b d f e = dihY a b c d e f :=
  dihXf_swap2356 _ _ _ _ _ _

private theorem dihY_swap2635 (a b c d e f : ℝ) :
    dihY a f e d c b = dihY a b c d e f :=
  dihXf_swap2635 _ _ _ _ _ _

private theorem dihY_swap2536 (a b c d e f : ℝ) :
    dihY a e f d b c = dihY a b c d e f :=
  dihXf_swap2536 _ _ _ _ _ _

/-- Clean 6-dihedral expansion of `gamma4fgcy` (valid unconditionally). -/
private theorem gamma4fgcy_six_dih (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 f =
      volY y1 y2 y3 y4 y5 y6
      - (2 * mm1 / Real.pi) *
          (2 * (dihY y1 y2 y3 y4 y5 y6 + dihY y2 y3 y1 y5 y6 y4 +
                dihY y3 y1 y2 y6 y4 y5 + dihY y4 y3 y5 y1 y6 y2 +
                dihY y5 y1 y6 y2 y4 y3 + dihY y6 y1 y5 y3 y4 y2) - 4 * Real.pi)
      + (8 * mm2 / Real.pi) *
          (f (y1 / 2) * dihY y1 y2 y3 y4 y5 y6 +
           f (y2 / 2) * dihY y2 y3 y1 y5 y6 y4 +
           f (y3 / 2) * dihY y3 y1 y2 y6 y4 y5 +
           f (y4 / 2) * dihY y4 y3 y5 y1 y6 y2 +
           f (y5 / 2) * dihY y5 y1 y6 y2 y4 y3 +
           f (y6 / 2) * dihY y6 y1 y5 y3 y4 y2) := by
  unfold gamma4fgcy vol4f solY
  have e1 : dihY y1 y5 y6 y4 y2 y3 = dihY y1 y2 y3 y4 y5 y6 := dihY_swap2536 ..
  have e2 : dihY y5 y6 y1 y2 y3 y4 = dihY y5 y1 y6 y2 y4 y3 := dihY_swap2356 ..
  have e3 : dihY y4 y5 y3 y1 y2 y6 = dihY y4 y3 y5 y1 y6 y2 := dihY_swap2356 ..
  have e4 : dihY y5 y3 y4 y2 y6 y1 = dihY y5 y1 y6 y2 y4 y3 := by
    rw [dihY_swap2635]
  have e5 : dihY y3 y4 y5 y6 y1 y2 = dihY y3 y1 y2 y6 y4 y5 := by
    rw [dihY_swap2536]
  have e6 : dihY y4 y2 y6 y1 y5 y3 = dihY y4 y3 y5 y1 y6 y2 := by
    rw [dihY_swap2635]
  have e7 : dihY y2 y6 y4 y5 y3 y1 = dihY y2 y3 y1 y5 y6 y4 := by
    rw [dihY_swap2536]
  have e8 : dihY y6 y4 y2 y3 y1 y5 = dihY y6 y1 y5 y3 y4 y2 := by
    rw [dihY_swap2536]
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  ring

/-- V4 generator `σ1`: `(y2, y5) ↔ (y3, y6)`. -/
theorem gamma4fgcy_sigma1 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcy y1 y3 y2 y4 y6 y5 f = gamma4fgcy y1 y2 y3 y4 y5 y6 f := by
  rw [gamma4fgcy_six_dih, gamma4fgcy_six_dih]
  have hv : volY y1 y3 y2 y4 y6 y5 = volY y1 y2 y3 y4 y5 y6 := by
    unfold volY volXf deltaX; ring_nf
  have d1 : dihY y1 y3 y2 y4 y6 y5 = dihY y1 y2 y3 y4 y5 y6 := dihY_swap2356 ..
  have d2 : dihY y3 y2 y1 y6 y5 y4 = dihY y3 y1 y2 y6 y4 y5 := dihY_swap2356 ..
  have d3 : dihY y2 y1 y3 y5 y4 y6 = dihY y2 y3 y1 y5 y6 y4 := dihY_swap2356 ..
  have d4 : dihY y4 y2 y6 y1 y5 y3 = dihY y4 y3 y5 y1 y6 y2 := dihY_swap2635 ..
  rw [hv, d1, d2, d3, d4]
  ring

/-- V4 generator `σ2`: `(y2, y3) ↔ (y5, y6)`. -/
theorem gamma4fgcy_sigma2 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcy y1 y5 y6 y4 y2 y3 f = gamma4fgcy y1 y2 y3 y4 y5 y6 f := by
  rw [gamma4fgcy_six_dih, gamma4fgcy_six_dih]
  have hv : volY y1 y5 y6 y4 y2 y3 = volY y1 y2 y3 y4 y5 y6 := by
    unfold volY volXf deltaX; ring_nf
  have d1 : dihY y1 y5 y6 y4 y2 y3 = dihY y1 y2 y3 y4 y5 y6 := dihY_swap2536 ..
  have d2 : dihY y5 y6 y1 y2 y3 y4 = dihY y5 y1 y6 y2 y4 y3 := dihY_swap2356 ..
  have d4 : dihY y4 y6 y2 y1 y3 y5 = dihY y4 y3 y5 y1 y6 y2 := dihY_swap2536 ..
  have d5 : dihY y2 y1 y3 y5 y4 y6 = dihY y2 y3 y1 y5 y6 y4 := dihY_swap2356 ..
  rw [hv, d1, d2, d4, d5]
  ring

/-- V4 element `σ3 = σ1 ∘ σ2`: `(y2, y3) ↔ (y6, y5)`. -/
theorem gamma4fgcy_sigma3 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcy y1 y6 y5 y4 y3 y2 f = gamma4fgcy y1 y2 y3 y4 y5 y6 f := by
  rw [gamma4fgcy_sigma1, gamma4fgcy_sigma2]

/-! ## 3. Step 1: 6D derivative bridge (`DerivCert` ⇒ `0 < ∂γ4/∂y2` ⇒ 4-axis pin) -/

private theorem derivCert_mem {y1 y2 y3 y4 y5 y6 : ℝ} (hb : xllInBox y1 y2 y3 y4 y5 y6) :
    DerivCert.derivRootBox.mem ![y1, y2, y3, y4, y5, y6] := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := hb
  rw [xll_two_hplus] at h1 h4
  have hs8 := xll_sqrt8_le_hi
  intro i
  fin_cases i <;>
    simp only [DerivCert.derivRootBox, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, QR.toQ] <;>
    constructor <;> norm_num at hs8 ⊢ <;> linarith

private theorem derivCert_consts (y : Fin 6 → ℝ) :
    DerivCert.f19 y = tau0 ∧ DerivCert.f25 y = mm1 ∧ DerivCert.f32 y = mm2 := by
  have h19 : DerivCert.f19 y = tau0 := by
    simp only [DerivCert.f19, DerivCert.f16, DerivCert.f15, DerivCert.f13,
      DerivCert.f18, DerivCert.f17, DerivCert.f14, tau0]
    norm_num
  have h25 : DerivCert.f25 y = mm1 := by
    simp only [DerivCert.f25, DerivCert.f24, DerivCert.f23, DerivCert.f21,
      DerivCert.f22, DerivCert.f20, DerivCert.f14, h19, mm1, div_eq_mul_inv]
    rw [xll_sqrt8_eq]
    norm_num
  have h32 : DerivCert.f32 y = mm2 := by
    simp only [DerivCert.f32, DerivCert.f29, DerivCert.f28, DerivCert.f27,
      DerivCert.f26, DerivCert.f14, DerivCert.f13, DerivCert.f22, DerivCert.f21,
      DerivCert.f31, DerivCert.f30, h19, mm2, div_eq_mul_inv]
    norm_num
  exact ⟨h19, h25, h32⟩

/-- Identify `DerivCert.derivTarget` with `√Δ · ∂γ4/∂y2` minus the nonnegative `π/2 - d2` slack. -/
theorem xll_derivTarget_le {y1 y2 y3 y4 y5 y6 : ℝ} (hb : xllInBox y1 y2 y3 y4 y5 y6) :
    DerivCert.derivTarget ![y1, y2, y3, y4, y5, y6] ≤
      Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) *
        (g4dDVolY2 y1 y2 y3 y4 y5 y6 - g4dDVol4f2 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1))) := by
  set y : Fin 6 → ℝ := ![y1, y2, y3, y4, y5, y6]
  have hy1 : 0 < y1 := by have h := hb.1; rw [xll_two_hplus] at h; linarith
  have hy2 : 0 < y2 := by linarith [hb.2.2.1]
  have hy3 : 0 < y3 := by linarith [hb.2.2.2.2.1]
  have hy4 : 0 < y4 := by have h := hb.2.2.2.2.2.2.1; rw [xll_two_hplus] at h; linarith
  have hy5 : 0 < y5 := by linarith [hb.2.2.2.2.2.2.2.2.1]
  have hy6 : 0 < y6 := by linarith [hb.2.2.2.2.2.2.2.2.2.2.1]
  have hd : 0 < deltaY y1 y2 y3 y4 y5 y6 := xll_deltaY_pos hb
  have hsd : 0 < Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := Real.sqrt_pos.mpr hd
  have hsd0 : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) ≠ 0 := ne_of_gt hsd
  have hu126 : upsX (y1 * y1) (y2 * y2) (y6 * y6) ≠ 0 := ne_of_gt (xll_u126_pos hb)
  have hu234 : upsX (y2 * y2) (y3 * y3) (y4 * y4) ≠ 0 := ne_of_gt (xll_u234_pos hb)
  have hpi0 : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
  -- Step A: identify the polynomial sub-nodes in DerivCert
  have hdx : DerivCert.f70 y = deltaY y1 y2 y3 y4 y5 y6 := by
    simp only [y, DerivCert.f70, DerivCert.f62, DerivCert.f60, DerivCert.f58, DerivCert.f59,
      DerivCert.f61, DerivCert.f69, DerivCert.f65, DerivCert.f63, DerivCert.f64, DerivCert.f68,
      DerivCert.f66, DerivCert.f67, DerivCert.f53, DerivCert.f55, DerivCert.f57, DerivCert.f52,
      DerivCert.f54, DerivCert.f56, DerivCert.f49, DerivCert.f50, DerivCert.f51,
      DerivCert.f34, DerivCert.f35, DerivCert.f36, DerivCert.f37, DerivCert.f38, DerivCert.f39,
      DerivCert.f42, DerivCert.f7, DerivCert.f8, DerivCert.f9, DerivCert.f10, DerivCert.f11,
      DerivCert.f12, DerivCert.f1, DerivCert.f2, DerivCert.f3, DerivCert.f4, DerivCert.f5,
      DerivCert.f6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, deltaY, deltaX]
    ring
  have hD1 : DerivCert.f77 y = g4dDX1 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by
    simp only [y, DerivCert.f77, DerivCert.f73, DerivCert.f72, DerivCert.f76, DerivCert.f74,
      DerivCert.f75, DerivCert.f53, DerivCert.f52, DerivCert.f49, DerivCert.f50, DerivCert.f51,
      DerivCert.f35, DerivCert.f36, DerivCert.f48, DerivCert.f46, DerivCert.f7, DerivCert.f8,
      DerivCert.f9, DerivCert.f10, DerivCert.f11, DerivCert.f12, DerivCert.f1, DerivCert.f2,
      DerivCert.f3, DerivCert.f4, DerivCert.f5, DerivCert.f6, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, g4dDX1]
    ring
  have hD2 : DerivCert.f83 y = g4dDX2 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by
    simp only [y, DerivCert.f83, DerivCert.f79, DerivCert.f78, DerivCert.f82, DerivCert.f80,
      DerivCert.f81, DerivCert.f55, DerivCert.f54, DerivCert.f49, DerivCert.f50, DerivCert.f51,
      DerivCert.f34, DerivCert.f36, DerivCert.f47, DerivCert.f44, DerivCert.f7, DerivCert.f8,
      DerivCert.f9, DerivCert.f10, DerivCert.f11, DerivCert.f12, DerivCert.f1, DerivCert.f2,
      DerivCert.f3, DerivCert.f4, DerivCert.f5, DerivCert.f6, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, g4dDX2]
    ring
  have hD3 : DerivCert.f89 y = g4dDX3 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by
    simp only [y, DerivCert.f89, DerivCert.f85, DerivCert.f84, DerivCert.f88, DerivCert.f86,
      DerivCert.f87, DerivCert.f57, DerivCert.f56, DerivCert.f49, DerivCert.f50, DerivCert.f51,
      DerivCert.f34, DerivCert.f35, DerivCert.f45, DerivCert.f43, DerivCert.f7, DerivCert.f8,
      DerivCert.f9, DerivCert.f10, DerivCert.f11, DerivCert.f12, DerivCert.f1, DerivCert.f2,
      DerivCert.f3, DerivCert.f4, DerivCert.f5, DerivCert.f6, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, g4dDX3]
    ring
  have hD4 : DerivCert.f94 y = deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by
    simp only [y, DerivCert.f94, DerivCert.f91, DerivCert.f90, DerivCert.f93, DerivCert.f74,
      DerivCert.f92, DerivCert.f53, DerivCert.f52, DerivCert.f49, DerivCert.f50, DerivCert.f51,
      DerivCert.f35, DerivCert.f36, DerivCert.f37, DerivCert.f40, DerivCert.f7, DerivCert.f8,
      DerivCert.f9, DerivCert.f10, DerivCert.f11, DerivCert.f12, DerivCert.f1, DerivCert.f2,
      DerivCert.f3, DerivCert.f4, DerivCert.f5, DerivCert.f6, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, deltaX4]
    ring
  have hD5 : DerivCert.f99 y = deltaX5 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by
    simp only [y, DerivCert.f99, DerivCert.f96, DerivCert.f95, DerivCert.f98, DerivCert.f80,
      DerivCert.f97, DerivCert.f55, DerivCert.f54, DerivCert.f49, DerivCert.f50, DerivCert.f51,
      DerivCert.f34, DerivCert.f36, DerivCert.f38, DerivCert.f41, DerivCert.f7, DerivCert.f8,
      DerivCert.f9, DerivCert.f10, DerivCert.f11, DerivCert.f12, DerivCert.f1, DerivCert.f2,
      DerivCert.f3, DerivCert.f4, DerivCert.f5, DerivCert.f6, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, deltaX5]
    ring
  have hD6 : DerivCert.f104 y = g4dDX6 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by
    simp only [y, DerivCert.f104, DerivCert.f101, DerivCert.f100, DerivCert.f103, DerivCert.f86,
      DerivCert.f102, DerivCert.f57, DerivCert.f56, DerivCert.f49, DerivCert.f50, DerivCert.f51,
      DerivCert.f34, DerivCert.f35, DerivCert.f39, DerivCert.f42, DerivCert.f7, DerivCert.f8,
      DerivCert.f9, DerivCert.f10, DerivCert.f11, DerivCert.f12, DerivCert.f1, DerivCert.f2,
      DerivCert.f3, DerivCert.f4, DerivCert.f5, DerivCert.f6, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, g4dDX6]
    ring
  have hU126 : DerivCert.f113 y = upsX (y1*y1) (y2*y2) (y6*y6) := by
    simp only [y, DerivCert.f113, DerivCert.f107, DerivCert.f106, DerivCert.f105, DerivCert.f112,
      DerivCert.f110, DerivCert.f108, DerivCert.f109, DerivCert.f111, DerivCert.f21,
      DerivCert.f39, DerivCert.f44, DerivCert.f46, DerivCert.f7, DerivCert.f8, DerivCert.f12,
      DerivCert.f1, DerivCert.f2, DerivCert.f6, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, upsX]
    norm_num; ring
  have hU234 : DerivCert.f121 y = upsX (y2*y2) (y3*y3) (y4*y4) := by
    simp only [y, DerivCert.f121, DerivCert.f116, DerivCert.f115, DerivCert.f114, DerivCert.f120,
      DerivCert.f118, DerivCert.f109, DerivCert.f117, DerivCert.f119, DerivCert.f21,
      DerivCert.f37, DerivCert.f45, DerivCert.f47, DerivCert.f8, DerivCert.f9, DerivCert.f10,
      DerivCert.f2, DerivCert.f3, DerivCert.f4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, upsX]
    norm_num; ring
  -- Step B: identify the 6 dihedral y2-partials (× √Δ)
  have hdd1 : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * g4dDDihY2 y1 y2 y3 y4 y5 y6 = DerivCert.f128 y := by
    unfold g4dDDihY2 g4dDihX2
    rw [show deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) = deltaY y1 y2 y3 y4 y5 y6 from rfl,
        sqrt_four_sq_mul hy1 hd]
    simp only [DerivCert.f128, DerivCert.f127, DerivCert.f126, DerivCert.f125, DerivCert.f124,
      DerivCert.f122, hD3, hU126]
    simp only [y, DerivCert.f1, DerivCert.f2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hy10 : y1 ≠ 0 := ne_of_gt hy1
    field_simp [hsd0, hu126, hy10]; norm_num; ring
  have hdd3 : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * g4dDDihY3 y3 y1 y2 y6 y4 y5 = DerivCert.f131 y := by
    unfold g4dDDihY3 g4dDihX3
    have hp : deltaX (y3*y3) (y1*y1) (y2*y2) (y6*y6) (y4*y4) (y5*y5) = deltaY y1 y2 y3 y4 y5 y6 := by
      unfold deltaY deltaX; ring
    have hdx' : g4dDX2 (y3*y3) (y1*y1) (y2*y2) (y6*y6) (y4*y4) (y5*y5) =
        g4dDX1 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by unfold g4dDX2 g4dDX1; ring
    have hu' : upsX (y3*y3) (y2*y2) (y4*y4) = upsX (y2*y2) (y3*y3) (y4*y4) := by unfold upsX; ring
    rw [hp, hdx', hu', sqrt_four_sq_mul hy3 hd]
    simp only [DerivCert.f131, DerivCert.f130, DerivCert.f129, DerivCert.f125, DerivCert.f124,
      DerivCert.f123, hD1, hU234]
    simp only [y, DerivCert.f2, DerivCert.f3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hy30 : y3 ≠ 0 := ne_of_gt hy3
    field_simp [hsd0, hu234, hy30]; norm_num; ring
  have hdd4 : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * g4dDDihY6 y4 y3 y5 y1 y6 y2 = DerivCert.f134 y := by
    unfold g4dDDihY6 g4dDihX6
    have hp : deltaX (y4*y4) (y3*y3) (y5*y5) (y1*y1) (y6*y6) (y2*y2) = deltaY y1 y2 y3 y4 y5 y6 := by
      unfold deltaY deltaX; ring
    have hdx' : deltaX5 (y4*y4) (y3*y3) (y5*y5) (y1*y1) (y6*y6) (y2*y2) =
        g4dDX6 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by unfold deltaX5 g4dDX6; ring
    have hu' : upsX (y4*y4) (y3*y3) (y2*y2) = upsX (y2*y2) (y3*y3) (y4*y4) := by unfold upsX; ring
    rw [hp, hdx', hu', sqrt_four_sq_mul hy4 hd]
    simp only [DerivCert.f134, DerivCert.f133, DerivCert.f132, DerivCert.f125, DerivCert.f124,
      DerivCert.f123, hD6, hU234]
    simp only [y, DerivCert.f2, DerivCert.f4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hy40 : y4 ≠ 0 := ne_of_gt hy4
    field_simp [hsd0, hu234, hy40]; norm_num; ring
  have hdd5 : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * g4dDDihY4 y5 y1 y6 y2 y4 y3 = DerivCert.f136 y := by
    unfold g4dDDihY4 g4dDihX4
    have hp : deltaX (y5*y5) (y1*y1) (y6*y6) (y2*y2) (y4*y4) (y3*y3) = deltaY y1 y2 y3 y4 y5 y6 := by
      unfold deltaY deltaX; ring
    rw [hp, sqrt_four_sq_mul hy5 hd]
    simp only [DerivCert.f136, DerivCert.f135, DerivCert.f21]
    simp only [y, DerivCert.f2, DerivCert.f5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hy50 : y5 ≠ 0 := ne_of_gt hy5
    field_simp [hsd0, hy50]; norm_num
  have hdd6 : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * g4dDDihY6 y6 y1 y5 y3 y4 y2 = DerivCert.f139 y := by
    unfold g4dDDihY6 g4dDihX6
    have hp : deltaX (y6*y6) (y1*y1) (y5*y5) (y3*y3) (y4*y4) (y2*y2) = deltaY y1 y2 y3 y4 y5 y6 := by
      unfold deltaY deltaX; ring
    have hdx' : deltaX5 (y6*y6) (y1*y1) (y5*y5) (y3*y3) (y4*y4) (y2*y2) =
        deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by unfold deltaX5 deltaX4; ring
    have hu' : upsX (y6*y6) (y1*y1) (y2*y2) = upsX (y1*y1) (y2*y2) (y6*y6) := by unfold upsX; ring
    rw [hp, hdx', hu', sqrt_four_sq_mul hy6 hd]
    simp only [DerivCert.f139, DerivCert.f138, DerivCert.f137, DerivCert.f125, DerivCert.f124,
      DerivCert.f122, hD4, hU126]
    simp only [y, DerivCert.f2, DerivCert.f6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hy60 : y6 ≠ 0 := ne_of_gt hy6
    field_simp [hsd0, hu126, hy60]; norm_num; ring
  have hdd2 : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * g4dDDihY1 y2 y3 y1 y5 y6 y4 = DerivCert.f151 y := by
    unfold g4dDDihY1 g4dDihX1
    have hp : deltaX (y2*y2) (y3*y3) (y1*y1) (y5*y5) (y6*y6) (y4*y4) = deltaY y1 y2 y3 y4 y5 y6 := by
      unfold deltaY deltaX; ring
    have hdx4' : deltaX4 (y2*y2) (y3*y3) (y1*y1) (y5*y5) (y6*y6) (y4*y4) =
        deltaX5 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by unfold deltaX4 deltaX5; ring
    have hdx1' : g4dDX1 (y2*y2) (y3*y3) (y1*y1) (y5*y5) (y6*y6) (y4*y4) =
        g4dDX2 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by unfold g4dDX1 g4dDX2; ring
    have hu1' : upsX (y2*y2) (y3*y3) (y4*y4) = upsX (y2*y2) (y3*y3) (y4*y4) := rfl
    have hu2' : upsX (y2*y2) (y1*y1) (y6*y6) = upsX (y1*y1) (y2*y2) (y6*y6) := by unfold upsX; ring
    have hlin : DerivCert.f140 y =
        -2 * (y2*y2) + (y3*y3) + (y1*y1) - 2 * (y5*y5) + (y6*y6) + (y4*y4) := by
      simp only [y, DerivCert.f140, DerivCert.f55, DerivCert.f54, DerivCert.f49, DerivCert.f50,
        DerivCert.f51, DerivCert.f7, DerivCert.f8, DerivCert.f9, DerivCert.f10, DerivCert.f11,
        DerivCert.f12, DerivCert.f1, DerivCert.f2, DerivCert.f3, DerivCert.f4, DerivCert.f5,
        DerivCert.f6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hp, hdx4', hdx1', hu2', sqrt_four_sq_mul hy2 hd]
    simp only [DerivCert.f151, DerivCert.f149, DerivCert.f148, DerivCert.f144, DerivCert.f141,
      DerivCert.f143, DerivCert.f142, DerivCert.f147, DerivCert.f146, DerivCert.f145,
      DerivCert.f150, DerivCert.f122, DerivCert.f123, DerivCert.f21, hdx, hD2, hD5, hU126, hU234, hlin]
    simp only [y, DerivCert.f8, DerivCert.f2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hy20 : y2 ≠ 0 := ne_of_gt hy2
    field_simp [hsd0, hu126, hu234, hy20]; norm_num; ring
  -- Step C: the 4 solY partials sum to 2 * (sum of the 6 dihedral partials)
  have hsol_sum : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) *
      (g4dDSolY2 y1 y2 y3 y4 y5 y6 + g4dDSolY5 y1 y5 y6 y4 y2 y3 +
       g4dDSolY5 y4 y5 y3 y1 y2 y6 + g4dDSolY2 y4 y2 y6 y1 y5 y3) =
      2 * DerivCert.f161 y := by
    -- Match the remaining 6 permuted dihedral partial terms to the 6 canonical ones!
    have p1 : g4dDDihY5 y1 y5 y6 y4 y2 y3 = g4dDDihY2 y1 y2 y3 y4 y5 y6 := by
      unfold g4dDDihY5 g4dDDihY2 g4dDihX5 g4dDihX2
      have h1 : deltaX (y1*y1) (y5*y5) (y6*y6) (y4*y4) (y2*y2) (y3*y3) = deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by unfold deltaX; ring
      have h2 : g4dDX6 (y1*y1) (y5*y5) (y6*y6) (y4*y4) (y2*y2) (y3*y3) = g4dDX3 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by unfold g4dDX6 g4dDX3; ring
      have h3 : upsX (y1*y1) (y6*y6) (y2*y2) = upsX (y1*y1) (y2*y2) (y6*y6) := by unfold upsX; ring
      rw [h1, h2, h3]
    have p2 : g4dDDihY4 y5 y6 y1 y2 y3 y4 = g4dDDihY4 y5 y1 y6 y2 y4 y3 := by
      unfold g4dDDihY4 g4dDihX4
      have h1 : deltaX (y5*y5) (y6*y6) (y1*y1) (y2*y2) (y3*y3) (y4*y4) = deltaX (y5*y5) (y1*y1) (y6*y6) (y2*y2) (y4*y4) (y3*y3) := by unfold deltaX; ring
      rw [h1]
    have p3 : g4dDDihY5 y4 y5 y3 y1 y2 y6 = g4dDDihY6 y4 y3 y5 y1 y6 y2 := by
      unfold g4dDDihY5 g4dDDihY6 g4dDihX5 g4dDihX6
      have h1 : deltaX (y4*y4) (y5*y5) (y3*y3) (y1*y1) (y2*y2) (y6*y6) = deltaX (y4*y4) (y3*y3) (y5*y5) (y1*y1) (y6*y6) (y2*y2) := by unfold deltaX; ring
      have h2 : g4dDX6 (y4*y4) (y5*y5) (y3*y3) (y1*y1) (y2*y2) (y6*y6) = deltaX5 (y4*y4) (y3*y3) (y5*y5) (y1*y1) (y6*y6) (y2*y2) := by unfold g4dDX6 deltaX5; ring
      have h3 : upsX (y4*y4) (y3*y3) (y2*y2) = upsX (y4*y4) (y3*y3) (y2*y2) := rfl
      rw [h1, h2]
    have p4 : g4dDDihY4 y5 y3 y4 y2 y6 y1 = g4dDDihY4 y5 y1 y6 y2 y4 y3 := by
      unfold g4dDDihY4 g4dDihX4
      have h1 : deltaX (y5*y5) (y3*y3) (y4*y4) (y2*y2) (y6*y6) (y1*y1) = deltaX (y5*y5) (y1*y1) (y6*y6) (y2*y2) (y4*y4) (y3*y3) := by unfold deltaX; ring
      rw [h1]
    have p5 : g4dDDihY6 y3 y4 y5 y6 y1 y2 = g4dDDihY3 y3 y1 y2 y6 y4 y5 := by
      unfold g4dDDihY6 g4dDDihY3 g4dDihX6 g4dDihX3
      have h1 : deltaX (y3*y3) (y4*y4) (y5*y5) (y6*y6) (y1*y1) (y2*y2) = deltaX (y3*y3) (y1*y1) (y2*y2) (y6*y6) (y4*y4) (y5*y5) := by unfold deltaX; ring
      have h2 : deltaX5 (y3*y3) (y4*y4) (y5*y5) (y6*y6) (y1*y1) (y2*y2) = g4dDX2 (y3*y3) (y1*y1) (y2*y2) (y6*y6) (y4*y4) (y5*y5) := by unfold deltaX5 g4dDX2; ring
      have h3 : upsX (y3*y3) (y4*y4) (y2*y2) = upsX (y3*y3) (y2*y2) (y4*y4) := by unfold upsX; ring
      rw [h1, h2, h3]
    have p6 : g4dDDihY2 y4 y2 y6 y1 y5 y3 = g4dDDihY6 y4 y3 y5 y1 y6 y2 := by
      unfold g4dDDihY2 g4dDDihY6 g4dDihX2 g4dDihX6
      have h1 : deltaX (y4*y4) (y2*y2) (y6*y6) (y1*y1) (y5*y5) (y3*y3) = deltaX (y4*y4) (y3*y3) (y5*y5) (y1*y1) (y6*y6) (y2*y2) := by unfold deltaX; ring
      have h2 : g4dDX3 (y4*y4) (y2*y2) (y6*y6) (y1*y1) (y5*y5) (y3*y3) = deltaX5 (y4*y4) (y3*y3) (y5*y5) (y1*y1) (y6*y6) (y2*y2) := by unfold g4dDX3 deltaX5; ring
      have h3 : upsX (y4*y4) (y2*y2) (y3*y3) = upsX (y4*y4) (y3*y3) (y2*y2) := by unfold upsX; ring
      rw [h1, h2, h3]
    have p7 : g4dDDihY1 y2 y6 y4 y5 y3 y1 = g4dDDihY1 y2 y3 y1 y5 y6 y4 := by
      unfold g4dDDihY1 g4dDihX1
      have h1 : deltaX (y2*y2) (y6*y6) (y4*y4) (y5*y5) (y3*y3) (y1*y1) = deltaX (y2*y2) (y3*y3) (y1*y1) (y5*y5) (y6*y6) (y4*y4) := by unfold deltaX; ring
      have h2 : deltaX4 (y2*y2) (y6*y6) (y4*y4) (y5*y5) (y3*y3) (y1*y1) = deltaX4 (y2*y2) (y3*y3) (y1*y1) (y5*y5) (y6*y6) (y4*y4) := by unfold deltaX4; ring
      have h3 : g4dDX1 (y2*y2) (y6*y6) (y4*y4) (y5*y5) (y3*y3) (y1*y1) = g4dDX1 (y2*y2) (y3*y3) (y1*y1) (y5*y5) (y6*y6) (y4*y4) := by unfold g4dDX1; ring
      have h4 : upsX (y2*y2) (y6*y6) (y1*y1) * upsX (y2*y2) (y4*y4) (y3*y3) = upsX (y2*y2) (y3*y3) (y4*y4) * upsX (y2*y2) (y1*y1) (y6*y6) := by unfold upsX; ring
      have h5 : -2*(y2*y2) + y6*y6 + y4*y4 - 2*(y5*y5) + y3*y3 + y1*y1 = -2*(y2*y2) + y3*y3 + y1*y1 - 2*(y5*y5) + y6*y6 + y4*y4 := by ring
      rw [h1, h2, h3, h4, h5]
    have p8 : g4dDDihY3 y6 y4 y2 y3 y1 y5 = g4dDDihY6 y6 y1 y5 y3 y4 y2 := by
      unfold g4dDDihY3 g4dDDihY6 g4dDihX3 g4dDihX6
      have h1 : deltaX (y6*y6) (y4*y4) (y2*y2) (y3*y3) (y1*y1) (y5*y5) = deltaX (y6*y6) (y1*y1) (y5*y5) (y3*y3) (y4*y4) (y2*y2) := by unfold deltaX; ring
      have h2 : g4dDX2 (y6*y6) (y4*y4) (y2*y2) (y3*y3) (y1*y1) (y5*y5) = deltaX5 (y6*y6) (y1*y1) (y5*y5) (y3*y3) (y4*y4) (y2*y2) := by unfold g4dDX2 deltaX5; ring
      have h3 : upsX (y6*y6) (y2*y2) (y1*y1) = upsX (y6*y6) (y1*y1) (y2*y2) := by unfold upsX; ring
      rw [h1, h2, h3]
    unfold g4dDSolY2 g4dDSolY5
    rw [p1, p2, p3, p4, p5, p6, p7, p8]
    simp only [DerivCert.f161, DerivCert.f160, DerivCert.f159, DerivCert.f158, DerivCert.f157]
    rw [← hdd1, ← hdd2, ← hdd3, ← hdd4, ← hdd5, ← hdd6]
    ring
  -- Step D: combine everything and compare `d2 < π/2`!
  have hdvol : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * g4dDVolY2 y1 y2 y3 y4 y5 y6 = DerivCert.f154 y := by
    unfold g4dDVolY2
    simp only [DerivCert.f154, DerivCert.f153, DerivCert.f152, hD2]
    simp only [y, DerivCert.f2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hsd0]; norm_num; ring
  have hlm1 : lmfun (y1 / 2) = 0 := xll_lmfun_zero hb.1
  have hlm4 : lmfun (y4 / 2) = 0 := xll_lmfun_zero hb.2.2.2.2.2.2.1
  have hlm2 : lmfun (y2 / 2) = DerivCert.f163 y := by
    rw [xll_lmfun_short hb.2.2.2.1]
    simp only [y, DerivCert.f163, DerivCert.f162, DerivCert.f155, DerivCert.f156, DerivCert.f2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hlm3 : lmfun (y3 / 2) = DerivCert.f166 y := by
    rw [xll_lmfun_short hb.2.2.2.2.2.1]
    simp only [y, DerivCert.f166, DerivCert.f165, DerivCert.f155, DerivCert.f156, DerivCert.f3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hlm5 : lmfun (y5 / 2) = DerivCert.f170 y := by
    rw [xll_lmfun_short hb.2.2.2.2.2.2.2.2.2.1]
    simp only [y, DerivCert.f170, DerivCert.f169, DerivCert.f155, DerivCert.f156, DerivCert.f5,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hlm6 : lmfun (y6 / 2) = DerivCert.f173 y := by
    rw [xll_lmfun_short hb.2.2.2.2.2.2.2.2.2.2.2]
    simp only [y, DerivCert.f173, DerivCert.f172, DerivCert.f155, DerivCert.f156, DerivCert.f6,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hL : (-1 / (h0 - 1) : ℝ) / 2 = -(25 / 13 : ℝ) := by unfold h0; norm_num
  have ⟨_, hmm1, hmm2⟩ := derivCert_consts y
  have hdiff : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) *
      (g4dDVolY2 y1 y2 y3 y4 y5 y6 - g4dDVol4f2 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1))) -
      DerivCert.derivTarget y =
      (8 * mm2 / Real.pi) * (25 / 13) * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) *
        (Real.pi / 2 - dihY y2 y3 y1 y5 y6 y4) := by
    unfold g4dDVol4f2
    rw [hlm1, hlm4, hlm2, hlm3, hlm5, hlm6, hL]
    have hRHS : DerivCert.derivTarget y =
        DerivCert.f154 y - (4 * mm1 / Real.pi) * DerivCert.f161 y +
        (8 * mm2 / Real.pi) * DerivCert.f176 y -
        (100 / 13) * mm2 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := by
      simp only [DerivCert.derivTarget, DerivCert.f189, DerivCert.f187, DerivCert.f185,
        DerivCert.f184, DerivCert.f186, DerivCert.f188, DerivCert.f178, DerivCert.f177,
        DerivCert.f181, DerivCert.f180, DerivCert.f183, DerivCert.f182, DerivCert.f179,
        DerivCert.f15, DerivCert.f33, DerivCert.f13, DerivCert.f71, hdx, hmm1, hmm2, div_eq_mul_inv]
      norm_num
    have hlm_sum : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) *
        (DerivCert.f163 y * g4dDDihY1 y2 y3 y1 y5 y6 y4 +
         DerivCert.f166 y * g4dDDihY3 y3 y1 y2 y6 y4 y5 +
         DerivCert.f170 y * g4dDDihY4 y5 y1 y6 y2 y4 y3 +
         DerivCert.f173 y * g4dDDihY6 y6 y1 y5 y3 y4 y2) = DerivCert.f176 y := by
      simp only [DerivCert.f176, DerivCert.f168, DerivCert.f164, DerivCert.f167,
        DerivCert.f175, DerivCert.f171, DerivCert.f174]
      rw [← hdd2, ← hdd3, ← hdd5, ← hdd6]; ring
    rw [hRHS]
    have hstep1 : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) *
        (g4dDVolY2 y1 y2 y3 y4 y5 y6 -
         ((2 * mm1 / Real.pi) * (g4dDSolY2 y1 y2 y3 y4 y5 y6 + g4dDSolY5 y1 y5 y6 y4 y2 y3 +
            g4dDSolY5 y4 y5 y3 y1 y2 y6 + g4dDSolY2 y4 y2 y6 y1 y5 y3) -
          (8 * mm2 / Real.pi) *
            (0 * g4dDDihY2 y1 y2 y3 y4 y5 y6 + DerivCert.f163 y * g4dDDihY1 y2 y3 y1 y5 y6 y4 +
             DerivCert.f166 y * g4dDDihY3 y3 y1 y2 y6 y4 y5 + 0 * g4dDDihY6 y4 y3 y5 y1 y6 y2 +
             DerivCert.f170 y * g4dDDihY4 y5 y1 y6 y2 y4 y3 + DerivCert.f173 y * g4dDDihY6 y6 y1 y5 y3 y4 y2 +
             -(25 / 13) * dihY y2 y3 y1 y5 y6 y4))) =
        DerivCert.f154 y - (2 * mm1 / Real.pi) * (2 * DerivCert.f161 y) +
        (8 * mm2 / Real.pi) * DerivCert.f176 y -
        (8 * mm2 / Real.pi) * (25 / 13) * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) *
          dihY y2 y3 y1 y5 y6 y4 := by
      rw [← hdvol, ← hsol_sum, ← hlm_sum]; ring
    rw [hstep1]
    field_simp [hpi0]
    ring
  have hslack : 0 < (8 * mm2 / Real.pi) * (25 / 13) * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) *
      (Real.pi / 2 - dihY y2 y3 y1 y5 y6 y4) := by
    have h1 : 0 < mm2 := xll_mm2_pos
    have h2 : 0 < Real.pi := Real.pi_pos
    have h3 : 0 < Real.pi / 2 - dihY y2 y3 y1 y5 y6 y4 := by linarith [xll_dih2_lt_pi_div_two hb]
    positivity
  linarith

/-- Strict positivity of `∂(gamma4fgcy)/∂y2` everywhere on the 6D box. -/
theorem xll_deriv_y2_pos {y1 y2 y3 y4 y5 y6 : ℝ} (hb : xllInBox y1 y2 y3 y4 y5 y6) :
    0 < g4dDVolY2 y1 y2 y3 y4 y5 y6 - g4dDVol4f2 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) := by
  have hcert : 0 < DerivCert.derivTarget ![y1, y2, y3, y4, y5, y6] :=
    DerivCert.deriv_pos _ (derivCert_mem hb)
  have hle := xll_derivTarget_le hb
  have hsd : 0 < Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := Real.sqrt_pos.mpr (xll_deltaY_pos hb)
  nlinarith

/-- Monotonicity in `y2` on the 6D box (MVT). -/
theorem xll_mono_y2 {y1 y2 y3 y4 y5 y6 : ℝ} (hb : xllInBox y1 y2 y3 y4 y5 y6) :
    gamma4fgcy y1 2 y3 y4 y5 y6 lmfun ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := hb
  have h1c : (2.6508 : ℝ) ≤ y1 := by rw [← xll_two_hplus]; exact h1
  have h4c : (2.6508 : ℝ) ≤ y4 := by rw [← xll_two_hplus]; exact h4
  have hmono : MonotoneOn (fun t => gamma4fgcy y1 t y3 y4 y5 y6 lmfun) (Set.Icc 2 y2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 2 y2) ?_ ?_ ?_
    · intro t ht
      have hbox : xllInBox y1 t y3 y4 y5 y6 :=
        ⟨h1, h1', ht.1, le_trans ht.2 h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩
      have hd := gamma4fgcy_hasDerivAt_y2 y1 t y3 y4 y5 y6 (-1 / (h0 - 1))
        (by linarith) (by linarith [ht.1]) (by linarith) (by linarith) (by linarith) (by linarith)
        (xll_deltaY_pos hbox) (xll_lmfun_deriv_short (le_trans ht.2 h2'))
      exact hd.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hbox : xllInBox y1 t y3 y4 y5 y6 :=
        ⟨h1, h1', ht.1.le, le_trans ht.2.le h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩
      have hd := gamma4fgcy_hasDerivAt_y2 y1 t y3 y4 y5 y6 (-1 / (h0 - 1))
        (by linarith) (by linarith [ht.1]) (by linarith) (by linarith) (by linarith) (by linarith)
        (xll_deltaY_pos hbox) (xll_lmfun_deriv_short (le_trans ht.2.le h2'))
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hbox : xllInBox y1 t y3 y4 y5 y6 :=
        ⟨h1, h1', ht.1.le, le_trans ht.2.le h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩
      have hd := gamma4fgcy_hasDerivAt_y2 y1 t y3 y4 y5 y6 (-1 / (h0 - 1))
        (by linarith) (by linarith [ht.1]) (by linarith) (by linarith) (by linarith) (by linarith)
        (xll_deltaY_pos hbox) (xll_lmfun_deriv_short (le_trans ht.2.le h2'))
      rw [hd.deriv]
      exact (xll_deriv_y2_pos hbox).le
  exact hmono ⟨le_rfl, h2⟩ ⟨h2, le_rfl⟩ h2

/-- Pin ALL FOUR short edges `y2 = y3 = y5 = y6 = 2` via `xll_mono_y2` + V4 symmetry! -/
theorem xll_pin_short_edges {y1 y2 y3 y4 y5 y6 : ℝ} (hb : xllInBox y1 y2 y3 y4 y5 y6) :
    gamma4fgcy y1 2 2 y4 2 2 lmfun ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := hb
  have h2le : (2 : ℝ) ≤ 2.01 := by norm_num
  have s1 : gamma4fgcy y1 2 y3 y4 y5 y6 lmfun ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun :=
    xll_mono_y2 ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩
  have s2 : gamma4fgcy y1 2 2 y4 y5 y6 lmfun ≤ gamma4fgcy y1 2 y3 y4 y5 y6 lmfun := by
    rw [← gamma4fgcy_sigma1 y1 2 2 y4 y5 y6, ← gamma4fgcy_sigma1 y1 2 y3 y4 y5 y6]
    exact xll_mono_y2 ⟨h1, h1', h3, h3', le_rfl, h2le, h4, h4', h6, h6', h5, h5'⟩
  have s3 : gamma4fgcy y1 2 2 y4 2 y6 lmfun ≤ gamma4fgcy y1 2 2 y4 y5 y6 lmfun := by
    rw [← gamma4fgcy_sigma2 y1 2 2 y4 2 y6, ← gamma4fgcy_sigma2 y1 2 2 y4 y5 y6]
    exact xll_mono_y2 ⟨h1, h1', h5, h5', h6, h6', h4, h4', le_rfl, h2le, le_rfl, h2le⟩
  have s4 : gamma4fgcy y1 2 2 y4 2 2 lmfun ≤ gamma4fgcy y1 2 2 y4 2 y6 lmfun := by
    rw [← gamma4fgcy_sigma3 y1 2 2 y4 2 2, ← gamma4fgcy_sigma3 y1 2 2 y4 2 y6]
    exact xll_mono_y2 ⟨h1, h1', h6, h6', le_rfl, h2le, h4, h4', le_rfl, h2le, le_rfl, h2le⟩
  linarith

/-! ## 4. Step 2: 2D slice identity & closure (`Slice2DCert` ⇒ `bank_TSKAJXYXLLIPLS`) -/

private theorem slice2DCert_mem {y1 y4 : ℝ}
    (h1 : 2 * hplus ≤ y1) (h1' : y1 ≤ Real.sqrt 8)
    (h4 : 2 * hplus ≤ y4) (h4' : y4 ≤ 2.8) :
    Slice2DCert.slice2DRootBox.mem ![y1, y4, 0, 0, 0, 0] := by
  rw [xll_two_hplus] at h1 h4
  have hs8 := xll_sqrt8_le_hi
  intro i
  fin_cases i <;>
    simp only [Slice2DCert.slice2DRootBox, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, QR.toQ] <;>
    constructor <;> norm_num at hs8 ⊢ <;> linarith

private theorem slice2D_consts (y : Fin 6 → ℝ) :
    Slice2DCert.f11 y = tau0 ∧ Slice2DCert.f17 y = mm1 ∧ Slice2DCert.f24 y = mm2 := by
  have h11 : Slice2DCert.f11 y = tau0 := by
    simp only [Slice2DCert.f11, Slice2DCert.f8, Slice2DCert.f7, Slice2DCert.f5,
      Slice2DCert.f10, Slice2DCert.f9, Slice2DCert.f6, tau0]; norm_num
  have h17 : Slice2DCert.f17 y = mm1 := by
    simp only [Slice2DCert.f17, Slice2DCert.f16, Slice2DCert.f15, Slice2DCert.f13,
      Slice2DCert.f14, Slice2DCert.f12, Slice2DCert.f6, h11, mm1, div_eq_mul_inv]
    rw [xll_sqrt8_eq]; norm_num
  have h24 : Slice2DCert.f24 y = mm2 := by
    simp only [Slice2DCert.f24, Slice2DCert.f21, Slice2DCert.f20, Slice2DCert.f19,
      Slice2DCert.f18, Slice2DCert.f6, Slice2DCert.f5, Slice2DCert.f14, Slice2DCert.f13,
      Slice2DCert.f23, Slice2DCert.f22, h11, mm2, div_eq_mul_inv]
    norm_num
  exact ⟨h11, h17, h24⟩

/-- Rationalized half-angle identity for `d1` (and by symmetry `d4`) on the 2D slice! -/
private theorem slice2D_dih_long {a b : ℝ} (ha : 0 < a) (_hb : 0 < b)
    (ha2 : a * a < 16) (hd : 0 < a * a * (b * b) * (16 - a * a - b * b)) :
    dihY a 2 2 b 2 2 = Real.pi / 2 +
      2 * Real.arctan (a * (a * a + 2 * (b * b) - 16) *
        (a * (16 - a * a) + 2 * Real.sqrt (a * a * (b * b) * (16 - a * a - b * b)))⁻¹) := by
  set Δ := a * a * (b * b) * (16 - a * a - b * b)
  have hsd : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hd
  have hsd0 : Real.sqrt Δ ≠ 0 := ne_of_gt hsd
  have hdx : deltaX (a * a) (2 * 2) (2 * 2) (b * b) (2 * 2) (2 * 2) = Δ := by
    unfold deltaX; ring
  have hdx4 : deltaX4 (a * a) (2 * 2) (2 * 2) (b * b) (2 * 2) (2 * 2) =
      -(a * a) * (a * a + 2 * (b * b) - 16) := by
    unfold deltaX4; ring
  have hA : Real.sqrt (4 * (a * a) * Δ) = 2 * a * Real.sqrt Δ := sqrt_four_sq_mul ha hd
  unfold dihY dihXf
  rw [hdx, hdx4, hA, atn2_eq_arctan (by positivity)]
  set u := -( -(a * a) * (a * a + 2 * (b * b) - 16) ) / (2 * a * Real.sqrt Δ)
  rw [arctan_halfatn u]
  congr 1; congr 1; congr 1
  unfold halfatn
  have hsq : 1 + u ^ 2 = (a * (16 - a * a) / (2 * Real.sqrt Δ)) ^ 2 := by
    have hΔsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hd.le
    have ha0 : a ≠ 0 := ne_of_gt ha
    dsimp only [u]
    field_simp [ha0, hsd0]
    rw [hΔsq]
    dsimp only [Δ]
    ring
  have hpos : 0 ≤ a * (16 - a * a) / (2 * Real.sqrt Δ) := by
    have : 0 < 16 - a * a := by linarith
    positivity
  rw [hsq, Real.sqrt_sq hpos]
  have hden1 : a * (16 - a * a) / (2 * Real.sqrt Δ) + 1 ≠ 0 := by positivity
  have hden2 : a * (16 - a * a) + 2 * Real.sqrt Δ ≠ 0 := by
    have : 0 < 16 - a * a := by linarith
    positivity
  have ha0 : a ≠ 0 := ne_of_gt ha
  dsimp only [u]
  field_simp [ha0, hsd0, hden1, hden2]

/-- Exact identity `Slice2DCert.slice2DTarget ![y1, y4, 0, 0, 0, 0] = gamma4fgcy y1 2 2 y4 2 2 lmfun`. -/
theorem slice2D_eq_gamma4 {y1 y4 : ℝ}
    (h1 : 2 * hplus ≤ y1) (h1' : y1 ≤ Real.sqrt 8)
    (h4 : 2 * hplus ≤ y4) (h4' : y4 ≤ 2.8) :
    Slice2DCert.slice2DTarget ![y1, y4, 0, 0, 0, 0] = gamma4fgcy y1 2 2 y4 2 2 lmfun := by
  have hb : xllInBox y1 2 2 y4 2 2 :=
    ⟨h1, h1', le_rfl, by norm_num, le_rfl, by norm_num, h4, h4', le_rfl, by norm_num, le_rfl, by norm_num⟩
  obtain ⟨hx1, hx1', _, _, _, _, hx4, hx4', _, _, _, _⟩ := xll_sq_ranges hb
  have hy1 : 0 < y1 := by rw [xll_two_hplus] at h1; linarith
  have hy4 : 0 < y4 := by rw [xll_two_hplus] at h4; linarith
  set y : Fin 6 → ℝ := ![y1, y4, 0, 0, 0, 0]
  set Δ := y1 * y1 * (y4 * y4) * (16 - y1 * y1 - y4 * y4)
  have hd : 0 < Δ := by
    have : 0 < 16 - y1 * y1 - y4 * y4 := by linarith
    positivity
  have hsd : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hd
  have hf30 : Slice2DCert.f30 y = Δ := by
    simp only [y, Slice2DCert.f30, Slice2DCert.f26, Slice2DCert.f29, Slice2DCert.f28,
      Slice2DCert.f27, Slice2DCert.f3, Slice2DCert.f4, Slice2DCert.f1, Slice2DCert.f2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  have hvol : volY y1 2 2 y4 2 2 = Slice2DCert.f33 y := by
    unfold volY volXf
    have hdx : deltaX (y1*y1) (2*2) (2*2) (y4*y4) (2*2) (2*2) = Δ := by unfold deltaX; ring
    rw [hdx]
    simp only [Slice2DCert.f33, Slice2DCert.f32, Slice2DCert.f31, hf30]
    norm_num; ring
  have hd1 : dihY y1 2 2 y4 2 2 = Real.pi / 2 + Slice2DCert.f57 y := by
    rw [slice2D_dih_long hy1 hy4 (by linarith) hd]
    simp only [Slice2DCert.f57, Slice2DCert.f56, Slice2DCert.f42, Slice2DCert.f38, Slice2DCert.f37,
      Slice2DCert.f36, Slice2DCert.f35, Slice2DCert.f41, Slice2DCert.f40, Slice2DCert.f39,
      Slice2DCert.f28, Slice2DCert.f34, Slice2DCert.f31, Slice2DCert.f27, Slice2DCert.f13,
      Slice2DCert.f3, Slice2DCert.f4, Slice2DCert.f1, Slice2DCert.f2, hf30, y,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [Δ]; norm_num
  have hd4 : dihY y4 2 2 y1 2 2 = Real.pi / 2 + Slice2DCert.f59 y := by
    have hd' : 0 < y4 * y4 * (y1 * y1) * (16 - y4 * y4 - y1 * y1) := by linarith
    have heq : y4 * y4 * (y1 * y1) * (16 - y4 * y4 - y1 * y1) = Δ := by ring
    rw [slice2D_dih_long hy4 hy1 (by linarith) hd', heq]
    simp only [Slice2DCert.f59, Slice2DCert.f58, Slice2DCert.f51, Slice2DCert.f46, Slice2DCert.f45,
      Slice2DCert.f44, Slice2DCert.f43, Slice2DCert.f50, Slice2DCert.f49, Slice2DCert.f48,
      Slice2DCert.f47, Slice2DCert.f34, Slice2DCert.f31, Slice2DCert.f27, Slice2DCert.f13,
      Slice2DCert.f3, Slice2DCert.f4, Slice2DCert.f1, Slice2DCert.f2, hf30, y,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hd2 : dihY 2 2 y1 2 2 y4 = Slice2DCert.f55 y := by
    unfold dihY dihXf
    have hdx : deltaX (2*2) (2*2) (y1*y1) (2*2) (2*2) (y4*y4) = Δ := by unfold deltaX; ring
    have hdx4 : deltaX4 (2*2) (2*2) (y1*y1) (2*2) (2*2) (y4*y4) = (y1*y1)*(y4*y4) := by unfold deltaX4; ring
    have hA : Real.sqrt (4 * (2*2) * Δ) = 4 * Real.sqrt Δ := by
      have h16 : 4 * (2*2 : ℝ) * Δ = 4 ^ 2 * Δ := by ring
      rw [h16, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [hdx, hdx4, hA, atn2_eq_arctan (by positivity)]
    have hpos_arg : 0 < 4 * Real.sqrt Δ / ((y1 * y1) * (y4 * y4)) := by positivity
    have hrec := Real.arctan_inv_of_pos hpos_arg
    have hinv_eq : (y1 * y1) * (y4 * y4) / (4 * Real.sqrt Δ) = (4 * Real.sqrt Δ / ((y1 * y1) * (y4 * y4)))⁻¹ := by
      rw [inv_div]
    rw [neg_div, Real.arctan_neg, hinv_eq, hrec]
    simp only [Slice2DCert.f55, Slice2DCert.f54, Slice2DCert.f52, Slice2DCert.f53, Slice2DCert.f31,
      Slice2DCert.f26, Slice2DCert.f7, Slice2DCert.f3, Slice2DCert.f4, Slice2DCert.f1, Slice2DCert.f2,
      hf30, y, Matrix.cons_val_zero, Matrix.cons_val_one, div_eq_mul_inv]
    norm_num
  have hd3_eq : dihY 2 y1 2 2 y4 2 = dihY 2 2 y1 2 2 y4 := dihY_swap2356 ..
  have hd5_eq : dihY 2 y1 2 2 y4 2 = dihY 2 2 y1 2 2 y4 := hd3_eq
  have hd6_eq : dihY 2 y1 2 2 y4 2 = dihY 2 2 y1 2 2 y4 := hd3_eq
  have hlm1 : lmfun (y1 / 2) = 0 := xll_lmfun_zero h1
  have hlm4 : lmfun (y4 / 2) = 0 := xll_lmfun_zero h4
  have hlm2 : lmfun ((2 : ℝ) / 2) = 1 := by unfold lmfun h0; rw [if_pos (by norm_num)]; norm_num
  have ⟨_, hmm1, hmm2⟩ := slice2D_consts y
  have hpi0 : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
  rw [gamma4fgcy_six_dih, hvol, hd1, hd4, hd3_eq, hd2, hlm1, hlm4, hlm2]
  simp only [Slice2DCert.slice2DTarget, Slice2DCert.f74, Slice2DCert.f73, Slice2DCert.f71,
    Slice2DCert.f72, Slice2DCert.f69, Slice2DCert.f70, Slice2DCert.f60, Slice2DCert.f63,
    Slice2DCert.f62, Slice2DCert.f61, Slice2DCert.f68, Slice2DCert.f67, Slice2DCert.f65,
    Slice2DCert.f66, Slice2DCert.f64, Slice2DCert.f27, Slice2DCert.f25, Slice2DCert.f7,
    Slice2DCert.f5, hmm1, hmm2]
  field_simp [hpi0]
  norm_num; ring

end Kepler.Nli.Banks.Tsk.SlimXLL

namespace Kepler.Text

open Kepler.Nli.Banks.Tsk.SlimXLL

/-- **TSKAJXY-XLLIPLS closed (slim pure Standard Three proof, 52 K2T leaves total!)**
Drop-in replacement for `Kepler.Text.packIneqTskXLLIPLS` with ZERO imports from
`Kepler.Interval.Cases.TskXLL*`. -/
theorem packIneqTskXLLIPLS_slim : bank_TSKAJXYXLLIPLS := by
  intro y1 y2 y3 y4 y5 y6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  have hb : xllInBox y1 y2 y3 y4 y5 y6 :=
    ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩
  have hpin := xll_pin_short_edges hb
  have h2d : 0 < Slice2DCert.slice2DTarget ![y1, y4, 0, 0, 0, 0] :=
    Slice2DCert.slice2D_pos _ (slice2DCert_mem h1 h1' h4 h4')
  rw [slice2D_eq_gamma4 h1 h1' h4 h4'] at h2d
  linarith

#print axioms packIneqTskXLLIPLS_slim

end Kepler.Text
