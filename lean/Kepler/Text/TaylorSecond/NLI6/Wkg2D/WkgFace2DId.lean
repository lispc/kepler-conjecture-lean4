/-
Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgFace2DId — lane `tsk-wkguesb-2d-close-w3`
(2026-12-09).

Exact 2D base-face identity:
  `fDAG2F ![y1, y4] = gamma4fgcy y1 2.01 2 y4 2 2 lmfun`
for all `y1, y4 ∈ [2·hplus, √8]`.

Proof ingredients:
* `pi_div2_add_atn2_pos_mobius`: for `A, B > 0`,
  `π/2 + atn2 A B = 3π/4 + arctan((B - A)/(B + A))` (via `Real.arctan_add` + `Real.arctan_one`);
* `pi_div2_add_atn2_neg` (from `WkgSchlafli`): for `A, B > 0`,
  `π/2 + atn2 A (-B) = arctan(A / B)`;
* `solY_sum_eq_two_dih`: collapses the 4 `solY` terms to `2 * Σ₆ dihY - 4π` via `WkgSym`;
* exact `lmfun` evaluations (`0` at `y1/2, y4/2`; `51/52` at `2.01/2`; `1` at `1`);
* exact π cancellation: `2*mm1/π * (2*(3π/2) - 4π) = -2*mm1`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgBase2DAlign
import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgSchlafli
import Mathlib.Data.Fin.VecNotation

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace Wkg2D

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgBase2DAlign

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

/-! ## 1. `atn2` Möbius shift and `solY` sum collapse -/

theorem atn2_of_pos_pos {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    atn2 A B = Real.arctan (B / A) := by
  unfold atn2
  by_cases h1 : |B| < A
  · rw [if_pos h1]
  · rw [if_neg h1, if_pos hB]
    have hBA : 0 < B / A := div_pos hB hA
    have hrec : A / B = (B / A)⁻¹ := by field_simp [ne_of_gt hA, ne_of_gt hB]
    rw [hrec, Real.arctan_inv_of_pos hBA]
    ring

/-- Möbius shift for `A, B > 0`:
`π/2 + atn2 A B = 3π/4 + arctan ((B - A) / (B + A))`. -/
theorem pi_div2_add_atn2_pos_mobius {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Real.pi / 2 + atn2 A B = 3 * Real.pi / 4 + Real.arctan ((B - A) / (B + A)) := by
  rw [atn2_of_pos_pos hA hB]
  have hsum : 0 < B + A := by linarith
  have hvlt : (1 : ℝ) * ((B - A) / (B + A)) < 1 := by
    rw [one_mul, div_lt_one hsum]; linarith
  have hadd := Real.arctan_add hvlt
  rw [Real.arctan_one] at hadd
  have harg : (1 + (B - A) / (B + A)) / (1 - 1 * ((B - A) / (B + A))) = B / A := by
    field_simp [ne_of_gt hA, ne_of_gt hsum]
    ring
  rw [harg] at hadd
  linarith

/-- Collapse the four `solY` terms of `vol4f` to `2 * Σ₆ dihY - 4π` via `WkgSym`. -/
theorem solY_sum_eq_two_dih (y1 y2 y3 y4 y5 y6 : ℝ) :
    solY y1 y2 y3 y4 y5 y6 + solY y1 y5 y6 y4 y2 y3
      + solY y4 y5 y3 y1 y2 y6 + solY y4 y2 y6 y1 y5 y3 =
    2 * (dihY y1 y2 y3 y4 y5 y6 + dihY y2 y3 y1 y5 y6 y4 + dihY y3 y1 y2 y6 y4 y5
       + dihY y4 y3 y5 y1 y6 y2 + dihY y5 y1 y6 y2 y4 y3 + dihY y6 y1 y5 y3 y4 y2)
      - 4 * Real.pi := by
  unfold solY
  have e1 : dihY y1 y5 y6 y4 y2 y3 = dihY y1 y2 y3 y4 y5 y6 := dihY_rho y1 y2 y3 y4 y5 y6
  have e2 : dihY y2 y6 y4 y5 y3 y1 = dihY y2 y3 y1 y5 y6 y4 := dihY_rho y2 y3 y1 y5 y6 y4
  have e3 : dihY y3 y4 y5 y6 y1 y2 = dihY y3 y1 y2 y6 y4 y5 := dihY_rho y3 y1 y2 y6 y4 y5
  have e4a : dihY y4 y5 y3 y1 y2 y6 = dihY y4 y3 y5 y1 y6 y2 := dihY_s23 y4 y3 y5 y1 y6 y2
  have e4b : dihY y4 y2 y6 y1 y5 y3 = dihY y4 y3 y5 y1 y6 y2 := dihY_s01 y4 y3 y5 y1 y6 y2
  have e5a : dihY y5 y6 y1 y2 y3 y4 = dihY y5 y1 y6 y2 y4 y3 := dihY_s23 y5 y1 y6 y2 y4 y3
  have e5b : dihY y5 y3 y4 y2 y6 y1 = dihY y5 y1 y6 y2 y4 y3 := dihY_s01 y5 y1 y6 y2 y4 y3
  have e6 : dihY y6 y4 y2 y3 y1 y5 = dihY y6 y1 y5 y3 y4 y2 := dihY_rho y6 y1 y5 y3 y4 y2
  linear_combination e1 + e2 + e3 + e4a + e4b + e5a + e5b + e6

/-! ## 2. Exact `lmfun` values on the 2D face -/

private theorem lmfun_201_div2 : lmfun ((2.01 : ℝ) / 2) = 51 / 52 := by
  unfold lmfun h0
  rw [if_pos (by norm_num)]
  norm_num

private theorem lmfun_two_div2 : lmfun ((2 : ℝ) / 2) = 1 := by
  unfold lmfun h0
  rw [if_pos (by norm_num)]
  norm_num

/-! ## 3. Exact 2D face identity `fDAG2F ![y1, y4] = gamma4fgcy y1 2.01 2 y4 2 2 lmfun` -/

private theorem sqrt_4_sq_mul_face {a D : ℝ} (ha : 0 < a) :
    Real.sqrt (4 * (a * a) * D) = 2 * a * Real.sqrt D := by
  rw [show 4 * (a * a) * D = (2 * a) ^ 2 * D by ring,
      Real.sqrt_mul (sq_nonneg (2 * a)), Real.sqrt_sq (by linarith)]

/-- On the 2D base face `[2·hplus, √8]²`, the 80-node mechanical DAG `fDAG2F`
equals `gamma4fgcy y1 2.01 2 y4 2 2 lmfun` identically. -/
theorem fDAG2F_eq_gamma4 {y1 y4 : ℝ}
    (h1l : 2 * hplus ≤ y1) (h1h : y1 ≤ Real.sqrt 8)
    (h4l : 2 * hplus ≤ y4) (h4h : y4 ≤ Real.sqrt 8) :
    fDAG2F ![y1, y4] = gamma4fgcy y1 2.01 2 y4 2 2 lmfun := by
  have q1 := wkg_sq_long h1l h1h
  have q4 := wkg_sq_long h4l h4h
  have hh0 : h0 = (1.26 : ℝ) := rfl
  have hy1gt : 2 * h0 < y1 := by rw [wkg_two_hplus_eq] at h1l; rw [hh0]; linarith
  have hy4gt : 2 * h0 < y4 := by rw [wkg_two_hplus_eq] at h4l; rw [hh0]; linarith
  have hy1p : 0 < y1 := by rw [hh0] at hy1gt; linarith
  have hy4p : 0 < y4 := by rw [hh0] at hy4gt; linarith
  have h2le : (2 : ℝ) ≤ (15397 : ℝ) / 6250 := by norm_num
  have h201le : (2.01 : ℝ) ≤ (15397 : ℝ) / 6250 := by norm_num
  have hd : 0 < deltaY y1 2.01 2 y4 2 2 :=
    wkg_deltaY_pos_y2 h1l h1h le_rfl h201le le_rfl h2le h4l h4h le_rfl h2le le_rfl h2le
  have hd' : 0 < deltaX (y1*y1) (2.01*2.01) (2*2) (y4*y4) (2*2) (2*2) := hd
  set x1 := y1 * y1
  set x4 := y4 * y4
  set D := deltaX x1 (2.01 * 2.01) (2 * 2) x4 (2 * 2) (2 * 2)
  set sD := Real.sqrt D
  have hsDpos : 0 < sD := Real.sqrt_pos.mpr hd'
  -- The six face polynomials
  set p16 := x1 * (x1 + 2 * x4 - (160401 : ℝ) / 10000)
  set p20 := x4 * (2 * x1 + x4 - (160401 : ℝ) / 10000)
  set p25 := x1 * x4 + (401 : ℝ) / 10000 * (x1 + x4) + (-32240801 : ℝ) / 100000000
  set p27 := x1 * x4 + (-401 : ℝ) / 1250
  set p31 := x1 * x4 - (401 : ℝ) / 10000 * x1 + (401 : ℝ) / 1250
  set p34 := x1 * x4 - (401 : ℝ) / 10000 * x4 + (401 : ℝ) / 1250
  have hp16 : 0 < p16 := by dsimp only [p16]; nlinarith [q1.1, q4.1]
  have hp20 : 0 < p20 := by dsimp only [p20]; nlinarith [q1.1, q4.1]
  have hp25 : 0 < p25 := by dsimp only [p25]; nlinarith [q1.1, q4.1]
  have hp27 : 0 < p27 := by dsimp only [p27]; nlinarith [q1.1, q4.1]
  have hp31 : 0 < p31 := by dsimp only [p31]; nlinarith [q1.1, q1.2, q4.1]
  have hp34 : 0 < p34 := by dsimp only [p34]; nlinarith [q1.1, q4.1, q4.2]
  -- Polynomial identities matching the 6 `deltaX4` arguments and `D`
  have hD_eq : x1 * x4 * ((160401 : ℝ) / 10000 - (x1 + x4)) - (160801 : ℝ) / 25000000 = D := by
    simp only [D, deltaX]; ring
  have hd4_1 : deltaX4 x1 (2.01 * 2.01) (2 * 2) x4 (2 * 2) (2 * 2) = -p16 := by
    simp only [deltaX4, p16]; ring
  have hd4_2 : deltaX4 (2.01 * 2.01) (2 * 2) x1 (2 * 2) (2 * 2) x4 = p25 := by
    simp only [deltaX4, p25]; ring
  have hd4_3 : deltaX4 (2 * 2) x1 (2.01 * 2.01) (2 * 2) x4 (2 * 2) = p31 := by
    simp only [deltaX4, p31]; ring
  have hd4_4 : deltaX4 x4 (2 * 2) (2 * 2) x1 (2 * 2) (2.01 * 2.01) = -p20 := by
    simp only [deltaX4, p20]; ring
  have hd4_5 : deltaX4 (2 * 2) x1 (2 * 2) (2.01 * 2.01) x4 (2 * 2) = p27 := by
    simp only [deltaX4, p27]; ring
  have hd4_6 : deltaX4 (2 * 2) x1 (2 * 2) (2 * 2) x4 (2.01 * 2.01) = p34 := by
    simp only [deltaX4, p34]; ring
  -- Evaluate the six `dihY` terms on the 2D face
  have hdih1 : dihY y1 2.01 2 y4 2 2 =
      3 * Real.pi / 4 + Real.arctan ((p16 - y1 * (2 * sD)) / (p16 + y1 * (2 * sD))) := by
    unfold dihY dihXf
    change Real.pi / 2 + atn2 (Real.sqrt (4 * x1 * D)) (-(deltaX4 x1 (2.01 * 2.01) (2 * 2) x4 (2 * 2) (2 * 2))) = _
    rw [hd4_1, neg_neg, sqrt_4_sq_mul_face hy1p]
    have hA : 0 < 2 * y1 * sD := by positivity
    rw [pi_div2_add_atn2_pos_mobius hA hp16]
    congr 2; ring
  have hdih4 : dihY y4 2 2 y1 2 2.01 =
      3 * Real.pi / 4 + Real.arctan ((p20 - y4 * (2 * sD)) / (p20 + y4 * (2 * sD))) := by
    unfold dihY dihXf
    rw [g4d_deltaX_p435162 (y1*y1) (2.01*2.01) (2*2) (y4*y4) (2*2) (2*2)]
    change Real.pi / 2 + atn2 (Real.sqrt (4 * x4 * D)) (-(deltaX4 x4 (2 * 2) (2 * 2) x1 (2 * 2) (2.01 * 2.01))) = _
    rw [hd4_4, neg_neg, sqrt_4_sq_mul_face hy4p]
    have hA : 0 < 2 * y4 * sD := by positivity
    rw [pi_div2_add_atn2_pos_mobius hA hp20]
    congr 2; ring
  have hdih2 : dihY 2.01 2 y1 2 2 y4 = Real.arctan (((201 : ℝ) / 50 * sD) / p25) := by
    unfold dihY dihXf
    rw [g4d_deltaX_p231564 (y1*y1) (2.01*2.01) (2*2) (y4*y4) (2*2) (2*2)]
    change Real.pi / 2 + atn2 (Real.sqrt (4 * (2.01 * 2.01) * D)) (-(deltaX4 (2.01 * 2.01) (2 * 2) x1 (2 * 2) (2 * 2) x4)) = _
    rw [hd4_2, sqrt_4_sq_mul_face (by norm_num : (0 : ℝ) < 2.01)]
    have hA : 0 < 2 * (2.01 : ℝ) * sD := by positivity
    rw [pi_div2_add_atn2_neg hA hp25]
    congr 1; ring
  have hdih3 : dihY 2 y1 2.01 2 y4 2 = Real.arctan ((4 * sD) / p31) := by
    unfold dihY dihXf
    rw [g4d_deltaX_p312645 (y1*y1) (2.01*2.01) (2*2) (y4*y4) (2*2) (2*2)]
    change Real.pi / 2 + atn2 (Real.sqrt (4 * (2 * 2) * D)) (-(deltaX4 (2 * 2) x1 (2.01 * 2.01) (2 * 2) x4 (2 * 2))) = _
    rw [hd4_3, sqrt_4_sq_mul_face (by norm_num : (0 : ℝ) < 2)]
    have hA : 0 < 2 * (2 : ℝ) * sD := by positivity
    rw [pi_div2_add_atn2_neg hA hp31]
    congr 1; ring
  have hdih5 : dihY 2 y1 2 2.01 y4 2 = Real.arctan ((4 * sD) / p27) := by
    unfold dihY dihXf
    rw [g4d_deltaX_p516243 (y1*y1) (2.01*2.01) (2*2) (y4*y4) (2*2) (2*2)]
    change Real.pi / 2 + atn2 (Real.sqrt (4 * (2 * 2) * D)) (-(deltaX4 (2 * 2) x1 (2 * 2) (2.01 * 2.01) x4 (2 * 2))) = _
    rw [hd4_5, sqrt_4_sq_mul_face (by norm_num : (0 : ℝ) < 2)]
    have hA : 0 < 2 * (2 : ℝ) * sD := by positivity
    rw [pi_div2_add_atn2_neg hA hp27]
    congr 1; ring
  have hdih6 : dihY 2 y1 2 2 y4 2.01 = Real.arctan ((4 * sD) / p34) := by
    unfold dihY dihXf
    rw [g4d_deltaX_p615342 (y1*y1) (2.01*2.01) (2*2) (y4*y4) (2*2) (2*2)]
    change Real.pi / 2 + atn2 (Real.sqrt (4 * (2 * 2) * D)) (-(deltaX4 (2 * 2) x1 (2 * 2) (2 * 2) x4 (2.01 * 2.01))) = _
    rw [hd4_6, sqrt_4_sq_mul_face (by norm_num : (0 : ℝ) < 2)]
    have hA : 0 < 2 * (2 : ℝ) * sD := by positivity
    rw [pi_div2_add_atn2_neg hA hp34]
    congr 1; ring
  -- Evaluate the RHS `gamma4fgcy y1 2.01 2 y4 2 2 lmfun`
  have hrhs : gamma4fgcy y1 2.01 2 y4 2 2 lmfun =
      (1 / 12 : ℝ) * sD + (2 * mm1)
      - (4 * mm1 / Real.pi) *
          (Real.arctan ((p16 - y1 * (2 * sD)) / (p16 + y1 * (2 * sD)))
           + Real.arctan ((p20 - y4 * (2 * sD)) / (p20 + y4 * (2 * sD))))
      - (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * (51 / 52 : ℝ)) *
          Real.arctan (((201 : ℝ) / 50 * sD) / p25)
      - (4 * mm1 / Real.pi - 8 * mm2 / Real.pi) *
          (Real.arctan ((4 * sD) / p31) + Real.arctan ((4 * sD) / p27) + Real.arctan ((4 * sD) / p34)) := by
    unfold gamma4fgcy volY volXf vol4f
    rw [solY_sum_eq_two_dih, lmfun_zero_of_gt hy1gt, lmfun_zero_of_gt hy4gt,
        lmfun_201_div2, lmfun_two_div2, hdih1, hdih2, hdih3, hdih4, hdih5, hdih6]
    change sD / 12 - _ = _
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi]
    ring
  rw [hrhs]
  -- Evaluate the LHS `fDAG2F ![y1, y4]` (cleanly reducing vector indexing + 10 QR constants + 4 wVals)
  unfold fDAG2F
  have hidx0 : ∀ h : 0 < 2, ![y1, y4] ⟨0, h⟩ = y1 := fun _ => rfl
  have hidx1 : ∀ h : 1 < 2, ![y1, y4] ⟨1, h⟩ = y4 := fun _ => rfl
  simp only [hidx0, hidx1]
  have hc6 : (((((⟨(160401 : Int), 9999⟩ : QR).n : ℚ) / ((((⟨(160401 : Int), 9999⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ)) = 160401 / 10000 := by norm_num
  have hc7 : (((((⟨(160801 : Int), 24999999⟩ : QR).n : ℚ) / ((((⟨(160801 : Int), 24999999⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ)) = 160801 / 25000000 := by norm_num
  have hc12 : (((((⟨(2 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(2 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ)) = 2 := by norm_num
  have hc21 : (((((⟨(401 : Int), 9999⟩ : QR).n : ℚ) / ((((⟨(401 : Int), 9999⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ)) = 401 / 10000 := by norm_num
  have hc22 : (((((⟨(-32240801 : Int), 99999999⟩ : QR).n : ℚ) / ((((⟨(-32240801 : Int), 99999999⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ)) = -32240801 / 100000000 := by norm_num
  have hc26 : (((((⟨(-401 : Int), 1249⟩ : QR).n : ℚ) / ((((⟨(-401 : Int), 1249⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ)) = -401 / 1250 := by norm_num
  have hc28 : (((((⟨(401 : Int), 1249⟩ : QR).n : ℚ) / ((((⟨(401 : Int), 1249⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ)) = 401 / 1250 := by norm_num
  have hc48 : (((((⟨(201 : Int), 49⟩ : QR).n : ℚ) / ((((⟨(201 : Int), 49⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ)) = 201 / 50 := by norm_num
  have hc49 : (((((⟨(4 : Int), 0⟩ : QR).n : ℚ) / ((((⟨(4 : Int), 0⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ)) = 4 := by norm_num
  have hc64 : (((((⟨(1 : Int), 11⟩ : QR).n : ℚ) / ((((⟨(1 : Int), 11⟩ : QR).d + 1 : Nat)) : ℚ)) : ℝ)) = 1 / 12 := by norm_num
  have hw1 : wVal 1 = 4 * mm1 / Real.pi := rfl
  have hw3 : wVal 3 = 2 * mm1 := rfl
  have hw4 : wVal 4 = 4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * (51 / 52 : ℝ) := rfl
  have hw5 : wVal 5 = 4 * mm1 / Real.pi - 8 * mm2 / Real.pi := rfl
  simp only [hc6, hc7, hc12, hc21, hc22, hc26, hc28, hc48, hc49, hc64, hw1, hw3, hw4, hw5]
  have hsD_eq : Real.sqrt (y1 * y1 * (y4 * y4) * (160401 / 10000 - (y1 * y1 + y4 * y4)) - 160801 / 25000000) = sD := by
    rw [show y1 * y1 * (y4 * y4) * (160401 / 10000 - (y1 * y1 + y4 * y4)) - 160801 / 25000000 = D by
      rw [← hD_eq]]
  rw [hsD_eq]
  -- Match each of the 6 arctan arguments identically
  have ha1 : (y1 * y1 * (y1 * y1 + 2 * (y4 * y4) - 160401 / 10000) - y1 * (2 * sD)) *
      (y1 * y1 * (y1 * y1 + 2 * (y4 * y4) - 160401 / 10000) + y1 * (2 * sD))⁻¹ =
      (p16 - y1 * (2 * sD)) / (p16 + y1 * (2 * sD)) := by
    simp only [p16, x1, x4, div_eq_mul_inv]
  have ha2 : (y4 * y4 * (2 * (y1 * y1) + y4 * y4 - 160401 / 10000) - y4 * (2 * sD)) *
      (y4 * y4 * (2 * (y1 * y1) + y4 * y4 - 160401 / 10000) + y4 * (2 * sD))⁻¹ =
      (p20 - y4 * (2 * sD)) / (p20 + y4 * (2 * sD)) := by
    simp only [p20, x1, x4, div_eq_mul_inv]
  have ha3 : 201 / 50 * sD * (y1 * y1 * (y4 * y4) + 401 / 10000 * (y1 * y1 + y4 * y4) + -32240801 / 100000000)⁻¹ =
      201 / 50 * sD / p25 := by
    simp only [p25, x1, x4, div_eq_mul_inv]
  have ha4 : 4 * sD * (y1 * y1 * (y4 * y4) - 401 / 10000 * (y1 * y1) + 401 / 1250)⁻¹ = 4 * sD / p31 := by
    simp only [p31, x1, x4, div_eq_mul_inv]
  have ha5 : 4 * sD * (y1 * y1 * (y4 * y4) + -401 / 1250)⁻¹ = 4 * sD / p27 := by
    simp only [p27, x1, x4, div_eq_mul_inv]
  have ha6 : 4 * sD * (y1 * y1 * (y4 * y4) - 401 / 10000 * (y4 * y4) + 401 / 1250)⁻¹ = 4 * sD / p34 := by
    simp only [p34, x1, x4, div_eq_mul_inv]
  rw [ha1, ha2, ha3, ha4, ha5, ha6]

#print axioms fDAG2F_eq_gamma4

end Wkg2D
end NLI6
end Kepler.Text.TaylorSecond
