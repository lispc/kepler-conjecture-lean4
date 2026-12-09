/-
Kepler.Text.TaylorSecond.NLI6.LP829Family.StmtBridgeSib — lane `lp-829-wave23-close-w1`
(2026-12-09).

Complete parameterized 6D-to-5D statement bridge for the 4 remaining LP 829 siblings:
  * `bank_bridge_101` (`6404645741`, `c = 1.914`,  `T = 0.155`,  Branch S + Branch F on `boxF640`)
  * `bank_bridge_102` (`1968758929`, `c = 2.9`,    `T = 0.21`,   pure Branch S)
  * `bank_bridge_103` (`6723997360`, `c = 4.05`,   `T = 0.501/2`,pure Branch S)
  * `bank_bridge_100` (`2513405547`, `c = 6.8158`, `T = 0.316`,  pure Branch S)

Reuses:
  * `ArctanShift.{dih1_collapse, d5star_affine, scout_id2}`;
  * `StmtBridge829.{arctan_mobius_half_any, arctan_mobius_half_neg_any}`;
  * Landed shared prerequisites `PrereqX4lb.x4lb_pos` (monotone in `c ≥ 0.833`) and
    `PrereqP3d.corner0_pos..corner7_pos` (independent of `(c, T)`).

Proves Mobius denominator positivity (`den2 > 0`, `den3 > 0` for all `c ≥ 1`, and
`U - d4(4)^2 > 0`, `den1/2/3 > 0` on `boxF640`) purely algebraically (0 extra leaf certificates).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.IneqClosureDefs
import Kepler.Text.TaylorSecond.NLI6.LP829Family.ArctanShift
import Kepler.Text.TaylorSecond.NLI6.LP829Family.AlignSib
import Kepler.Text.TaylorSecond.NLI6.LP829Family.StmtBridge829

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace LP829Family

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero QR.toQ)

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## 1. Box helpers, Heron positivity, and `deltaX4 > 0` -/

private theorem upsX_heron_s (a b c : ℝ) :
    upsX (a * a) (b * b) (c * c) = (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by
  unfold upsX; ring

private theorem upsX_pos_126_s {y1 y2 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) := by
  rw [upsX_heron_s]
  have ha : 0 < y1 + y2 + y6 := by linarith
  have hb : 0 < y1 + y2 - y6 := by linarith
  have hc : 0 < y1 - y2 + y6 := by linarith
  have hd : 0 < -y1 + y2 + y6 := by linarith
  positivity

private theorem upsX_pos_135_s {y1 y3 y5 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10) :
    0 < upsX (y1 * y1) (y3 * y3) (y5 * y5) := by
  rw [upsX_heron_s]
  have ha : 0 < y1 + y3 + y5 := by linarith
  have hb : 0 < y1 + y3 - y5 := by linarith
  have hc : 0 < y1 - y3 + y5 := by linarith
  have hd : 0 < -y1 + y3 + y5 := by linarith
  positivity

private theorem upsX_pos_234_s {y2 y3 t : ℝ}
    (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (ht : 2 ≤ t ∧ t ≤ 3969 / 625) :
    0 < upsX (y2 * y2) (y3 * y3) t := by
  set r := Real.sqrt t
  have hr2 : r * r = t := Real.mul_self_sqrt (by linarith)
  rw [← hr2, upsX_heron_s]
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

private theorem deltaX4_pos_box_s {x1 x2 x3 t x5 x6 : ℝ}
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

private theorem sq_mem_box252_s {z : ℝ} (h : 2 ≤ z ∧ z ≤ 63 / 25) :
    4 ≤ z * z ∧ z * z ≤ 3969 / 625 := by
  constructor
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ z - 2) (by linarith : (0 : ℝ) ≤ z + 2)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 63 / 25 - z) (by linarith : (0 : ℝ) ≤ 63 / 25 + z)]

private theorem sq_mem_box39_s {z : ℝ} (h : 301 / 100 ≤ z ∧ z ≤ 39 / 10) :
    90601 / 10000 ≤ z * z ∧ z * z ≤ 1521 / 100 := by
  constructor
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ z - 301 / 100) (by linarith : (0 : ℝ) ≤ z + 301 / 100)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 39 / 10 - z) (by linarith : (0 : ℝ) ≤ 39 / 10 + z)]

private theorem mem_rootBox5D_s {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10)
    (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    rootBox5D.mem ![y1, y2, y3, y5, y6] := by
  intro i
  fin_cases i <;> simp only [rootBox5D, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num <;>
    first | exact h1 | exact h2 | exact h3 | exact h5 | exact h6

private theorem mem_rootBox3D_s {y1 y2 y3 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) :
    rootBox3D.mem ![y1, y2, y3] := by
  intro i
  fin_cases i <;> simp only [rootBox3D, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.head_cons, Matrix.cons_val_fin_one] <;> norm_num <;>
    first | exact h1 | exact h2 | exact h3

private theorem cLy_pos_s : 0 < const1 * (25 / 13 : ℝ) := by
  have hm := mem_cLy
  simp only [QInterval.mem, QI.toQI] at hm
  have hlo : (0 : ℝ) < (qCLy.lo.toQ : ℝ) := by
    have hb : dZero.lt qCLy.lo = true := by decide +kernel
    have hq := (Wt0Jet.toQ_lt _ _).mp hb
    rw [Wt0Jet.toQ_dZero] at hq
    exact_mod_cast hq
  linarith [hm.1]

/-! ## 2. Algebraic Mobius denominator positivity for all `c ≥ 1` (0 leaves!) -/

private theorem den2_pos_sib {c y1 y2 y3 y5 y6 : ℝ} (hc : 1 ≤ c)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10)
    (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
    let s126 := Real.sqrt (upsX x1 x2 x6)
    let s135 := Real.sqrt (upsX x1 x3 x5)
    let p126 := x1 + x2 - x6
    let p135 := x1 + x3 - x5
    let w2 := (2 * Real.sqrt c) * (y1 * y2)
    let q2 := Real.sqrt (c + 1) * (p135 * s126)
    0 < 2 * (w2 * s135) + (p126 * s135 - q2) := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3; set x5 := y5 * y5; set x6 := y6 * y6
  set u126 := upsX x1 x2 x6
  set u135 := upsX x1 x3 x5
  set s126 := Real.sqrt u126
  set s135 := Real.sqrt u135
  set p126 := x1 + x2 - x6
  set p135 := x1 + x3 - x5
  set sc := Real.sqrt c
  set scp1 := Real.sqrt (c + 1)
  have hx1 := sq_mem_box252_s h1
  have hx2 := sq_mem_box252_s h2
  have hx3 := sq_mem_box252_s h3
  have hx5 := sq_mem_box39_s h5
  have hx6 := sq_mem_box252_s h6
  have hu126 : 0 < u126 := upsX_pos_126_s h1 h2 h6
  have hu135 : 0 < u135 := upsX_pos_135_s h1 h3 h5
  have hs126 : 0 < s126 := Real.sqrt_pos.mpr hu126
  have hs135 : 0 < s135 := Real.sqrt_pos.mpr hu135
  have hsc : 0 < sc := Real.sqrt_pos.mpr (by linarith)
  have hscp1 : 0 < scp1 := Real.sqrt_pos.mpr (by linarith)
  have hp126 : 1 < p126 := by dsimp only [p126]; linarith
  have hy12 : 4 ≤ y1 * y2 := by nlinarith
  by_cases hp135_le : p135 ≤ 0
  · have hq2_le : scp1 * (p135 * s126) ≤ 0 := by nlinarith [mul_nonpos_of_nonpos_of_nonneg hp135_le (le_of_lt hs126)]
    have hpos : 0 < (p126 + 4 * sc * (y1 * y2)) * s135 := mul_pos (by nlinarith) hs135
    linarith
  · push_neg at hp135_le
    have hp135_hi : p135 < 37 / 10 := by dsimp only [p135]; linarith
    have hu126_lt : u126 < 196 := by
      dsimp only [u126, upsX]
      nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x6]
    have hs126_lt : s126 < 14 := by
      have hsq : u126 < (14 : ℝ) ^ 2 := by norm_num; linarith
      have hlt := Real.sqrt_lt_sqrt (le_of_lt hu126) hsq
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14)] at hlt
    have hu135_gt : 36 < u135 := by
      have hher : u135 = (y1 + y3 + y5) * (y1 + y3 - y5) * (y1 - y3 + y5) * (-y1 + y3 + y5) :=
        upsX_heron_s y1 y3 y5
      have ha : 7 ≤ y1 + y3 + y5 := by linarith
      have hsum_hi : y1 + y3 + y5 ≤ 9 := by linarith
      have hprod : 8 < (y1 + y3 + y5) * (y1 + y3 - y5) := by
        have hid : (y1 + y3 + y5) * (y1 + y3 - y5) = p135 + 2 * y1 * y3 := by
          dsimp only [p135, x1, x3, x5]; ring
        nlinarith
      have hb : 8 / 9 < y1 + y3 - y5 := by nlinarith
      have hc1 : 249 / 100 ≤ y1 - y3 + y5 := by linarith
      have hd1 : 249 / 100 ≤ -y1 + y3 + y5 := by linarith
      rw [hher]
      have h12 : 8 < (y1 + y3 + y5) * (y1 + y3 - y5) := hprod
      have h34 : (249 / 100 : ℝ) * (249 / 100) ≤ (y1 - y3 + y5) * (-y1 + y3 + y5) := by nlinarith
      nlinarith
    have hs135_gt : 6 < s135 := by
      have hsq : (6 : ℝ) ^ 2 < u135 := by norm_num; linarith
      have hlt := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 6 ^ 2) hsq
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)] at hlt
    have hsc2 : sc * sc = c := Real.mul_self_sqrt (by linarith)
    have hscp12 : scp1 * scp1 = c + 1 := Real.mul_self_sqrt (by linarith)
    have hratio : 52 * scp1 < 96 * sc := by
      have hsq : (52 * scp1) ^ 2 < (96 * sc) ^ 2 := by
        have h1 : (52 * scp1) ^ 2 = 2704 * (scp1 * scp1) := by ring
        have h2 : (96 * sc) ^ 2 = 9216 * (sc * sc) := by ring
        rw [h1, h2, hscp12, hsc2]; linarith
      nlinarith
    have hL : 96 * sc < (p126 + 4 * sc * (y1 * y2)) * s135 := by
      have hA : 16 * sc < p126 + 4 * sc * (y1 * y2) := by nlinarith
      nlinarith
    have hR : scp1 * (p135 * s126) < 52 * scp1 := by
      have hp : p135 * s126 < (37 / 10 : ℝ) * 14 := by nlinarith
      nlinarith
    have hmain : scp1 * (p135 * s126) < (p126 + 4 * sc * (y1 * y2)) * s135 := by linarith
    dsimp only
    linarith

private theorem den3_pos_sib {c y1 y2 y3 y5 y6 : ℝ} (hc : 1 ≤ c)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10)
    (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
    let s126 := Real.sqrt (upsX x1 x2 x6)
    let s135 := Real.sqrt (upsX x1 x3 x5)
    let p126 := x1 + x2 - x6
    let p135 := x1 + x3 - x5
    let w3 := (2 * Real.sqrt c) * (y1 * y3)
    let q3 := Real.sqrt (c + 1) * (p126 * s135)
    0 < 2 * (w3 * s126) - (p135 * s126 - q3) := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3; set x5 := y5 * y5; set x6 := y6 * y6
  have hx1 := sq_mem_box252_s h1
  have hx2 := sq_mem_box252_s h2
  have hx3 := sq_mem_box252_s h3
  have hx5 := sq_mem_box39_s h5
  have hx6 := sq_mem_box252_s h6
  have hs126 : 0 < Real.sqrt (upsX x1 x2 x6) := Real.sqrt_pos.mpr (upsX_pos_126_s h1 h2 h6)
  have hs135 : 0 < Real.sqrt (upsX x1 x3 x5) := Real.sqrt_pos.mpr (upsX_pos_135_s h1 h3 h5)
  have hsc : 1 ≤ Real.sqrt c := by
    have h1' := Real.sqrt_le_sqrt hc; rwa [Real.sqrt_one] at h1'
  have hscp1 : 0 < Real.sqrt (c + 1) := Real.sqrt_pos.mpr (by linarith)
  have hp126 : 0 < x1 + x2 - x6 := by linarith
  have hp135 : x1 + x3 - x5 < 4 := by linarith
  have h13 : 4 ≤ y1 * y3 := by nlinarith
  have hcoeff : 0 < 4 * Real.sqrt c * (y1 * y3) - (x1 + x3 - x5) := by nlinarith
  have hq3 : 0 < Real.sqrt (c + 1) * ((x1 + x2 - x6) * Real.sqrt (upsX x1 x3 x5)) := by positivity
  dsimp only
  nlinarith

/-! ## 3. Corner lifting for `targetP3d` and `HasDerivAt` / `taumX4Atn` chain -/

private theorem affine_pos_s {a b x fa fb fx : ℝ} (hab : a < b)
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

private theorem concave_quad_pos_s {a b x fa fb fx c2 : ℝ} (hab : a < b)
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

private theorem targetP3d_pos_all_s {y : Fin 3 → ℝ} (hy0 : 2 ≤ y 0)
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
    affine_pos_s (by norm_num) h6 hc0 hc1 (by unfold targetP3d; ring)
  have ha1 : 0 < targetP3d 2 (1521 / 100) x6 y :=
    affine_pos_s (by norm_num) h6 hc2 hc3 (by unfold targetP3d; ring)
  have ha2 : 0 < targetP3d (3969 / 625) (90601 / 10000) x6 y :=
    affine_pos_s (by norm_num) h6 hc4 hc5 (by unfold targetP3d; ring)
  have ha3 : 0 < targetP3d (3969 / 625) (1521 / 100) x6 y :=
    affine_pos_s (by norm_num) h6 hc6 hc7 (by unfold targetP3d; ring)
  have hb0 : 0 < targetP3d 2 x5 x6 y :=
    affine_pos_s (by norm_num) h5 ha0 ha1 (by unfold targetP3d; ring)
  have hb1 : 0 < targetP3d (3969 / 625) x5 x6 y :=
    affine_pos_s (by norm_num) h5 ha2 ha3 (by unfold targetP3d; ring)
  have hcLy := cLy_pos_s
  have hc2_nn : 0 ≤ (1 + const1 * (25 / 13 : ℝ) * (y 0 - 2)) * y 0 := by
    have hr : 0 ≤ 1 + const1 * (25 / 13 : ℝ) * (y 0 - 2) := by
      have : 0 ≤ const1 * (25 / 13 : ℝ) * (y 0 - 2) := mul_nonneg (le_of_lt hcLy) (by linarith)
      linarith
    exact mul_nonneg hr (by linarith)
  exact concave_quad_pos_s (by norm_num) h4 hb0 hb1 hc2_nn (by unfold targetP3d; ring)

private theorem hasDerivAt_dih_atn_s {a t N' D' : ℝ} {N D : ℝ → ℝ}
    (ha : 0 < a) (hDpos : 0 < D t)
    (hN : HasDerivAt N N' t) (hD : HasDerivAt D D' t) :
    HasDerivAt (fun s => Real.pi / 2 + Real.arctan (-(N s) / Real.sqrt (4 * a * D s)))
      (((-2 * N' * D t + N t * D') * Real.sqrt a) /
        ((4 * a * D t + (N t) ^ 2) * Real.sqrt (D t))) t := by
  have h4aD_pos : 0 < 4 * a * D t := by positivity
  have hS_pos : 0 < Real.sqrt (4 * a * D t) := Real.sqrt_pos.mpr h4aD_pos
  have hS_ne : Real.sqrt (4 * a * D t) ≠ 0 := ne_of_gt hS_pos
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
  have htot := hat.const_add (Real.pi / 2)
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

private noncomputable def taumX4AtnS (y1 y2 y3 y5 y6 t : ℝ) : ℝ :=
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
  let cLy := const1 * (25 / 13 : ℝ)
  let rho1 := 1 + cLy * (y1 - 2)
  let rho2 := 1 + cLy * (y2 - 2)
  let rho3 := 1 + cLy * (y3 - 2)
  let d1 := Real.pi / 2 + Real.arctan (-(deltaX4 x1 x2 x3 t x5 x6) / Real.sqrt (4 * x1 * deltaX x1 x2 x3 t x5 x6))
  let d2 := Real.pi / 2 + Real.arctan (-(deltaX4 x2 x3 x1 x5 x6 t) / Real.sqrt (4 * x2 * deltaX x1 x2 x3 t x5 x6))
  let d3 := Real.pi / 2 + Real.arctan (-(deltaX4 x3 x1 x2 x6 t x5) / Real.sqrt (4 * x3 * deltaX x1 x2 x3 t x5 x6))
  rho1 * d1 + rho2 * d2 + rho3 * d3 - (1 + const1) * Real.pi

private theorem hasDerivAt_taumX4AtnS {y1 y2 y3 y5 y6 t : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hD : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) t (y5 * y5) (y6 * y6))
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hu234 : 0 < upsX (y2 * y2) (y3 * y3) t) :
    HasDerivAt (taumX4AtnS y1 y2 y3 y5 y6)
      (targetP3d t (y5 * y5) (y6 * y6) ![y1, y2, y3] /
        (upsX (y2 * y2) (y3 * y3) t * Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) t (y5 * y5) (y6 * y6)))) t := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3; set x5 := y5 * y5; set x6 := y6 * y6
  have hx1 : 0 < x1 := mul_pos hy1 hy1
  have hx2 : 0 < x2 := mul_pos hy2 hy2
  have hx3 : 0 < x3 := mul_pos hy3 hy3
  have hsq1 : Real.sqrt x1 = y1 := Real.sqrt_mul_self (le_of_lt hy1)
  have hsq2 : Real.sqrt x2 = y2 := Real.sqrt_mul_self (le_of_lt hy2)
  have hsq3 : Real.sqrt x3 = y3 := Real.sqrt_mul_self (le_of_lt hy3)
  have hD' : HasDerivAt (fun s => deltaX x1 x2 x3 s x5 x6) (deltaX4 x1 x2 x3 t x5 x6) t := by
    have hfun : (fun s => deltaX x1 x2 x3 s x5 x6) =
        fun s => (-x1) * s ^ 2 + deltaX4 x1 x2 x3 0 x5 x6 * s + deltaX x1 x2 x3 0 x5 x6 := by
      funext s; unfold deltaX deltaX4; ring
    rw [hfun]
    have h1 : HasDerivAt (fun s => (-x1) * s ^ 2) ((-x1) * (2 * t)) t := by
      simpa [pow_one] using (hasDerivAt_pow 2 t).const_mul (-x1)
    have h2 : HasDerivAt (fun s => deltaX4 x1 x2 x3 0 x5 x6 * s) (deltaX4 x1 x2 x3 0 x5 x6) t := by
      simpa using (hasDerivAt_id t).const_mul (deltaX4 x1 x2 x3 0 x5 x6)
    exact ((h1.add h2).add_const (deltaX x1 x2 x3 0 x5 x6)).congr_deriv (by unfold deltaX4; ring)
  have h4' : HasDerivAt (fun s => deltaX4 x1 x2 x3 s x5 x6) (-2 * x1) t := by
    have hfun : (fun s => deltaX4 x1 x2 x3 s x5 x6) = fun s => (-2 * x1) * s + deltaX4 x1 x2 x3 0 x5 x6 := by
      funext s; unfold deltaX4; ring
    rw [hfun]; simpa using ((hasDerivAt_id t).const_mul (-2 * x1)).add_const (deltaX4 x1 x2 x3 0 x5 x6)
  have h5' : HasDerivAt (fun s => deltaX4 x2 x3 x1 x5 x6 s) (x1 + x2 - x6) t := by
    have hfun : (fun s => deltaX4 x2 x3 x1 x5 x6 s) = fun s => (x1 + x2 - x6) * s + deltaX4 x2 x3 x1 x5 x6 0 := by
      funext s; unfold deltaX4; ring
    rw [hfun]; simpa using ((hasDerivAt_id t).const_mul (x1 + x2 - x6)).add_const (deltaX4 x2 x3 x1 x5 x6 0)
  have h6' : HasDerivAt (fun s => deltaX4 x3 x1 x2 x6 s x5) (x1 + x3 - x5) t := by
    have hfun : (fun s => deltaX4 x3 x1 x2 x6 s x5) = fun s => (x1 + x3 - x5) * s + deltaX4 x3 x1 x2 x6 0 x5 := by
      funext s; unfold deltaX4; ring
    rw [hfun]; simpa using ((hasDerivAt_id t).const_mul (x1 + x3 - x5)).add_const (deltaX4 x3 x1 x2 x6 0 x5)
  have hd1 := hasDerivAt_dih_atn_s (D := fun s => deltaX x1 x2 x3 s x5 x6) hx1 hD h4' hD'
  have hd2 := hasDerivAt_dih_atn_s (D := fun s => deltaX x1 x2 x3 s x5 x6) hx2 hD h5' hD'
  have hd3 := hasDerivAt_dih_atn_s (D := fun s => deltaX x1 x2 x3 s x5 x6) hx3 hD h6' hD'
  set rho1 := 1 + const1 * (25 / 13 : ℝ) * (y1 - 2)
  set rho2 := 1 + const1 * (25 / 13 : ℝ) * (y2 - 2)
  set rho3 := 1 + const1 * (25 / 13 : ℝ) * (y3 - 2)
  have htot := (((hd1.const_mul rho1).add (hd2.const_mul rho2)).add (hd3.const_mul rho3)).sub_const ((1 + const1) * Real.pi)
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

private theorem taumX4AtnS_eq_taum {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hD : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    taumX4AtnS y1 y2 y3 y5 y6 (y4 * y4) = taum y1 y2 y3 y4 y5 y6 := by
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
  unfold taum solY lnazim ly taumX4AtnS
  rw [h1, h2, h3]
  norm_num
  ring

private theorem taumX4AtnS_mono_seg {y1 y2 y3 y5 y6 a b : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (hb5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10)
    (hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hab : a ≤ b) (ha2 : 2 ≤ a) (hb_hi : b ≤ 3969 / 625)
    (hD_seg : ∀ t ∈ Set.Icc a b, 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) t (y5 * y5) (y6 * y6))
    (hc0 : ∀ x, rootBox3D.mem x → 0 < targetP3d (2 / 1) (90601 / 10000) (4 / 1) x)
    (hc1 : ∀ x, rootBox3D.mem x → 0 < targetP3d (2 / 1) (90601 / 10000) (3969 / 625) x)
    (hc2 : ∀ x, rootBox3D.mem x → 0 < targetP3d (2 / 1) (1521 / 100) (4 / 1) x)
    (hc3 : ∀ x, rootBox3D.mem x → 0 < targetP3d (2 / 1) (1521 / 100) (3969 / 625) x)
    (hc4 : ∀ x, rootBox3D.mem x → 0 < targetP3d (3969 / 625) (90601 / 10000) (4 / 1) x)
    (hc5 : ∀ x, rootBox3D.mem x → 0 < targetP3d (3969 / 625) (90601 / 10000) (3969 / 625) x)
    (hc6 : ∀ x, rootBox3D.mem x → 0 < targetP3d (3969 / 625) (1521 / 100) (4 / 1) x)
    (hc7 : ∀ x, rootBox3D.mem x → 0 < targetP3d (3969 / 625) (1521 / 100) (3969 / 625) x) :
    taumX4AtnS y1 y2 y3 y5 y6 a ≤ taumX4AtnS y1 y2 y3 y5 y6 b := by
  have hy1 : 0 < y1 := by linarith [hb1.1]
  have hy2 : 0 < y2 := by linarith [hb2.1]
  have hy3 : 0 < y3 := by linarith [hb3.1]
  have hx5b := sq_mem_box39_s hb5
  have hx6b := sq_mem_box252_s hb6
  have hu126 := upsX_pos_126_s hb1 hb2 hb6
  have hu135 := upsX_pos_135_s hb1 hb3 hb5
  have hm3 := mem_rootBox3D_s hb1 hb2 hb3
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt (taumX4AtnS y1 y2 y3 y5 y6)
        (targetP3d t (y5 * y5) (y6 * y6) ![y1, y2, y3] /
          (upsX (y2 * y2) (y3 * y3) t * Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) t (y5 * y5) (y6 * y6)))) t := by
    intro t ht
    have ht_box : 2 ≤ t ∧ t ≤ 3969 / 625 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hasDerivAt_taumX4AtnS hy1 hy2 hy3 (hD_seg t ht) hu126 hu135 (upsX_pos_234_s hb2 hb3 ht_box)
  have hmono : MonotoneOn (taumX4AtnS y1 y2 y3 y5 y6) (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htm : t ∈ Set.Icc a b := interior_subset ht
      have ht_box : 2 ≤ t ∧ t ≤ 3969 / 625 := ⟨by linarith [htm.1], by linarith [htm.2]⟩
      rw [(hderiv t htm).deriv]
      have hP : 0 < targetP3d t (y5 * y5) (y6 * y6) ![y1, y2, y3] :=
        targetP3d_pos_all_s (by simp [hb1.1]) ht_box hx5b hx6b
          (hc0 _ hm3) (hc1 _ hm3) (hc2 _ hm3) (hc3 _ hm3)
          (hc4 _ hm3) (hc5 _ hm3) (hc6 _ hm3) (hc7 _ hm3)
      have hu234 := upsX_pos_234_s hb2 hb3 ht_box
      have hsD := Real.sqrt_pos.mpr (hD_seg t htm)
      exact le_of_lt (div_pos hP (mul_pos hu234 hsD))
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-! ## 4. Parameterized Branch-S collapse identity & generic Branch-S bridge -/

private theorem scout_id3_s (x1 x2 x3 x5 x6 : ℝ) :
    2 * x1 * deltaX4 x3 x1 x2 x6 0 x5 + (x1 + x3 - x5) * deltaX4 x1 x2 x3 0 x5 x6
      = upsX x1 x3 x5 * (x1 + x2 - x6) := by
  unfold deltaX4 upsX; ring

private theorem d6star_affine_s (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 x3 x1 x2 x6 x4 x5 =
      deltaX4 x3 x1 x2 x6 0 x5 + (x1 + x3 - x5) * x4 := by
  unfold deltaX4; ring

private theorem sibC_ge_one (id : SibId) : 1 ≤ sibC id := by
  cases id <;> simp only [sibC] <;> norm_num

private theorem taumX4AtnS_collapse_eq_sib (id : SibId) {y1 y2 y3 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (hb5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10)
    (hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
    let c := sibC id
    let x4s := (deltaX4 x1 x2 x3 0 x5 x6 -
      Real.sqrt (upsX x1 x2 x6 * upsX x1 x3 x5 / (c + 1))) / (2 * x1)
    taumX4AtnS y1 y2 y3 y5 y6 x4s - sibT id = targetMainSib id ![y1, y2, y3, y5, y6] := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3; set x5 := y5 * y5; set x6 := y6 * y6
  set c := sibC id
  have hc1 : 1 ≤ c := sibC_ge_one id
  have hcpos : 0 < c := by linarith
  have hy1 : 0 < y1 := by linarith [hb1.1]
  have hy2 : 0 < y2 := by linarith [hb2.1]
  have hy3 : 0 < y3 := by linarith [hb3.1]
  set u126 := upsX x1 x2 x6
  set u135 := upsX x1 x3 x5
  have hu126 : 0 < u126 := upsX_pos_126_s hb1 hb2 hb6
  have hu135 : 0 < u135 := upsX_pos_135_s hb1 hb3 hb5
  set s126 := Real.sqrt u126
  set s135 := Real.sqrt u135
  set scp1 := Real.sqrt (c + 1)
  set sc := Real.sqrt c
  set d4s := Real.sqrt (u126 * u135 / (c + 1))
  set x4s := (deltaX4 x1 x2 x3 0 x5 x6 - d4s) / (2 * x1)
  have hx1 : 0 < x1 := mul_pos hy1 hy1
  have hs126 : 0 < s126 := Real.sqrt_pos.mpr hu126
  have hs135 : 0 < s135 := Real.sqrt_pos.mpr hu135
  have hscp1 : 0 < scp1 := Real.sqrt_pos.mpr (by linarith)
  have hsc : 0 < sc := Real.sqrt_pos.mpr hcpos
  have hd4s_pos : 0 < d4s := Real.sqrt_pos.mpr (by positivity)
  have hd4s_eq : deltaX4 x1 x2 x3 x4s x5 x6 = d4s := by
    have haff : deltaX4 x1 x2 x3 x4s x5 x6 = deltaX4 x1 x2 x3 0 x5 x6 - 2 * x1 * x4s := by
      unfold deltaX4; ring
    rw [haff]
    have hx1ne : x1 ≠ 0 := ne_of_gt hx1
    show deltaX4 x1 x2 x3 0 x5 x6 - 2 * x1 * ((deltaX4 x1 x2 x3 0 x5 x6 - d4s) / (2 * x1)) = d4s
    field_simp [hx1ne]; ring
  have hd4s_split : d4s = s126 * s135 / scp1 := by
    rw [show d4s = Real.sqrt (u126 * u135 / (c + 1)) from rfl,
      Real.sqrt_div (by positivity), Real.sqrt_mul (le_of_lt hu126)]
  have hdisc : 4 * x1 * deltaX x1 x2 x3 x4s x5 x6 + deltaX4 x1 x2 x3 x4s x5 x6 ^ 2 = u126 * u135 := by
    simp only [u126, u135, deltaX, deltaX4, upsX]; ring
  have h4x1D : 4 * x1 * deltaX x1 x2 x3 x4s x5 x6 = c * d4s ^ 2 := by
    have hsq : d4s ^ 2 = u126 * u135 / (c + 1) := Real.sq_sqrt (by positivity)
    rw [hd4s_eq] at hdisc
    have hcp1ne : c + 1 ≠ 0 := by linarith
    have hU : u126 * u135 = (c + 1) * d4s ^ 2 := by rw [hsq]; field_simp [hcp1ne]
    linarith
  have hdih1 : Real.pi / 2 +
      Real.arctan (-(deltaX4 x1 x2 x3 x4s x5 x6) / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4s x5 x6)) =
      Real.arctan sc := by
    have h := dih1_collapse x1 x2 x3 x4s x5 x6 c hx1 hcpos
      (by rw [hd4s_eq]; exact hd4s_pos) (by rw [hd4s_eq]; exact h4x1D)
    unfold dihXf at h
    rw [T11Pilot.atn2_eq_arctan (Real.sqrt_pos.mpr (by rw [h4x1D]; positivity))] at h
    exact h
  have hs4x2D : Real.sqrt (4 * x2 * deltaX x1 x2 x3 x4s x5 x6) = (y2 / y1) * sc * d4s := by
    have heq : 4 * x2 * deltaX x1 x2 x3 x4s x5 x6 = ((y2 / y1) * sc * d4s) ^ 2 := by
      have hsc2 : sc ^ 2 = c := Real.sq_sqrt (le_of_lt hcpos)
      have hy1ne : y1 ≠ 0 := ne_of_gt hy1
      have : deltaX x1 x2 x3 x4s x5 x6 = c * d4s ^ 2 / (4 * x1) := by
        have : (4 * x1 : ℝ) ≠ 0 := by positivity
        field_simp [this]; linarith [h4x1D]
      rw [this, show x1 = y1 * y1 from rfl, show x2 = y2 * y2 from rfl]
      field_simp [hy1ne]; rw [← hsc2]
    rw [heq, Real.sqrt_sq (by positivity)]
  have hs4x3D : Real.sqrt (4 * x3 * deltaX x1 x2 x3 x4s x5 x6) = (y3 / y1) * sc * d4s := by
    have heq : 4 * x3 * deltaX x1 x2 x3 x4s x5 x6 = ((y3 / y1) * sc * d4s) ^ 2 := by
      have hsc2 : sc ^ 2 = c := Real.sq_sqrt (le_of_lt hcpos)
      have hy1ne : y1 ≠ 0 := ne_of_gt hy1
      have : deltaX x1 x2 x3 x4s x5 x6 = c * d4s ^ 2 / (4 * x1) := by
        have : (4 * x1 : ℝ) ≠ 0 := by positivity
        field_simp [this]; linarith [h4x1D]
      rw [this, show x1 = y1 * y1 from rfl, show x3 = y3 * y3 from rfl]
      field_simp [hy1ne]; rw [← hsc2]
    rw [heq, Real.sqrt_sq (by positivity)]
  set p126 := x1 + x2 - x6
  set p135 := x1 + x3 - x5
  set w2 := (2 * sc) * (y1 * y2)
  set w3 := (2 * sc) * (y1 * y3)
  set q2 := scp1 * (p135 * s126)
  set q3 := scp1 * (p126 * s135)
  have hd5_fac : -(2 * x1 * deltaX4 x2 x3 x1 x5 x6 x4s) = (d4s / s135) * (p126 * s135 - q2) := by
    rw [d5star_affine x1 x2 x3 x4s x5 x6]
    have hmul : 2 * x1 * x4s = deltaX4 x1 x2 x3 0 x5 x6 - d4s := by
      have hx1ne : x1 ≠ 0 := ne_of_gt hx1
      show 2 * x1 * ((deltaX4 x1 x2 x3 0 x5 x6 - d4s) / (2 * x1)) = _; field_simp [hx1ne]
    have h2 : 2 * x1 * (deltaX4 x2 x3 x1 x5 x6 0 + p126 * x4s) = u126 * p135 - p126 * d4s := by
      have hs := scout_id2 x1 x2 x3 x5 x6; linear_combination hs + p126 * hmul
    rw [h2, hd4s_split]
    have hs126_2 : s126 * s126 = u126 := Real.mul_self_sqrt (le_of_lt hu126)
    have hs135_ne : s135 ≠ 0 := ne_of_gt hs135
    have hscp1_ne : scp1 ≠ 0 := ne_of_gt hscp1
    field_simp [hs135_ne, hscp1_ne]; rw [← hs126_2]; dsimp only [q2]; ring
  have hd6_fac : -(2 * x1 * deltaX4 x3 x1 x2 x6 x4s x5) = (d4s / s126) * (p135 * s126 - q3) := by
    rw [d6star_affine_s x1 x2 x3 x4s x5 x6]
    have hmul : 2 * x1 * x4s = deltaX4 x1 x2 x3 0 x5 x6 - d4s := by
      have hx1ne : x1 ≠ 0 := ne_of_gt hx1
      show 2 * x1 * ((deltaX4 x1 x2 x3 0 x5 x6 - d4s) / (2 * x1)) = _; field_simp [hx1ne]
    have h2 : 2 * x1 * (deltaX4 x3 x1 x2 x6 0 x5 + p135 * x4s) = u135 * p126 - p135 * d4s := by
      have hs := scout_id3_s x1 x2 x3 x5 x6; linear_combination hs + p135 * hmul
    rw [h2, hd4s_split]
    have hs135_2 : s135 * s135 = u135 := Real.mul_self_sqrt (le_of_lt hu135)
    have hs126_ne : s126 ≠ 0 := ne_of_gt hs126
    have hscp1_ne : scp1 ≠ 0 := ne_of_gt hscp1
    field_simp [hs126_ne, hscp1_ne]; rw [← hs135_2]; dsimp only [q3]; ring
  have harg2 : -(deltaX4 x2 x3 x1 x5 x6 x4s) / Real.sqrt (4 * x2 * deltaX x1 x2 x3 x4s x5 x6) =
      (p126 * s135 - q2) / (w2 * s135) := by
    rw [hs4x2D]
    have h1 : -(deltaX4 x2 x3 x1 x5 x6 x4s) = -(2 * x1 * deltaX4 x2 x3 x1 x5 x6 x4s) / (2 * x1) := by
      have h2x1 : (2 * x1 : ℝ) ≠ 0 := by positivity
      field_simp [h2x1]
    rw [h1, hd5_fac]
    have hy1ne : y1 ≠ 0 := ne_of_gt hy1; have hy2ne : y2 ≠ 0 := ne_of_gt hy2
    have hscne : sc ≠ 0 := ne_of_gt hsc; have hd4ne : d4s ≠ 0 := ne_of_gt hd4s_pos
    have hs135ne : s135 ≠ 0 := ne_of_gt hs135
    show (d4s / s135 * (p126 * s135 - q2) / (2 * (y1 * y1))) / (y2 / y1 * sc * d4s) =
      (p126 * s135 - q2) / (2 * sc * (y1 * y2) * s135)
    field_simp [hy1ne, hy2ne, hscne, hd4ne, hs135ne]
  have harg3 : -(deltaX4 x3 x1 x2 x6 x4s x5) / Real.sqrt (4 * x3 * deltaX x1 x2 x3 x4s x5 x6) =
      (p135 * s126 - q3) / (w3 * s126) := by
    rw [hs4x3D]
    have h1 : -(deltaX4 x3 x1 x2 x6 x4s x5) = -(2 * x1 * deltaX4 x3 x1 x2 x6 x4s x5) / (2 * x1) := by
      have h2x1 : (2 * x1 : ℝ) ≠ 0 := by positivity
      field_simp [h2x1]
    rw [h1, hd6_fac]
    have hy1ne : y1 ≠ 0 := ne_of_gt hy1; have hy3ne : y3 ≠ 0 := ne_of_gt hy3
    have hscne : sc ≠ 0 := ne_of_gt hsc; have hd4ne : d4s ≠ 0 := ne_of_gt hd4s_pos
    have hs126ne : s126 ≠ 0 := ne_of_gt hs126
    show (d4s / s126 * (p135 * s126 - q3) / (2 * (y1 * y1))) / (y3 / y1 * sc * d4s) =
      (p135 * s126 - q3) / (2 * sc * (y1 * y3) * s126)
    field_simp [hy1ne, hy3ne, hscne, hd4ne, hs126ne]
  have hden2_pos : 0 < 2 * (w2 * s135) + (p126 * s135 - q2) := den2_pos_sib hc1 hb1 hb2 hb3 hb5 hb6
  have hden3_pos : 0 < 2 * (w3 * s126) - (p135 * s126 - q3) := den3_pos_sib hc1 hb1 hb2 hb3 hb5 hb6
  have hmob2 := arctan_mobius_half_any (p := p126 * s135 - q2) (q := w2 * s135) (by positivity) hden2_pos
  have hmob3 := arctan_mobius_half_neg_any (p := p135 * s126 - q3) (q := w3 * s126) (by positivity) hden3_pos
  have hnum2_eq : 2 * (p126 * s135 - q2) - w2 * s135 = (2 * p126 - w2) * s135 - 2 * q2 := by ring
  have hden2_eq : 2 * (w2 * s135) + (p126 * s135 - q2) = (p126 + 2 * w2) * s135 - q2 := by ring
  have hnum3_eq : 2 * (p135 * s126 - q3) + w3 * s126 = (2 * p135 + w3) * s126 - 2 * q3 := by ring
  have hden3_eq : 2 * (w3 * s126) - (p135 * s126 - q3) = (2 * w3 - p135) * s126 + q3 := by ring
  rw [hnum2_eq, hden2_eq] at hmob2
  rw [hnum3_eq, hden3_eq] at hmob3
  have hu1 : x1 * (2 * (x2 + x6) - x1) - (x2 - x6) * (x2 - x6) = u126 := by simp only [u126, upsX]; ring
  have hu2 : x1 * (2 * (x3 + x5) - x1) - (x3 - x5) * (x3 - x5) = u135 := by simp only [u135, upsX]; ring
  unfold taumX4AtnS targetMainSib
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
    Matrix.cons_val_fin_one]
  rw [hdih1, harg2, harg3, hmob2, hmob3, hu1, hu2]
  ring

private theorem discharge_branchS (id : SibId) {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (hb4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (hb5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10) (hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hbranch : sibC id * (yOfX delta4SquaredX y1 y2 y3 y4 y5 y6) ≤
      (4 : ℝ) * (yOfX x1DeltaX y1 y2 y3 y4 y5 y6))
    (hmain_pt : 0 < targetMainSib id ![y1, y2, y3, y5, y6])
    (hx4lb : ∀ x, rootBox5D.mem x → 0 < targetX4lb829 x)
    (hc0 : ∀ x, rootBox3D.mem x → 0 < targetP3d (2 / 1) (90601 / 10000) (4 / 1) x)
    (hc1 : ∀ x, rootBox3D.mem x → 0 < targetP3d (2 / 1) (90601 / 10000) (3969 / 625) x)
    (hc2 : ∀ x, rootBox3D.mem x → 0 < targetP3d (2 / 1) (1521 / 100) (4 / 1) x)
    (hc3 : ∀ x, rootBox3D.mem x → 0 < targetP3d (2 / 1) (1521 / 100) (3969 / 625) x)
    (hc4 : ∀ x, rootBox3D.mem x → 0 < targetP3d (3969 / 625) (90601 / 10000) (4 / 1) x)
    (hc5 : ∀ x, rootBox3D.mem x → 0 < targetP3d (3969 / 625) (90601 / 10000) (3969 / 625) x)
    (hc6 : ∀ x, rootBox3D.mem x → 0 < targetP3d (3969 / 625) (1521 / 100) (4 / 1) x)
    (hc7 : ∀ x, rootBox3D.mem x → 0 < targetP3d (3969 / 625) (1521 / 100) (3969 / 625) x) :
    taum y1 y2 y3 y4 y5 y6 > sibT id := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  have hx1b := sq_mem_box252_s hb1; have hx2b := sq_mem_box252_s hb2
  have hx3b := sq_mem_box252_s hb3; have hx4b := sq_mem_box252_s hb4
  have hx5b := sq_mem_box39_s hb5;  have hx6b := sq_mem_box252_s hb6
  have hy1 : 0 < y1 := by linarith [hb1.1]
  have hy2 : 0 < y2 := by linarith [hb2.1]
  have hy3 : 0 < y3 := by linarith [hb3.1]
  have hx1pos : 0 < x1 := by linarith [hx1b.1]
  have hu126 := upsX_pos_126_s hb1 hb2 hb6
  have hu135 := upsX_pos_135_s hb1 hb3 hb5
  have hm5 := mem_rootBox5D_s hb1 hb2 hb3 hb5 hb6
  set c := sibC id
  have hc_one : 1 ≤ c := sibC_ge_one id
  have hc_ge : (833 / 1000 : ℝ) ≤ c := by linarith
  set U := upsX x1 x2 x6 * upsX x1 x3 x5
  set d4s := Real.sqrt (U / (c + 1))
  set x4s := (deltaX4 x1 x2 x3 0 x5 x6 - d4s) / (2 * x1)
  have hUpos : 0 < U := mul_pos hu126 hu135
  have hd4s_pos : 0 < d4s := Real.sqrt_pos.mpr (by positivity)
  have hd4s_sq : d4s ^ 2 = U / (c + 1) := Real.sq_sqrt (by positivity)
  have hlb : 0 < targetX4lb829 ![y1, y2, y3, y5, y6] := hx4lb _ hm5
  have hlb_eq : targetX4lb829 ![y1, y2, y3, y5, y6] =
      (1833 / 1000 : ℝ) * deltaX4 x1 x2 x3 2 x5 x6 ^ 2 - U := by
    simp only [targetX4lb829, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.head_cons, x1, x2, x3, x5, x6, U, deltaX4, upsX]
    norm_num; ring
  have hd4_at2_pos : 0 < deltaX4 x1 x2 x3 2 x5 x6 :=
    deltaX4_pos_box_s hx1b hx2b hx3b ⟨le_rfl, by norm_num⟩ hx5b hx6b
  have hx4s_gt_2 : 2 < x4s := by
    rw [hlb_eq] at hlb
    have hcp1_gt : (1833 / 1000 : ℝ) ≤ c + 1 := by linarith
    have hlt_U : U < (c + 1) * deltaX4 x1 x2 x3 2 x5 x6 ^ 2 := by
      nlinarith [sq_nonneg (deltaX4 x1 x2 x3 2 x5 x6)]
    have hlt : d4s ^ 2 < deltaX4 x1 x2 x3 2 x5 x6 ^ 2 := by
      rw [hd4s_sq, div_lt_iff₀ (by linarith : (0 : ℝ) < c + 1)]; linarith
    have hd4lt : d4s < deltaX4 x1 x2 x3 2 x5 x6 := by nlinarith [hd4s_pos, hd4_at2_pos]
    have haff2 : deltaX4 x1 x2 x3 2 x5 x6 = deltaX4 x1 x2 x3 0 x5 x6 - 4 * x1 := by unfold deltaX4; ring
    rw [show x4s = (deltaX4 x1 x2 x3 0 x5 x6 - d4s) / (2 * x1) from rfl,
      lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * x1)]
    linarith
  have hx4s_le_x4 : x4s ≤ x4 := by
    unfold yOfX x1DeltaX delta4SquaredX at hbranch
    have hdisc : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 = U := by
      simp only [U, deltaX, deltaX4, upsX]; ring
    have hle_sq : deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 ≤ d4s ^ 2 := by
      rw [hd4s_sq, le_div_iff₀ (by linarith : (0 : ℝ) < c + 1)]; linarith
    have hd4_x4_pos : 0 < deltaX4 x1 x2 x3 x4 x5 x6 :=
      deltaX4_pos_box_s hx1b hx2b hx3b ⟨by linarith [hx4b.1], hx4b.2⟩ hx5b hx6b
    have hd4le : deltaX4 x1 x2 x3 x4 x5 x6 ≤ d4s := by nlinarith
    have haff4 : deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x2 x3 0 x5 x6 - 2 * x1 * x4 := by unfold deltaX4; ring
    rw [show x4s = (deltaX4 x1 x2 x3 0 x5 x6 - d4s) / (2 * x1) from rfl,
      div_le_iff₀ (by positivity : (0 : ℝ) < 2 * x1)]
    linarith
  have hD_seg : ∀ t ∈ Set.Icc x4s x4, 0 < deltaX x1 x2 x3 t x5 x6 := by
    intro t ht
    have ht_box : 2 ≤ t ∧ t ≤ 3969 / 625 := ⟨by linarith [ht.1, hx4s_gt_2], by linarith [ht.2, hx4b.2]⟩
    have hd4_t_pos : 0 < deltaX4 x1 x2 x3 t x5 x6 :=
      deltaX4_pos_box_s hx1b hx2b hx3b ht_box hx5b hx6b
    have hd4_t_le : deltaX4 x1 x2 x3 t x5 x6 ≤ d4s := by
      have haff : deltaX4 x1 x2 x3 t x5 x6 = deltaX4 x1 x2 x3 0 x5 x6 - 2 * x1 * t := by unfold deltaX4; ring
      have h2x1 : deltaX4 x1 x2 x3 0 x5 x6 - d4s ≤ 2 * x1 * t := by
        have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * x1)).mp ht.1; linarith
      linarith
    have hdisc_t : 4 * x1 * deltaX x1 x2 x3 t x5 x6 + deltaX4 x1 x2 x3 t x5 x6 ^ 2 = U := by
      simp only [U, deltaX, deltaX4, upsX]; ring
    have hsq_le : deltaX4 x1 x2 x3 t x5 x6 ^ 2 ≤ d4s ^ 2 := by nlinarith
    have hU_gt : d4s ^ 2 < U := by
      rw [hd4s_sq, div_lt_iff₀ (by linarith : (0 : ℝ) < c + 1)]; nlinarith
    nlinarith
  have htaum_ge := taumX4AtnS_mono_seg hb1 hb2 hb3 hb5 hb6 hx4s_le_x4 (le_of_lt hx4s_gt_2) hx4b.2
    hD_seg hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7
  have hEnd : taumX4AtnS y1 y2 y3 y5 y6 x4 = taum y1 y2 y3 y4 y5 y6 :=
    taumX4AtnS_eq_taum hy1 hy2 hy3 (hD_seg x4 ⟨hx4s_le_x4, le_rfl⟩)
  have hStart : taumX4AtnS y1 y2 y3 y5 y6 x4s - sibT id = targetMainSib id ![y1, y2, y3, y5, y6] :=
    taumX4AtnS_collapse_eq_sib id hb1 hb2 hb3 hb5 hb6
  linarith

/-! ## 5. Branch-F floor-face bridge on `boxF640` (for `6404645741`) -/

private theorem boxF640_coords {y1 y2 y3 y5 y6 : ℝ} (hF : boxF640.mem ![y1, y2, y3, y5, y6]) :
    (1873 / 800 ≤ y1 ∧ y1 ≤ 63 / 25) ∧
    (2 ≤ y2 ∧ y2 ≤ 813 / 400) ∧
    (2 ≤ y3 ∧ y3 ≤ 413 / 200) ∧
    (301 / 100 ≤ y5 ∧ y5 ≤ 981 / 320) ∧
    (2 ≤ y6 ∧ y6 ≤ 413 / 200) := by
  have h0 := hF 0; have h1 := hF 1; have h2 := hF 2; have h3 := hF 3; have h4 := hF 4
  simp only [boxF640, QR.toQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.head_cons, Matrix.cons_val_fin_one] at h0 h1 h2 h3 h4
  norm_num at h0 h1 h2 h3 h4
  exact ⟨h0, h1, h2, h3, h4⟩

private theorem discharge_branchF640 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (hb4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (hb5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10) (hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hBF : boxF640.mem ![y1, y2, y3, y5, y6])
    (hFpos : 0 < targetF640 ![y1, y2, y3, y5, y6])
    (hc0 : ∀ x, rootBox3D.mem x → 0 < targetP3d (2 / 1) (90601 / 10000) (4 / 1) x)
    (hc1 : ∀ x, rootBox3D.mem x → 0 < targetP3d (2 / 1) (90601 / 10000) (3969 / 625) x)
    (hc2 : ∀ x, rootBox3D.mem x → 0 < targetP3d (2 / 1) (1521 / 100) (4 / 1) x)
    (hc3 : ∀ x, rootBox3D.mem x → 0 < targetP3d (2 / 1) (1521 / 100) (3969 / 625) x)
    (hc4 : ∀ x, rootBox3D.mem x → 0 < targetP3d (3969 / 625) (90601 / 10000) (4 / 1) x)
    (hc5 : ∀ x, rootBox3D.mem x → 0 < targetP3d (3969 / 625) (90601 / 10000) (3969 / 625) x)
    (hc6 : ∀ x, rootBox3D.mem x → 0 < targetP3d (3969 / 625) (1521 / 100) (4 / 1) x)
    (hc7 : ∀ x, rootBox3D.mem x → 0 < targetP3d (3969 / 625) (1521 / 100) (3969 / 625) x) :
    taum y1 y2 y3 y4 y5 y6 > (0.155 : ℝ) := by
  obtain ⟨hf1, hf2, hf3, hf5, hf6⟩ := boxF640_coords hBF
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  have hx1b := sq_mem_box252_s hb1; have hx2b := sq_mem_box252_s hb2
  have hx3b := sq_mem_box252_s hb3; have hx4b := sq_mem_box252_s hb4
  have hx5b := sq_mem_box39_s hb5;  have hx6b := sq_mem_box252_s hb6
  have hy1 : 0 < y1 := by linarith [hb1.1]
  have hy2 : 0 < y2 := by linarith [hb2.1]
  have hy3 : 0 < y3 := by linarith [hb3.1]
  have hx1f : 548 / 100 ≤ x1 ∧ x1 ≤ 636 / 100 := by
    constructor <;> nlinarith [hf1.1, hf1.2]
  have hx2f : 4 ≤ x2 ∧ x2 ≤ 414 / 100 := by
    constructor <;> nlinarith [hf2.1, hf2.2]
  have hx3f : 4 ≤ x3 ∧ x3 ≤ 427 / 100 := by
    constructor <;> nlinarith [hf3.1, hf3.2]
  have hx5f : 906 / 100 ≤ x5 ∧ x5 ≤ 940 / 100 := by
    constructor <;> nlinarith [hf5.1, hf5.2]
  have hx6f : 4 ≤ x6 ∧ x6 ≤ 427 / 100 := by
    constructor <;> nlinarith [hf6.1, hf6.2]
  set u126 := upsX x1 x2 x6
  set u135 := upsX x1 x3 x5
  set d4 := deltaX4 x1 x2 x3 4 x5 x6
  set d5 := deltaX4 x2 x3 x1 x5 x6 4
  set d6 := deltaX4 x3 x1 x2 x6 4 x5
  -- 1. Pure algebraic positivity on boxF640: U - d4^2 > 0, d4 > 0, d5 < 0, d6 > 0
  have hu126_lo : 49 ≤ u126 := by
    have hher := upsX_heron_s y1 y2 y6
    have ha : 634 / 100 ≤ y1 + y2 + y6 := by linarith [hf1.1, hf2.1, hf6.1]
    have hb : 227 / 100 ≤ y1 + y2 - y6 := by linarith [hf1.1, hf2.1, hf6.2]
    have hc' : 230 / 100 ≤ y1 - y2 + y6 := by linarith [hf1.1, hf2.2, hf6.1]
    have hd : 148 / 100 ≤ -y1 + y2 + y6 := by linarith [hf1.2, hf2.1, hf6.1]
    rw [show u126 = upsX (y1 * y1) (y2 * y2) (y6 * y6) from rfl, hher]
    have h12 : (634 / 100 : ℝ) * (227 / 100) ≤ (y1 + y2 + y6) * (y1 + y2 - y6) := by nlinarith
    have h34 : (230 / 100 : ℝ) * (148 / 100) ≤ (y1 - y2 + y6) * (-y1 + y2 + y6) := by nlinarith
    nlinarith
  have hu135_lo : 76 ≤ u135 := by
    have hher := upsX_heron_s y1 y3 y5
    have ha : 735 / 100 ≤ y1 + y3 + y5 := by linarith [hf1.1, hf3.1, hf5.1]
    have hb : 127 / 100 ≤ y1 + y3 - y5 := by linarith [hf1.1, hf3.1, hf5.2]
    have hc' : 328 / 100 ≤ y1 - y3 + y5 := by linarith [hf1.1, hf3.2, hf5.1]
    have hd : 249 / 100 ≤ -y1 + y3 + y5 := by linarith [hf1.2, hf3.1, hf5.1]
    rw [show u135 = upsX (y1 * y1) (y3 * y3) (y5 * y5) from rfl, hher]
    have h12 : (735 / 100 : ℝ) * (127 / 100) ≤ (y1 + y3 + y5) * (y1 + y3 - y5) := by nlinarith
    have h34 : (328 / 100 : ℝ) * (249 / 100) ≤ (y1 - y3 + y5) * (-y1 + y3 + y5) := by nlinarith
    nlinarith
  have hd4_pos : 0 < d4 := deltaX4_pos_box_s hx1b hx2b hx3b ⟨by norm_num, by norm_num⟩ hx5b hx6b
  have hd4_hi : d4 ≤ 57 := by
    have hid : d4 = (x2 - x6) * (x5 - x3) + x1 * ((x2 + x3 + (x5 + x6) - x1) - 8) := by
      dsimp only [d4, deltaX4]; ring
    rw [hid]
    have h1 : (x2 - x6) * (x5 - x3) ≤ (414 / 100 - 4) * (940 / 100 - 4) := by nlinarith [hx2f.1, hx2f.2, hx3f.1, hx5f.2, hx6f.1]
    have h2 : x1 * ((x2 + x3 + (x5 + x6) - x1) - 8) ≤ (636 / 100) * ((414 / 100 + 427 / 100 + (940 / 100 + 427 / 100) - 548 / 100) - 8) := by
      nlinarith [hx1f.1, hx1f.2, hx2f.2, hx3f.2, hx5f.2, hx6f.2]
    linarith
  have hUd4_pos : 0 < u126 * u135 - d4 * d4 := by nlinarith
  have hd5_neg : d5 < 0 := by
    have hid : d5 = (x1 - x6) * (4 - x3) + x2 * (((x1 + x3) + (4 + x6)) - (x2 + 2 * x5)) := by
      dsimp only [d5, deltaX4]; ring
    rw [hid]
    have h1 : (x1 - x6) * (4 - x3) ≤ 0 := by nlinarith [hx1f.1, hx3f.1, hx6f.2]
    have h2 : ((x1 + x3) + (4 + x6)) - (x2 + 2 * x5) < 0 := by linarith [hx1f.2, hx2f.1, hx3f.2, hx5f.1, hx6f.2]
    nlinarith [hx2f.1]
  have hd6_pos : 0 < d6 := by
    have hid : d6 = (x1 - x5) * (4 - x2) + x3 * (((x1 + x2) + (4 + x5)) - (x3 + 2 * x6)) := by
      dsimp only [d6, deltaX4]; ring
    rw [hid]
    have h1 : 0 ≤ (x1 - x5) * (4 - x2) := by nlinarith [hx1f.2, hx2f.1, hx5f.1]
    have h2 : 0 < ((x1 + x2) + (4 + x5)) - (x3 + 2 * x6) := by linarith [hx1f.1, hx2f.1, hx3f.2, hx5f.1, hx6f.2]
    nlinarith [hx3f.1]
  -- 2. Delta(t) > 0 for all t ∈ [4, x4]
  have hD_seg : ∀ t ∈ Set.Icc (4 : ℝ) x4, 0 < deltaX x1 x2 x3 t x5 x6 := by
    intro t ht
    have ht_box : 2 ≤ t ∧ t ≤ 3969 / 625 := ⟨by linarith [ht.1], by linarith [ht.2, hx4b.2]⟩
    have hd4_t_pos : 0 < deltaX4 x1 x2 x3 t x5 x6 :=
      deltaX4_pos_box_s hx1b hx2b hx3b ht_box hx5b hx6b
    have hd4_t_le : deltaX4 x1 x2 x3 t x5 x6 ≤ d4 := by
      have hid : deltaX4 x1 x2 x3 t x5 x6 = d4 - 2 * x1 * (t - 4) := by dsimp only [d4, deltaX4]; ring
      nlinarith [ht.1, hx1b.1]
    have hdisc_t : 4 * x1 * deltaX x1 x2 x3 t x5 x6 + deltaX4 x1 x2 x3 t x5 x6 ^ 2 = u126 * u135 := by
      simp only [u126, u135, deltaX, deltaX4, upsX]; ring
    nlinarith [hx1b.1]
  -- 3. Monotonicity on [4, x4]
  have htaum_ge := taumX4AtnS_mono_seg hb1 hb2 hb3 hb5 hb6 hx4b.1 (by norm_num) hx4b.2
    hD_seg hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7
  have hEnd : taumX4AtnS y1 y2 y3 y5 y6 x4 = taum y1 y2 y3 y4 y5 y6 :=
    taumX4AtnS_eq_taum hy1 hy2 hy3 (hD_seg x4 ⟨hx4b.1, le_rfl⟩)
  -- 4. Exact identity: taumX4AtnS ... 4 - 31/200 = targetF640 ![y1, y2, y3, y5, y6]
  set S1 := Real.sqrt (u126 * u135 - d4 * d4)
  have hS1_pos : 0 < S1 := Real.sqrt_pos.mpr hUd4_pos
  have h4x1D4 : 4 * x1 * deltaX x1 x2 x3 4 x5 x6 = u126 * u135 - d4 * d4 := by
    simp only [u126, u135, d4, deltaX, deltaX4, upsX]; ring
  have hs4x1D4 : Real.sqrt (4 * x1 * deltaX x1 x2 x3 4 x5 x6) = S1 := by rw [h4x1D4]
  have hS2 : S1 ^ 2 = 4 * x1 * deltaX x1 x2 x3 4 x5 x6 := by
    rw [h4x1D4]; exact Real.sq_sqrt (le_of_lt hUd4_pos)
  have hs4x2D4 : Real.sqrt (4 * x2 * deltaX x1 x2 x3 4 x5 x6) = (y2 / y1) * S1 := by
    have heq : 4 * x2 * deltaX x1 x2 x3 4 x5 x6 = ((y2 / y1) * S1) ^ 2 := by
      have hy1ne : y1 ≠ 0 := ne_of_gt hy1
      rw [mul_pow, hS2, show x1 = y1 * y1 from rfl, show x2 = y2 * y2 from rfl]
      field_simp [hy1ne]
    rw [heq, Real.sqrt_sq (by positivity)]
  have hs4x3D4 : Real.sqrt (4 * x3 * deltaX x1 x2 x3 4 x5 x6) = (y3 / y1) * S1 := by
    have heq : 4 * x3 * deltaX x1 x2 x3 4 x5 x6 = ((y3 / y1) * S1) ^ 2 := by
      have hy1ne : y1 ≠ 0 := ne_of_gt hy1
      rw [mul_pow, hS2, show x1 = y1 * y1 from rfl, show x3 = y3 * y3 from rfl]
      field_simp [hy1ne]
    rw [heq, Real.sqrt_sq (by positivity)]
  have harg2 : -d5 / ((y2 / y1) * S1) = (0 - y1 * d5) / (y2 * S1) := by
    have hy1ne : y1 ≠ 0 := ne_of_gt hy1; have hy2ne : y2 ≠ 0 := ne_of_gt hy2; have hS1ne : S1 ≠ 0 := ne_of_gt hS1_pos
    field_simp [hy1ne, hy2ne, hS1ne]; ring
  have harg3 : -d6 / ((y3 / y1) * S1) = (0 - y1 * d6) / (y3 * S1) := by
    have hy1ne : y1 ≠ 0 := ne_of_gt hy1; have hy3ne : y3 ≠ 0 := ne_of_gt hy3; have hS1ne : S1 ≠ 0 := ne_of_gt hS1_pos
    field_simp [hy1ne, hy3ne, hS1ne]; ring
  have hmob1 := arctan_mobius_half_neg_any (p := -d4) (q := S1) hS1_pos (by linarith)
  have hmob2 := arctan_mobius_half_any (p := 0 - y1 * d5) (q := y2 * S1) (by positivity) (by nlinarith)
  have hmob3 := arctan_mobius_half_neg_any (p := 0 - y1 * d6) (q := y3 * S1) (by positivity) (by nlinarith)
  have hnum1 : 2 * -d4 + S1 = S1 - 2 * d4 := by ring
  have hden1 : 2 * S1 - -d4 = 2 * S1 + d4 := by ring
  rw [hnum1, hden1] at hmob1
  have hu1 : x1 * (2 * (x2 + x6) - x1) - (x2 - x6) * (x2 - x6) = u126 := by simp only [u126, upsX]; ring
  have hu2 : x1 * (2 * (x3 + x5) - x1) - (x3 - x5) * (x3 - x5) = u135 := by simp only [u135, upsX]; ring
  have hd4_dag : (x2 - x6) * (x5 - x3) + x1 * (((x2 + x3) + (x5 + x6) - x1) - 8) = d4 := by
    dsimp only [d4, deltaX4]; ring
  have hd5_dag : (x1 - x6) * (4 - x3) + x2 * (((x1 + x3) + (4 + x6)) - (x2 + 2 * x5)) = d5 := by
    dsimp only [d5, deltaX4]; ring
  have hd6_dag : (x1 - x5) * (4 - x2) + x3 * (((x1 + x2) + (4 + x5)) - (x3 + 2 * x6)) = d6 := by
    dsimp only [d6, deltaX4]; ring
  have hStart : taumX4AtnS y1 y2 y3 y5 y6 4 - 31 / 200 = targetF640 ![y1, y2, y3, y5, y6] := by
    unfold taumX4AtnS targetF640
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
      Matrix.cons_val_fin_one]
    rw [hs4x1D4, hs4x2D4, hs4x3D4, harg2, harg3, hmob1, hmob2, hmob3, hu1, hu2, hd4_dag, hd5_dag, hd6_dag]
    ring
  have h0155 : (0.155 : ℝ) = 31 / 200 := by norm_num
  linarith

/-! ## 6. Four final statement bridges (`bank_bridge_101`, `102`, `103`, `100`) -/

/-- Statement bridge for LP #101 (`6404645741`, `c = 1.914`, `T = 0.155`, Branch S + Branch F). -/
theorem bank_bridge_101
    (hmain : ∀ x, rootBox5D.mem x → ok640 x)
    (hx4lb : ∀ x, rootBox5D.mem x → 0 < targetX4lb829 x)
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
          ((1.914 : ℝ) * (yOfX delta4SquaredX y1 y2 y3 y4 y5 y6))) ∨
        ((taum y1 y2 y3 y4 y5 y6) > (0.155 : ℝ))) := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1.1, by linarith [h1.2, h2h0]⟩
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2.1, by linarith [h2.2, h2h0]⟩
  have hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3.1, by linarith [h3.2, h2h0]⟩
  have hb4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25 := ⟨h4.1, by linarith [h4.2, h2h0]⟩
  have hb5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10 := by norm_num at h5 ⊢; exact h5
  have hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25 := ⟨h6.1, by linarith [h6.2, h2h0]⟩
  by_cases hbranch : (4 : ℝ) * (yOfX x1DeltaX y1 y2 y3 y4 y5 y6) <
      (1.914 : ℝ) * (yOfX delta4SquaredX y1 y2 y3 y4 y5 y6)
  · exact Or.inl hbranch
  · right
    push_neg at hbranch
    have hm5 := mem_rootBox5D_s hb1 hb2 hb3 hb5 hb6
    rcases hmain _ hm5 with hS | ⟨hBF, hF⟩
    · have hc_eq : (1.914 : ℝ) = sibC .s640 := by norm_num [sibC]
      have hT_eq : (0.155 : ℝ) = sibT .s640 := by norm_num [sibT]
      rw [hc_eq] at hbranch; rw [hT_eq]
      exact discharge_branchS .s640 hb1 hb2 hb3 hb4 hb5 hb6 hbranch hS hx4lb hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7
    · exact discharge_branchF640 hb1 hb2 hb3 hb4 hb5 hb6 hBF hF hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7

/-- Statement bridge for LP #102 (`1968758929`, `c = 2.9`, `T = 0.21`, pure Branch S). -/
theorem bank_bridge_102
    (hmain : ∀ x, rootBox5D.mem x → 0 < targetMainSib .s196 x)
    (hx4lb : ∀ x, rootBox5D.mem x → 0 < targetX4lb829 x)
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
          ((2.9 : ℝ) * (yOfX delta4SquaredX y1 y2 y3 y4 y5 y6))) ∨
        ((taum y1 y2 y3 y4 y5 y6) > (0.21 : ℝ))) := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1.1, by linarith [h1.2, h2h0]⟩
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2.1, by linarith [h2.2, h2h0]⟩
  have hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3.1, by linarith [h3.2, h2h0]⟩
  have hb4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25 := ⟨h4.1, by linarith [h4.2, h2h0]⟩
  have hb5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10 := by norm_num at h5 ⊢; exact h5
  have hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25 := ⟨h6.1, by linarith [h6.2, h2h0]⟩
  by_cases hbranch : (4 : ℝ) * (yOfX x1DeltaX y1 y2 y3 y4 y5 y6) <
      (2.9 : ℝ) * (yOfX delta4SquaredX y1 y2 y3 y4 y5 y6)
  · exact Or.inl hbranch
  · right
    push_neg at hbranch
    have hc_eq : (2.9 : ℝ) = sibC .s196 := by norm_num [sibC]
    have hT_eq : (0.21 : ℝ) = sibT .s196 := by norm_num [sibT]
    rw [hc_eq] at hbranch; rw [hT_eq]
    exact discharge_branchS .s196 hb1 hb2 hb3 hb4 hb5 hb6 hbranch
      (hmain _ (mem_rootBox5D_s hb1 hb2 hb3 hb5 hb6)) hx4lb hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7

/-- Statement bridge for LP #103 (`6723997360`, `c = 4.05`, `T = 0.501 / 2`, pure Branch S). -/
theorem bank_bridge_103
    (hmain : ∀ x, rootBox5D.mem x → 0 < targetMainSib .s672 x)
    (hx4lb : ∀ x, rootBox5D.mem x → 0 < targetX4lb829 x)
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
          ((4.05 : ℝ) * (yOfX delta4SquaredX y1 y2 y3 y4 y5 y6))) ∨
        ((taum y1 y2 y3 y4 y5 y6) > ((0.501 : ℝ) / (2 : ℝ)))) := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1.1, by linarith [h1.2, h2h0]⟩
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2.1, by linarith [h2.2, h2h0]⟩
  have hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3.1, by linarith [h3.2, h2h0]⟩
  have hb4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25 := ⟨h4.1, by linarith [h4.2, h2h0]⟩
  have hb5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10 := by norm_num at h5 ⊢; exact h5
  have hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25 := ⟨h6.1, by linarith [h6.2, h2h0]⟩
  by_cases hbranch : (4 : ℝ) * (yOfX x1DeltaX y1 y2 y3 y4 y5 y6) <
      (4.05 : ℝ) * (yOfX delta4SquaredX y1 y2 y3 y4 y5 y6)
  · exact Or.inl hbranch
  · right
    push_neg at hbranch
    have hc_eq : (4.05 : ℝ) = sibC .s672 := by norm_num [sibC]
    have hT_eq : ((0.501 : ℝ) / (2 : ℝ)) = sibT .s672 := by norm_num [sibT]
    rw [hc_eq] at hbranch; rw [hT_eq]
    exact discharge_branchS .s672 hb1 hb2 hb3 hb4 hb5 hb6 hbranch
      (hmain _ (mem_rootBox5D_s hb1 hb2 hb3 hb5 hb6)) hx4lb hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7

/-- Statement bridge for LP #100 (`2513405547`, `c = 6.8158`, `T = 0.316`, pure Branch S). -/
theorem bank_bridge_100
    (hmain : ∀ x, rootBox5D.mem x → 0 < targetMainSib .s251 x)
    (hx4lb : ∀ x, rootBox5D.mem x → 0 < targetX4lb829 x)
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
          ((6.8158 : ℝ) * (yOfX delta4SquaredX y1 y2 y3 y4 y5 y6))) ∨
        ((taum y1 y2 y3 y4 y5 y6) > (0.316 : ℝ))) := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1.1, by linarith [h1.2, h2h0]⟩
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2.1, by linarith [h2.2, h2h0]⟩
  have hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3.1, by linarith [h3.2, h2h0]⟩
  have hb4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25 := ⟨h4.1, by linarith [h4.2, h2h0]⟩
  have hb5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10 := by norm_num at h5 ⊢; exact h5
  have hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25 := ⟨h6.1, by linarith [h6.2, h2h0]⟩
  by_cases hbranch : (4 : ℝ) * (yOfX x1DeltaX y1 y2 y3 y4 y5 y6) <
      (6.8158 : ℝ) * (yOfX delta4SquaredX y1 y2 y3 y4 y5 y6)
  · exact Or.inl hbranch
  · right
    push_neg at hbranch
    have hc_eq : (6.8158 : ℝ) = sibC .s251 := by norm_num [sibC]
    have hT_eq : (0.316 : ℝ) = sibT .s251 := by norm_num [sibT]
    rw [hc_eq] at hbranch; rw [hT_eq]
    exact discharge_branchS .s251 hb1 hb2 hb3 hb4 hb5 hb6 hbranch
      (hmain _ (mem_rootBox5D_s hb1 hb2 hb3 hb5 hb6)) hx4lb hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7

#print axioms bank_bridge_101
#print axioms bank_bridge_102
#print axioms bank_bridge_103
#print axioms bank_bridge_100

end LP829Family
end NLI6
end Kepler.Text.TaylorSecond
