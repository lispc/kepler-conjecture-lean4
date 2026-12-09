/-
Root989Cases — lane `lp-v10-989-refine-w1` (2026-12-09).
Pure-algebra case lemmas for the 9893763499 5D reduction bridge (no tree):
  - d989_deltaX4 / d989_idisc: affine form of deltaX4 + discriminant identity
  - d989_phi_form: delta234 as explicit quadratic in x4
  - phi989_anti: delta234 decreasing in x4 on the slice (via C4aux cert)
  - psi989_close: 607-style monotone algebra (sign+val at pin ⟹ left disjunct)
  - case989C2: C2 leaf cert ⟹ left disjunct on the whole slice
  - case989C4: C4 leaf cert ⟹ right disjunct on the whole slice
  - cert989_close: generic S-cert (pin xi) ⟹ full disjunction on the slice
All real-linear/nlinarith algebra; no sqrt computed. Trust: no axiom/sorry/
admit/native_decide.
-/
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Kit829

namespace Kepler.Text.TaylorSecond.NLI6.LP829Res

open Kepler.Text
open Kepler.Text.TaylorSecond.NLI6.LP829Family

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## Affine form + discriminant identity -/

theorem d989_deltaX4 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 x1 x2 x3 x4 x5 x6 =
      (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6))
        - 2 * x1 * x4 := by
  simp only [deltaX4]; ring

/-- Discriminant identity: `4*x1*delta + deltaX4^2 = ups126 * ups135`. -/
theorem d989_idisc (x1 x2 x3 x4 x5 x6 : ℝ) :
    (4 : ℝ) * x1 * deltaX x1 x2 x3 x4 x5 x6 + deltaX4 x1 x2 x3 x4 x5 x6 ^ 2
      = (-x1 * x1 - x2 * x2 - x6 * x6 + 2 * x1 * x6 + 2 * x1 * x2 + 2 * x2 * x6) *
        (-x1 * x1 - x3 * x3 - x5 * x5 + 2 * x1 * x5 + 2 * x1 * x3 + 2 * x3 * x5) := by
  simp only [deltaX, deltaX4, upsX]
  ring

/-- delta234 as an explicit quadratic in x4 (phi form), with E, F spelled out. -/
theorem d989_phi_form (x2 x3 t : ℝ) :
    deltaX (3969 / 625) x2 x3 t 4 4
      = -(3969 / 625 : ℝ) * (t * t)
        + t * ((3969 / 625 : ℝ) * (-(3969 / 625) + x2 + x3 + 8)
               + 4 * x2 + 4 * x3 - x2 * x3 - 16)
        + (4 : ℝ) * x2 * ((3969 / 625) - x2 + x3)
        + (4 : ℝ) * x3 * ((3969 / 625) + x2 - x3)
        - (3969 / 625 : ℝ) * 4 * (x2 + x3) := by
  simp only [deltaX]; ring

/-! ## delta234 decreasing on the slice (aux cert) -/

/-- phi decreasing: for `B ≤ t ≤ xi`, `phi(xi) ≤ phi(t)` given the aux cert
`s*(B+T) - E > 0` (i.e. `E < s*(B+T)`), since `phi(t)-phi(xi) = (t-xi)*(E-s(t+xi))`
and `t+xi ≥ 2B` on the slice. -/
private theorem phi989_anti (x2 x3 : ℝ) {t xi : ℝ}
    (hBt : (90601 : ℝ) / 10000 ≤ t) (hxiB : (90601 : ℝ) / 10000 ≤ xi)
    (htxi : t ≤ xi)
    (haux : 0 < (3969 / 625 : ℝ) * ((90601 / 10000) + (90601 / 10000))
              - ((3969 / 625 : ℝ) * (-(3969 / 625) + x2 + x3 + 8)
                 + 4 * x2 + 4 * x3 - x2 * x3 - 16)) :
    deltaX (3969 / 625) x2 x3 xi 4 4 ≤ deltaX (3969 / 625) x2 x3 t 4 4 := by
  have hE := d989_phi_form x2 x3 t
  have hExi := d989_phi_form x2 x3 xi
  have hfac : deltaX (3969 / 625) x2 x3 t 4 4 - deltaX (3969 / 625) x2 x3 xi 4 4
      = (t - xi) * (((3969 / 625 : ℝ) * (-(3969 / 625) + x2 + x3 + 8)
            + 4 * x2 + 4 * x3 - x2 * x3 - 16)
          - (3969 / 625 : ℝ) * (t + xi)) := by
    rw [hE, hExi]; ring
  have hEpos : (0 : ℝ) ≤ (3969 / 625 : ℝ) * (t + xi)
      - ((3969 / 625 : ℝ) * (-(3969 / 625) + x2 + x3 + 8) + 4 * x2 + 4 * x3 - x2 * x3 - 16) := by
    have h1 : ((3969 / 625 : ℝ) * (-(3969 / 625) + x2 + x3 + 8)
        + 4 * x2 + 4 * x3 - x2 * x3 - 16)
        ≤ (3969 / 625 : ℝ) * ((90601 : ℝ) / 10000 + (90601 : ℝ) / 10000) := by
      linarith [haux]
    have h2 : (90601 : ℝ) / 10000 + (90601 : ℝ) / 10000 ≤ t + xi := by
      have h30 : (0 : ℝ) ≤ (90601 : ℝ) / 10000 := by norm_num
      nlinarith [hBt, hxiB, h30]
    nlinarith
  have hte : t - xi ≤ 0 := by linarith
  have h30 : (0 : ℝ) ≤ 3969 / 625 := by norm_num
  nlinarith [hfac, hte, hEpos]

/-! ## 607-style monotone algebra: sign+val at pin ⟹ left disjunct above pin -/

private theorem psi989_close (x1 x2 x3 t x5 x6 xi : ℝ)
    (hx1 : (0 : ℝ) ≤ x1) (hxi : xi ≤ t)
    (hsign : 0 < 2 * x1 * xi
      - (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6)))
    (hval : 0 < (39709 / 100 : ℝ) * (2 * x1 * xi
      - (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6))) ^ 2
      - ((-x1 * x1 - x2 * x2 - x6 * x6 + 2 * x1 * x6 + 2 * x1 * x2 + 2 * x2 * x6) *
         (-x1 * x1 - x3 * x3 - x5 * x5 + 2 * x1 * x5 + 2 * x1 * x3 + 2 * x3 * x5))) :
    (4 : ℝ) * x1 * deltaX x1 x2 x3 t x5 x6
      < (39609 / 100 : ℝ) * (deltaX4 x1 x2 x3 t x5 x6) ^ 2 := by
  have hd4 : deltaX4 x1 x2 x3 t x5 x6 =
      (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6))
        - 2 * x1 * t := d989_deltaX4 x1 x2 x3 t x5 x6
  have hd4xi : deltaX4 x1 x2 x3 xi x5 x6 =
      (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6))
        - 2 * x1 * xi := d989_deltaX4 x1 x2 x3 xi x5 x6
  have hb0 : 0 < 2 * x1 * xi
      - (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6
          + x1 * (-x1 + x2 + x3 + x5 + x6)) := hsign
  have hd4neg : deltaX4 x1 x2 x3 xi x5 x6 < 0 := by
    have : (0 : ℝ) < 2 * x1 * xi
        - (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6
            + x1 * (-x1 + x2 + x3 + x5 + x6)) := hb0
    linarith [hd4xi]
  have hd4le : deltaX4 x1 x2 x3 t x5 x6 ≤ deltaX4 x1 x2 x3 xi x5 x6 := by
    nlinarith [hx1, hxi]
  have hsq : (deltaX4 x1 x2 x3 xi x5 x6) ^ 2 ≤ (deltaX4 x1 x2 x3 t x5 x6) ^ 2 := by
    have h1 : deltaX4 x1 x2 x3 t x5 x6 + deltaX4 x1 x2 x3 xi x5 x6 ≤ 0 := by
      linarith [hd4neg]
    have h2 : deltaX4 x1 x2 x3 t x5 x6 - deltaX4 x1 x2 x3 xi x5 x6 ≤ 0 := by
      linarith [hd4le]
    nlinarith [h1, h2]
  have h397 : (39709 / 100 : ℝ) * (deltaX4 x1 x2 x3 xi x5 x6) ^ 2
      ≤ (39709 / 100 : ℝ) * (deltaX4 x1 x2 x3 t x5 x6) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by norm_num)
  have hdisc := d989_idisc x1 x2 x3 t x5 x6
  have hsqeq : (2 * x1 * xi
      - (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6))) ^ 2
      = (deltaX4 x1 x2 x3 xi x5 x6) ^ 2 := by
    rw [hd4xi]; ring
  rw [hsqeq] at hval
  linarith [hdisc, hval, h397]

/-! ## Case C2: leaf cert at pin B ⟹ left disjunct on the whole slice -/

theorem case989C2 (x1 x2 x3 x4 x5 x6 : ℝ)
    (hx1 : (0 : ℝ) ≤ x1)
    (hB : (90601 : ℝ) / 10000 ≤ x4 ∧ x4 ≤ 7056 / 625)
    (hsign : 0 < 2 * x1 * ((90601 : ℝ) / 10000)
      - (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6)))
    (hval : 0 < (39709 / 100 : ℝ) * (2 * x1 * ((90601 : ℝ) / 10000)
      - (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6))) ^ 2
      - ((-x1 * x1 - x2 * x2 - x6 * x6 + 2 * x1 * x6 + 2 * x1 * x2 + 2 * x2 * x6) *
         (-x1 * x1 - x3 * x3 - x5 * x5 + 2 * x1 * x5 + 2 * x1 * x3 + 2 * x3 * x5))) :
    (4 : ℝ) * x1 * deltaX x1 x2 x3 x4 x5 x6
      < (39609 / 100 : ℝ) * (deltaX4 x1 x2 x3 x4 x5 x6) ^ 2 :=
  psi989_close x1 x2 x3 x4 x5 x6 ((90601 : ℝ) / 10000) hx1 hB.1 hsign hval

/-! ## Case C4: leaf cert at top ⟹ right disjunct on the whole slice -/

theorem case989C4 (x2 x3 : ℝ) {t : ℝ}
    (hBt : (90601 : ℝ) / 10000 ≤ t) (hTt : t ≤ 7056 / 625)
    (haux : 0 < (3969 / 625 : ℝ) * ((90601 / 10000) + (90601 / 10000))
              - ((3969 / 625 : ℝ) * (-(3969 / 625) + x2 + x3 + 8)
                 + 4 * x2 + 4 * x3 - x2 * x3 - 16))
    (hphiT : 0 < deltaX (3969 / 625) x2 x3 (7056 / 625) 4 4 - 98) :
    (98 : ℝ) < deltaX (3969 / 625) x2 x3 t 4 4 := by
  have hanti := phi989_anti x2 x3 (t := t) (xi := 7056 / 625) hBt
    (by norm_num : (90601 : ℝ) / 10000 ≤ (7056 : ℝ) / 625)
    hTt haux
  linarith

/-! ## Generic S-cert closure: pin xi in the window ⟹ full disjunction -/

private theorem cert989_close (x1 x2 x3 x5 x6 : ℝ) {xi : ℝ}
    (hx1 : (0 : ℝ) ≤ x1)
    (hxiB : (90601 : ℝ) / 10000 ≤ xi ∧ xi ≤ 7056 / 625)
    (hsign : 0 < 2 * x1 * xi
      - (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6)))
    (hval : 0 < (39709 / 100 : ℝ) * (2 * x1 * xi
      - (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6))) ^ 2
      - ((-x1 * x1 - x2 * x2 - x6 * x6 + 2 * x1 * x6 + 2 * x1 * x2 + 2 * x2 * x6) *
         (-x1 * x1 - x3 * x3 - x5 * x5 + 2 * x1 * x5 + 2 * x1 * x3 + 2 * x3 * x5)))
    (haux : 0 < (3969 / 625 : ℝ) * ((90601 / 10000) + (90601 / 10000))
              - ((3969 / 625 : ℝ) * (-(3969 / 625) + x2 + x3 + 8)
                 + 4 * x2 + 4 * x3 - x2 * x3 - 16))
    (hphi : 0 < deltaX (3969 / 625) x2 x3 xi 4 4 - 98) :
    ∀ t, (90601 : ℝ) / 10000 ≤ t → t ≤ 7056 / 625 →
      ((4 : ℝ) * x1 * deltaX x1 x2 x3 t x5 x6
        < (39609 / 100 : ℝ) * (deltaX4 x1 x2 x3 t x5 x6) ^ 2) ∨
      ((98 : ℝ) < deltaX (3969 / 625) x2 x3 t 4 4) := by
  intro t hBt hTt
  by_cases hle : xi ≤ t
  · left
    exact psi989_close x1 x2 x3 t x5 x6 xi hx1 hle hsign hval
  · right
    have hanti := phi989_anti x2 x3 (t := t) (xi := xi) hBt hxiB.1
      (by linarith) haux
    linarith [hphi, hanti]

end Kepler.Text.TaylorSecond.NLI6.LP829Res
