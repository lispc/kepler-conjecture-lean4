/-
Kepler.Nli.Gamma23.QuadKit — the **univariate Bernstein (degree 3 / 4) engine**
(lane `gamma23-quartic-w1`).  This is the parameterized half of the
workorder's Phase 1 (*univariate monotonicity / extremum lemmas, standard
three*).

## What is here

* `bern4_pos` / `bern3_pos` — if the five (resp. four) Bernstein coefficients
  of a degree-4 (resp. degree-3) polynomial on `[a,b]` are nonnegative, the
  polynomial is nonnegative on `[a,b]`.  The *unscaled* form is used: the
  positive factor `(b-a)^n` is divided out.
* `bern4_bracket` / `bern3_bracket` — the "`F ≥ lo` on `[a,b]`" corollary.  A
  certificate is *the coefficients plus one `ring` call* identifying `F t - lo`
  with its Bernstein form (`hform`).

## How certificates are produced

`gen/p0lib.py` converts a polynomial to tensor-product Bernstein form over a
box in exact rational arithmetic (`bernstein_coeffs`) and decides its sign by
bisection (`sign_on_box`); `gen/p0_mono.py` uses it to certify the slot
monotonicity table of `PLAN.md`.  The univariate columns of that engine are
exactly the shape consumed by the brackets below.

## Status in this lane

The kit is **not yet consumed by a closed proof**: the decisive gate
(`gen/p0_gate.py`, `DELIVERY.md` §3) showed that per-slot extreme data cannot
close `Pocket.pocket_g23_of_data`, so no per-slot certificate file was
generated.  It is delivered as the parameterized half of Phase 1.

No `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Mathlib

namespace Kepler.Nli.Gamma23

/-! ## 1. The degree-4 and degree-3 certificate lemmas -/

/-- **Degree-4 Bernstein certificate.**  Given
`F t = c0*(b-t)^4 + 4*c1*(t-a)*(b-t)^3 + 6*c2*(t-a)^2*(b-t)^2 +
4*c3*(t-a)^3*(b-t) + c4*(t-a)^4` (no `(b-a)^4` denominator — the positive
factor is divided out), all `c* ≥ 0` and `t ∈ [a,b]` imply `F t ≥ 0`. -/
theorem bern4_pos {a b t c0 c1 c2 c3 c4 : ℝ} (_hab : a ≤ b) (ht : a ≤ t) (htb : t ≤ b)
    (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (h4 : 0 ≤ c4) :
    0 ≤ c0 * (b - t) ^ 4 + 4 * c1 * (t - a) * (b - t) ^ 3
      + 6 * c2 * (t - a) ^ 2 * (b - t) ^ 2
      + 4 * c3 * (t - a) ^ 3 * (b - t) + c4 * (t - a) ^ 4 := by
  have du : 0 ≤ t - a := by linarith
  have dv : 0 ≤ b - t := by linarith
  have e1 : 0 ≤ (b - t) ^ 4 := pow_nonneg dv 4
  have e3 : 0 ≤ (b - t) ^ 3 := pow_nonneg dv 3
  have e2 : 0 ≤ (t - a) ^ 2 := pow_nonneg du 2
  have e4 : 0 ≤ (b - t) ^ 2 := pow_nonneg dv 2
  have e6 : 0 ≤ (t - a) ^ 3 := pow_nonneg du 3
  have e8 : 0 ≤ (t - a) ^ 4 := pow_nonneg du 4
  have t1 : 0 ≤ c0 * (b - t) ^ 4 := mul_nonneg h0 e1
  have t2 : 0 ≤ (4 * c1) * ((t - a) * (b - t) ^ 3) :=
    mul_nonneg (by nlinarith) (mul_nonneg du e3)
  have t3 : 0 ≤ (6 * c2) * ((t - a) ^ 2 * (b - t) ^ 2) :=
    mul_nonneg (by nlinarith) (mul_nonneg e2 e4)
  have t4 : 0 ≤ (4 * c3) * ((t - a) ^ 3 * (b - t)) :=
    mul_nonneg (by nlinarith) (mul_nonneg e6 dv)
  have t5 : 0 ≤ c4 * (t - a) ^ 4 := mul_nonneg h4 e8
  nlinarith

/-- **Degree-3 twin.** -/
theorem bern3_pos {a b t c0 c1 c2 c3 : ℝ} (_hab : a ≤ b) (ht : a ≤ t) (htb : t ≤ b)
    (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) :
    0 ≤ c0 * (b - t) ^ 3 + 3 * c1 * (t - a) * (b - t) ^ 2
      + 3 * c2 * (t - a) ^ 2 * (b - t) + c3 * (t - a) ^ 3 := by
  have du : 0 ≤ t - a := by linarith
  have dv : 0 ≤ b - t := by linarith
  have e1 : 0 ≤ (b - t) ^ 3 := pow_nonneg dv 3
  have e2 : 0 ≤ (b - t) ^ 2 := pow_nonneg dv 2
  have e4 : 0 ≤ (t - a) ^ 2 := pow_nonneg du 2
  have e6 : 0 ≤ (t - a) ^ 3 := pow_nonneg du 3
  have t1 : 0 ≤ c0 * (b - t) ^ 3 := mul_nonneg h0 e1
  have t2 : 0 ≤ (3 * c1) * ((t - a) * (b - t) ^ 2) :=
    mul_nonneg (by nlinarith) (mul_nonneg du e2)
  have t3 : 0 ≤ (3 * c2) * ((t - a) ^ 2 * (b - t)) :=
    mul_nonneg (by nlinarith) (mul_nonneg e4 dv)
  have t4 : 0 ≤ c3 * (t - a) ^ 3 := mul_nonneg h3 e6
  nlinarith

/-! ## 2. The bracket corollaries -/

/-- **`F ≥ lo` on `[a,b]`** from the degree-4 Bernstein certificate of `F - lo`. -/
theorem bern4_bracket {a b : ℝ} {F : ℝ → ℝ} {lo c0 c1 c2 c3 c4 : ℝ}
    (_hab : a ≤ b)
    (hcoeff : 0 ≤ c0 ∧ 0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3 ∧ 0 ≤ c4)
    (hform : ∀ t : ℝ, a ≤ t → t ≤ b →
      F t - lo = c0 * (b - t) ^ 4 + 4 * c1 * (t - a) * (b - t) ^ 3
        + 6 * c2 * (t - a) ^ 2 * (b - t) ^ 2
        + 4 * c3 * (t - a) ^ 3 * (b - t) + c4 * (t - a) ^ 4) :
    ∀ t : ℝ, a ≤ t → t ≤ b → lo ≤ F t := by
  intro t ht htb
  have h := bern4_pos (a := a) (b := b) (t := t) _hab ht htb hcoeff.1 hcoeff.2.1
    hcoeff.2.2.1 hcoeff.2.2.2.1 hcoeff.2.2.2.2
  rw [← hform t ht htb] at h
  linarith

/-- **`F ≥ lo` on `[a,b]`** from the degree-3 Bernstein certificate of `F - lo`. -/
theorem bern3_bracket {a b : ℝ} {F : ℝ → ℝ} {lo c0 c1 c2 c3 : ℝ}
    (_hab : a ≤ b)
    (hcoeff : 0 ≤ c0 ∧ 0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3)
    (hform : ∀ t : ℝ, a ≤ t → t ≤ b →
      F t - lo = c0 * (b - t) ^ 3 + 3 * c1 * (t - a) * (b - t) ^ 2
        + 3 * c2 * (t - a) ^ 2 * (b - t) + c3 * (t - a) ^ 3) :
    ∀ t : ℝ, a ≤ t → t ≤ b → lo ≤ F t := by
  intro t ht htb
  have h := bern3_pos (a := a) (b := b) (t := t) _hab ht htb hcoeff.1 hcoeff.2.1
    hcoeff.2.2.1 hcoeff.2.2.2
  rw [← hform t ht htb] at h
  linarith

/-! ## 3. Axiom audit -/

#print axioms Kepler.Nli.Gamma23.bern4_pos
#print axioms Kepler.Nli.Gamma23.bern3_pos
#print axioms Kepler.Nli.Gamma23.bern4_bracket
#print axioms Kepler.Nli.Gamma23.bern3_bracket

end Kepler.Nli.Gamma23
