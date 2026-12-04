/-
Kepler.Text.TaylorSecond.Hess829.Poly — lane `829-hessian-lean-w1` (2026-12-03).

Polynomial layer for the 829 structured sparse Hessian channel (L-M4 series of
`829-sparse-hessian-w1/LEAN_SOUNDNESS_SPEC.md`).

A `Poly6` is a coefficient table: a list of (exponent, `QR` coefficient)
pairs, exactly the format emitted by the numeric lane's `derive/` scripts
(canonical order: exponent tuples sorted lexicographically).  `Poly6.eval`
reads a table as a function `(Fin 6 → ℝ) → ℝ`; `Poly6.pdiff` is the formal
partial derivative on tables.

Generic facts proven here (once, for every table):
* `contDiff_eval`      — every table eval is `C^m`;
* `hasDerivAt_eval_update` — univariate derivative along a coordinate line;
* `partial1_eval`      — `partial1 j (eval p) x = eval (pdiff p j) x`;
* `partial2_eval`      — the same at second order.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.Coordinate
import Kepler.Text.TaylorSecond.Wt0W.Wt0JetKit
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Filter
open scoped Topology ContDiff

set_option autoImplicit false

/-- Exponent vector of a monomial in 6 variables. -/
abbrev Mono6 := Fin 6 → ℕ

/-- A polynomial in 6 real variables as a coefficient table. -/
abbrev Poly6 := List (Mono6 × QR)

/-- The real value of a QR coefficient. -/
noncomputable def qR (c : QR) : ℝ := ((c.toQ : ℚ) : ℝ)

/-- Monomial value, six explicit factors (left-nested). -/
noncomputable def mval (e : Mono6) (x : Fin 6 → ℝ) : ℝ :=
  x 0 ^ e 0 * x 1 ^ e 1 * x 2 ^ e 2 * x 3 ^ e 3 * x 4 ^ e 4 * x 5 ^ e 5

/-- Table evaluation. -/
noncomputable def Poly6.eval (p : Poly6) (x : Fin 6 → ℝ) : ℝ :=
  (p.map fun t => qR t.2 * mval t.1 x).sum

/-- Formal partial derivative of a table in coordinate `j`. -/
def Poly6.pdiff (p : Poly6) (j : Fin 6) : Poly6 :=
  p.filterMap fun t =>
    if 0 < t.1 j then
      some (Function.update t.1 j (t.1 j - 1), t.2.mul ⟨(t.1 j : Int), 0⟩)
    else none

/-- `qR` of an integer-scaled QR coefficient. -/
theorem qR_mul_nat (c : QR) (m : ℕ) : qR (c.mul ⟨(m : Int), 0⟩) = qR c * (m : ℝ) := by
  simp only [qR, Wt0Jet.toQ_mul]
  rw [show (⟨(m : Int), 0⟩ : QR).toQ = (m : ℚ) by simp [QR.toQ]]
  push_cast
  ring

/-! ## Monomial derivative along a coordinate line -/

private theorem mval_update_hasDerivAt (e : Mono6) (x : Fin 6 → ℝ) (j : Fin 6) (t : ℝ) :
    HasDerivAt (fun t => mval e (Function.update x j t))
      ((e j : ℝ) * mval (Function.update e j (e j - 1)) (Function.update x j t)) t := by
  fin_cases j
  · show HasDerivAt (fun t => mval e (Function.update x 0 t))
      ((e 0 : ℝ) * mval (Function.update e 0 (e 0 - 1)) (Function.update x 0 t)) t
    have hu : (fun t => mval e (Function.update x 0 t)) = fun t =>
        ((((t ^ e 0 * x 1 ^ e 1) * x 2 ^ e 2) * x 3 ^ e 3) * x 4 ^ e 4) * x 5 ^ e 5 := by
      funext t
      simp only [mval, Function.update_self,
        Function.update_of_ne (show (1 : Fin 6) ≠ 0 by decide),
        Function.update_of_ne (show (2 : Fin 6) ≠ 0 by decide),
        Function.update_of_ne (show (3 : Fin 6) ≠ 0 by decide),
        Function.update_of_ne (show (4 : Fin 6) ≠ 0 by decide),
        Function.update_of_ne (show (5 : Fin 6) ≠ 0 by decide)]
    rw [hu]
    have hv : mval (Function.update e 0 (e 0 - 1)) (Function.update x 0 t)
        = t ^ (e 0 - 1) * x 1 ^ e 1 * x 2 ^ e 2 * x 3 ^ e 3 * x 4 ^ e 4 * x 5 ^ e 5 := by
      simp only [mval, Function.update_self,
        Function.update_of_ne (show (1 : Fin 6) ≠ 0 by decide),
        Function.update_of_ne (show (2 : Fin 6) ≠ 0 by decide),
        Function.update_of_ne (show (3 : Fin 6) ≠ 0 by decide),
        Function.update_of_ne (show (4 : Fin 6) ≠ 0 by decide),
        Function.update_of_ne (show (5 : Fin 6) ≠ 0 by decide)]
    have hd := ((((((hasDerivAt_pow (e 0) t).mul_const (x 1 ^ e 1)).mul_const
      (x 2 ^ e 2)).mul_const (x 3 ^ e 3)).mul_const (x 4 ^ e 4)).mul_const (x 5 ^ e 5))
    refine hd.congr_deriv ?_
    rw [hv]
    ring
  · show HasDerivAt (fun t => mval e (Function.update x 1 t))
      ((e 1 : ℝ) * mval (Function.update e 1 (e 1 - 1)) (Function.update x 1 t)) t
    have hu : (fun t => mval e (Function.update x 1 t)) = fun t =>
        ((((x 0 ^ e 0 * t ^ e 1) * x 2 ^ e 2) * x 3 ^ e 3) * x 4 ^ e 4) * x 5 ^ e 5 := by
      funext t
      simp only [mval, Function.update_self,
        Function.update_of_ne (show (0 : Fin 6) ≠ 1 by decide),
        Function.update_of_ne (show (2 : Fin 6) ≠ 1 by decide),
        Function.update_of_ne (show (3 : Fin 6) ≠ 1 by decide),
        Function.update_of_ne (show (4 : Fin 6) ≠ 1 by decide),
        Function.update_of_ne (show (5 : Fin 6) ≠ 1 by decide)]
    rw [hu]
    have hv : mval (Function.update e 1 (e 1 - 1)) (Function.update x 1 t)
        = x 0 ^ e 0 * t ^ (e 1 - 1) * x 2 ^ e 2 * x 3 ^ e 3 * x 4 ^ e 4 * x 5 ^ e 5 := by
      simp only [mval, Function.update_self,
        Function.update_of_ne (show (0 : Fin 6) ≠ 1 by decide),
        Function.update_of_ne (show (2 : Fin 6) ≠ 1 by decide),
        Function.update_of_ne (show (3 : Fin 6) ≠ 1 by decide),
        Function.update_of_ne (show (4 : Fin 6) ≠ 1 by decide),
        Function.update_of_ne (show (5 : Fin 6) ≠ 1 by decide)]
    have hd := ((((((hasDerivAt_const t (x 0 ^ e 0)).mul
      (hasDerivAt_pow (e 1) t)).mul_const (x 2 ^ e 2)).mul_const
      (x 3 ^ e 3)).mul_const (x 4 ^ e 4)).mul_const (x 5 ^ e 5))
    refine hd.congr_deriv ?_
    rw [hv]
    ring
  · show HasDerivAt (fun t => mval e (Function.update x 2 t))
      ((e 2 : ℝ) * mval (Function.update e 2 (e 2 - 1)) (Function.update x 2 t)) t
    have hu : (fun t => mval e (Function.update x 2 t)) = fun t =>
        ((((x 0 ^ e 0 * x 1 ^ e 1) * t ^ e 2) * x 3 ^ e 3) * x 4 ^ e 4) * x 5 ^ e 5 := by
      funext t
      simp only [mval, Function.update_self,
        Function.update_of_ne (show (0 : Fin 6) ≠ 2 by decide),
        Function.update_of_ne (show (1 : Fin 6) ≠ 2 by decide),
        Function.update_of_ne (show (3 : Fin 6) ≠ 2 by decide),
        Function.update_of_ne (show (4 : Fin 6) ≠ 2 by decide),
        Function.update_of_ne (show (5 : Fin 6) ≠ 2 by decide)]
    rw [hu]
    have hv : mval (Function.update e 2 (e 2 - 1)) (Function.update x 2 t)
        = x 0 ^ e 0 * x 1 ^ e 1 * t ^ (e 2 - 1) * x 3 ^ e 3 * x 4 ^ e 4 * x 5 ^ e 5 := by
      simp only [mval, Function.update_self,
        Function.update_of_ne (show (0 : Fin 6) ≠ 2 by decide),
        Function.update_of_ne (show (1 : Fin 6) ≠ 2 by decide),
        Function.update_of_ne (show (3 : Fin 6) ≠ 2 by decide),
        Function.update_of_ne (show (4 : Fin 6) ≠ 2 by decide),
        Function.update_of_ne (show (5 : Fin 6) ≠ 2 by decide)]
    have hd := (((((hasDerivAt_const t (x 0 ^ e 0 * x 1 ^ e 1)).mul
      (hasDerivAt_pow (e 2) t)).mul_const (x 3 ^ e 3)).mul_const
      (x 4 ^ e 4)).mul_const (x 5 ^ e 5))
    refine hd.congr_deriv ?_
    rw [hv]
    ring
  · show HasDerivAt (fun t => mval e (Function.update x 3 t))
      ((e 3 : ℝ) * mval (Function.update e 3 (e 3 - 1)) (Function.update x 3 t)) t
    have hu : (fun t => mval e (Function.update x 3 t)) = fun t =>
        ((((x 0 ^ e 0 * x 1 ^ e 1) * x 2 ^ e 2) * t ^ e 3) * x 4 ^ e 4) * x 5 ^ e 5 := by
      funext t
      simp only [mval, Function.update_self,
        Function.update_of_ne (show (0 : Fin 6) ≠ 3 by decide),
        Function.update_of_ne (show (1 : Fin 6) ≠ 3 by decide),
        Function.update_of_ne (show (2 : Fin 6) ≠ 3 by decide),
        Function.update_of_ne (show (4 : Fin 6) ≠ 3 by decide),
        Function.update_of_ne (show (5 : Fin 6) ≠ 3 by decide)]
    rw [hu]
    have hv : mval (Function.update e 3 (e 3 - 1)) (Function.update x 3 t)
        = x 0 ^ e 0 * x 1 ^ e 1 * x 2 ^ e 2 * t ^ (e 3 - 1) * x 4 ^ e 4 * x 5 ^ e 5 := by
      simp only [mval, Function.update_self,
        Function.update_of_ne (show (0 : Fin 6) ≠ 3 by decide),
        Function.update_of_ne (show (1 : Fin 6) ≠ 3 by decide),
        Function.update_of_ne (show (2 : Fin 6) ≠ 3 by decide),
        Function.update_of_ne (show (4 : Fin 6) ≠ 3 by decide),
        Function.update_of_ne (show (5 : Fin 6) ≠ 3 by decide)]
    have hd := (((hasDerivAt_const t (x 0 ^ e 0 * x 1 ^ e 1 * x 2 ^ e 2)).mul
      (hasDerivAt_pow (e 3) t)).mul_const (x 4 ^ e 4)).mul_const (x 5 ^ e 5)
    refine hd.congr_deriv ?_
    rw [hv]
    ring
  · show HasDerivAt (fun t => mval e (Function.update x 4 t))
      ((e 4 : ℝ) * mval (Function.update e 4 (e 4 - 1)) (Function.update x 4 t)) t
    have hu : (fun t => mval e (Function.update x 4 t)) = fun t =>
        ((((x 0 ^ e 0 * x 1 ^ e 1) * x 2 ^ e 2) * x 3 ^ e 3) * t ^ e 4) * x 5 ^ e 5 := by
      funext t
      simp only [mval, Function.update_self,
        Function.update_of_ne (show (0 : Fin 6) ≠ 4 by decide),
        Function.update_of_ne (show (1 : Fin 6) ≠ 4 by decide),
        Function.update_of_ne (show (2 : Fin 6) ≠ 4 by decide),
        Function.update_of_ne (show (3 : Fin 6) ≠ 4 by decide),
        Function.update_of_ne (show (5 : Fin 6) ≠ 4 by decide)]
    rw [hu]
    have hv : mval (Function.update e 4 (e 4 - 1)) (Function.update x 4 t)
        = x 0 ^ e 0 * x 1 ^ e 1 * x 2 ^ e 2 * x 3 ^ e 3 * t ^ (e 4 - 1) * x 5 ^ e 5 := by
      simp only [mval, Function.update_self,
        Function.update_of_ne (show (0 : Fin 6) ≠ 4 by decide),
        Function.update_of_ne (show (1 : Fin 6) ≠ 4 by decide),
        Function.update_of_ne (show (2 : Fin 6) ≠ 4 by decide),
        Function.update_of_ne (show (3 : Fin 6) ≠ 4 by decide),
        Function.update_of_ne (show (5 : Fin 6) ≠ 4 by decide)]
    have hd := ((hasDerivAt_const t (x 0 ^ e 0 * x 1 ^ e 1 * x 2 ^ e 2 * x 3 ^ e 3)).mul
      (hasDerivAt_pow (e 4) t)).mul_const (x 5 ^ e 5)
    refine hd.congr_deriv ?_
    rw [hv]
    ring
  · show HasDerivAt (fun t => mval e (Function.update x 5 t))
      ((e 5 : ℝ) * mval (Function.update e 5 (e 5 - 1)) (Function.update x 5 t)) t
    have hu : (fun t => mval e (Function.update x 5 t)) = fun t =>
        ((((x 0 ^ e 0 * x 1 ^ e 1) * x 2 ^ e 2) * x 3 ^ e 3) * x 4 ^ e 4) * t ^ e 5 := by
      funext t
      simp only [mval, Function.update_self,
        Function.update_of_ne (show (0 : Fin 6) ≠ 5 by decide),
        Function.update_of_ne (show (1 : Fin 6) ≠ 5 by decide),
        Function.update_of_ne (show (2 : Fin 6) ≠ 5 by decide),
        Function.update_of_ne (show (3 : Fin 6) ≠ 5 by decide),
        Function.update_of_ne (show (4 : Fin 6) ≠ 5 by decide)]
    rw [hu]
    have hv : mval (Function.update e 5 (e 5 - 1)) (Function.update x 5 t)
        = x 0 ^ e 0 * x 1 ^ e 1 * x 2 ^ e 2 * x 3 ^ e 3 * x 4 ^ e 4 * t ^ (e 5 - 1) := by
      simp only [mval, Function.update_self,
        Function.update_of_ne (show (0 : Fin 6) ≠ 5 by decide),
        Function.update_of_ne (show (1 : Fin 6) ≠ 5 by decide),
        Function.update_of_ne (show (2 : Fin 6) ≠ 5 by decide),
        Function.update_of_ne (show (3 : Fin 6) ≠ 5 by decide),
        Function.update_of_ne (show (4 : Fin 6) ≠ 5 by decide)]
    have hd := (hasDerivAt_const t (x 0 ^ e 0 * x 1 ^ e 1 * x 2 ^ e 2 * x 3 ^ e 3
      * x 4 ^ e 4)).mul (hasDerivAt_pow (e 5) t)
    refine hd.congr_deriv ?_
    rw [hv]
    ring

/-- Table-level univariate derivative along a coordinate line. -/
theorem hasDerivAt_eval_update (p : Poly6) (x : Fin 6 → ℝ) (j : Fin 6) (t : ℝ) :
    HasDerivAt (fun t => p.eval (Function.update x j t))
      ((p.pdiff j).eval (Function.update x j t)) t := by
  induction p with
  | nil =>
      have h0 : (fun t : ℝ => Poly6.eval [] (Function.update x j t)) = fun _ => 0 := rfl
      rw [h0]
      have : Poly6.eval (Poly6.pdiff [] j) (Function.update x j t) = 0 := by
        simp [Poly6.pdiff, Poly6.eval]
      rw [this]
      exact hasDerivAt_const t (0 : ℝ)
  | cons hd tl ih =>
      obtain ⟨e, c⟩ := hd
      by_cases hj : 0 < e j
      · have hpd : (Poly6.pdiff ((e, c) :: tl) j)
            = (Function.update e j (e j - 1), c.mul ⟨(e j : Int), 0⟩)
              :: Poly6.pdiff tl j := by
          simp [Poly6.pdiff, hj]
        have h1 : HasDerivAt (fun t => qR c * mval e (Function.update x j t))
            (qR (c.mul ⟨(e j : Int), 0⟩)
              * mval (Function.update e j (e j - 1)) (Function.update x j t)) t := by
          have h := (mval_update_hasDerivAt e x j t).const_mul (qR c)
          refine h.congr_deriv ?_
          rw [qR_mul_nat]
          ring
        have h2 := h1.add ih
        rw [show (fun t => Poly6.eval ((e, c) :: tl) (Function.update x j t))
            = fun t => qR c * mval e (Function.update x j t)
              + Poly6.eval tl (Function.update x j t) from rfl, hpd]
        exact h2
      · have hpd : (Poly6.pdiff ((e, c) :: tl) j) = Poly6.pdiff tl j := by
          simp [Poly6.pdiff, hj]
        have hzero : e j = 0 := by omega
        have h1 : HasDerivAt (fun t => qR c * mval e (Function.update x j t))
            (0 : ℝ) t := by
          have h := (mval_update_hasDerivAt e x j t).const_mul (qR c)
          refine h.congr_deriv ?_
          rw [hzero]
          simp
        have h2 := h1.add ih
        rw [show (fun t => Poly6.eval ((e, c) :: tl) (Function.update x j t))
            = fun t => qR c * mval e (Function.update x j t)
              + Poly6.eval tl (Function.update x j t) from rfl, hpd]
        refine h2.congr_deriv ?_
        simp [Poly6.eval]

/-- Every table eval is smooth. -/
theorem contDiff_eval (m : ℕ∞ω) (p : Poly6) : ContDiff ℝ m p.eval := by
  induction p with
  | nil =>
      show ContDiff ℝ m (fun _ : Fin 6 → ℝ => (0 : ℝ))
      exact contDiff_const
  | cons hd tl ih =>
      obtain ⟨e, c⟩ := hd
      have hmono : ContDiff ℝ m (fun x : Fin 6 → ℝ => qR c * mval e x) := by
        have h1 : ContDiff ℝ m (fun x : Fin 6 → ℝ => mval e x) := by
          simp only [mval]
          fun_prop
        exact contDiff_const.mul h1
      have hev : Poly6.eval ((e, c) :: tl) = fun x =>
          qR c * mval e x + Poly6.eval tl x := rfl
      rw [hev]
      exact hmono.add ih

/-- **First partials of a table eval are the table partials** (L0.1 shape). -/
theorem partial1_eval (p : Poly6) (j : Fin 6) (x : Fin 6 → ℝ) :
    partial1 j p.eval x = (p.pdiff j).eval x := by
  rw [partial1_eq_deriv_update ((contDiff_eval 1 p).contDiffAt) j]
  have h := (hasDerivAt_eval_update p x j (x j)).deriv
  rw [Function.update_eq_self] at h
  exact h

/-- **Second partials of a table eval are the table second partials.** -/
theorem partial2_eval (p : Poly6) (k j : Fin 6) (x : Fin 6 → ℝ) :
    partial2 k j p.eval x = ((p.pdiff j).pdiff k).eval x := by
  have hfun : (fun y => partial1 j p.eval y) = (p.pdiff j).eval :=
    funext fun y => partial1_eval p j y
  rw [partial2, hfun]
  exact partial1_eval (p.pdiff j) k x

#print axioms hasDerivAt_eval_update
#print axioms contDiff_eval
#print axioms partial1_eval
#print axioms partial2_eval

end Hess829
end Kepler.Text.TaylorSecond
