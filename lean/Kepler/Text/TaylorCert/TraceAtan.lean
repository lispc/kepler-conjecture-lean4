/-
Kepler.Text.TaylorCert.TraceAtan — lane `taylor-cert-hmem-trace-w1` (2026-12-02).

**A self-contained rational two-sided bound for `Real.arctan`.**

For every real `x`,

    min x (x - x^3/3)  ≤  arctan x  ≤  max x (x - x^3/3).

The lower half is the cubic Taylor bound on `[0,∞)` (the same auxiliary
function as `ToyTrans.atan_rem_deriv`, but on the whole half-line); the upper
half is `arctan x ≤ x`.  Both are proved here by
`monotoneOn_of_deriv_nonneg`.  The pool's Mathlib olean does **not** carry
`Real.arctan_le_self` (stale olean, PR-72 class), so nothing here depends on
it.

The `QR` wrappers `atanLo`/`atanHi` are what the trace checker compares
against; `atanLo_sound`/`atanHi_sound` are the semantic halves consumed by
`Trace.nodeCheck_sound`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.Box
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Kepler.Text.TaylorCert
namespace TraceAtan

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero toQ_sub toQ_mul toQ_min toQ_max)

set_option autoImplicit false

/-! ## The real-valued bounds -/

/-- `G u = arctan u - u + u³/3`. -/
noncomputable def G (u : ℝ) : ℝ := Real.arctan u - u + u ^ 3 / 3

/-- `H u = u - arctan u`. -/
noncomputable def H (u : ℝ) : ℝ := u - Real.arctan u

/-- `G' s = s⁴/(1+s²) ≥ 0`. -/
theorem G_deriv (s : ℝ) : HasDerivAt G (s ^ 4 / (1 + s ^ 2)) s := by
  show HasDerivAt (fun u : ℝ => Real.arctan u - u + u ^ 3 / 3) _ s
  have h1 : HasDerivAt (Real.arctan - fun u : ℝ => u) (1 / (1 + s ^ 2) - 1) s :=
    (Real.hasDerivAt_arctan s).sub (hasDerivAt_id s)
  have h3 : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (s ^ 2) s := by
    have h := (hasDerivAt_pow 3 s).div_const 3
    simpa using h
  have h := h1.add h3
  have hval : 1 / (1 + s ^ 2) - 1 + s ^ 2 = s ^ 4 / (1 + s ^ 2) := by
    field_simp
    ring
  rw [hval] at h
  exact h

/-- `H' s = s²/(1+s²) ≥ 0`. -/
theorem H_deriv (s : ℝ) : HasDerivAt H (s ^ 2 / (1 + s ^ 2)) s := by
  show HasDerivAt (fun u : ℝ => u - Real.arctan u) _ s
  have h1 : HasDerivAt (fun u : ℝ => u) 1 s := hasDerivAt_id s
  have h2 : HasDerivAt ((fun u : ℝ => u) - Real.arctan) (1 - 1 / (1 + s ^ 2)) s :=
    h1.sub (Real.hasDerivAt_arctan s)
  have hval : 1 - 1 / (1 + s ^ 2) = s ^ 2 / (1 + s ^ 2) := by
    field_simp
    ring
  rw [hval] at h2
  exact h2

theorem G_diff : Differentiable ℝ G := by
  have h1 : Differentiable ℝ Real.arctan := Real.differentiable_arctan
  have h2 : Differentiable ℝ (fun u : ℝ => u) := differentiable_id
  have h3 : Differentiable ℝ (fun u : ℝ => u ^ 3 / 3) :=
    (differentiable_id.pow 3).div_const 3
  exact (h1.sub h2).add h3

theorem H_diff : Differentiable ℝ H := by
  have h1 : Differentiable ℝ Real.arctan := Real.differentiable_arctan
  have h2 : Differentiable ℝ (fun u : ℝ => u) := differentiable_id
  exact h2.sub h1

/-- Cubic lower bound on the non-negative half-line. -/
theorem le_atan_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 ≤ Real.arctan x := by
  have hmono : MonotoneOn G (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) G_diff.continuous.continuousOn
      G_diff.differentiableOn ?_
    intro s _
    rw [(G_deriv s).deriv]
    positivity
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := by simp
  have hx' : x ∈ Set.Ici (0 : ℝ) := by simpa using hx
  have h := hmono h0 hx' hx
  have hG0 : G 0 = 0 := by norm_num [G, Real.arctan_zero]
  simp only [G] at h hG0
  linarith

/-- `arctan x ≤ x` on the non-negative half-line (self-contained). -/
theorem atan_le_self' {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have hmono : MonotoneOn H (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) H_diff.continuous.continuousOn
      H_diff.differentiableOn ?_
    intro s _
    rw [(H_deriv s).deriv]
    positivity
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := by simp
  have hx' : x ∈ Set.Ici (0 : ℝ) := by simpa using hx
  have h := hmono h0 hx' hx
  have hH0 : H 0 = 0 := by norm_num [H, Real.arctan_zero]
  simp only [H] at h hH0
  linarith

/-- **Global lower bound**: `min x (x − x³/3) ≤ arctan x`. -/
theorem atan_lo_le (x : ℝ) : min x (x - x ^ 3 / 3) ≤ Real.arctan x := by
  rcases le_total 0 x with hx | hx
  · have h1 : x - x ^ 3 / 3 ≤ x := by
      have h3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
      linarith
    rw [min_eq_right h1]
    exact le_atan_of_nonneg hx
  · have h3 : x ^ 3 ≤ 0 := by
      have hsq : 0 ≤ x ^ 2 := sq_nonneg x
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hx hsq]
    have h1 : x ≤ x - x ^ 3 / 3 := by linarith
    rw [min_eq_left h1]
    have hy : 0 ≤ -x := by linarith
    have h2 : Real.arctan (-x) ≤ -x := atan_le_self' hy
    rw [Real.arctan_neg] at h2
    linarith

/-- **Global upper bound**: `arctan x ≤ max x (x − x³/3)`. -/
theorem atan_le_hi (x : ℝ) : Real.arctan x ≤ max x (x - x ^ 3 / 3) := by
  rcases le_total 0 x with hx | hx
  · have h1 : x - x ^ 3 / 3 ≤ x := by
      have h3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
      linarith
    rw [max_eq_left h1]
    exact atan_le_self' hx
  · have h3 : x ^ 3 ≤ 0 := by
      have hsq : 0 ≤ x ^ 2 := sq_nonneg x
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hx hsq]
    have h1 : x ≤ x - x ^ 3 / 3 := by linarith
    rw [max_eq_right h1]
    have hy : 0 ≤ -x := by linarith
    have h2 : (-x) - (-x) ^ 3 / 3 ≤ Real.arctan (-x) := le_atan_of_nonneg hy
    rw [Real.arctan_neg] at h2
    have hcube : (-x) ^ 3 = - x ^ 3 := by ring
    rw [hcube] at h2
    linarith

/-! ## `QR` wrappers consumed by the trace checker -/

/-- The exact rational `1/3`. -/
def qThird : QR := ⟨1, 2⟩

theorem qThird_toQ : qThird.toQ = 1 / 3 := by norm_num [qThird, QR.toQ]

/-- `x³/3` in `QR`. -/
def atanCube (x : QR) : QR := ((x.mul x).mul x).mul qThird

theorem atanCube_toQ (x : QR) : (atanCube x).toQ = x.toQ ^ 3 / 3 := by
  simp only [atanCube, toQ_mul, qThird_toQ]
  ring

/-- Rational lower enclosure candidate `min x (x − x³/3)`. -/
def atanLo (x : QR) : QR := QR.min x (x.sub (atanCube x))

/-- Rational upper enclosure candidate `max x (x − x³/3)`. -/
def atanHi (x : QR) : QR := QR.max x (x.sub (atanCube x))

theorem atanLo_toQ (x : QR) :
    (atanLo x).toQ = min x.toQ (x.toQ - x.toQ ^ 3 / 3) := by
  simp only [atanLo, toQ_min, toQ_sub, atanCube_toQ]

theorem atanHi_toQ (x : QR) :
    (atanHi x).toQ = max x.toQ (x.toQ - x.toQ ^ 3 / 3) := by
  simp only [atanHi, toQ_max, toQ_sub, atanCube_toQ]

theorem atanLo_sound (x : QR) : (atanLo x).toQ ≤ Real.arctan (x.toQ : ℝ) := by
  rw [atanLo_toQ]
  have h := atan_lo_le (x.toQ : ℝ)
  push_cast
  exact h

theorem atanHi_sound (x : QR) : Real.arctan (x.toQ : ℝ) ≤ (atanHi x).toQ := by
  rw [atanHi_toQ]
  have h := atan_le_hi (x.toQ : ℝ)
  push_cast
  exact h

/-! ## Axiom audit -/

#print axioms atan_lo_le
#print axioms atan_le_hi
#print axioms atanLo_sound
#print axioms atanHi_sound

end TraceAtan
end Kepler.Text.TaylorCert
