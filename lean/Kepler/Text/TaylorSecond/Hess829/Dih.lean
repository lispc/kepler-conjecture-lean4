/-
Kepler.Text.TaylorSecond.Hess829.Dih — lane `829-hessian-lean-w1` (2026-12-03).

The semantic dihedral angle of the 829 channel and its first derivative
(L-M4.1 of `829-sparse-hessian-w1/LEAN_SOUNDNESS_SPEC.md`):

  `dih_i = π/2 + arctan(−d4_i / √(P_i))`,  `P_i = 4 x_{y1} Δ`,
  `∂dih_i/∂x_j = E_ij / (√P_i · A_i)`,  `A_i = P_i + d4_i²`.

The derivative is computed along `Function.update` coordinate lines from
`hasDerivAt_eval_update` (polynomials), the chain rule for `arctan`
(`Real.hasDerivAt_arctan`) and `HasDerivAt.sqrt`; the final shape is field
algebra over `√P ^ 2 = P`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.Hess829.Identities
import Kepler.Text.TaylorSecond.Hess829.HExpr
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Filter
open scoped Topology ContDiff

set_option autoImplicit false

/-- Guard bundle for the 829 dih channel at a point: `Δ > 0` and the axis
coordinate positive (on the 829 prep domain every coordinate is `≥ 4`). -/
def GoodAt (i : Fin 3) (x : Fin 6 → ℝ) : Prop :=
  0 < Df x ∧ 0 < x (ax i)

theorem Pf_pos (i : Fin 3) (x : Fin 6 → ℝ) (h : GoodAt i x) : 0 < Pf i x := by
  have h1 : (0:ℝ) < 4 * x (ax i) := by
    have := h.2
    linarith
  exact mul_pos h1 h.1

theorem Af_pos (i : Fin 3) (x : Fin 6 → ℝ) (h : GoodAt i x) : 0 < Af i x := by
  have hP := Pf_pos i x h
  have : Af i x = Pf i x + (d4f i x) ^ 2 := rfl
  rw [this]
  positivity

/-- The semantic dihedral angle of rotation `i` (HOL `dih_x` in the
`π/2 + arctan(−δ4/√(4x₁Δ))` normal form; `sphere.hl:153-161`). -/
noncomputable def dihF (i : Fin 3) (x : Fin 6 → ℝ) : ℝ :=
  Real.pi / 2 + Real.arctan (-(d4f i x) / Real.sqrt (Pf i x))

/-- `arctan` is `C²` (from `Real.deriv_arctan`). -/
theorem contDiff2_arctan : ContDiff ℝ 2 Real.arctan := by
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨Real.differentiable_arctan, ?_, ?_⟩
  · intro h
    exact absurd h (by norm_num)
  · rw [Real.deriv_arctan]
    have h1 : (fun x : ℝ => 1 / (1 + x ^ 2)) = fun x => (1 + x ^ 2)⁻¹ := by
      funext x
      rw [one_div]
    rw [h1]
    exact ContDiff.inv (by fun_prop) (fun x => by positivity)

theorem contDiffAt_dihF (i : Fin 3) (x : Fin 6 → ℝ) (h : GoodAt i x) :
    ContDiffAt ℝ 2 (dihF i) x := by
  have hP0 : Pf i x ≠ 0 := ne_of_gt (Pf_pos i x h)
  have hd4 : ContDiffAt ℝ 2 (d4f i) x := (contDiff_eval 2 (d4T i)).contDiffAt
  have hDf : ContDiffAt ℝ 2 Df x := (contDiff_eval 2 deltaT).contDiffAt
  have hx : ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => y (ax i)) x := by fun_prop
  have hPf : ContDiffAt ℝ 2 (Pf i) x :=
    (contDiffAt_const.mul hx).mul hDf
  have hsq : ContDiffAt ℝ 2 (fun y => Real.sqrt (Pf i y)) x :=
    (Real.contDiffAt_sqrt hP0).comp x hPf
  have hsq0 : Real.sqrt (Pf i x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (Pf_pos i x h))
  have hu : ContDiffAt ℝ 2 (fun y => -(d4f i y) / Real.sqrt (Pf i y)) x :=
    hd4.neg.div hsq hsq0
  exact contDiffAt_const.add (contDiff2_arctan.contDiffAt.comp x hu)

/-- **L-M4.1**: the first derivative of `dih_i` in E-form. -/
theorem partial1_dihF (i : Fin 3) (x : Fin 6 → ℝ) (h : GoodAt i x) (j : Fin 6) :
    partial1 j (dihF i) x
      = Ef i j x / (Real.sqrt (Pf i x) * Af i x) := by
  have hPpos : 0 < Pf i x := Pf_pos i x h
  have hsq0 : Real.sqrt (Pf i x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hPpos)
  have hsq2 : Real.sqrt (Pf i x) ^ 2 = Pf i x := Real.sq_sqrt (le_of_lt hPpos)
  have hApos : 0 < Af i x := Af_pos i x h
  rw [partial1_eq_deriv_update ((contDiffAt_dihF i x h).of_le (by norm_num)) j]
  -- polynomial pieces along the line
  have hD4 : HasDerivAt (fun t => d4f i (Function.update x j t)) (dd4f i j x) (x j) := by
    have hd := hasDerivAt_eval_update (d4T i) x j (x j)
    rw [Function.update_eq_self] at hd
    exact hd
  have hDl : HasDerivAt (fun t => Df (Function.update x j t)) (dD j x) (x j) := by
    have hd := hasDerivAt_eval_update deltaT x j (x j)
    rw [Function.update_eq_self] at hd
    exact hd
  -- P_i along the line
  have hPf : HasDerivAt (fun t => Pf i (Function.update x j t)) (Pjf i j x) (x j) := by
    by_cases hj : j = ax i
    · have hfun : (fun t => Pf i (Function.update x j t))
          = fun t => (4 * t) * Df (Function.update x j t) := by
        funext t
        simp only [Pf, hj, Function.update_self] <;> ring
      rw [hfun]
      have hd := ((hasDerivAt_id' (x := x j)).const_mul (4 : ℝ)).mul hDl
      refine hd.congr_deriv ?_
      simp only [Pjf, if_pos hj, hj, Function.update_self, Function.update_eq_self,
        if_true] <;> ring
    · have hfun : (fun t => Pf i (Function.update x j t))
          = fun t => (4 * x (ax i)) * Df (Function.update x j t) := by
        funext t
        simp only [Pf, Function.update_of_ne (Ne.symm hj)] <;> ring
      rw [hfun]
      have hd := hDl.const_mul (4 * x (ax i))
      refine hd.congr_deriv ?_
      simp only [Pjf, if_neg hj] <;> ring
  have hsq' : HasDerivAt (fun t => Real.sqrt (Pf i (Function.update x j t)))
      (Pjf i j x / (2 * Real.sqrt (Pf i x))) (x j) := by
    have h := hPf.sqrt (by
      simp only [Function.update_eq_self]
      exact ne_of_gt hPpos)
    simp only [Function.update_eq_self] at h
    exact h
  have hu := hD4.neg.div hsq' (by
    simp only [Function.update_eq_self]
    exact hsq0)
  simp only [Pi.neg_apply, Pi.div_apply, Function.update_eq_self] at hu
  have hatan := (Real.hasDerivAt_arctan _).comp (x j) hu
  simp only [Pi.neg_apply, Pi.div_apply, Function.update_eq_self] at hatan
  have htot := hatan.const_add (Real.pi / 2)
  have hfun : (fun t => dihF i (Function.update x j t))
      = fun t => Real.pi / 2
        + Real.arctan (-(d4f i (Function.update x j t))
          / Real.sqrt (Pf i (Function.update x j t))) := rfl
  rw [hfun]
  refine htot.deriv.trans ?_
  -- field algebra: (1/(1+u²))·u' = E/(√P·A)
  simp only [Ef, Af]
  set sP := Real.sqrt (Pf i x) with hsPdef
  rw [← hsq2]
  have hA0 : sP ^ 2 + d4f i x ^ 2 ≠ 0 := by
    rw [hsq2]
    exact ne_of_gt (Af_pos i x h)
  field_simp
  ring

#print axioms partial1_dihF
#print axioms contDiffAt_dihF

end Hess829
end Kepler.Text.TaylorSecond
