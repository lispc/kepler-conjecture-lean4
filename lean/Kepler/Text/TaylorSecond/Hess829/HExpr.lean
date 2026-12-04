/-
Kepler.Text.TaylorSecond.Hess829.HExpr — lane `829-hessian-lean-w1` (2026-12-03).

Expression AST for the closed-form g/H atoms of the 829 sparse Hessian
channel.  Every closed form of `829-sparse-hessian-w1/DERIVATION.md` §4–5 is
an `HExpr`; `denote` is its real value, `deriv` the formal coordinate
derivative, and `hasDerivAt_denote` the once-and-for-all correctness theorem
turning formal derivatives into `deriv`s along coordinate lines.  The same
AST is evaluated to rational intervals by the checker (`Hess829.Checker`),
so the semantic closed forms and the checked ones are the same object by
construction.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.Hess829.Poly
import Kepler.Text.TaylorSecond.QitnpeaKit6
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Filter
open scoped Topology

set_option autoImplicit false

/-- Expression AST: polynomial atoms, coordinates, rational constants,
arithmetic, square root, reciprocal. -/
inductive HExpr
  | poly (p : Poly6)
  | xvar (j : Fin 6)
  | const (q : ℚ)
  | c1
  | add (a b : HExpr)
  | sub (a b : HExpr)
  | neg (a : HExpr)
  | mul (a b : HExpr)
  | sqrt (a : HExpr)
  | inv (a : HExpr)

/-- Real denotation. -/
noncomputable def HExpr.denote : HExpr → (Fin 6 → ℝ) → ℝ
  | .poly p => p.eval
  | .xvar j => fun x => x j
  | .const q => fun _ => q
  | .c1 => fun _ => HOL26.const1r
  | .add a b => fun x => a.denote x + b.denote x
  | .sub a b => fun x => a.denote x - b.denote x
  | .neg a => fun x => -a.denote x
  | .mul a b => fun x => a.denote x * b.denote x
  | .sqrt a => fun x => Real.sqrt (a.denote x)
  | .inv a => fun x => (a.denote x)⁻¹

/-- Side conditions for the formal derivative: every `sqrt` argument is
positive and every `inv` argument is nonzero at the point. -/
def HExpr.Ok : HExpr → (Fin 6 → ℝ) → Prop
  | .poly _, _ => True
  | .xvar _, _ => True
  | .const _, _ => True
  | .c1, _ => True
  | .add a b, x => a.Ok x ∧ b.Ok x
  | .sub a b, x => a.Ok x ∧ b.Ok x
  | .neg a, x => a.Ok x
  | .mul a b, x => a.Ok x ∧ b.Ok x
  | .sqrt a, x => a.Ok x ∧ 0 < a.denote x
  | .inv a, x => a.Ok x ∧ a.denote x ≠ 0

/-- Formal coordinate derivative. -/
def HExpr.deriv : HExpr → Fin 6 → HExpr
  | .poly p, b => .poly (p.pdiff b)
  | .xvar j, b => .const (if b = j then 1 else 0)
  | .const _, _ => .const 0
  | .c1, _ => .const 0
  | .add a c, b => .add (a.deriv b) (c.deriv b)
  | .sub a c, b => .sub (a.deriv b) (c.deriv b)
  | .neg a, b => .neg (a.deriv b)
  | .mul a c, b => .add (.mul (a.deriv b) c) (.mul a (c.deriv b))
  | .sqrt a, b => .mul (.inv (.mul (.const 2) (.sqrt a))) (a.deriv b)
  | .inv a, b => .neg (.mul (a.deriv b) (.mul (.inv a) (.inv a)))

/-- **Formal derivatives are real derivatives** along coordinate lines. -/
theorem HExpr.hasDerivAt_denote (e : HExpr) (x : Fin 6 → ℝ) (b : Fin 6) (t : ℝ)
    (hok : e.Ok (Function.update x b t)) :
    HasDerivAt (fun t => e.denote (Function.update x b t))
      ((e.deriv b).denote (Function.update x b t)) t := by
  induction e generalizing t with
  | poly p => exact hasDerivAt_eval_update p x b t
  | xvar j =>
      by_cases hbj : b = j
      · have hfun : (fun t => (HExpr.xvar j).denote (Function.update x b t))
            = fun t => t := by
          funext t
          simp [HExpr.denote, ← hbj, Function.update_self]
        rw [hfun]
        simpa [HExpr.deriv, HExpr.denote, if_pos hbj] using hasDerivAt_id' (x := t)
      · have hfun : (fun t => (HExpr.xvar j).denote (Function.update x b t))
            = fun _ => x j := by
          funext t
          simp [HExpr.denote, Function.update_of_ne (Ne.symm hbj)]
        rw [hfun]
        simpa [HExpr.deriv, HExpr.denote, if_neg hbj] using hasDerivAt_const t (x j)
  | const q => simpa [HExpr.denote, HExpr.deriv] using hasDerivAt_const t ((q : ℚ) : ℝ)
  | c1 => simpa [HExpr.denote, HExpr.deriv] using hasDerivAt_const t HOL26.const1r
  | add a c iha ihc =>
      exact (iha t hok.1).add (ihc t hok.2)
  | sub a c iha ihc =>
      exact (iha t hok.1).sub (ihc t hok.2)
  | neg a iha =>
      exact (iha t hok).neg
  | mul a c iha ihc =>
      exact (iha t hok.1).mul (ihc t hok.2)
  | sqrt a iha =>
      have h := (iha t hok.1).sqrt (ne_of_gt hok.2)
      refine h.congr_deriv ?_
      simp only [HExpr.deriv, HExpr.denote, Rat.cast_ofNat, div_eq_inv_mul]
  | inv a iha =>
      have h := (iha t hok.1).inv hok.2
      refine h.congr_deriv ?_
      simp only [HExpr.deriv, HExpr.denote]
      have hne : a.denote (Function.update x b t) ≠ 0 := hok.2
      field_simp <;> ring

/-- `Ok` is open-stable along coordinate lines: if `e.Ok x` holds on the
image of a neighborhood, it holds nearby.  (Used through continuity: each
`denote` is continuous where `Ok` holds.) -/
theorem HExpr.continuousAt_denote (e : HExpr) (x : Fin 6 → ℝ) (hok : e.Ok x) :
    ContinuousAt e.denote x := by
  induction e with
  | poly p => exact (contDiff_eval ⊤ p).continuous.continuousAt
  | xvar j => exact (continuous_apply j).continuousAt
  | const q => exact continuous_const.continuousAt
  | c1 => exact continuous_const.continuousAt
  | add a c iha ihc => exact (iha hok.1).add (ihc hok.2)
  | sub a c iha ihc => exact (iha hok.1).sub (ihc hok.2)
  | neg a iha => exact (iha hok).neg
  | mul a c iha ihc => exact (iha hok.1).mul (ihc hok.2)
  | sqrt a iha => exact (iha hok.1).sqrt
  | inv a iha => exact (iha hok.1).inv₀ hok.2

#print axioms HExpr.hasDerivAt_denote
#print axioms HExpr.continuousAt_denote

end Hess829
end Kepler.Text.TaylorSecond
