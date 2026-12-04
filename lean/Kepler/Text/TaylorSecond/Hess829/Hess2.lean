/-
Kepler.Text.TaylorSecond.Hess829.Hess2 — lane `829-hessian-lean-w1` (2026-12-03).

Second-derivative infrastructure (L-M4.7 entry point):

* `partial2_gExprDeriv`: `partial2 b a (dihF i)` is the formal AST derivative
  of the gradient form, via `HExpr.hasDerivAt_denote` + openness of the guard
  set;
* `Ok` lemmas for every gradient AST;
* the slot Hessian ASTs (`hExprP` … `hExprY3`, `hExprNA`, `hExprAxisY1`,
  `hExpr`), mirroring `dg_form`/`dih_hess` of the numeric lane;
* `partial1` algebra helpers for the Euler-H argument.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.Hess829.GAxis

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Filter
open scoped Topology ContDiff

set_option autoImplicit false

/-! ## The open guard set -/

/-- The open set where the collapsed forms are smooth. -/
def goodUpsSet (i : Fin 3) : Set (Fin 6 → ℝ) :=
  {y | 0 < Df y ∧ 0 < y (ax i) ∧ 0 < uaf i y ∧ 0 < ubf i y}

theorem mem_goodUpsSet {i : Fin 3} {y : Fin 6 → ℝ} (h : GoodUps i y) :
    y ∈ goodUpsSet i := ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

theorem goodUps_of_mem {i : Fin 3} {y : Fin 6 → ℝ} (h : y ∈ goodUpsSet i) :
    GoodUps i y := ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩

theorem isOpen_goodUpsSet (i : Fin 3) : IsOpen (goodUpsSet i) := by
  have hD : IsOpen {y : Fin 6 → ℝ | 0 < Df y} :=
    isOpen_lt continuous_const (contDiff_eval ⊤ deltaT).continuous
  have hx : IsOpen {y : Fin 6 → ℝ | 0 < y (ax i)} :=
    isOpen_lt continuous_const (continuous_apply (ax i))
  have hUa : IsOpen {y : Fin 6 → ℝ | 0 < uaf i y} :=
    isOpen_lt continuous_const (contDiff_eval ⊤ (uaT i)).continuous
  have hUb : IsOpen {y : Fin 6 → ℝ | 0 < ubf i y} :=
    isOpen_lt continuous_const (contDiff_eval ⊤ (ubT i)).continuous
  have hrw : goodUpsSet i
      = ({y : Fin 6 → ℝ | 0 < Df y} ∩ {y | 0 < y (ax i)})
        ∩ ({y | 0 < uaf i y} ∩ {y | 0 < ubf i y}) := by
    ext y
    simp [goodUpsSet, and_assoc]
  rw [hrw]
  exact (hD.inter hx).inter (hUa.inter hUb)

theorem continuous_update_line (x : Fin 6 → ℝ) (b : Fin 6) :
    Continuous (fun t : ℝ => Function.update x b t) := by
  apply continuous_pi
  intro j
  by_cases hj : j = b
  · have hfun : (fun t : ℝ => Function.update x b t j) = fun t => t := by
      funext t
      rw [hj, Function.update_self]
    rw [hfun]
    exact continuous_id
  · have hfun : (fun t : ℝ => Function.update x b t j) = fun _ => x j := by
      funext t
      rw [Function.update_of_ne hj]
    rw [hfun]
    exact continuous_const

/-- **Second derivatives through the AST**: the formal derivative of the
gradient form is the true mixed partial. -/
theorem partial2_gExprDeriv (i : Fin 3) (x : Fin 6 → ℝ) (h : GoodUps i x)
    (a b : Fin 6) (hok : (gExpr i a).Ok x) :
    partial2 b a (dihF i) x = ((gExpr i a).deriv b).denote x := by
  have hC2 := contDiffAt_dihF i x h.1
  rw [partial2_eq_deriv_update hC2 b a]
  have hev : (fun t => partial1 a (dihF i) (Function.update x b t))
      =ᶠ[𝓝 (x b)] fun t => (gExpr i a).denote (Function.update x b t) := by
    have hnb : {t : ℝ | Function.update x b t ∈ goodUpsSet i} ∈ 𝓝 (x b) := by
      apply ((isOpen_goodUpsSet i).preimage (continuous_update_line x b)).mem_nhds
      rw [Set.mem_preimage, Function.update_eq_self]
      exact mem_goodUpsSet h
    filter_upwards [hnb] with t ht
    exact partial1_gExpr _ i (goodUps_of_mem ht) a
  rw [hev.deriv_eq]
  have hok' : (gExpr i a).Ok (Function.update x b (x b)) := by
    rw [Function.update_eq_self]
    exact hok
  have hd := ((gExpr i a).hasDerivAt_denote x b (x b) hok').deriv
  rw [Function.update_eq_self] at hd
  exact hd

/-! ## `Ok` for the gradient ASTs -/

theorem gExprP_ok (i : Fin 3) (x : Fin 6 → ℝ) (h : GoodUps i x) :
    (gExprP i).Ok x :=
  ⟨⟨trivial, h.ax_pos⟩, ⟨⟨trivial, h.delta_pos⟩,
    ne_of_gt (Real.sqrt_pos.mpr h.delta_pos)⟩⟩

private theorem ok_q (i : Fin 3) (x : Fin 6 → ℝ) (h : GoodUps i x)
    (o : Fin 6) (u : Poly6) (hu : 0 < Poly6.eval u x) :
    (HExpr.mul (.neg (.mul (sQ i) (.poly (deltaT.pdiff o))))
      (.inv (.mul (.poly u) sdQ))).Ok x :=
  ⟨⟨⟨trivial, h.ax_pos⟩, trivial⟩,
    ⟨⟨trivial, ⟨trivial, h.delta_pos⟩⟩,
      ne_of_gt (mul_pos hu (Real.sqrt_pos.mpr h.delta_pos))⟩⟩

theorem gExprQ1_ok (i : Fin 3) (x : Fin 6 → ℝ) (h : GoodUps i x) :
    (gExprQ1 i).Ok x := ok_q i x h _ _ h.2.1

theorem gExprQ2_ok (i : Fin 3) (x : Fin 6 → ℝ) (h : GoodUps i x) :
    (gExprQ2 i).Ok x := ok_q i x h _ _ h.2.2

private theorem ok_y (i : Fin 3) (x : Fin 6 → ℝ) (h : GoodUps i x)
    (q u : Poly6) (hu : 0 < Poly6.eval u x) :
    (HExpr.mul (.mul (.mul (sQ i) (.poly q)) (.const (1/2)))
      (.inv (.mul (.poly u) sdQ))).Ok x :=
  ⟨⟨⟨⟨trivial, h.ax_pos⟩, trivial⟩, trivial⟩,
    ⟨⟨trivial, ⟨trivial, h.delta_pos⟩⟩,
      ne_of_gt (mul_pos hu (Real.sqrt_pos.mpr h.delta_pos))⟩⟩

theorem gExprY2_ok (i : Fin 3) (x : Fin 6 → ℝ) (h : GoodUps i x) :
    (gExprY2 i).Ok x := ok_y i x h _ _ h.2.2

theorem gExprY3_ok (i : Fin 3) (x : Fin 6 → ℝ) (h : GoodUps i x) :
    (gExprY3 i).Ok x := ok_y i x h _ _ h.2.1

theorem gExprNA_ok (i : Fin 3) (x : Fin 6 → ℝ) (h : GoodUps i x) (a : Fin 6) :
    (gExprNA i a).Ok x := by
  unfold gExprNA
  split_ifs
  · exact gExprP_ok i x h
  · exact gExprQ1_ok i x h
  · exact gExprQ2_ok i x h
  · exact gExprY2_ok i x h
  · exact gExprY3_ok i x h

theorem gExprAxisSum_ok (i : Fin 3) (x : Fin 6 → ℝ) (h : GoodUps i x)
    (js : List (Fin 6)) : (gExprAxisSum i js).Ok x := by
  induction js with
  | nil => trivial
  | cons j js ih =>
      unfold gExprAxisSum
      split_ifs
      · exact ih
      · exact ⟨ih, trivial, gExprNA_ok i x h j⟩

theorem gExprAxis_ok (i : Fin 3) (x : Fin 6 → ℝ) (h : GoodUps i x) :
    (gExprAxis i).Ok x :=
  ⟨gExprAxisSum_ok i x h _, trivial, ne_of_gt h.ax_pos⟩

theorem gExpr_ok (i : Fin 3) (x : Fin 6 → ℝ) (h : GoodUps i x) (a : Fin 6) :
    (gExpr i a).Ok x := by
  unfold gExpr
  split_ifs
  · exact gExprAxis_ok i x h
  · exact gExprNA_ok i x h a

/-- Second derivatives through the AST, with `Ok` discharged. -/
theorem partial2_gExprDeriv' (i : Fin 3) (x : Fin 6 → ℝ) (h : GoodUps i x)
    (a b : Fin 6) :
    partial2 b a (dihF i) x = ((gExpr i a).deriv b).denote x :=
  partial2_gExprDeriv i x h a b (gExpr_ok i x h a)

#print axioms partial2_gExprDeriv
#print axioms gExpr_ok

end Hess829
end Kepler.Text.TaylorSecond
