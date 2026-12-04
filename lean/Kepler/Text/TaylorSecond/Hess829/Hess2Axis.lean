/-
Kepler.Text.TaylorSecond.Hess829.Hess2Axis — lane `829-hessian-lean-w1` (2026-12-03).

The Euler reduction at second order (L-M4.5 analytic part) and the full
Hessian correctness theorem.

From `Σ_j x_j ∂_j dih_i = 0` on the open guard set (the polynomial Euler
identity divided by `√P·A`), differentiating in `x_{y1}` gives

  `∂²dih_i/∂x_{y1}² = −(G_{y1} + Σ_{j≠y1} x_j H_{j,y1}) / x_{y1}`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.Hess829.Hess2Slot
import Kepler.Text.TaylorSecond.NLI6.TaylorN

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Filter
open scoped Topology ContDiff

set_option autoImplicit false

/-! ## `partial1` algebra helpers -/

theorem partial1_add' {f g : (Fin 6 → ℝ) → ℝ} {x : Fin 6 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Fin 6) :
    partial1 k (f + g) x = partial1 k f x + partial1 k g x := by
  rw [partial1, fderiv_add hf hg]
  rfl

theorem partial1_mul' {f g : (Fin 6 → ℝ) → ℝ} {x : Fin 6 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Fin 6) :
    partial1 k (fun y => f y * g y) x
      = partial1 k f x * g x + f x * partial1 k g x := by
  have h : (fun y => f y * g y) = f * g := rfl
  rw [partial1, h, fderiv_mul hf hg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, partial1]
  ring

section Euler

variable (i : Fin 3) (x : Fin 6 → ℝ)

/-- The Euler sum vanishes on the guard set (L-M4.5, first order). -/
theorem euler_sum_zero (h : GoodUps i x) (y : Fin 6 → ℝ) (hy : y ∈ goodUpsSet i) :
    y 0 * partial1 0 (dihF i) y + y 1 * partial1 1 (dihF i) y
      + y 2 * partial1 2 (dihF i) y + y 3 * partial1 3 (dihF i) y
      + y 4 * partial1 4 (dihF i) y + y 5 * partial1 5 (dihF i) y = 0 := by
  have hy' := goodUps_of_mem hy
  have h1 : ∀ j, partial1 j (dihF i) y
      = Ef i j y / (Real.sqrt (Pf i y) * Af i y) :=
    fun j => partial1_dihF i y hy'.1 j
  have hD : Real.sqrt (Pf i y) * Af i y ≠ 0 :=
    ne_of_gt (mul_pos (Real.sqrt_pos.mpr (Pf_pos i y hy'.1)) (Af_pos i y hy'.1))
  have hsplit : y 0 * (Ef i 0 y / (Real.sqrt (Pf i y) * Af i y))
      + y 1 * (Ef i 1 y / (Real.sqrt (Pf i y) * Af i y))
      + y 2 * (Ef i 2 y / (Real.sqrt (Pf i y) * Af i y))
      + y 3 * (Ef i 3 y / (Real.sqrt (Pf i y) * Af i y))
      + y 4 * (Ef i 4 y / (Real.sqrt (Pf i y) * Af i y))
      + y 5 * (Ef i 5 y / (Real.sqrt (Pf i y) * Af i y))
      = (y 0 * Ef i 0 y + y 1 * Ef i 1 y + y 2 * Ef i 2 y
          + y 3 * Ef i 3 y + y 4 * Ef i 4 y + y 5 * Ef i 5 y)
        / (Real.sqrt (Pf i y) * Af i y) := by
    field_simp <;> ring
  rw [h1 0, h1 1, h1 2, h1 3, h1 4, h1 5, hsplit, ident_Euler' i y, zero_div]

/-- The differentiated Euler identity, expanded (symbolic `k`). -/
theorem euler_expand (h : GoodUps i x) (k : Fin 6) :
    ((if k = 0 then partial1 0 (dihF i) x else 0) + x 0 * partial2 k 0 (dihF i) x)
      + ((if k = 1 then partial1 1 (dihF i) x else 0) + x 1 * partial2 k 1 (dihF i) x)
      + ((if k = 2 then partial1 2 (dihF i) x else 0) + x 2 * partial2 k 2 (dihF i) x)
      + ((if k = 3 then partial1 3 (dihF i) x else 0) + x 3 * partial2 k 3 (dihF i) x)
      + ((if k = 4 then partial1 4 (dihF i) x else 0) + x 4 * partial2 k 4 (dihF i) x)
      + ((if k = 5 then partial1 5 (dihF i) x else 0) + x 5 * partial2 k 5 (dihF i) x)
      = 0 := by
  have hC2 := contDiffAt_dihF i x h.1
  set F := dihF i with hF
  set E : (Fin 6 → ℝ) → ℝ := fun y =>
    y 0 * partial1 0 F y + y 1 * partial1 1 F y + y 2 * partial1 2 F y
      + y 3 * partial1 3 F y + y 4 * partial1 4 F y + y 5 * partial1 5 F y with hE
  have hev0 : E =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(isOpen_goodUpsSet i).mem_nhds (mem_goodUpsSet h)] with y hy
    exact euler_sum_zero i x h y hy
  have h0 : partial1 k E x = 0 := by
    have : partial1 k E x = partial1 k (fun _ => 0) x := by
      unfold partial1
      rw [hev0.fderiv_eq]
    rw [this]
    simp [partial1]
  have hd : ∀ j : Fin 6, DifferentiableAt ℝ (fun y : Fin 6 → ℝ => y j) x := by
    intro j
    exact (differentiable_apply j).differentiableAt
  have hdp : ∀ j : Fin 6, DifferentiableAt ℝ (fun y => partial1 j F y) x :=
    fun j => differentiableAt_partial1 hC2 j
  have hterm : ∀ j : Fin 6, DifferentiableAt ℝ
      (fun y : Fin 6 → ℝ => y j * partial1 j F y) x :=
    fun j => (hd j).mul (hdp j)
  have hexp : partial1 k E x
      = ((if k = 0 then partial1 0 F x else 0) + x 0 * partial2 k 0 F x)
        + ((if k = 1 then partial1 1 F x else 0) + x 1 * partial2 k 1 F x)
        + ((if k = 2 then partial1 2 F x else 0) + x 2 * partial2 k 2 F x)
        + ((if k = 3 then partial1 3 F x else 0) + x 3 * partial2 k 3 F x)
        + ((if k = 4 then partial1 4 F x else 0) + x 4 * partial2 k 4 F x)
        + ((if k = 5 then partial1 5 F x else 0) + x 5 * partial2 k 5 F x) := by
    have e0 : partial1 k (fun y : Fin 6 → ℝ => y 0 * partial1 0 F y) x
        = (if k = 0 then partial1 0 F x else 0) + x 0 * partial2 k 0 F x := by
      rw [partial1_mul' (hd 0) (hdp 0) k, NLI6.partial1_coordN 0 k x]
      simp only [partial2, partial1]
      by_cases hk : k = 0
      · simp only [if_pos hk]
        ring
      · simp only [if_neg hk]
        ring
    have e1 : partial1 k (fun y : Fin 6 → ℝ => y 1 * partial1 1 F y) x
        = (if k = 1 then partial1 1 F x else 0) + x 1 * partial2 k 1 F x := by
      rw [partial1_mul' (hd 1) (hdp 1) k, NLI6.partial1_coordN 1 k x]
      simp only [partial2, partial1]
      by_cases hk : k = 1
      · simp only [if_pos hk]
        ring
      · simp only [if_neg hk]
        ring
    have e2 : partial1 k (fun y : Fin 6 → ℝ => y 2 * partial1 2 F y) x
        = (if k = 2 then partial1 2 F x else 0) + x 2 * partial2 k 2 F x := by
      rw [partial1_mul' (hd 2) (hdp 2) k, NLI6.partial1_coordN 2 k x]
      simp only [partial2, partial1]
      by_cases hk : k = 2
      · simp only [if_pos hk]
        ring
      · simp only [if_neg hk]
        ring
    have e3 : partial1 k (fun y : Fin 6 → ℝ => y 3 * partial1 3 F y) x
        = (if k = 3 then partial1 3 F x else 0) + x 3 * partial2 k 3 F x := by
      rw [partial1_mul' (hd 3) (hdp 3) k, NLI6.partial1_coordN 3 k x]
      simp only [partial2, partial1]
      by_cases hk : k = 3
      · simp only [if_pos hk]
        ring
      · simp only [if_neg hk]
        ring
    have e4 : partial1 k (fun y : Fin 6 → ℝ => y 4 * partial1 4 F y) x
        = (if k = 4 then partial1 4 F x else 0) + x 4 * partial2 k 4 F x := by
      rw [partial1_mul' (hd 4) (hdp 4) k, NLI6.partial1_coordN 4 k x]
      simp only [partial2, partial1]
      by_cases hk : k = 4
      · simp only [if_pos hk]
        ring
      · simp only [if_neg hk]
        ring
    have e5 : partial1 k (fun y : Fin 6 → ℝ => y 5 * partial1 5 F y) x
        = (if k = 5 then partial1 5 F x else 0) + x 5 * partial2 k 5 F x := by
      rw [partial1_mul' (hd 5) (hdp 5) k, NLI6.partial1_coordN 5 k x]
      simp only [partial2, partial1]
      by_cases hk : k = 5
      · simp only [if_pos hk]
        ring
      · simp only [if_neg hk]
        ring
    have hE2 : E = (fun y : Fin 6 → ℝ => y 0 * partial1 0 F y)
        + (fun y : Fin 6 → ℝ => y 1 * partial1 1 F y)
        + (fun y : Fin 6 → ℝ => y 2 * partial1 2 F y)
        + (fun y : Fin 6 → ℝ => y 3 * partial1 3 F y)
        + (fun y : Fin 6 → ℝ => y 4 * partial1 4 F y)
        + (fun y : Fin 6 → ℝ => y 5 * partial1 5 F y) := rfl
    rw [hE2]
    rw [partial1_add'
      (((((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)).add (hterm 4))
      (hterm 5) k]
    rw [partial1_add' ((((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3))
      (hterm 4) k]
    rw [partial1_add' (((hterm 0).add (hterm 1)).add (hterm 2)) (hterm 3) k]
    rw [partial1_add' ((hterm 0).add (hterm 1)) (hterm 2) k]
    rw [partial1_add' (hterm 0) (hterm 1) k]
    rw [e0, e1, e2, e3, e4, e5]
  rw [hexp] at h0
  exact h0

end Euler

section AxisY1

variable (x : Fin 6 → ℝ)

private theorem hExprAxisY1_denote0 :
    (hExprAxisY1 0).denote x
      = -((gExprAxis 0).denote x + (x 1 * (hExprNA 0 1 0).denote x
          + x 2 * (hExprNA 0 2 0).denote x + x 3 * (hExprNA 0 3 0).denote x
          + x 4 * (hExprNA 0 4 0).denote x + x 5 * (hExprNA 0 5 0).denote x))
        * (x 0)⁻¹ := by
  simp [hExprAxisY1, hExprAxisSum, ax, HExpr.denote]
  first
    | (left; ring)
    | ring
    | trivial

private theorem hExprAxisY1_denote1 :
    (hExprAxisY1 1).denote x
      = -((gExprAxis 1).denote x + (x 0 * (hExprNA 1 0 1).denote x
          + x 2 * (hExprNA 1 2 1).denote x + x 3 * (hExprNA 1 3 1).denote x
          + x 4 * (hExprNA 1 4 1).denote x + x 5 * (hExprNA 1 5 1).denote x))
        * (x 1)⁻¹ := by
  simp [hExprAxisY1, hExprAxisSum, ax, HExpr.denote]
  first
    | (left; ring)
    | ring
    | trivial

private theorem hExprAxisY1_denote2 :
    (hExprAxisY1 2).denote x
      = -((gExprAxis 2).denote x + (x 0 * (hExprNA 2 0 2).denote x
          + x 1 * (hExprNA 2 1 2).denote x + x 3 * (hExprNA 2 3 2).denote x
          + x 4 * (hExprNA 2 4 2).denote x + x 5 * (hExprNA 2 5 2).denote x))
        * (x 2)⁻¹ := by
  simp [hExprAxisY1, hExprAxisSum, ax, HExpr.denote]
  first
    | (left; ring)
    | ring
    | trivial

private theorem axisY1_0 (h : GoodUps 0 x) :
    partial2 (ax 0) (ax 0) (dihF 0) x = (hExprAxisY1 0).denote x := by
  have he := euler_expand 0 x h 0
  simp only [if_pos rfl, if_neg (by decide : ¬ (0:Fin 6) = 1),
    if_neg (by decide : ¬ (0:Fin 6) = 2), if_neg (by decide : ¬ (0:Fin 6) = 3),
    if_neg (by decide : ¬ (0:Fin 6) = 4), if_neg (by decide : ¬ (0:Fin 6) = 5),
    if_true, zero_add] at he
  have hx0 : (0:ℝ) < x 0 := h.ax_pos
  have hsolve : partial2 0 0 (dihF 0) x
      = -(partial1 0 (dihF 0) x + (x 1 * partial2 0 1 (dihF 0) x
          + x 2 * partial2 0 2 (dihF 0) x + x 3 * partial2 0 3 (dihF 0) x
          + x 4 * partial2 0 4 (dihF 0) x + x 5 * partial2 0 5 (dihF 0) x))
        / x 0 := by
    rw [eq_div_iff (ne_of_gt hx0)]
    linarith [he]
  simp only [ax]
  have hax : partial1 0 (dihF 0) x = (gExprAxis 0).denote x := partial1_axis0 x h
  rw [hExprAxisY1_denote0, hsolve, hax,
    partial2_hExprNA 0 x h 1 0 (by decide), partial2_hExprNA 0 x h 2 0 (by decide),
    partial2_hExprNA 0 x h 3 0 (by decide), partial2_hExprNA 0 x h 4 0 (by decide),
    partial2_hExprNA 0 x h 5 0 (by decide), div_eq_mul_inv]

private theorem axisY1_1 (h : GoodUps 1 x) :
    partial2 (ax 1) (ax 1) (dihF 1) x = (hExprAxisY1 1).denote x := by
  have he := euler_expand 1 x h 1
  simp only [if_pos rfl, if_neg (by decide : ¬ (1:Fin 6) = 0),
    if_neg (by decide : ¬ (1:Fin 6) = 2), if_neg (by decide : ¬ (1:Fin 6) = 3),
    if_neg (by decide : ¬ (1:Fin 6) = 4), if_neg (by decide : ¬ (1:Fin 6) = 5),
    if_true, zero_add] at he
  have hx0 : (0:ℝ) < x 1 := h.ax_pos
  have hsolve : partial2 1 1 (dihF 1) x
      = -(partial1 1 (dihF 1) x + (x 0 * partial2 1 0 (dihF 1) x
          + x 2 * partial2 1 2 (dihF 1) x + x 3 * partial2 1 3 (dihF 1) x
          + x 4 * partial2 1 4 (dihF 1) x + x 5 * partial2 1 5 (dihF 1) x))
        / x 1 := by
    rw [eq_div_iff (ne_of_gt hx0)]
    linarith [he]
  simp only [ax]
  have hax : partial1 1 (dihF 1) x = (gExprAxis 1).denote x := partial1_axis1 x h
  rw [hExprAxisY1_denote1, hsolve, hax,
    partial2_hExprNA 1 x h 0 1 (by decide), partial2_hExprNA 1 x h 2 1 (by decide),
    partial2_hExprNA 1 x h 3 1 (by decide), partial2_hExprNA 1 x h 4 1 (by decide),
    partial2_hExprNA 1 x h 5 1 (by decide), div_eq_mul_inv]

private theorem axisY1_2 (h : GoodUps 2 x) :
    partial2 (ax 2) (ax 2) (dihF 2) x = (hExprAxisY1 2).denote x := by
  have he := euler_expand 2 x h 2
  simp only [if_pos rfl, if_neg (by decide : ¬ (2:Fin 6) = 0),
    if_neg (by decide : ¬ (2:Fin 6) = 1), if_neg (by decide : ¬ (2:Fin 6) = 3),
    if_neg (by decide : ¬ (2:Fin 6) = 4), if_neg (by decide : ¬ (2:Fin 6) = 5),
    if_true, zero_add] at he
  have hx0 : (0:ℝ) < x 2 := h.ax_pos
  have hsolve : partial2 2 2 (dihF 2) x
      = -(partial1 2 (dihF 2) x + (x 0 * partial2 2 0 (dihF 2) x
          + x 1 * partial2 2 1 (dihF 2) x + x 3 * partial2 2 3 (dihF 2) x
          + x 4 * partial2 2 4 (dihF 2) x + x 5 * partial2 2 5 (dihF 2) x))
        / x 2 := by
    rw [eq_div_iff (ne_of_gt hx0)]
    linarith [he]
  simp only [ax]
  have hax : partial1 2 (dihF 2) x = (gExprAxis 2).denote x := partial1_axis2 x h
  rw [hExprAxisY1_denote2, hsolve, hax,
    partial2_hExprNA 2 x h 0 2 (by decide), partial2_hExprNA 2 x h 1 2 (by decide),
    partial2_hExprNA 2 x h 3 2 (by decide), partial2_hExprNA 2 x h 4 2 (by decide),
    partial2_hExprNA 2 x h 5 2 (by decide), div_eq_mul_inv]

/-- **Euler axis-axis Hessian** (L-M4.5 second-order part). -/
theorem partial2_axisY1 (i : Fin 3) (h : GoodUps i x) :
    partial2 (ax i) (ax i) (dihF i) x = (hExprAxisY1 i).denote x := by
  fin_cases i
  · exact axisY1_0 x h
  · exact axisY1_1 x h
  · exact axisY1_2 x h

/-- **Full Hessian correctness** (L-M4.7 + Euler reduction): every entry of
the dih Hessian is the corresponding AST denotation. -/
theorem partial2_hExpr (i : Fin 3) (h : GoodUps i x) (a b : Fin 6) :
    partial2 b a (dihF i) x = (hExpr i a b).denote x := by
  by_cases ha : a = ax i
  · subst ha
    by_cases hb : b = ax i
    · subst hb
      rw [show hExpr i (ax i) (ax i) = hExprAxisY1 i by simp [hExpr]]
      exact partial2_axisY1 x i h
    · rw [show hExpr i (ax i) b = hExprNA i b (ax i) by simp [hExpr, hb]]
      rw [partial2_comm (contDiffAt_dihF i x h.1) b (ax i)]
      exact partial2_hExprNA i x h b (ax i) hb
  · rw [show hExpr i a b = hExprNA i a b by simp [hExpr, ha]]
    exact partial2_hExprNA i x h a b ha

end AxisY1

#print axioms euler_expand
#print axioms partial2_axisY1
#print axioms partial2_hExpr

end Hess829
end Kepler.Text.TaylorSecond
