/-
Kepler.Text.TaylorSecond.Hess829.F2 — lane `829-hessian-lean-w1` (2026-12-03).

The f2 assembly (L-M4.9): `f2 = π(1+c1) − 0.026 − Σ_i ρ(x_i)·dih_i` with
`ρ(t) = 1 + c1·(√t − 2)·(25/13)` (HOL `rho ∘ sqrt` in x-space; the numeric
lane's `F2AST`), and the first/second derivative formulas

  `∂_j f2 = −Σ_i [ρ_i ∂_j dih_i + [j=i] ρ'_i dih_i]`
  `∂_k∂_j f2 = −Σ_i [ρ_i ∂_k∂_j dih_i + [j=i]ρ'_i ∂_k dih_i
                       + [k=i]ρ'_i ∂_j dih_i + [j=i][k=i]ρ''_i dih_i]`.

`c1` is `HOL26.const1r = sol0/π` (rational bounds in `QitnpeaKit6`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.Hess829.Hess2Axis

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Filter
open scoped Topology ContDiff

set_option autoImplicit false

/-- `ρ(t) = 1 + c1·(√t − 2)·(25/13)` (HOL `rho` at `√t`, x-space). -/
noncomputable def rhoF (t : ℝ) : ℝ :=
  1 + HOL26.const1r * (Real.sqrt t - 2) * (25 / 13)

/-- `ρ'(t) = c1·(25/13)·(2√t)⁻¹`. -/
noncomputable def drhoF (t : ℝ) : ℝ :=
  HOL26.const1r * (25 / 13) * (2 * Real.sqrt t)⁻¹

/-- `ρ''(t) = −c1·(25/13)·(4·(t·√t))⁻¹`. -/
noncomputable def drho2F (t : ℝ) : ℝ :=
  -(HOL26.const1r * (25 / 13)) * (4 * (t * Real.sqrt t))⁻¹

/-- All three rotations certified at `x`. -/
def GoodAll (x : Fin 6 → ℝ) : Prop :=
  GoodUps 0 x ∧ GoodUps 1 x ∧ GoodUps 2 x

theorem GoodAll.delta_pos {x : Fin 6 → ℝ} (h : GoodAll x) : 0 < Df x := h.1.1.1

theorem GoodAll.ax_pos {x : Fin 6 → ℝ} (h : GoodAll x) (i : Fin 3) :
    0 < x (ax i) := by
  fin_cases i
  · exact h.1.1.2
  · exact h.2.1.1.2
  · exact h.2.2.1.2

/-- The semantic f2 of the 829 certificate (`F2AST` of the numeric lane;
`= −(taum + 0.026)` in HOL terms, cf. `lpIneqStatement_099`). -/
noncomputable def f2F (x : Fin 6 → ℝ) : ℝ :=
  Real.pi * (1 + HOL26.const1r) - 0.026
    - (rhoF (x 0) * dihF 0 x + rhoF (x 1) * dihF 1 x + rhoF (x 2) * dihF 2 x)

section RhoDeriv

theorem hasDerivAt_rhoF (t : ℝ) (ht : 0 < t) :
    HasDerivAt rhoF (drhoF t) t := by
  have h1 := Real.hasDerivAt_sqrt (ne_of_gt ht)
  have h2 := (((h1.sub_const 2).const_mul HOL26.const1r).mul_const
    ((25 / 13 : ℝ))).const_add 1
  refine h2.congr_deriv ?_
  simp only [drhoF]
  have hs : (0:ℝ) < Real.sqrt t := Real.sqrt_pos.mpr ht
  field_simp <;> ring

theorem hasDerivAt_drhoF (t : ℝ) (ht : 0 < t) :
    HasDerivAt drhoF (drho2F t) t := by
  have h1 := Real.hasDerivAt_sqrt (ne_of_gt ht)
  have hs : (0:ℝ) < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h2 := ((h1.const_mul 2).inv (by positivity)).const_mul
    (HOL26.const1r * (25 / 13))
  have hfun : drhoF = fun t => (HOL26.const1r * (25 / 13)) * (2 * Real.sqrt t)⁻¹ :=
    rfl
  rw [hfun]
  refine h2.congr_deriv ?_
  simp only [drho2F]
  set s := Real.sqrt t with hsdef
  have hs2 : s ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
  have hs0 : s ≠ 0 := ne_of_gt hs
  field_simp
  rw [← hs2]
  ring

/-- `partial1` of `ρ(x_i)` along a coordinate. -/
theorem partial1_rhoProj (x : Fin 6 → ℝ) (h : GoodAll x) (i : Fin 3) (j : Fin 6) :
    partial1 j (fun y : Fin 6 → ℝ => rhoF (y (ax i))) x
      = if j = ax i then drhoF (x (ax i)) else 0 := by
  have hxi : (0:ℝ) < x (ax i) := h.ax_pos i
  have hC1 : ContDiffAt ℝ 1 (fun y : Fin 6 → ℝ => rhoF (y (ax i))) x := by
    have h1 : ContDiffAt ℝ 1 rhoF (x (ax i)) := by
      have hsq : ContDiffAt ℝ 1 (fun t : ℝ => Real.sqrt t) (x (ax i)) :=
        Real.contDiffAt_sqrt (ne_of_gt hxi)
      have hrw : rhoF = fun t => 1 + HOL26.const1r * (Real.sqrt t - 2) * (25/13) :=
        rfl
      rw [hrw]
      exact contDiffAt_const.add
        ((contDiffAt_const.mul (hsq.sub contDiffAt_const)).mul contDiffAt_const)
    have hproj : ContDiffAt ℝ 1 (fun y : Fin 6 → ℝ => y (ax i)) x := by fun_prop
    exact ContDiffAt.comp (f := fun y : Fin 6 → ℝ => y (ax i)) (g := rhoF) x h1 hproj
  rw [partial1_eq_deriv_update hC1 j]
  by_cases hj : j = ax i
  · have hfun : (fun t : ℝ => rhoF (Function.update x j t (ax i)))
        = fun t => rhoF t := by
      funext t
      rw [hj, Function.update_self]
    rw [hfun, if_pos hj, hj]
    exact (hasDerivAt_rhoF (x (ax i)) hxi).deriv
  · have hfun : (fun t : ℝ => rhoF (Function.update x j t (ax i)))
        = fun _ => rhoF (x (ax i)) := by
      funext t
      rw [Function.update_of_ne (Ne.symm hj)]
    rw [hfun, if_neg hj]
    simp

/-- `partial1` of `ρ'(x_i)` along a coordinate. -/
theorem partial1_drhoProj (x : Fin 6 → ℝ) (h : GoodAll x) (i : Fin 3) (j : Fin 6) :
    partial1 j (fun y : Fin 6 → ℝ => drhoF (y (ax i))) x
      = if j = ax i then drho2F (x (ax i)) else 0 := by
  have hxi : (0:ℝ) < x (ax i) := h.ax_pos i
  have hC1 : ContDiffAt ℝ 1 (fun y : Fin 6 → ℝ => drhoF (y (ax i))) x := by
    have h1 : ContDiffAt ℝ 1 drhoF (x (ax i)) := by
      have hsq : ContDiffAt ℝ 1 (fun t : ℝ => Real.sqrt t) (x (ax i)) :=
        Real.contDiffAt_sqrt (ne_of_gt hxi)
      have hne : (2:ℝ) * Real.sqrt (x (ax i)) ≠ 0 := by
        have := Real.sqrt_pos.mpr hxi
        positivity
      have h2 : ContDiffAt ℝ 1 (fun t : ℝ => (2 * Real.sqrt t)⁻¹) (x (ax i)) := by
        have hd := (contDiffAt_const (c := (1:ℝ))).div (contDiffAt_const.mul hsq) hne
        have h1d : (fun t : ℝ => (2 * Real.sqrt t)⁻¹)
            = fun t => 1 / (2 * Real.sqrt t) := by
          funext t
          rw [one_div]
        rw [h1d]
        exact hd
      exact contDiffAt_const.mul h2
    have hproj : ContDiffAt ℝ 1 (fun y : Fin 6 → ℝ => y (ax i)) x := by fun_prop
    exact ContDiffAt.comp (f := fun y : Fin 6 → ℝ => y (ax i)) (g := drhoF) x h1 hproj
  rw [partial1_eq_deriv_update hC1 j]
  by_cases hj : j = ax i
  · have hfun : (fun t : ℝ => drhoF (Function.update x j t (ax i)))
        = fun t => drhoF t := by
      funext t
      rw [hj, Function.update_self]
    rw [hfun, if_pos hj, hj]
    exact (hasDerivAt_drhoF (x (ax i)) hxi).deriv
  · have hfun : (fun t : ℝ => drhoF (Function.update x j t (ax i)))
        = fun _ => drhoF (x (ax i)) := by
      funext t
      rw [Function.update_of_ne (Ne.symm hj)]
    rw [hfun, if_neg hj]
    simp

end RhoDeriv

#print axioms hasDerivAt_rhoF
#print axioms hasDerivAt_drhoF
#print axioms partial1_rhoProj
#print axioms partial1_drhoProj

section Assembly

variable (x : Fin 6 → ℝ)

theorem differentiableAt_rhoProj (h : GoodAll x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y : Fin 6 → ℝ => rhoF (y (ax i))) x := by
  have hxi : (0:ℝ) < x (ax i) := h.ax_pos i
  exact DifferentiableAt.comp (f := fun y : Fin 6 → ℝ => y (ax i)) (g := rhoF) x
    ((hasDerivAt_rhoF (x (ax i)) hxi).differentiableAt)
    ((differentiable_apply (ax i)).differentiableAt)

theorem differentiableAt_drhoProj (h : GoodAll x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y : Fin 6 → ℝ => drhoF (y (ax i))) x := by
  have hxi : (0:ℝ) < x (ax i) := h.ax_pos i
  have h1 : DifferentiableAt ℝ drhoF (x (ax i)) := by
    have h2 := hasDerivAt_drhoF (x (ax i)) hxi
    exact h2.differentiableAt
  exact DifferentiableAt.comp (f := fun y : Fin 6 → ℝ => y (ax i)) (g := drhoF) x
    h1 ((differentiable_apply (ax i)).differentiableAt)

theorem differentiableAt_dih (h : GoodAll x) (i : Fin 3) :
    DifferentiableAt ℝ (dihF i) x := by
  have hgu : GoodUps i x := by
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  exact ((contDiffAt_dihF i x hgu.1).differentiableAt (by norm_num))

theorem partial1_addL {f g : (Fin 6 → ℝ) → ℝ} {y : Fin 6 → ℝ}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (k : Fin 6) :
    partial1 k (fun z => f z + g z) y = partial1 k f y + partial1 k g y := by
  have h : (fun z => f z + g z) = f + g := rfl
  rw [h, partial1_add' hf hg k]

theorem partial1_neg' {f : (Fin 6 → ℝ) → ℝ} {y : Fin 6 → ℝ}
    (hf : DifferentiableAt ℝ f y) (k : Fin 6) :
    partial1 k (-f) y = -partial1 k f y := by
  rw [partial1, fderiv_neg]
  rfl

theorem partial1_negL {f : (Fin 6 → ℝ) → ℝ} {y : Fin 6 → ℝ}
    (hf : DifferentiableAt ℝ f y) (k : Fin 6) :
    partial1 k (fun z => -f z) y = -partial1 k f y := by
  have h : (fun z => -f z) = -f := rfl
  rw [h, partial1_neg' hf k]

theorem partial1_sub_const' {f : (Fin 6 → ℝ) → ℝ} {y : Fin 6 → ℝ}
    (hf : DifferentiableAt ℝ f y) (c : ℝ) (k : Fin 6) :
    partial1 k (fun z => c - f z) y = -partial1 k f y := by
  have hfun : (fun z => c - f z) = (fun _ => c) + (-f) := by
    funext z
    simp only [Pi.add_apply, Pi.neg_apply]
    ring
  rw [hfun, partial1_add' (differentiableAt_const c) hf.neg k, partial1_neg' hf k]
  simp [partial1]

/-- **L-M4.9, first order.** -/
theorem partial1_f2F (h : GoodAll x) (j : Fin 6) :
    partial1 j f2F x
      = -((rhoF (x (ax 0)) * partial1 j (dihF 0) x
            + (if j = ax 0 then drhoF (x (ax 0)) * dihF 0 x else 0))
          + (rhoF (x (ax 1)) * partial1 j (dihF 1) x
            + (if j = ax 1 then drhoF (x (ax 1)) * dihF 1 x else 0))
          + (rhoF (x (ax 2)) * partial1 j (dihF 2) x
            + (if j = ax 2 then drhoF (x (ax 2)) * dihF 2 x else 0))) := by
  have hf2 : f2F = fun y => (Real.pi * (1 + HOL26.const1r) - 0.026)
      - ((rhoF (y (ax 0)) * dihF 0 y + rhoF (y (ax 1)) * dihF 1 y)
        + rhoF (y (ax 2)) * dihF 2 y) := by
    funext y
    simp only [f2F, ax] <;> ring
  rw [hf2]
  have hd0 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ => rhoF (y (ax 0)) * dihF 0 y) x :=
    differentiableAt_rhoProj x h 0 |>.mul (differentiableAt_dih x h 0)
  have hd1 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ => rhoF (y (ax 1)) * dihF 1 y) x :=
    differentiableAt_rhoProj x h 1 |>.mul (differentiableAt_dih x h 1)
  have hd2 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ => rhoF (y (ax 2)) * dihF 2 y) x :=
    differentiableAt_rhoProj x h 2 |>.mul (differentiableAt_dih x h 2)
  have hS : DifferentiableAt ℝ (fun y : Fin 6 → ℝ =>
      (rhoF (y (ax 0)) * dihF 0 y + rhoF (y (ax 1)) * dihF 1 y)
        + rhoF (y (ax 2)) * dihF 2 y) x := (hd0.add hd1).add hd2
  have hd01 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ =>
      rhoF (y (ax 0)) * dihF 0 y + rhoF (y (ax 1)) * dihF 1 y) x := hd0.add hd1
  rw [partial1_sub_const' hS _ j]
  rw [partial1_addL hd01 hd2 j]
  rw [partial1_addL hd0 hd1 j]
  have hp : ∀ i : Fin 3, partial1 j (fun y : Fin 6 → ℝ => rhoF (y (ax i)) * dihF i y) x
      = rhoF (x (ax i)) * partial1 j (dihF i) x
        + (if j = ax i then drhoF (x (ax i)) else 0) * dihF i x := by
    intro i
    rw [partial1_mul' (differentiableAt_rhoProj x h i)
      ((differentiableAt_dih x h i)) j, partial1_rhoProj x h i j]
    ring
  rw [hp 0, hp 1, hp 2]
  have hz : ∀ i : Fin 3, (if j = ax i then drhoF (x (ax i)) else 0) * dihF i x
      = if j = ax i then drhoF (x (ax i)) * dihF i x else 0 := by
    intro i
    by_cases hj : j = ax i
    · simp [if_pos hj]
    · simp [if_neg hj]
  rw [hz 0, hz 1, hz 2] <;> ring

end Assembly

#print axioms partial1_f2F

section Assembly2

variable (x : Fin 6 → ℝ)

/-- The open set where all three rotations are certified. -/
def goodAllSet : Set (Fin 6 → ℝ) :=
  goodUpsSet 0 ∩ goodUpsSet 1 ∩ goodUpsSet 2

theorem isOpen_goodAllSet : IsOpen goodAllSet :=
  ((isOpen_goodUpsSet 0).inter (isOpen_goodUpsSet 1)).inter (isOpen_goodUpsSet 2)

theorem mem_goodAllSet (h : GoodAll x) : x ∈ goodAllSet :=
  ⟨⟨mem_goodUpsSet h.1, mem_goodUpsSet h.2.1⟩, mem_goodUpsSet h.2.2⟩

theorem goodAll_of_mem {y : Fin 6 → ℝ} (hy : y ∈ goodAllSet) : GoodAll y :=
  ⟨goodUps_of_mem hy.1.1, goodUps_of_mem hy.1.2, goodUps_of_mem hy.2⟩

/-- Per-rotation differentiated group. -/
private theorem group_deriv (h : GoodAll x) (i : Fin 3) (j k : Fin 6) :
    partial1 k (fun y : Fin 6 → ℝ => rhoF (y (ax i)) * partial1 j (dihF i) y
        + (if j = ax i then drhoF (y (ax i)) * dihF i y else 0)) x
      = (if k = ax i then drhoF (x (ax i)) else 0) * partial1 j (dihF i) x
        + rhoF (x (ax i)) * partial2 k j (dihF i) x
        + (if j = ax i then
            (if k = ax i then drho2F (x (ax i)) else 0) * dihF i x
              + drhoF (x (ax i)) * partial1 k (dihF i) x
          else 0) := by
  have hgu : GoodUps i x := by
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have hdρ : DifferentiableAt ℝ (fun y : Fin 6 → ℝ => rhoF (y (ax i))) x :=
    differentiableAt_rhoProj x h i
  have hdρ' : DifferentiableAt ℝ (fun y : Fin 6 → ℝ => drhoF (y (ax i))) x :=
    differentiableAt_drhoProj x h i
  have hd1 : DifferentiableAt ℝ (fun y => partial1 j (dihF i) y) x :=
    differentiableAt_partial1 (contDiffAt_dihF i x hgu.1) j
  have hdd : DifferentiableAt ℝ (dihF i) x :=
    (contDiffAt_dihF i x hgu.1).differentiableAt (by norm_num)
  have hA : DifferentiableAt ℝ (fun y : Fin 6 → ℝ =>
      rhoF (y (ax i)) * partial1 j (dihF i) y) x := hdρ.mul hd1
  have hp2 : partial1 k (fun y => partial1 j (dihF i) y) x
      = partial2 k j (dihF i) x := rfl
  by_cases hj : j = ax i
  · simp only [if_pos hj]
    have hB : DifferentiableAt ℝ (fun y : Fin 6 → ℝ =>
        drhoF (y (ax i)) * dihF i y) x := hdρ'.mul hdd
    rw [partial1_addL hA hB k, partial1_mul' hdρ hd1 k, partial1_rhoProj x h i k,
      partial1_mul' hdρ' hdd k, partial1_drhoProj x h i k, hp2] <;> ring
  · simp only [if_neg hj]
    have hB : DifferentiableAt ℝ (fun _ : Fin 6 → ℝ => (0:ℝ)) x :=
      differentiableAt_const 0
    rw [partial1_addL hA hB k, partial1_mul' hdρ hd1 k, partial1_rhoProj x h i k,
      hp2]
    simp [partial1]

/-- **L-M4.9, second order.** -/
theorem partial2_f2F (h : GoodAll x) (j k : Fin 6) :
    partial2 k j f2F x
      = -((rhoF (x (ax 0)) * partial2 k j (dihF 0) x
            + (if j = ax 0 then drhoF (x (ax 0)) * partial1 k (dihF 0) x else 0)
            + (if k = ax 0 then drhoF (x (ax 0)) * partial1 j (dihF 0) x else 0)
            + (if j = ax 0 then
                (if k = ax 0 then drho2F (x (ax 0)) * dihF 0 x else 0) else 0))
          + (rhoF (x (ax 1)) * partial2 k j (dihF 1) x
            + (if j = ax 1 then drhoF (x (ax 1)) * partial1 k (dihF 1) x else 0)
            + (if k = ax 1 then drhoF (x (ax 1)) * partial1 j (dihF 1) x else 0)
            + (if j = ax 1 then
                (if k = ax 1 then drho2F (x (ax 1)) * dihF 1 x else 0) else 0))
          + (rhoF (x (ax 2)) * partial2 k j (dihF 2) x
            + (if j = ax 2 then drhoF (x (ax 2)) * partial1 k (dihF 2) x else 0)
            + (if k = ax 2 then drhoF (x (ax 2)) * partial1 j (dihF 2) x else 0)
            + (if j = ax 2 then
                (if k = ax 2 then drho2F (x (ax 2)) * dihF 2 x else 0) else 0))) := by
  have hev : (fun y => partial1 j f2F y) =ᶠ[𝓝 x] fun y =>
      -((rhoF (y (ax 0)) * partial1 j (dihF 0) y
          + (if j = ax 0 then drhoF (y (ax 0)) * dihF 0 y else 0))
        + (rhoF (y (ax 1)) * partial1 j (dihF 1) y
          + (if j = ax 1 then drhoF (y (ax 1)) * dihF 1 y else 0))
        + (rhoF (y (ax 2)) * partial1 j (dihF 2) y
          + (if j = ax 2 then drhoF (y (ax 2)) * dihF 2 y else 0))) := by
    filter_upwards [isOpen_goodAllSet.mem_nhds (mem_goodAllSet x h)] with y hy
    exact partial1_f2F y (goodAll_of_mem hy) j
  have hp : partial2 k j f2F x = partial1 k (fun y => partial1 j f2F y) x := rfl
  rw [hp]
  have hcongr : partial1 k (fun y => partial1 j f2F y) x
      = partial1 k (fun y =>
      -((rhoF (y (ax 0)) * partial1 j (dihF 0) y
          + (if j = ax 0 then drhoF (y (ax 0)) * dihF 0 y else 0))
        + (rhoF (y (ax 1)) * partial1 j (dihF 1) y
          + (if j = ax 1 then drhoF (y (ax 1)) * dihF 1 y else 0))
        + (rhoF (y (ax 2)) * partial1 j (dihF 2) y
          + (if j = ax 2 then drhoF (y (ax 2)) * dihF 2 y else 0)))) x :=
    congrArg (fun L : (Fin 6 → ℝ) →L[ℝ] ℝ => L (coord k)) hev.fderiv_eq
  rw [hcongr]
  -- differentiability of the group functions
  have hgu0 : GoodUps 0 x := h.1
  have hgu1 : GoodUps 1 x := h.2.1
  have hgu2 : GoodUps 2 x := h.2.2
  have hG : ∀ i : Fin 3, DifferentiableAt ℝ (fun y : Fin 6 → ℝ =>
      rhoF (y (ax i)) * partial1 j (dihF i) y
        + (if j = ax i then drhoF (y (ax i)) * dihF i y else 0)) x := by
    intro i
    have hgu : GoodUps i x := by
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    have hA : DifferentiableAt ℝ (fun y : Fin 6 → ℝ =>
        rhoF (y (ax i)) * partial1 j (dihF i) y) x :=
      (differentiableAt_rhoProj x h i).mul
        (differentiableAt_partial1 (contDiffAt_dihF i x hgu.1) j)
    by_cases hj : j = ax i
    · simp only [if_pos hj]
      exact hA.add ((differentiableAt_drhoProj x h i).mul
        ((contDiffAt_dihF i x hgu.1).differentiableAt (by norm_num)))
    · simp only [if_neg hj]
      exact hA.add (differentiableAt_const 0)
  have hG0 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ =>
      rhoF (y (ax 0)) * partial1 j (dihF 0) y
        + (if j = ax 0 then drhoF (y (ax 0)) * dihF 0 y else 0)) x := hG 0
  have hG1 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ =>
      rhoF (y (ax 1)) * partial1 j (dihF 1) y
        + (if j = ax 1 then drhoF (y (ax 1)) * dihF 1 y else 0)) x := hG 1
  have hG2 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ =>
      rhoF (y (ax 2)) * partial1 j (dihF 2) y
        + (if j = ax 2 then drhoF (y (ax 2)) * dihF 2 y else 0)) x := hG 2
  have hG01 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ =>
      (rhoF (y (ax 0)) * partial1 j (dihF 0) y
          + (if j = ax 0 then drhoF (y (ax 0)) * dihF 0 y else 0))
        + (rhoF (y (ax 1)) * partial1 j (dihF 1) y
          + (if j = ax 1 then drhoF (y (ax 1)) * dihF 1 y else 0))) x :=
    hG0.add hG1
  have hG012 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ =>
      ((rhoF (y (ax 0)) * partial1 j (dihF 0) y
          + (if j = ax 0 then drhoF (y (ax 0)) * dihF 0 y else 0))
        + (rhoF (y (ax 1)) * partial1 j (dihF 1) y
          + (if j = ax 1 then drhoF (y (ax 1)) * dihF 1 y else 0)))
        + (rhoF (y (ax 2)) * partial1 j (dihF 2) y
          + (if j = ax 2 then drhoF (y (ax 2)) * dihF 2 y else 0))) x :=
    hG01.add hG2
  rw [partial1_negL hG012 k]
  rw [partial1_addL hG01 hG2 k]
  rw [partial1_addL hG0 hG1 k]
  rw [group_deriv x h 0 j k, group_deriv x h 1 j k, group_deriv x h 2 j k]
  -- per-rotation if-massage
  have hm : ∀ i : Fin 3,
      ((if k = ax i then drhoF (x (ax i)) else 0) * partial1 j (dihF i) x
        + rhoF (x (ax i)) * partial2 k j (dihF i) x
        + (if j = ax i then
            (if k = ax i then drho2F (x (ax i)) else 0) * dihF i x
              + drhoF (x (ax i)) * partial1 k (dihF i) x
          else 0))
      = (rhoF (x (ax i)) * partial2 k j (dihF i) x
          + (if j = ax i then drhoF (x (ax i)) * partial1 k (dihF i) x else 0)
          + (if k = ax i then drhoF (x (ax i)) * partial1 j (dihF i) x else 0)
          + (if j = ax i then
              (if k = ax i then drho2F (x (ax i)) * dihF i x else 0) else 0)) := by
    intro i
    by_cases hj : j = ax i <;> by_cases hk : k = ax i
    · simp only [if_pos hj, if_pos hk]
      ring
    · simp only [if_pos hj, if_neg hk]
      ring
    · simp only [if_neg hj, if_pos hk]
      ring
    · simp only [if_neg hj, if_neg hk]
      ring
  rw [hm 0, hm 1, hm 2]

end Assembly2

#print axioms partial2_f2F

section C2

variable (x : Fin 6 → ℝ)

theorem contDiffAt_rhoProj (h : GoodAll x) (i : Fin 3) :
    ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => rhoF (y (ax i))) x := by
  have hxi : (0:ℝ) < x (ax i) := h.ax_pos i
  have h1 : ContDiffAt ℝ 2 rhoF (x (ax i)) := by
    have hsq : ContDiffAt ℝ 2 (fun t : ℝ => Real.sqrt t) (x (ax i)) :=
      Real.contDiffAt_sqrt (ne_of_gt hxi)
    have hrw : rhoF = fun t => 1 + HOL26.const1r * (Real.sqrt t - 2) * (25/13) :=
      rfl
    rw [hrw]
    exact contDiffAt_const.add
      ((contDiffAt_const.mul (hsq.sub contDiffAt_const)).mul contDiffAt_const)
  have hproj : ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => y (ax i)) x := by fun_prop
  exact ContDiffAt.comp (f := fun y : Fin 6 → ℝ => y (ax i)) (g := rhoF) x h1 hproj

/-- `f2` is `C²` on the guard set. -/
theorem contDiffAt_f2F (h : GoodAll x) : ContDiffAt ℝ 2 f2F x := by
  have hgu : ∀ i : Fin 3, GoodUps i x := by
    intro i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have hd : ∀ i : Fin 3, ContDiffAt ℝ 2 (dihF i) x :=
    fun i => contDiffAt_dihF i x (hgu i).1
  have hr : ∀ i : Fin 3, ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => rhoF (y (ax i))) x :=
    fun i => contDiffAt_rhoProj x h i
  have hf2 : f2F = fun y => (Real.pi * (1 + HOL26.const1r) - 0.026)
      - ((rhoF (y (ax 0)) * dihF 0 y + rhoF (y (ax 1)) * dihF 1 y)
        + rhoF (y (ax 2)) * dihF 2 y) := by
    funext y
    simp only [f2F, ax] <;> ring
  rw [hf2]
  exact contDiffAt_const.sub
    ((((hr 0).mul (hd 0)).add ((hr 1).mul (hd 1))).add ((hr 2).mul (hd 2)))

end C2

#print axioms contDiffAt_f2F

end Hess829
end Kepler.Text.TaylorSecond
