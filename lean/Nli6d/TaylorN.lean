/-
Kepler.Text.TaylorSecond.NLI6.TaylorN — lane `nli-6d-lift-w1` (2026-11-29).

The `n`-variable restatements of the landed three-variable Taylor bounds
(`Kepler.Text.TaylorSecond.Taylor3` / `DCTaylor2`), needed by the 6D jet lift
(`Jet6`/`Sem`/`Sound`).  The 3D proofs are already dimension-generic up to the
`Fin 3` in their statements: the only dimension-specific ingredient is
`clm_apply_eq_sum_coord`, restated here as `clm_apply_eq_sum_coordN` with an
explicit `{n : Nat}` (probe P5 of the Step 0 lane).

Everything is proven **from scratch** at `Fin n` (the statements are new
declarations; nothing in `Taylor3.lean` / `DCTaylor2.lean` is touched), under
the **default** `maxHeartbeats` / `maxRecDepth` — no `set_option` anywhere.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Taylor3
import Kepler.Text.TaylorSecond.DCTaylor2
import Kepler.Text.TaylorSecond.Coordinate

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Filter
open scoped Topology

/-- A continuous linear functional on `Fin n → ℝ` is the sum of its coordinate
values: `L h = Σ_i h i * L (coord i)`. -/
theorem clm_apply_eq_sum_coordN {n : Nat} (L : (Fin n → ℝ) →L[ℝ] ℝ) (h : Fin n → ℝ) :
    L h = ∑ i, h i * L (coord i) := by
  have hdecomp : h = ∑ i, h i • coord i := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, coord, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      have hjb : ¬ (j = b) := fun hj => hb hj.symm
      simp only [hjb, if_false, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul]

/-- **One-sided second-order Taylor upper bound in `n` variables.** -/
theorem taylorN_upper {n : Nat} {f : (Fin n → ℝ) → ℝ} {D : Set (Fin n → ℝ)}
    {c : Fin n → ℝ} {w : Fin n → ℝ} {fc : ℝ} {g : Fin n → ℝ}
    {e : Fin n → Fin n → ℝ}
    (hc : c ∈ D)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hC2 : ∀ x ∈ D, ContDiffAt ℝ 2 f x)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ w i)
    (hval : f c ≤ fc)
    (hg : ∀ i, |partial1 i f c| ≤ g i)
    (he : ∀ x ∈ D, ∀ i j, |partial2 j i f x| ≤ e i j) :
    ∀ x ∈ D, f x ≤ fc + ∑ i, w i * g i + (1 / 2) * ∑ i, ∑ j, w i * w j * e i j := by
  intro x hx
  -- the segment and its parametrisation
  set h : Fin n → ℝ := fun i => x i - c i with hh
  set γ : ℝ → (Fin n → ℝ) := fun t i => c i + t * h i with hγ
  set G : ℝ → ℝ := fun t => f (γ t) with hG
  have hhi : ∀ i, h i = x i - c i := fun i => by rw [hh]
  have hγ0 : γ 0 = c := by
    funext i
    simp [hγ]
  have hγ1 : γ 1 = x := by
    funext i
    simp only [hγ, one_mul]
    ring
  have hγγ : γ = fun t => c + t • h := by
    funext t i
    simp [hγ, Pi.add_apply, Pi.smul_apply]
  have hγderiv : ∀ t, HasDerivAt γ h t := by
    intro t
    rw [hγγ]
    have h1 : HasDerivAt (fun t : ℝ => t • h) ((1 : ℝ) • h) t := (hasDerivAt_id t).smul_const h
    exact (h1.const_add c).congr_deriv (by simp)
  -- affine images of points of `D` stay in `D`
  have hγmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ D := fun t ht => hconv x hx t ht
  -- `G` is `C²` on `[0,1]`
  have hG2 : ContDiffOn ℝ 2 G (Set.Icc (0 : ℝ) 1) := by
    have hf2 : ContDiffOn ℝ 2 f D := fun y hy => (hC2 y hy).contDiffWithinAt
    have hγ2 : ContDiffOn ℝ 2 γ (Set.Icc (0 : ℝ) 1) := by
      rw [hγγ]
      exact contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const)
    exact hf2.comp hγ2 hγmem
  -- `deriv G t = Σ_i h_i ∂_i f (γ t)`
  have hG1 : ∀ t, γ t ∈ D → HasDerivAt G (∑ i, h i * partial1 i f (γ t)) t := by
    intro t hmem
    have hfD : DifferentiableAt ℝ f (γ t) := (hC2 (γ t) hmem).differentiableAt (by norm_num)
    have hG' : HasDerivAt G (fderiv ℝ f (γ t) h) t :=
      hfD.hasFDerivAt.comp_hasDerivAt t (hγderiv t)
    have hexp : fderiv ℝ f (γ t) h = ∑ i, h i * partial1 i f (γ t) :=
      clm_apply_eq_sum_coordN (fderiv ℝ f (γ t)) h
    simpa [hexp] using hG'
  -- the one-dimensional Taylor step
  have hG1c : ContDiffOn ℝ 1 G (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num)]
    exact hG2.of_le (by norm_num)
  have hGd : DifferentiableOn ℝ (iteratedDerivWithin 1 G (Set.uIcc (0 : ℝ) 1))
      (Set.uIoo (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have h := hG2.differentiableOn_iteratedDerivWithin (m := 1)
      (by norm_num) (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
    exact h.mono Set.Ioo_subset_Icc_self
  obtain ⟨ξ, hξ, hLag⟩ :=
    taylor_mean_remainder_lagrange (f := G) (x := 1) (x₀ := 0) (n := 1)
      (by norm_num) hG1c hGd
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hLag
  have hξmem : ξ ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hξ
    exact hξ
  -- the derivative within the closed segment at the left endpoint is the
  -- two-sided derivative
  have hset : Set.Icc (0 : ℝ) 1 =ᶠ[𝓝[{(0 : ℝ)}ᶜ] 0] Set.Ici 0 := by
    have hmem : Set.Iio (1 : ℝ) ∈ 𝓝 (0 : ℝ) := isOpen_Iio.mem_nhds (by norm_num)
    have hmem' : Set.Iio (1 : ℝ) ∈ 𝓝[{(0 : ℝ)}ᶜ] (0 : ℝ) := nhdsWithin_le_nhds hmem
    filter_upwards [hmem'] with y hy
    have hiff : y ∈ Set.Icc (0:ℝ) 1 ↔ y ∈ Set.Ici (0:ℝ) :=
      ⟨fun h => h.1, fun h => ⟨h, le_of_lt (Set.mem_Iio.mp hy)⟩⟩
    first | exact hiff | exact propext hiff
  have hd0 : deriv G 0 = ∑ i, h i * partial1 i f c := by
    have h := (hG1 0 (by rw [hγ0]; exact hc)).deriv
    rw [hγ0] at h
    exact h
  have hdw : derivWithin G (Set.Icc (0 : ℝ) 1) 0 = deriv G 0 := by
    rw [derivWithin_congr_set' 0 hset]
    have h := ((hG1 0 (by rw [hγ0]; exact hc)).hasDerivWithinAt).derivWithin
      (uniqueDiffWithinAt_Ici 0)
    rw [hγ0] at h
    exact h.trans hd0.symm
  have htw : taylorWithinEval G 1 (Set.Icc (0 : ℝ) 1) 0 1 = G 0 + deriv G 0 := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    have h1 : iteratedDerivWithin (0 + 1) G (Set.Icc (0 : ℝ) 1) 0 = deriv G 0 := by
      rw [iteratedDerivWithin_one, hdw]
    rw [h1]
    norm_num
  -- the second derivative at the interior point `ξ` is that of `G`
  have hξcont : ∀ᶠ t in 𝓝 ξ, ContDiffAt ℝ 2 G t := by
    filter_upwards [isOpen_Ioo.mem_nhds hξmem] with t ht
    exact (hC2 (γ t) (hγmem t (Set.Ioo_subset_Icc_self ht))).comp t (by
      rw [hγγ]
      fun_prop)
  have hsec : iteratedDerivWithin 2 G (Set.Icc (0 : ℝ) 1) ξ = deriv (deriv G) ξ := by
    have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
    rw [iteratedDerivWithin_eq_iteratedDeriv hs
      ((hξcont.self_of_nhds))
      (Set.Ioo_subset_Icc_self hξmem)]
    rw [iteratedDeriv_eq_iterate]
    rfl
  -- assemble `G 1 = G 0 + deriv G 0 + deriv (deriv G) ξ / 2`
  have hTaylor : G 1 = G 0 + deriv G 0 + deriv (deriv G) ξ / 2 := by
    rw [htw, hsec] at hLag
    norm_num at hLag
    linarith
  -- the second derivative of `G` as the quadratic form of the coordinate Hessian
  have hd2 : deriv (deriv G) ξ = ∑ i, ∑ j, h i * h j * partial2 j i f (γ ξ) := by
    have hev : deriv G =ᶠ[𝓝 ξ] fun t => ∑ i, h i * partial1 i f (γ t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hξmem] with t ht
      exact (hG1 t (hγmem t (Set.Ioo_subset_Icc_self ht))).deriv
    rw [hev.deriv_eq]
    have hmem : γ ξ ∈ D := hγmem ξ (Set.Ioo_subset_Icc_self hξmem)
    have hstep : ∀ i, HasDerivAt (fun t => h i * partial1 i f (γ t))
        (h i * ∑ j, h j * partial2 j i f (γ ξ)) ξ := by
      intro i
      have hfD : DifferentiableAt ℝ (fun y => partial1 i f y) (γ ξ) :=
        differentiableAt_partial1 (hC2 (γ ξ) hmem) i
      have hd : HasDerivAt (fun t => partial1 i f (γ t))
          (fderiv ℝ (fun y => partial1 i f y) (γ ξ) h) ξ :=
        hfD.hasFDerivAt.comp_hasDerivAt ξ (hγderiv ξ)
      have hexp : fderiv ℝ (fun y => partial1 i f y) (γ ξ) h
          = ∑ j, h j * partial2 j i f (γ ξ) :=
        clm_apply_eq_sum_coordN (fderiv ℝ (fun y => partial1 i f y) (γ ξ)) h
      rw [hexp] at hd
      exact hd.const_mul (h i)
    have hfun : (fun t => ∑ i, h i * partial1 i f (γ t))
        = ∑ i, (fun t => h i * partial1 i f (γ t)) := by
      funext t
      simp [Finset.sum_apply]
    have hsum : HasDerivAt (∑ i, (fun t => h i * partial1 i f (γ t)))
        (∑ i, h i * ∑ j, h j * partial2 j i f (γ ξ)) ξ :=
      HasDerivAt.sum (u := Finset.univ) (fun i _ => hstep i)
    rw [hfun, hsum.deriv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hG0val : G 0 = f c := by simp only [hG, hγ0]
  have hG1val : G 1 = f x := by simp only [hG, hγ1]
  -- final arithmetic
  have hlin : ∑ i, h i * partial1 i f c ≤ ∑ i, w i * g i := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : h i * partial1 i f c ≤ |h i * partial1 i f c| := le_abs_self _
    have h2 : |h i * partial1 i f c| = |h i| * |partial1 i f c| := abs_mul _ _
    have h3 : |h i| ≤ w i := by rw [hhi i]; exact hw x hx i
    have h4 : |partial1 i f c| ≤ g i := hg i
    have hw0 : 0 ≤ w i := le_trans (abs_nonneg _) h3
    calc h i * partial1 i f c ≤ |h i| * |partial1 i f c| := by rw [← h2]; exact h1
      _ ≤ w i * g i := mul_le_mul h3 h4 (abs_nonneg _) hw0
  have hquad : ∑ i, ∑ j, h i * h j * partial2 j i f (γ ξ)
      ≤ ∑ i, ∑ j, w i * w j * e i j := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h1 : h i * h j * partial2 j i f (γ ξ) ≤ |h i * h j * partial2 j i f (γ ξ)| :=
      le_abs_self _
    have h2 : |h i * h j * partial2 j i f (γ ξ)|
        = |h i| * |h j| * |partial2 j i f (γ ξ)| := by
      rw [abs_mul, abs_mul]
    have h3 : |h i| ≤ w i := by rw [hhi i]; exact hw x hx i
    have h4 : |h j| ≤ w j := by rw [hhi j]; exact hw x hx j
    have h5 : |partial2 j i f (γ ξ)| ≤ e i j :=
      he (γ ξ) (hγmem ξ (Set.Ioo_subset_Icc_self hξmem)) i j
    have hw0 : 0 ≤ w i := le_trans (abs_nonneg _) h3
    have hw0' : 0 ≤ w j := le_trans (abs_nonneg _) h4
    calc h i * h j * partial2 j i f (γ ξ)
        ≤ |h i| * |h j| * |partial2 j i f (γ ξ)| := by rw [← h2]; exact h1
      _ ≤ w i * w j * e i j := by
        exact mul_le_mul (mul_le_mul h3 h4 (abs_nonneg _) hw0) h5 (abs_nonneg _)
          (mul_nonneg hw0 hw0')
  calc f x = G 1 := hG1val.symm
    _ = f c + (∑ i, h i * partial1 i f c)
          + (1 / 2) * ∑ i, ∑ j, h i * h j * partial2 j i f (γ ξ) := by
        rw [hTaylor, hG0val, hd0, hd2]
        ring
    _ ≤ fc + ∑ i, w i * g i + (1 / 2) * ∑ i, ∑ j, w i * w j * e i j := by
        nlinarith [hval, hlin, hquad]

/-- Coordinate partials commute with negation (`n`-variable form). -/
theorem partial1N_neg {n : Nat} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partial1 i (fun y => -f y) x = -partial1 i f x := by
  unfold partial1
  rw [fderiv_fun_neg]
  rfl

/-- Mixed coordinate second partials commute with negation (`n`-variable form). -/
theorem partial2N_neg {n : Nat} (j i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partial2 j i (fun y => -f y) x = -partial2 j i f x := by
  unfold partial2
  have hfun : (fun y => partial1 i (fun y' => -f y') y) = fun y => -partial1 i f y := by
    funext y
    exact partial1N_neg i f y
  rw [hfun, fderiv_fun_neg]
  rfl

/-- **One-sided second-order Taylor lower bound** (`n`-variable form). -/
theorem taylorN_lower {n : Nat} {f : (Fin n → ℝ) → ℝ} {D : Set (Fin n → ℝ)}
    {c : Fin n → ℝ} {w : Fin n → ℝ} {fc : ℝ} {g : Fin n → ℝ}
    {e : Fin n → Fin n → ℝ}
    (hc : c ∈ D)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hC2 : ∀ x ∈ D, ContDiffAt ℝ 2 f x)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ w i)
    (hval : fc ≤ f c)
    (hg : ∀ i, |partial1 i f c| ≤ g i)
    (he : ∀ x ∈ D, ∀ i j, |partial2 j i f x| ≤ e i j) :
    ∀ x ∈ D, fc - (∑ i, w i * g i + (1 / 2) * ∑ i, ∑ j, w i * w j * e i j) ≤ f x := by
  have hC2' : ∀ x ∈ D, ContDiffAt ℝ 2 (fun y => -f y) x := fun x hx => (hC2 x hx).neg
  have hg' : ∀ i, |partial1 i (fun y => -f y) c| ≤ g i := by
    intro i
    rw [partial1N_neg, abs_neg]
    exact hg i
  have he' : ∀ x ∈ D, ∀ i j, |partial2 j i (fun y => -f y) x| ≤ e i j := by
    intro x hx i j
    rw [partial2N_neg, abs_neg]
    exact he x hx i j
  have h := taylorN_upper (f := fun y => -f y) (D := D) (c := c) (w := w)
    (fc := -fc) (g := g) (e := e) hc hconv hC2' hw (by linarith) hg' he'
  intro x hx
  have := h x hx
  linarith

/-- **One-sided first-order Taylor upper bound in `n` variables.** -/
theorem taylor2N_upper {n : Nat} {f : (Fin n → ℝ) → ℝ} {D : Set (Fin n → ℝ)}
    {c : Fin n → ℝ} {w : Fin n → ℝ} {fc : ℝ} {g : Fin n → ℝ}
    (hc : c ∈ D)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hC1 : ∀ x ∈ D, ContDiffAt ℝ 1 f x)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ w i)
    (hval : f c ≤ fc)
    (hg : ∀ x ∈ D, ∀ i, |partial1 i f x| ≤ g i) :
    ∀ x ∈ D, f x ≤ fc + ∑ i, w i * g i := by
  intro x hx
  -- the segment and its parametrisation
  set h : Fin n → ℝ := fun i => x i - c i with hh
  set γ : ℝ → (Fin n → ℝ) := fun t i => c i + t * h i with hγ
  set G : ℝ → ℝ := fun t => f (γ t) with hG
  have hhi : ∀ i, h i = x i - c i := fun i => by rw [hh]
  have hγ0 : γ 0 = c := by
    funext i
    simp [hγ]
  have hγ1 : γ 1 = x := by
    funext i
    simp only [hγ, one_mul]
    ring
  have hγγ : γ = fun t => c + t • h := by
    funext t i
    simp [hγ, Pi.add_apply, Pi.smul_apply]
  have hγderiv : ∀ t, HasDerivAt γ h t := by
    intro t
    rw [hγγ]
    have h1 : HasDerivAt (fun t : ℝ => t • h) ((1 : ℝ) • h) t := (hasDerivAt_id t).smul_const h
    exact (h1.const_add c).congr_deriv (by simp)
  have hγmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ D := fun t ht => hconv x hx t ht
  -- `deriv G t = Σ_i h_i ∂_i f (γ t)`
  have hG1 : ∀ t, γ t ∈ D → HasDerivAt G (∑ i, h i * partial1 i f (γ t)) t := by
    intro t hmem
    have hfD : DifferentiableAt ℝ f (γ t) :=
      (hC1 (γ t) hmem).differentiableAt (n := (1 : ℕ∞)) one_ne_zero
    have hG' : HasDerivAt G (fderiv ℝ f (γ t) h) t :=
      hfD.hasFDerivAt.comp_hasDerivAt t (hγderiv t)
    have hexp : fderiv ℝ f (γ t) h = ∑ i, h i * partial1 i f (γ t) :=
      clm_apply_eq_sum_coordN (fderiv ℝ f (γ t)) h
    simpa [hexp] using hG'
  -- continuity on the closed segment
  have hfcont : ContinuousOn f D :=
    fun y hy => (hC1 y hy).continuousAt.continuousWithinAt
  have hγcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
    rw [hγγ]
    exact continuousOn_const.add (continuousOn_id.smul continuousOn_const)
  have hGcont : ContinuousOn G (Set.Icc (0 : ℝ) 1) := hfcont.comp hγcont hγmem
  -- the one-dimensional step: Lagrange's mean value theorem
  obtain ⟨t₀, ht₀, hslope⟩ :=
    exists_hasDerivAt_eq_slope (a := (0 : ℝ)) (b := 1) G
      (fun t => ∑ i, h i * partial1 i f (γ t)) (by norm_num) hGcont
      (fun t ht => hG1 t (hγmem t (Set.Ioo_subset_Icc_self ht)))
  rw [sub_zero, div_one] at hslope
  have hG0val : G 0 = f c := by simp only [hG, hγ0]
  have hG1val : G 1 = f x := by simp only [hG, hγ1]
  have ht₀D : γ t₀ ∈ D := hγmem t₀ (Set.Ioo_subset_Icc_self ht₀)
  have hMVT : f x - f c = ∑ i, h i * partial1 i f (γ t₀) := by
    rw [← hG1val, ← hG0val]
    exact hslope.symm
  -- the linear bound
  have hlin : ∑ i, h i * partial1 i f (γ t₀) ≤ ∑ i, w i * g i := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : h i * partial1 i f (γ t₀) ≤ |h i * partial1 i f (γ t₀)| := le_abs_self _
    have h2 : |h i * partial1 i f (γ t₀)| = |h i| * |partial1 i f (γ t₀)| := abs_mul _ _
    have h3 : |h i| ≤ w i := by rw [hhi i]; exact hw x hx i
    have h4 : |partial1 i f (γ t₀)| ≤ g i := hg (γ t₀) ht₀D i
    have hw0 : 0 ≤ w i := le_trans (abs_nonneg _) h3
    calc h i * partial1 i f (γ t₀) ≤ |h i| * |partial1 i f (γ t₀)| := by rw [← h2]; exact h1
      _ ≤ w i * g i := mul_le_mul h3 h4 (abs_nonneg _) hw0
  linarith

/-- **One-sided first-order Taylor lower bound** (`n`-variable form). -/
theorem taylor2N_lower {n : Nat} {f : (Fin n → ℝ) → ℝ} {D : Set (Fin n → ℝ)}
    {c : Fin n → ℝ} {w : Fin n → ℝ} {fc : ℝ} {g : Fin n → ℝ}
    (hc : c ∈ D)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hC1 : ∀ x ∈ D, ContDiffAt ℝ 1 f x)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ w i)
    (hval : fc ≤ f c)
    (hg : ∀ x ∈ D, ∀ i, |partial1 i f x| ≤ g i) :
    ∀ x ∈ D, fc - ∑ i, w i * g i ≤ f x := by
  have hC1' : ∀ x ∈ D, ContDiffAt ℝ 1 (fun y => -f y) x := fun x hx => (hC1 x hx).neg
  have hg' : ∀ x ∈ D, ∀ i, |partial1 i (fun y => -f y) x| ≤ g i := by
    intro x hx i
    rw [partial1N_neg, abs_neg]
    exact hg x hx i
  have h := taylor2N_upper (f := fun y => -f y) (D := D) (c := c) (w := w)
    (fc := -fc) (g := g) hc hconv hC1' hw (by linarith) hg'
  intro x hx
  have := h x hx
  linarith

#print axioms clm_apply_eq_sum_coordN
#print axioms taylorN_upper
#print axioms taylorN_lower
#print axioms taylor2N_upper
#print axioms taylor2N_lower

/-! ## Coordinate projections (generic forms of `partial1_coord`/`partial2_coord`) -/

/-- Coordinate partial of a projection. -/
theorem partial1_coordN {n : Nat} (i j : Fin n) (x : Fin n → ℝ) :
    partial1 j (fun y : Fin n → ℝ => y i) x = if j = i then 1 else 0 := by
  have hC2 : ContDiffAt ℝ 1 (fun y : Fin n → ℝ => y i) x := by fun_prop
  rw [partial1_eq_deriv_update hC2 j]
  by_cases h : j = i
  · have hfun : (fun t : ℝ => (Function.update x j t) i) = fun t => t := by
      funext t
      rw [Function.update_apply, if_pos h.symm]
    rw [hfun, if_pos h]
    simp
  · have hfun : (fun t : ℝ => (Function.update x j t) i) = fun _ => x i := by
      funext t
      rw [Function.update_of_ne (Ne.symm h)]
    rw [hfun, if_neg h]
    simp

/-- Mixed second partial of a projection vanishes. -/
theorem partial2_coordN {n : Nat} (i j k : Fin n) (x : Fin n → ℝ) :
    partial2 j k (fun y : Fin n → ℝ => y i) x = 0 := by
  have hC2 : ContDiffAt ℝ 2 (fun y : Fin n → ℝ => y i) x := by fun_prop
  rw [partial2_eq_deriv_update hC2 j k]
  have hconst : (fun t : ℝ => partial1 k (fun y : Fin n → ℝ => y i) (Function.update x j t))
      = fun _ => (if k = i then (1 : ℝ) else 0) := by
    funext t
    exact partial1_coordN i k (Function.update x j t)
  rw [hconst]
  simp

#print axioms partial1_coordN
#print axioms partial2_coordN

end NLI6
end Kepler.Text.TaylorSecond
