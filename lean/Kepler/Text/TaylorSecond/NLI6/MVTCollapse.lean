/-
Kepler.Text.TaylorSecond.NLI6.MVTCollapse — lane `mvt-collapse-kit-w1` (2026-12-01).

**Derivative sign ⇒ box-dimension collapse** — the Lean-side soundness rule for
HOL's `allow_derivatives` termination (`reference/flyspeck/informal_code/
port_interval/recurse.hl:189` `has_monotone`; `m_verifier_main.hl:62`
`allow_derivatives = true` default; `:561` `mono_depth`).  Our `Jet.g` / `dPB`
channels already carry the gradient box enclosure (`eval_m_taylor_partial_bound`);
this module is the missing *soundness* bridge plus the certificate node, all
purely additive (no landed declaration is touched, no existing checker is
edited).

Sign convention (the one the emitter must use).  The NLI pass terminal is
positivity, so collapse pushes the **minimum**:

* `side = lo`: the minimum sits on the lower face; valid when the box
  derivative is nonnegative, `0 ≤ (dPB w X i).lo`;
* `side = hi`: the minimum sits on the upper face; valid when the box
  derivative is strictly negative, `(dPB w X i).hi < 0`.

(HOL's `has_monotone` picks the *maximum* face for its counterexample search;
the monotonicity theorem is the same one, only the face we keep differs.)

Contents:

* `CollapseSide` / `CollapseNode` / `checkCollapse` — the data check;
* `PBqN_lo_nonneg_of_check` / `PBqN_hi_neg_of_check` — data → semantic;
* `exists_slope_segment` — 1-D MVT along a segment (Mathlib
  `exists_hasDerivAt_eq_slope`), slope written in `partial1`;
* `mono_along_of_PBq_nonneg` / `mono_along_of_PBq_nonpos` — monotone along one
  axis on the box;
* `box_seg_mem` / `box_update_mem` — the box is closed under segments and under
  moving one coordinate inside its interval;
* `collapse_lo_box` / `collapse_hi_box` — the face dominates (resp. is
  dominated by) every box point;
* `pos_of_collapse_lo_box` / `pos_of_collapse_hi_box` — positivity on one face
  implies positivity on the whole box (the terminal a collapse node feeds);
* `pos_of_collapse_check_lo` / `pos_of_collapse_check_hi` — the same with the
  data check supplied as a `checkCollapse = true` hypothesis (the Batch 2
  wrapper interface).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.Sem

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero toQ_le toQ_lt toQ_dZero)

set_option autoImplicit false

/-! ## The certificate node and its data check -/

/-- Which face of the box the minimum is pushed to. -/
inductive CollapseSide where
  | lo
  | hi
  deriving DecidableEq, Repr

/-- One collapse directive: the axis `i` and the face `side`. -/
structure CollapseNode (n : Nat) where
  i : Fin n
  side : CollapseSide
  deriving DecidableEq, Repr

/-- Data check for one collapse directive against the jet `X` of the box with
widths `w` (the same `w` that feeds `dPB`):
* `lo`: `0 ≤ (dPB w X i).lo` — the whole derivative enclosure is nonnegative;
* `hi`: `(dPB w X i).hi < 0` — the whole derivative enclosure is negative. -/
def checkCollapse {n : Nat} (w : Fin n → QR) (X : Jet n) (nd : CollapseNode n) : Bool :=
  match nd.side with
  | CollapseSide.lo => dZero.le (dPB w X nd.i).lo
  | CollapseSide.hi => (dPB w X nd.i).hi.lt dZero

/-! ## Data → semantic bridges for the derivative enclosure -/

/-- A passing `lo` check gives a nonnegative lower end of the semantic partial
box `PBqN` (`eval_m_taylor_partial_bound`). -/
theorem PBqN_lo_nonneg_of_check {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ}
    {wQ : Fin n → ℚ} {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f}
    {X : Jet n} {w : Fin n → QR} (ha : JetEqN J X) (hW : ∀ i, (w i).toQ = wQ i)
    {i : Fin n} (h : checkCollapse w X ⟨i, CollapseSide.lo⟩ = true) :
    0 ≤ (PBqN J i).lo := by
  have h' : dZero.le (dPB w X i).lo = true := h
  have hle : dZero.toQ ≤ ((dPB w X i).lo).toQ := (toQ_le _ _).mp h'
  rw [toQ_dZero] at hle
  have hPB := PBq_eqN (J := J) ha hW i
  have hlo : (PBqN J i).lo = ((dPB w X i).lo).toQ := by
    rw [hPB]; rfl
  linarith

/-- A passing `hi` check gives a strictly negative upper end of `PBqN`. -/
theorem PBqN_hi_neg_of_check {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ}
    {wQ : Fin n → ℚ} {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f}
    {X : Jet n} {w : Fin n → QR} (ha : JetEqN J X) (hW : ∀ i, (w i).toQ = wQ i)
    {i : Fin n} (h : checkCollapse w X ⟨i, CollapseSide.hi⟩ = true) :
    (PBqN J i).hi < 0 := by
  have h' : (dPB w X i).hi.lt dZero = true := h
  have hlt : ((dPB w X i).hi).toQ < dZero.toQ := (toQ_lt _ _).mp h'
  rw [toQ_dZero] at hlt
  have hPB := PBq_eqN (J := J) ha hW i
  have hhi : (PBqN J i).hi = ((dPB w X i).hi).toQ := by
    rw [hPB]; rfl
  linarith

/-! ## The one-dimensional mean value theorem along a segment -/

/-- **MVT along the segment `x → y`.**  The slope is the directional derivative
written in the kit's `partial1` coordinates (same expansion as
`taylor2N_upper`; this lemma keeps only the exact identity). -/
theorem exists_slope_segment {n : Nat} {f : (Fin n → ℝ) → ℝ} {D : Set (Fin n → ℝ)}
    {x y : Fin n → ℝ}
    (hdiff : ∀ z ∈ D, ContDiffAt ℝ 1 f z)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun k => x k + t * (y k - x k)) ∈ D) :
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
      f y - f x = ∑ k, (y k - x k) * partial1 k f (fun k => x k + t₀ * (y k - x k)) := by
  set h : Fin n → ℝ := fun k => y k - x k with hh
  set γ : ℝ → (Fin n → ℝ) := fun t k => x k + t * h k with hγ
  set G : ℝ → ℝ := fun t => f (γ t) with hG
  have hγ0 : γ 0 = x := by
    funext k
    simp only [hγ, h, zero_mul, add_zero]
  have hγ1 : γ 1 = y := by
    funext k
    simp only [hγ, h, one_mul]
    ring
  have hγγ : γ = fun t => x + t • h := by
    funext t k
    simp only [hγ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hγderiv : ∀ t, HasDerivAt γ h t := by
    intro t
    rw [hγγ]
    have h1 : HasDerivAt (fun t : ℝ => t • h) ((1 : ℝ) • h) t := (hasDerivAt_id t).smul_const h
    exact (h1.const_add x).congr_deriv (by simp)
  have hfcont : ContinuousOn f D :=
    fun z hz => (hdiff z hz).continuousAt.continuousWithinAt
  have hγcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
    rw [hγγ]
    exact continuousOn_const.add (continuousOn_id.smul continuousOn_const)
  have hGcont : ContinuousOn G (Set.Icc (0 : ℝ) 1) :=
    hfcont.comp hγcont (fun t ht => hseg t ht)
  have hG1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt G (∑ k, (y k - x k) * partial1 k f (γ t)) t := by
    intro t ht
    have hmem : γ t ∈ D := hseg t (Set.Ioo_subset_Icc_self ht)
    have hfD : DifferentiableAt ℝ f (γ t) :=
      (hdiff (γ t) hmem).differentiableAt (n := (1 : ℕ∞)) one_ne_zero
    have hG' : HasDerivAt G (fderiv ℝ f (γ t) h) t :=
      hfD.hasFDerivAt.comp_hasDerivAt t (hγderiv t)
    have hexp : fderiv ℝ f (γ t) h = ∑ k, h k * partial1 k f (γ t) :=
      clm_apply_eq_sum_coordN (fderiv ℝ f (γ t)) h
    rw [hexp] at hG'
    simpa only [hh] using hG'
  obtain ⟨t₀, ht₀, hslope⟩ :=
    exists_hasDerivAt_eq_slope (a := (0 : ℝ)) (b := 1) G
      (fun t => ∑ k, (y k - x k) * partial1 k f (γ t)) (by norm_num) hGcont hG1
  refine ⟨t₀, ht₀, ?_⟩
  rw [sub_zero, div_one] at hslope
  have hG0val : G 0 = f x := by simp only [hG, hγ0]
  have hG1val : G 1 = f y := by simp only [hG, hγ1]
  rw [← hG1val, ← hG0val]
  simpa only [hγ, hh] using hslope.symm

/-- **Nondecreasing along axis `i`** from a nonnegative derivative enclosure:
`f x ≤ f y` whenever the two box points agree off `i` and `x i ≤ y i`. -/
theorem mono_along_of_PBq_nonneg {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ}
    {wQ : Fin n → ℚ} {f : (Fin n → ℝ) → ℝ} (J : HOL2JetN D c wQ f)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hseg : ∀ x ∈ D, ∀ y ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (fun k => x k + t * (y k - x k)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    {i : Fin n} (hPB : 0 ≤ (PBqN J i).lo)
    {x y : Fin n → ℝ} (hx : x ∈ D) (hy : y ∈ D)
    (heq : ∀ k, k ≠ i → x k = y k) (hle : x i ≤ y i) :
    f x ≤ f y := by
  have hdiff : ∀ z ∈ D, ContDiffAt ℝ 1 f z :=
    fun z hz => (J.diff2c z hz).of_le (by norm_num)
  obtain ⟨t₀, ht₀, hslope⟩ :=
    exists_slope_segment (D := D) (f := f) hdiff (fun t ht => hseg x hx y hy t ht)
  have hz : (fun k => x k + t₀ * (y k - x k)) ∈ D :=
    hseg x hx y hy t₀ (Set.Ioo_subset_Icc_self ht₀)
  have hPB' : (0 : ℝ) ≤ ((PBqN J i).lo : ℝ) := by exact_mod_cast hPB
  have hderiv : 0 ≤ partial1 i f (fun k => x k + t₀ * (y k - x k)) :=
    le_trans hPB' (mem_PBQN J hconv hw hz i).1
  have hsum : (∑ k, (y k - x k) * partial1 k f (fun k => x k + t₀ * (y k - x k)))
      = (y i - x i) * partial1 i f (fun k => x k + t₀ * (y k - x k)) := by
    refine Finset.sum_eq_single i (fun k _ hk => ?_) (fun hi => ?_)
    · have h0 : y k - x k = 0 := by rw [heq k hk]; ring
      rw [h0, zero_mul]
    · exact absurd (Finset.mem_univ i) hi
  rw [hsum] at hslope
  have hnonneg : 0 ≤ (y i - x i) * partial1 i f (fun k => x k + t₀ * (y k - x k)) :=
    mul_nonneg (by linarith) hderiv
  linarith

/-- **Nonincreasing along axis `i`** from a nonpositive derivative enclosure:
`f y ≤ f x` whenever the two box points agree off `i` and `x i ≤ y i`. -/
theorem mono_along_of_PBq_nonpos {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ}
    {wQ : Fin n → ℚ} {f : (Fin n → ℝ) → ℝ} (J : HOL2JetN D c wQ f)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hseg : ∀ x ∈ D, ∀ y ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (fun k => x k + t * (y k - x k)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    {i : Fin n} (hPB : (PBqN J i).hi ≤ 0)
    {x y : Fin n → ℝ} (hx : x ∈ D) (hy : y ∈ D)
    (heq : ∀ k, k ≠ i → x k = y k) (hle : x i ≤ y i) :
    f y ≤ f x := by
  have hdiff : ∀ z ∈ D, ContDiffAt ℝ 1 f z :=
    fun z hz => (J.diff2c z hz).of_le (by norm_num)
  obtain ⟨t₀, ht₀, hslope⟩ :=
    exists_slope_segment (D := D) (f := f) hdiff (fun t ht => hseg x hx y hy t ht)
  have hz : (fun k => x k + t₀ * (y k - x k)) ∈ D :=
    hseg x hx y hy t₀ (Set.Ioo_subset_Icc_self ht₀)
  have hPB' : ((PBqN J i).hi : ℝ) ≤ 0 := by exact_mod_cast hPB
  have hderiv : partial1 i f (fun k => x k + t₀ * (y k - x k)) ≤ 0 :=
    le_trans (mem_PBQN J hconv hw hz i).2 hPB'
  have hsum : (∑ k, (y k - x k) * partial1 k f (fun k => x k + t₀ * (y k - x k)))
      = (y i - x i) * partial1 i f (fun k => x k + t₀ * (y k - x k)) := by
    refine Finset.sum_eq_single i (fun k _ hk => ?_) (fun hi => ?_)
    · have h0 : y k - x k = 0 := by rw [heq k hk]; ring
      rw [h0, zero_mul]
    · exact absurd (Finset.mem_univ i) hi
  rw [hsum] at hslope
  have hnonpos : (y i - x i) * partial1 i f (fun k => x k + t₀ * (y k - x k)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hderiv
  linarith

/-! ## The coordinate box is closed under segments -/

/-- A segment between two box points stays in the box. -/
theorem box_seg_mem {n : Nat} {lo hi : Fin n → ℝ} {x y : Fin n → ℝ}
    (hx : x ∈ Box lo hi) (hy : y ∈ Box lo hi) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (fun k => x k + t * (y k - x k)) ∈ Box lo hi := by
  intro k
  obtain ⟨hxlo, hxhi⟩ := hx k
  obtain ⟨hylo, hyhi⟩ := hy k
  obtain ⟨ht0, ht1⟩ := ht
  have hkey : x k + t * (y k - x k) = (1 - t) * x k + t * y k := by ring
  change x k + t * (y k - x k) ∈ Set.Icc (lo k) (hi k)
  rw [hkey]
  constructor
  · have h3 : 0 ≤ (1 - t) * (x k - lo k) := mul_nonneg (by linarith) (by linarith)
    have h4 : 0 ≤ t * (y k - lo k) := mul_nonneg ht0 (by linarith)
    nlinarith
  · have h3 : 0 ≤ (1 - t) * (hi k - x k) := mul_nonneg (by linarith) (by linarith)
    have h4 : 0 ≤ t * (hi k - y k) := mul_nonneg ht0 (by linarith)
    nlinarith

/-- Moving one coordinate inside its interval keeps a box point in the box. -/
theorem box_update_mem {n : Nat} {lo hi : Fin n → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ Box lo hi) {i : Fin n} {v : ℝ} (hlo : lo i ≤ v) (hhi : v ≤ hi i) :
    Function.update x i v ∈ Box lo hi := by
  intro k
  rw [Function.update_apply]
  by_cases hk : k = i
  · subst hk
    rw [if_pos rfl]
    exact ⟨hlo, hhi⟩
  · rw [if_neg hk]
    exact hx k

/-! ## Face domination -/

/-- **Lower-face domination**: a nonnegative derivative on the box makes the
lower face the minimum face, `f (x with i := lo i) ≤ f x`. -/
theorem collapse_lo_box {n : Nat} {lo hi : Fin n → ℝ} {c : Fin n → ℝ}
    {wQ : Fin n → ℚ} {f : (Fin n → ℝ) → ℝ} (J : HOL2JetN (Box lo hi) c wQ f)
    (hw : ∀ x ∈ Box lo hi, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    {i : Fin n} (hPB : 0 ≤ (PBqN J i).lo)
    {x : Fin n → ℝ} (hx : x ∈ Box lo hi) :
    f (Function.update x i (lo i)) ≤ f x := by
  have hx' : Function.update x i (lo i) ∈ Box lo hi :=
    box_update_mem hx le_rfl (le_trans (hx i).1 (hx i).2)
  refine mono_along_of_PBq_nonneg J (fun y hy t ht => box_seg_mem J.hc hy ht)
    (fun y hy z hz t ht => box_seg_mem hy hz ht) hw hPB hx' hx ?_ ?_
  · intro k hk
    rw [Function.update_apply, if_neg hk]
  · rw [Function.update_apply, if_pos rfl]
    exact (hx i).1

/-- **Upper-face domination**: a nonpositive derivative on the box makes the
upper face the minimum face, `f (x with i := hi i) ≤ f x`. -/
theorem collapse_hi_box {n : Nat} {lo hi : Fin n → ℝ} {c : Fin n → ℝ}
    {wQ : Fin n → ℚ} {f : (Fin n → ℝ) → ℝ} (J : HOL2JetN (Box lo hi) c wQ f)
    (hw : ∀ x ∈ Box lo hi, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    {i : Fin n} (hPB : (PBqN J i).hi ≤ 0)
    {x : Fin n → ℝ} (hx : x ∈ Box lo hi) :
    f (Function.update x i (hi i)) ≤ f x := by
  have hx' : Function.update x i (hi i) ∈ Box lo hi :=
    box_update_mem hx (le_trans (hx i).1 (hx i).2) le_rfl
  refine mono_along_of_PBq_nonpos J (fun y hy t ht => box_seg_mem J.hc hy ht)
    (fun y hy z hz t ht => box_seg_mem hy hz ht) hw hPB hx hx' ?_ ?_
  · intro k hk
    rw [Function.update_apply, if_neg hk]
  · rw [Function.update_apply, if_pos rfl]
    exact (hx i).2

/-! ## The collapse terminal (positivity on one face ⇒ positivity on the box) -/

/-- **Collapse terminal, lower face**: if the target is positive on the lower
face `{x i = lo i}`, it is positive on the whole box. -/
theorem pos_of_collapse_lo_box {n : Nat} {lo hi : Fin n → ℝ} {c : Fin n → ℝ}
    {wQ : Fin n → ℚ} {f : (Fin n → ℝ) → ℝ} (J : HOL2JetN (Box lo hi) c wQ f)
    (hw : ∀ x ∈ Box lo hi, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    {i : Fin n} (hPB : 0 ≤ (PBqN J i).lo)
    (hface : ∀ y ∈ Box lo hi, y i = lo i → 0 < f y) :
    ∀ x ∈ Box lo hi, 0 < f x := by
  intro x hx
  have hx' : Function.update x i (lo i) ∈ Box lo hi :=
    box_update_mem hx le_rfl (le_trans (hx i).1 (hx i).2)
  have hmono := collapse_lo_box J hw hPB hx
  have hfacepos : 0 < f (Function.update x i (lo i)) :=
    hface _ hx' (by rw [Function.update_apply, if_pos rfl])
  linarith

/-- **Collapse terminal, upper face**: if the target is positive on the upper
face `{x i = hi i}`, it is positive on the whole box. -/
theorem pos_of_collapse_hi_box {n : Nat} {lo hi : Fin n → ℝ} {c : Fin n → ℝ}
    {wQ : Fin n → ℚ} {f : (Fin n → ℝ) → ℝ} (J : HOL2JetN (Box lo hi) c wQ f)
    (hw : ∀ x ∈ Box lo hi, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    {i : Fin n} (hPB : (PBqN J i).hi ≤ 0)
    (hface : ∀ y ∈ Box lo hi, y i = hi i → 0 < f y) :
    ∀ x ∈ Box lo hi, 0 < f x := by
  intro x hx
  have hx' : Function.update x i (hi i) ∈ Box lo hi :=
    box_update_mem hx (le_trans (hx i).1 (hx i).2) le_rfl
  have hmono := collapse_hi_box J hw hPB hx
  have hfacepos : 0 < f (Function.update x i (hi i)) :=
    hface _ hx' (by rw [Function.update_apply, if_pos rfl])
  linarith

/-! ## Data-check wrappers (the Batch 2 interface) -/

/-- The `lo` collapse terminal with the data check as the only new premise:
`checkCollapse w X ⟨i, lo⟩ = true` + positivity on the lower face proves
positivity on the box.  This is the lemma a collapsed leaf certificate calls. -/
theorem pos_of_collapse_check_lo {n : Nat} {lo hi : Fin n → ℝ} {c : Fin n → ℝ}
    {wQ : Fin n → ℚ} {f : (Fin n → ℝ) → ℝ} (J : HOL2JetN (Box lo hi) c wQ f)
    (hw : ∀ x ∈ Box lo hi, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    {X : Jet n} {w : Fin n → QR} (ha : JetEqN J X) (hW : ∀ i, (w i).toQ = wQ i)
    {i : Fin n} (hck : checkCollapse w X ⟨i, CollapseSide.lo⟩ = true)
    (hface : ∀ y ∈ Box lo hi, y i = lo i → 0 < f y) :
    ∀ x ∈ Box lo hi, 0 < f x :=
  pos_of_collapse_lo_box J hw (PBqN_lo_nonneg_of_check ha hW hck) hface

/-- The `hi` collapse terminal with the data check as the only new premise. -/
theorem pos_of_collapse_check_hi {n : Nat} {lo hi : Fin n → ℝ} {c : Fin n → ℝ}
    {wQ : Fin n → ℚ} {f : (Fin n → ℝ) → ℝ} (J : HOL2JetN (Box lo hi) c wQ f)
    (hw : ∀ x ∈ Box lo hi, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    {X : Jet n} {w : Fin n → QR} (ha : JetEqN J X) (hW : ∀ i, (w i).toQ = wQ i)
    {i : Fin n} (hck : checkCollapse w X ⟨i, CollapseSide.hi⟩ = true)
    (hface : ∀ y ∈ Box lo hi, y i = hi i → 0 < f y) :
    ∀ x ∈ Box lo hi, 0 < f x :=
  pos_of_collapse_hi_box J hw (le_of_lt (PBqN_hi_neg_of_check ha hW hck)) hface

#print axioms PBqN_lo_nonneg_of_check
#print axioms PBqN_hi_neg_of_check
#print axioms exists_slope_segment
#print axioms mono_along_of_PBq_nonneg
#print axioms mono_along_of_PBq_nonpos
#print axioms box_seg_mem
#print axioms box_update_mem
#print axioms collapse_lo_box
#print axioms collapse_hi_box
#print axioms pos_of_collapse_lo_box
#print axioms pos_of_collapse_hi_box
#print axioms pos_of_collapse_check_lo
#print axioms pos_of_collapse_check_hi
#print axioms checkCollapse

end NLI6
end Kepler.Text.TaylorSecond
