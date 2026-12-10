/-
Kepler.Text.TaylorCert.ToyTrans — lane `taylor-cert-checker-w1` (2026-12-02).

**Transcendental positive controls for Variant B (point-centre quadratic +
certified remainder):**

* `atan x + 1` on `[0,1/2]` at `0`: quadratic coefficient `0`, remainder
  `|atan x - x| ≤ 1/24` (proved here by monotonicity, `NO-COUNTERPART` for HOL:
  HOL has no third-order mechanism).
* `x² + atan x + 1` on `[0,1/2]` at `0`: genuine quadratic polynomial
  `1 + x + x²` plus the same cubic remainder — the "quadratic + third-order
  remainder" path requested by the T1 spec note.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.Toy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Kepler.Text.TaylorCert
namespace ToyTrans

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero toQ_sub)
open Kepler.Text.TaylorCert.Toy

set_option autoImplicit false

/-! ## QR literals -/

def qm1_24 : QR := ⟨-1, 23⟩
def q1_24 : QR := ⟨1, 23⟩
def q23_24 : QR := ⟨23, 23⟩

theorem qm1_24_toQ : qm1_24.toQ = -(1 / 24) := by norm_num [qm1_24, QR.toQ]
theorem q1_24_toQ : q1_24.toQ = 1 / 24 := by norm_num [q1_24, QR.toQ]
theorem q23_24_toQ : q23_24.toQ = 23 / 24 := by norm_num [q23_24, QR.toQ]

/-- `[0,1/2]`. -/
def halfBox : Box 1 := ⟨fun _ => Toy.qz, fun _ => Toy.qHalf⟩

/-! ## Derivative facts for `arctan (x 0)` -/

theorem hasFDerivAt_atanOnly (c : Fin 1 → ℝ) :
    HasFDerivAt (fun x : Fin 1 → ℝ => Real.arctan (x 0))
      (((1 / (1 + (c 0) ^ 2)) • ContinuousLinearMap.proj (0 : Fin 1)) :
        (Fin 1 → ℝ) →L[ℝ] ℝ) c := by
  have h1 : HasFDerivAt (fun x : Fin 1 → ℝ => x 0)
      (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ) c :=
    hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) (i := (0 : Fin 1)) c
  have hh := HasDerivAt.comp_hasFDerivAt (x := c) (h₂ := Real.arctan)
    (f := fun x : Fin 1 → ℝ => x 0) (Real.hasDerivAt_arctan (c 0)) h1
  simpa [Function.comp_def] using hh

/-- `atan x + 1`. -/
noncomputable abbrev atanToy : (Fin 1 → ℝ) → ℝ := fun x => Real.arctan (x 0) + 1

theorem hasFDerivAt_atanToy (c : Fin 1 → ℝ) :
    HasFDerivAt (fun x : Fin 1 → ℝ => Real.arctan (x 0) + 1)
      (((1 / (1 + (c 0) ^ 2)) • ContinuousLinearMap.proj (0 : Fin 1)) :
        (Fin 1 → ℝ) →L[ℝ] ℝ) c :=
  (hasFDerivAt_atanOnly c).add_const 1

theorem partial1_atanToy (c : Fin 1 → ℝ) :
    partial1 0 atanToy c = 1 / (1 + (c 0) ^ 2) := by
  rw [partial1, hasFDerivAt_atanToy c |>.fderiv]
  simp [coord, smul_apply, Pi.single_eq_same]

theorem hasFDerivAt_atanGrad_zero :
    HasFDerivAt (fun y : Fin 1 → ℝ => 1 / (1 + (y 0) ^ 2))
      (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) (fun _ => (0 : ℝ)) := by
  have h1 : HasFDerivAt (fun y : Fin 1 → ℝ => y 0)
      (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ) (fun _ => (0 : ℝ)) :=
    hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) (i := (0 : Fin 1)) (fun _ => (0 : ℝ))
  have hinv : HasDerivAt ((fun t : ℝ => 1 + t ^ 2)⁻¹) 0 0 := by
    have h : HasDerivAt (fun t : ℝ => 1 + t ^ 2) 0 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
      simpa using h1.const_add 1
    simpa using h.inv (by norm_num : (1 + (0:ℝ) ^ 2) ≠ 0)
  have hfun : (fun t : ℝ => 1 / (1 + t ^ 2)) = (fun t : ℝ => 1 + t ^ 2)⁻¹ := by
    funext t
    rw [one_div]
    rfl
  have hderiv : HasDerivAt (fun t : ℝ => 1 / (1 + t ^ 2)) 0 0 := by
    rw [hfun]; exact hinv
  have hh := HasDerivAt.comp_hasFDerivAt (x := (fun _ => (0:ℝ)))
    (h₂ := fun t : ℝ => 1 / (1 + t ^ 2)) (f := fun y : Fin 1 → ℝ => y 0) hderiv h1
  simpa [Function.comp_def, zero_smul] using hh

theorem partial2_atanToy_zero : partial2 0 0 atanToy (fun _ => 0) = 0 := by
  rw [partial2]
  have hfun : (fun y : Fin 1 → ℝ => partial1 0 atanToy y) =
      fun y : Fin 1 → ℝ => 1 / (1 + (y 0) ^ 2) := by
    funext y; exact partial1_atanToy y
  rw [hfun, hasFDerivAt_atanGrad_zero.fderiv]
  simp [coord]

/-! ## The remainder bound `|atan x - x| ≤ 1/24` on `[0,1/2]` -/

theorem atan_rem_deriv (s : ℝ) :
    HasDerivAt (fun u : ℝ => Real.arctan u - u + u ^ 3 / 3) (s ^ 4 / (1 + s ^ 2)) s := by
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

theorem atan_sub_deriv (s : ℝ) :
    HasDerivAt (fun u : ℝ => u - Real.arctan u) (s ^ 2 / (1 + s ^ 2)) s := by
  have h1 : HasDerivAt (fun u : ℝ => u) 1 s := hasDerivAt_id s
  have h2 : HasDerivAt ((fun u : ℝ => u) - Real.arctan) (1 - 1 / (1 + s ^ 2)) s :=
    h1.sub (Real.hasDerivAt_arctan s)
  have hval : 1 - 1 / (1 + s ^ 2) = s ^ 2 / (1 + s ^ 2) := by
    field_simp
    ring
  rw [hval] at h2
  exact h2

theorem atan_rem_bound {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/2)) :
    |Real.arctan t - t| ≤ 1/24 := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1/2 := ht.2
  have hdiff : Differentiable ℝ (fun u : ℝ => Real.arctan u - u + u ^ 3 / 3) := by
    have h1 : Differentiable ℝ Real.arctan := Real.differentiable_arctan
    have h2 : Differentiable ℝ (fun u : ℝ => u) := differentiable_id
    have h3 : Differentiable ℝ (fun u : ℝ => u ^ 3 / 3) :=
      (differentiable_id.pow 3).div_const 3
    exact (h1.sub h2).add h3
  have hmono : MonotoneOn (fun u : ℝ => Real.arctan u - u + u ^ 3 / 3) (Set.Icc 0 (1/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact hdiff.continuous.continuousOn
    · exact hdiff.differentiableOn
    · intro s hs
      rw [(atan_rem_deriv s).deriv]
      positivity
  have h0mem : (0:ℝ) ∈ Set.Icc (0:ℝ) (1/2) := by constructor <;> norm_num
  have hG0 : Real.arctan (0:ℝ) - 0 + 0 ^ 3 / 3 = 0 := by norm_num
  have hG : 0 ≤ Real.arctan t - t + t ^ 3 / 3 := by
    simpa [hG0] using hmono h0mem ht ht0
  have hlow : -(1/24 : ℝ) ≤ Real.arctan t - t := by
    have hcube : t ^ 3 / 3 ≤ 1/24 := by nlinarith [ht0, ht1, sq_nonneg t]
    linarith
  have hsubdiff : Differentiable ℝ (fun u : ℝ => u - Real.arctan u) := by
    have h1 : Differentiable ℝ Real.arctan := Real.differentiable_arctan
    have h2 : Differentiable ℝ (fun u : ℝ => u) := differentiable_id
    exact h2.sub h1
  have hsubmono : MonotoneOn (fun u : ℝ => u - Real.arctan u) (Set.Icc 0 (1/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact hsubdiff.continuous.continuousOn
    · exact hsubdiff.differentiableOn
    · intro s hs
      rw [(atan_sub_deriv s).deriv]
      positivity
  have hsub0 : (0:ℝ) - Real.arctan (0:ℝ) = 0 := by norm_num
  have hsub : 0 ≤ t - Real.arctan t := by
    simpa [hsub0] using hsubmono h0mem ht ht0
  have hhigh : Real.arctan t - t ≤ 1/24 := by linarith
  rw [abs_le]
  exact ⟨hlow, hhigh⟩

/-! ## Positive control: `atan x + 1` on `[0,1/2]` -/

def dataAtan : TaylorData 1 where
  c := fun _ => Toy.qz
  v := QI.const Toy.q1
  g := fun _ => QI.const Toy.q1
  h := fun _ _ => QI.const Toy.qz
  rem := ⟨qm1_24, q1_24⟩

def certAtan : Cert 1 := ⟨halfBox, dataAtan, q23_24⟩

theorem certAtan_cR : certAtan.data.cR = fun _ => (0 : ℝ) := by
  funext i
  norm_num [TaylorData.cR, certAtan, dataAtan, Toy.qz_toQ]

theorem taylor2_atan (x : Fin 1 → ℝ) : certAtan.data.taylor2 atanToy x = 1 + x 0 := by
  have hfr : List.finRange 1 = [(0 : Fin 1)] := rfl
  rw [TaylorData.taylor2, certAtan_cR, hfr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.flatMap_cons, List.flatMap_nil]
  rw [partial1_atanToy, partial2_atanToy_zero]
  norm_num

theorem validAtan : TaylorData.Valid atanToy certAtan.box certAtan.data := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    norm_num [certAtan, halfBox, dataAtan, Toy.qz_toQ, Toy.qHalf_toQ]
  · rw [certAtan_cR]
    norm_num [certAtan, dataAtan, atanToy, Toy.q1_toQ, QI.const, QI.toQI, QInterval.mem]
  · intro i
    have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
    rw [hi, certAtan_cR]
    norm_num [certAtan, dataAtan, partial1_atanToy, Toy.q1_toQ, QI.const, QI.toQI,
      QInterval.mem]
  · intro i j
    have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
    have hj : j = (0 : Fin 1) := Subsingleton.elim j 0
    rw [hi, hj, certAtan_cR]
    norm_num [certAtan, dataAtan, partial2_atanToy_zero, Toy.qz_toQ, QI.const, QI.toQI,
      QInterval.mem]
  · intro x hx
    have hx0 : x 0 ∈ Set.Icc (0:ℝ) (1/2) := by
      have h := hx 0
      exact ⟨by simpa [certAtan, halfBox, Toy.qz_toQ] using h.1,
        by simpa [certAtan, halfBox, Toy.qHalf_toQ] using h.2⟩
    have hb := atan_rem_bound hx0
    rw [taylor2_atan]
    have hb' : -(1/24 : ℝ) ≤ Real.arctan (x 0) - x 0 ∧
        Real.arctan (x 0) - x 0 ≤ 1/24 := by
      rw [abs_le] at hb
      exact ⟨hb.1, hb.2⟩
    simp only [certAtan, dataAtan, QI.toQI, QInterval.mem, qm1_24_toQ, q1_24_toQ]
    constructor
    · simp only [atanToy]
      push_cast
      linarith
    · simp only [atanToy]
      push_cast
      linarith

theorem atanCheck : tmCheck certAtan = true := by decide

theorem atanSound : ∀ x ∈ certAtan.box.toSet, 0 < atanToy x :=
  tmCheck_sound validAtan atanCheck

/-! ## Positive control: `x² + atan x + 1` on `[0,1/2]` (quadratic + cubic remainder) -/

noncomputable abbrev quadToy : (Fin 1 → ℝ) → ℝ :=
  fun x => x 0 ^ 2 + Real.arctan (x 0) + 1

theorem hasFDerivAt_quadToy (c : Fin 1 → ℝ) :
    HasFDerivAt (fun x : Fin 1 → ℝ => x 0 ^ 2 + Real.arctan (x 0) + 1)
      (((2 * c 0 + 1 / (1 + (c 0) ^ 2)) • ContinuousLinearMap.proj (0 : Fin 1)) :
        (Fin 1 → ℝ) →L[ℝ] ℝ) c := by
  have h1 := hasFDerivAt_toy1 c
  have h2 := hasFDerivAt_atanOnly c
  have h := h1.add h2
  have hfun : ((fun x : Fin 1 → ℝ => x 0 ^ 2 + 1) + fun x => Real.arctan (x 0))
      = fun x => x 0 ^ 2 + Real.arctan (x 0) + 1 := by
    funext x
    simp only [Pi.add_apply]
    ring
  have hder : ((2 * c 0) • (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ))
        + ((1 / (1 + (c 0) ^ 2)) •
            (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ))
      = ((2 * c 0 + 1 / (1 + (c 0) ^ 2)) •
          (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ)) := by
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rw [hfun, hder] at h
  exact h

theorem partial1_quadToy (c : Fin 1 → ℝ) :
    partial1 0 quadToy c = 2 * c 0 + 1 / (1 + (c 0) ^ 2) := by
  rw [partial1, hasFDerivAt_quadToy c |>.fderiv]
  simp [coord, smul_apply, Pi.single_eq_same]

theorem hasFDerivAt_quadGrad_zero :
    HasFDerivAt (fun y : Fin 1 → ℝ => 2 * y 0 + 1 / (1 + (y 0) ^ 2))
      (((2 : ℝ) • ContinuousLinearMap.proj (0 : Fin 1)) : (Fin 1 → ℝ) →L[ℝ] ℝ)
      (fun _ => (0 : ℝ)) := by
  have h1 := hasFDerivAt_toy1_grad (fun _ => (0:ℝ))
  have h2 := hasFDerivAt_atanGrad_zero
  have h := h1.add h2
  have hfun : ((2 : ℝ) • fun y : Fin 1 → ℝ => y 0)
        + (fun y => 1 / (1 + (y 0) ^ 2))
      = fun y => 2 * y 0 + 1 / (1 + (y 0) ^ 2) := by
    funext y
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hder : ((2 : ℝ) • ContinuousLinearMap.proj (0 : Fin 1))
        + (0 : (Fin 1 → ℝ) →L[ℝ] ℝ)
      = ((2 : ℝ) • ContinuousLinearMap.proj (0 : Fin 1)) := by simp
  rw [hfun, hder] at h
  exact h

theorem partial2_quadToy_zero : partial2 0 0 quadToy (fun _ => 0) = 2 := by
  rw [partial2]
  have hfun : (fun y : Fin 1 → ℝ => partial1 0 quadToy y) =
      fun y : Fin 1 → ℝ => 2 * y 0 + 1 / (1 + (y 0) ^ 2) := by
    funext y; exact partial1_quadToy y
  rw [hfun, hasFDerivAt_quadGrad_zero.fderiv]
  simp [coord, smul_apply, Pi.single_eq_same]

def dataQuad : TaylorData 1 where
  c := fun _ => Toy.qz
  v := QI.const Toy.q1
  g := fun _ => QI.const Toy.q1
  h := fun _ _ => QI.const Toy.q2
  rem := ⟨qm1_24, q1_24⟩

def certQuad : Cert 1 := ⟨halfBox, dataQuad, q23_24⟩

theorem certQuad_cR : certQuad.data.cR = fun _ => (0 : ℝ) := by
  funext i
  norm_num [TaylorData.cR, certQuad, dataQuad, Toy.qz_toQ]

theorem taylor2_quad (x : Fin 1 → ℝ) :
    certQuad.data.taylor2 quadToy x = 1 + x 0 + x 0 ^ 2 := by
  have hfr : List.finRange 1 = [(0 : Fin 1)] := rfl
  rw [TaylorData.taylor2, certQuad_cR, hfr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.flatMap_cons, List.flatMap_nil]
  rw [partial1_quadToy, partial2_quadToy_zero]
  norm_num [Real.arctan_zero, quadToy]
  ring

theorem validQuad : TaylorData.Valid quadToy certQuad.box certQuad.data := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    norm_num [certQuad, halfBox, dataQuad, Toy.qz_toQ, Toy.qHalf_toQ]
  · rw [certQuad_cR]
    norm_num [certQuad, dataQuad, quadToy, Toy.q1_toQ, QI.const, QI.toQI, QInterval.mem]
  · intro i
    have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
    rw [hi, certQuad_cR]
    norm_num [certQuad, dataQuad, partial1_quadToy, Toy.q1_toQ, QI.const, QI.toQI,
      QInterval.mem]
  · intro i j
    have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
    have hj : j = (0 : Fin 1) := Subsingleton.elim j 0
    rw [hi, hj, certQuad_cR]
    norm_num [certQuad, dataQuad, partial2_quadToy_zero, Toy.q2_toQ, QI.const, QI.toQI,
      QInterval.mem]
  · intro x hx
    have hx0 : x 0 ∈ Set.Icc (0:ℝ) (1/2) := by
      have h := hx 0
      exact ⟨by simpa [certQuad, halfBox, Toy.qz_toQ] using h.1,
        by simpa [certQuad, halfBox, Toy.qHalf_toQ] using h.2⟩
    have hb := atan_rem_bound hx0
    rw [taylor2_quad]
    have hb' : -(1/24 : ℝ) ≤ Real.arctan (x 0) - x 0 ∧
        Real.arctan (x 0) - x 0 ≤ 1/24 := by
      rw [abs_le] at hb
      exact ⟨hb.1, hb.2⟩
    simp only [certQuad, dataQuad, QI.toQI, QInterval.mem, qm1_24_toQ, q1_24_toQ]
    constructor
    · simp only [quadToy]
      push_cast
      linarith
    · simp only [quadToy]
      push_cast
      linarith

theorem quadCheck : tmCheck certQuad = true := by decide

theorem quadSound : ∀ x ∈ certQuad.box.toSet, 0 < quadToy x :=
  tmCheck_sound validQuad quadCheck

/-! ## Axiom audit -/

#print axioms atanSound
#print axioms quadSound
#print axioms atan_rem_bound

end ToyTrans
end Kepler.Text.TaylorCert
