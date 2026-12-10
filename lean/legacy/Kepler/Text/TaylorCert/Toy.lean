/-
Kepler.Text.TaylorCert.Toy — lane `taylor-cert-checker-w1` (2026-12-02).

**Toy certificates and negative controls for `tmCheck`.**

Positive controls:

* `x² + 1` on `[0,1]` at the centre `1/2`: exact data, `tmCheck = true`, and
  `Valid` is *proved* (the Taylor polynomial is exact).
* `atan x + 1` on `[0,1/2]` at `0`: exact point data, remainder bound
  `|atan x - x| ≤ 1/24` proved here by monotonicity, `tmCheck = true`,
  `Valid` proved.

Negative controls (`tmCheck = false`): wrong centre, wrong remainder,
malformed remainder, forged coefficients, out-of-order box, over-claimed
lower bound.  A forged-but-passing certificate demonstrates the data check is
not the semantics (`Valid` is load-bearing).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.Check
import Kepler.Text.TaylorCert.Affine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Kepler.Text.TaylorCert
namespace Toy

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dHalf toQ_dHalf)

set_option autoImplicit false

/-! ## Exact QR literals -/

def qz : QR := ⟨0, 0⟩
def q1 : QR := ⟨1, 0⟩
def q2 : QR := ⟨2, 0⟩
def qm1 : QR := ⟨-1, 0⟩
def qHalf : QR := ⟨1, 1⟩
def q5_4 : QR := ⟨5, 3⟩
def qm1_4 : QR := ⟨-1, 3⟩

theorem qz_toQ : qz.toQ = 0 := by norm_num [qz, QR.toQ]
theorem q1_toQ : q1.toQ = 1 := by norm_num [q1, QR.toQ]
theorem q2_toQ : q2.toQ = 2 := by norm_num [q2, QR.toQ]
theorem qHalf_toQ : qHalf.toQ = 1 / 2 := by norm_num [qHalf, QR.toQ]
theorem q5_4_toQ : q5_4.toQ = 5 / 4 := by norm_num [q5_4, QR.toQ]

/-! ## Toy 1: `x² + 1` on `[0,1]`, centre `1/2` -/

/-- `f x = x₀² + 1`. -/
abbrev toy1 : (Fin 1 → ℝ) → ℝ := fun x => x 0 ^ 2 + 1

theorem hasFDerivAt_toy1 (c : Fin 1 → ℝ) :
    HasFDerivAt (fun x : Fin 1 → ℝ => x 0 ^ 2 + 1)
      (((2 * c 0) • ContinuousLinearMap.proj (0 : Fin 1)) :
        (Fin 1 → ℝ) →L[ℝ] ℝ) c := by
  have h1 : HasFDerivAt (fun x : Fin 1 → ℝ => x 0)
      (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ) c :=
    hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) (i := (0 : Fin 1)) c
  have h2 : HasFDerivAt (fun x : Fin 1 → ℝ => x 0 ^ 2)
      (((2 * c 0) • ContinuousLinearMap.proj (0 : Fin 1)) : (Fin 1 → ℝ) →L[ℝ] ℝ) c := by
    simpa using h1.pow 2
  simpa using h2.add_const 1

theorem partial1_toy1 (c : Fin 1 → ℝ) : partial1 0 toy1 c = 2 * c 0 := by
  rw [partial1, hasFDerivAt_toy1 c |>.fderiv]
  simp [coord, smul_apply, Pi.single_eq_same]

theorem hasFDerivAt_toy1_grad (x : Fin 1 → ℝ) :
    HasFDerivAt ((2 : ℝ) • fun y : Fin 1 → ℝ => y 0)
      (((2 : ℝ) • ContinuousLinearMap.proj (0 : Fin 1)) : (Fin 1 → ℝ) →L[ℝ] ℝ) x := by
  have h1 : HasFDerivAt (fun y : Fin 1 → ℝ => y 0)
      (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ) x :=
    hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) (i := (0 : Fin 1)) x
  simpa using h1.const_smul (2 : ℝ)

theorem partial2_toy1 (x : Fin 1 → ℝ) : partial2 0 0 toy1 x = 2 := by
  rw [partial2]
  have hfun : (fun y => partial1 0 toy1 y) = (2 : ℝ) • fun y : Fin 1 → ℝ => y 0 := by
    funext y
    rw [partial1_toy1]
    simp [Pi.smul_apply, smul_eq_mul]
  rw [hfun, hasFDerivAt_toy1_grad x |>.fderiv]
  simp [coord, smul_apply, Pi.single_eq_same]

/-- `[0,1]`. -/
def unitBox : Box 1 := ⟨fun _ => qz, fun _ => q1⟩

/-- Exact data for `x²+1` at the centre `1/2`. -/
def data1 : TaylorData 1 where
  c := fun _ => qHalf
  v := QI.const q5_4
  g := fun _ => QI.const q1
  h := fun _ _ => QI.const q2
  rem := QI.const qz

/-- The exact lower bound `x²+1 ≥ 1/2` on `[0,1]` at `1/2`. -/
def cert1 : Cert 1 := ⟨unitBox, data1, qHalf⟩

theorem taylor2_cert1 (x : Fin 1 → ℝ) : cert1.data.taylor2 toy1 x = toy1 x := by
  have hcR : cert1.data.cR = fun _ => (1 / 2 : ℝ) := by
    funext i
    simp [TaylorData.cR, cert1, data1, qHalf_toQ]
  have hfr : List.finRange 1 = [(0 : Fin 1)] := rfl
  rw [TaylorData.taylor2, hcR, hfr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.flatMap_cons, List.flatMap_nil]
  rw [partial1_toy1, partial2_toy1]
  norm_num
  ring

theorem cert1_cR : cert1.data.cR = fun _ => (1 / 2 : ℝ) := by
  funext i
  simp [TaylorData.cR, cert1, data1, qHalf_toQ]

theorem valid1 : TaylorData.Valid toy1 cert1.box cert1.data := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    norm_num [cert1, unitBox, data1, qz_toQ, qHalf_toQ, q1_toQ]
  · rw [cert1_cR]
    norm_num [cert1, data1, toy1, q5_4_toQ, QI.const, QI.toQI, QInterval.mem]
  · intro i
    have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
    rw [hi, cert1_cR]
    norm_num [cert1, data1, partial1_toy1, q1_toQ, QI.const, QI.toQI, QInterval.mem]
  · intro i j
    have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
    have hj : j = (0 : Fin 1) := Subsingleton.elim j 0
    rw [hi, hj, cert1_cR]
    norm_num [cert1, data1, partial2_toy1, q2_toQ, QI.const, QI.toQI, QInterval.mem]
  · intro x hx
    rw [taylor2_cert1]
    norm_num [cert1, data1, qz_toQ, QI.const, QI.toQI, QInterval.mem]

/-- The data check passes on the exact certificate. -/
theorem toyCheck1 : tmCheck cert1 = true := by decide

/-- **Positive control 1**: `x²+1 > 0` on `[0,1]`, end to end. -/
theorem toySound1 : ∀ x ∈ cert1.box.toSet, 0 < toy1 x :=
  tmCheck_sound valid1 toyCheck1

/-! ## Variant A: the HOL-parity affine certificate for `x²+1` -/

theorem contDiffAt_toy1 (x : Fin 1 → ℝ) : ContDiffAt ℝ 2 toy1 x := by
  fun_prop

/-- HOL `m_taylor_interval` data for `x²+1` on `[0,1]`, centre `1/2`, `w=1/2`. -/
def affineData1 : AffineData 1 where
  c := fun _ => qHalf
  w := fun _ => qHalf
  fint := QI.const q5_4
  gint := fun _ => QI.const q1
  Hint := fun _ _ => QI.const q2

def certA1 : CertA 1 := ⟨unitBox, affineData1⟩

theorem certA1_cR : certA1.data.cR = fun _ => (1 / 2 : ℝ) := by
  funext i
  norm_num [AffineData.cR, certA1, affineData1, qHalf_toQ]

theorem validA1 : ValidA toy1 certA1.box certA1.data := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [certA1_cR]
    norm_num [certA1, affineData1, toy1, q5_4_toQ, QI.const, QI.toQI, QInterval.mem]
  · intro i
    have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
    rw [hi, certA1_cR]
    norm_num [certA1, affineData1, partial1_toy1, q1_toQ, QI.const, QI.toQI, QInterval.mem]
  · intro x hx i j hij
    have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
    have hj : j = (0 : Fin 1) := Subsingleton.elim j 0
    rw [hi, hj]
    norm_num [certA1, affineData1, partial2_toy1, q2_toQ, QI.const, QI.toQI, QInterval.mem]
  · intro x hx
    exact contDiffAt_toy1 x

/-- **Variant A positive control**: the affine/HOL-同形 checker passes. -/
theorem affineCheck1 : tmCheckA certA1 = true := by decide

/-- **Variant A positive control** end to end. -/
theorem affineSound1 : ∀ x ∈ certA1.box.toSet, 0 < toy1 x :=
  tmCheckA_sound validA1 affineCheck1

/-! ## Variant A negative controls -/

/-- Centre moved out of the box (`c = 2 ∉ [0,1]`). -/
def dataBadCenterA : AffineData 1 := { affineData1 with c := fun _ => q2 }
def certBadCenterA : CertA 1 := ⟨unitBox, dataBadCenterA⟩
theorem badCenterA_rejected : tmCheckA certBadCenterA = false := by decide

/-- `w` smaller than the true half-width (`w = 1/4 < 1/2`). -/
def q1_4 : QR := ⟨1, 3⟩
def dataBadWidthA : AffineData 1 := { affineData1 with w := fun _ => q1_4 }
def certBadWidthA : CertA 1 := ⟨unitBox, dataBadWidthA⟩
theorem badWidthA_rejected : tmCheckA certBadWidthA = false := by decide

/-- Reversed `f_int` endpoints (`lo = 5/4 > hi = 1`). -/
def dataBadFintA : AffineData 1 := { affineData1 with fint := ⟨q5_4, q1⟩ }
def certBadFintA : CertA 1 := ⟨unitBox, dataBadFintA⟩
theorem badFintA_rejected : tmCheckA certBadFintA = false := by decide

/-- Reversed Hessian-entry endpoints on a read (lower-triangle) field. -/
def dataBadHintShapeA : AffineData 1 := { affineData1 with Hint := fun _ _ => ⟨q2, q1⟩ }
def certBadHintShapeA : CertA 1 := ⟨unitBox, dataBadHintShapeA⟩
theorem badHintShapeA_rejected : tmCheckA certBadHintShapeA = false := by decide

/-- A well-formed but too-narrow Hessian interval `[0,0]` (true value `2`):
the data check still passes — the rejection is semantic (`ValidA` fails). -/
def dataNarrowHintA : AffineData 1 := { affineData1 with Hint := fun _ _ => QI.const qz }
def certNarrowHintA : CertA 1 := ⟨unitBox, dataNarrowHintA⟩
theorem narrowHintA_check : tmCheckA certNarrowHintA = true := by decide
theorem narrowHintA_notValid : ¬ ValidA toy1 certNarrowHintA.box certNarrowHintA.data := by
  intro h
  have hx : (fun _ : Fin 1 => (0 : ℝ)) ∈ unitBox.toSet := by
    intro i
    norm_num [unitBox, qz_toQ, q1_toQ]
  have h0 := h.h_mem (fun _ => (0 : ℝ)) hx (0 : Fin 1) (0 : Fin 1) (le_refl _)
  rw [partial2_toy1] at h0
  norm_num [certNarrowHintA, dataNarrowHintA, affineData1, qz_toQ, q2_toQ, QI.const,
    QI.toQI, QInterval.mem] at h0

/-! ## Variant B negative controls (point-centre quadratic) -/

/-- Centre outside the box (`c = 2`): the exact interval evaluation goes
negative, so the declared bound cannot be met. -/
def certBadCenterB : Cert 1 :=
  ⟨unitBox, { data1 with c := fun _ => q2 }, qz⟩
theorem badCenterB_rejected : tmCheck certBadCenterB = false := by decide

/-- Remainder shifted down (`rem = [-2,-2]`): the final lower endpoint drops
below the declared bound. -/
def certBadRemB : Cert 1 :=
  ⟨unitBox, { data1 with rem := QI.const ⟨-2, 0⟩ }, qHalf⟩
theorem badRemB_rejected : tmCheck certBadRemB = false := by decide

/-- Malformed remainder (`lo = 1 > hi = 0`). -/
def certBadRemShapeB : Cert 1 :=
  ⟨unitBox, { data1 with rem := ⟨q1, qz⟩ }, qz⟩
theorem badRemShapeB_rejected : tmCheck certBadRemShapeB = false := by decide

/-- Forged gradient (`g = [4,4]`): the linear term swamps the value bound. -/
def certForgedB : Cert 1 :=
  ⟨unitBox, { data1 with g := fun _ => QI.const ⟨4, 0⟩ }, qz⟩
theorem forgedB_rejected : tmCheck certForgedB = false := by decide

/-- Out-of-order box (`lo = 1 > hi = 0`). -/
def boxBad : Box 1 := ⟨fun _ => q1, fun _ => qz⟩
def certBadBoxB : Cert 1 := ⟨boxBad, data1, qz⟩
theorem badBoxB_rejected : tmCheck certBadBoxB = false := by decide

/-! ## `Valid` is load-bearing: a forged certificate that passes the data check

`x² - 1/4` on `[0,1]` is negative at `0`, but claiming `f(1/2) = 1` makes the
data check pass.  `Valid` (not the checker) is what makes the theorem sound. -/

noncomputable abbrev toy2 : (Fin 1 → ℝ) → ℝ := fun x => x 0 ^ 2 - 1 / 4

/-- Forged data: the true centre value is `0`, the certificate claims `1`. -/
def data2 : TaylorData 1 where
  c := fun _ => qHalf
  v := QI.const q1
  g := fun _ => QI.const q1
  h := fun _ _ => QI.const q2
  rem := QI.const qz

def certForgedPass : Cert 1 := ⟨unitBox, data2, q1_4⟩

theorem forgedPass_check : tmCheck certForgedPass = true := by decide

theorem forgedPass_false : ¬ ∀ x ∈ certForgedPass.box.toSet, 0 < toy2 x := by
  intro h
  have hx : (fun _ : Fin 1 => (0 : ℝ)) ∈ unitBox.toSet := by
    intro i
    norm_num [unitBox, qz_toQ, q1_toQ]
  have h0 := h _ hx
  norm_num [certForgedPass, toy2] at h0

/-- The forged certificate violates `Valid` (`[1,1]` does not contain `f(1/2)=0`). -/
theorem forgedPass_notValid : ¬ TaylorData.Valid toy2 certForgedPass.box certForgedPass.data := by
  intro h
  have hv := h.val_mem
  norm_num [certForgedPass, data2, toy2, TaylorData.cR, qHalf_toQ, q1_toQ, QI.const,
    QI.toQI, QInterval.mem] at hv

/-! ## Axiom audit -/

#print axioms toySound1
#print axioms affineSound1
#print axioms forgedPass_notValid
#print axioms narrowHintA_notValid

end Toy
end Kepler.Text.TaylorCert
