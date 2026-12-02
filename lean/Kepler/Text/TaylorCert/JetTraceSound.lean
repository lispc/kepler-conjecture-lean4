/-
Kepler.Text.TaylorCert.JetTraceSound — lane `taylor-cert-jet-trace-w1` (2026-12-02).

**Local soundness of the Jet-trace rules and the checker theorem.**

Each local rule is proved on the *declared* child intervals: the true value of
the node sits in the interval arithmetic expression because every factor's
true value is a member of its declared interval.  Guards: `inv` needs a
sign-definite value box, `sqrt` a positive value box plus the square bracket on
the node payload, `atan` a sign-definite box plus `|t| ≤ 1` (the kit's
`atanSecond` precondition).

Main result: `jetTraceCheck_sound` — a passing `jcheckNodes` yields
`Encl B (hints[k]) (node k function)` for every node index `k`.
`Encl.e_mem` at the root is exactly `ValidA.h_mem`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.JetTraceSem

namespace Kepler.Text.TaylorCert
namespace JetTrace

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dTwo dZeroI
  toQI_add toQI_mul toQI_sub toQI_neg toQI_inv toQI_const toQI_invFirst toQI_invSecond
  toQI_sqFirst toQI_sqSecond toQ_le toQ_lt toQ_dOne toQ_dZero toQ_mul
  dPos dNeg dInvOK dPos_sound dNeg_sound dInvOK_sound invFirst invSecond sqFirst sqSecond
  sqrtV_mem)

open Kepler.Text.TaylorSecond.Wt0Jet.QF

set_option autoImplicit false

/-! ## Interval membership helpers for the unary pieces -/

/-- `dZeroI` contains `0`. -/
theorem zeroI_mem : dZeroI.toQI.mem (0 : ℝ) := by
  rw [show dZeroI.toQI = QInterval.const 0 from by
    simp only [dZeroI, toQI_const, toQ_dZero]]
  simpa using QInterval.mem_const (q := (0 : ℚ))

/-- `QI.const dOne` contains `1`. -/
theorem oneI_mem : (QI.const dOne).toQI.mem (1 : ℝ) := by
  rw [toQI_const, toQ_dOne]
  simpa using QInterval.mem_const (q := (1 : ℚ))

/-- `scale 2` keeps strict positivity of the lower endpoint (ordered interval). -/
theorem scale_two_pos {I : QInterval} (h : 0 < I.lo) (hle : I.lo ≤ I.hi) :
    0 < (QInterval.scale 2 I).lo := by
  have hle2 : 2 * I.lo ≤ 2 * I.hi := by linarith
  have h2 : (0 : ℚ) < 2 * I.lo := by linarith
  have he : (QInterval.scale 2 I).lo = 2 * I.lo := by
    simp only [QInterval.scale, QInterval.mul, QInterval.const]
    rw [min_eq_left hle2, min_self]
  rw [he]
  exact h2

theorem invFirst_mem {I : QI} {t : ℝ} (ht : I.toQI.mem t)
    (hs : 0 < I.lo.toQ ∨ I.hi.toQ < 0) : (invFirst I).toQI.mem (-((t ^ 2)⁻¹)) := by
  have h1 : I.toQI.inv.mem t⁻¹ := QInterval.mem_inv ht hs
  have h2 : (I.toQI.inv.mul I.toQI.inv).mem (t⁻¹ * t⁻¹) := QInterval.mem_mul h1 h1
  have h3 : (I.toQI.inv.mul I.toQI.inv).neg.mem (-(t⁻¹ * t⁻¹)) := QInterval.mem_neg h2
  have he : t⁻¹ * t⁻¹ = (t ^ 2)⁻¹ := by
    rw [← sq, inv_pow]
  rw [toQI_invFirst]
  change ((I.toQI.inv.mul I.toQI.inv).neg).mem (-((t ^ 2)⁻¹))
  rw [← he]
  exact h3

theorem invSecond_mem {I : QI} {t : ℝ} (ht : I.toQI.mem t)
    (hs : 0 < I.lo.toQ ∨ I.hi.toQ < 0) : (invSecond I).toQI.mem (2 * ((t ^ 3)⁻¹)) := by
  have h1 : I.toQI.inv.mem t⁻¹ := QInterval.mem_inv ht hs
  have h2 : ((I.toQI.inv.mul I.toQI.inv).mul I.toQI.inv).mem ((t⁻¹ * t⁻¹) * t⁻¹) :=
    QInterval.mem_mul (QInterval.mem_mul h1 h1) h1
  have h3 : (QInterval.scale 2 ((I.toQI.inv.mul I.toQI.inv).mul I.toQI.inv)).mem
      (2 * ((t⁻¹ * t⁻¹) * t⁻¹)) :=
    QInterval.mem_mul (I := QInterval.const (2 : ℚ)) (J := _) (x := (2 : ℝ)) (y := _)
      QInterval.mem_const h2
  have he : (t⁻¹ * t⁻¹) * t⁻¹ = (t ^ 3)⁻¹ := by
    rw [show (t⁻¹ * t⁻¹) * t⁻¹ = t⁻¹ ^ 3 by ring]
    rw [inv_pow]
  rw [toQI_invSecond]
  change (QInterval.scale 2 ((I.toQI.inv.mul I.toQI.inv).mul I.toQI.inv)).mem
    (2 * ((t ^ 3)⁻¹))
  rw [← he]
  exact h3

theorem sqFirst_mem {V : QI} {t : ℝ} (hV : V.toQI.mem t) (hpos : 0 < V.lo.toQ)
    (hord : V.lo.toQ ≤ V.hi.toQ) :
    (sqFirst V).toQI.mem ((2 * t)⁻¹) := by
  have hVpos : (0 : ℚ) < V.toQI.lo := hpos
  have h2t : (QInterval.scale 2 V.toQI).mem (2 * t) := by
    have h := QInterval.mem_mul (I := QInterval.const (2 : ℚ)) (J := V.toQI)
      (x := (2 : ℝ)) (y := t) QInterval.mem_const hV
    simpa only [QInterval.scale, QInterval.const] using h
  rw [toQI_sqFirst]
  change ((QInterval.scale 2 V.toQI).inv).mem ((2 * t)⁻¹)
  exact QInterval.mem_inv h2t (Or.inl (scale_two_pos hVpos hord))

theorem sqSecond_mem {V W : QI} {t s : ℝ} (hV : V.toQI.mem t) (hW : W.toQI.mem s)
    (hVpos : 0 < V.lo.toQ) (hWpos : 0 < W.lo.toQ)
    (hordV : V.lo.toQ ≤ V.hi.toQ) (hordW : W.lo.toQ ≤ W.hi.toQ) :
    (sqSecond V W).toQI.mem (-((2 * t)⁻¹ * (2 * s)⁻¹)) := by
  have hVp : (0 : ℚ) < V.toQI.lo := hVpos
  have hWp : (0 : ℚ) < W.toQI.lo := hWpos
  have h1 : (QInterval.scale 2 V.toQI).mem (2 * t) := by
    have h := QInterval.mem_mul (I := QInterval.const (2 : ℚ)) (J := V.toQI)
      (x := (2 : ℝ)) (y := t) QInterval.mem_const hV
    simpa only [QInterval.scale, QInterval.const] using h
  have h2 : (QInterval.scale 2 W.toQI).mem (2 * s) := by
    have h := QInterval.mem_mul (I := QInterval.const (2 : ℚ)) (J := W.toQI)
      (x := (2 : ℝ)) (y := s) QInterval.mem_const hW
    simpa only [QInterval.scale, QInterval.const] using h
  have h3 : ((QInterval.scale 2 V.toQI).inv.mul (QInterval.scale 2 W.toQI).inv).mem
      ((2 * t)⁻¹ * (2 * s)⁻¹) :=
    QInterval.mem_mul
      (QInterval.mem_inv h1 (Or.inl (scale_two_pos hVp hordV)))
      (QInterval.mem_inv h2 (Or.inl (scale_two_pos hWp hordW)))
  rw [toQI_sqSecond]
  change (((QInterval.scale 2 V.toQI).inv.mul (QInterval.scale 2 W.toQI).inv).neg).mem
    (-((2 * t)⁻¹ * (2 * s)⁻¹))
  exact QInterval.mem_neg h3

/-- `dPos` on the lower endpoint as a `ℚ` fact. -/
theorem dPos_lo {I : QI} (h : dPos I.lo = true) : 0 < I.toQI.lo := by
  simpa only [QI.toQI] using dPos_sound h

/-! ## Transport through `coversJI` -/

theorem coversJI_sound {n : Nat} {B : Box n} {X R : JetQI n} {F : Fn n}
    (hc : coversJI X R = true) (hR : Encl B R F) : Encl B X F := by
  unfold coversJI at hc
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨⟨hv, hg⟩, he⟩ := hc
  have hgall := List.all_eq_true.mp hg
  have heall := List.all_eq_true.mp he
  refine ⟨fun x hx => covers_sound hv (hR.v_mem x hx),
    fun i x hx => covers_sound (hgall i (List.mem_finRange i)) (hR.g_mem i x hx),
    fun i j hij x hx => ?_, hR.diff2c⟩
  have h1 := List.all_eq_true.mp (heall i (List.mem_finRange i)) j (List.mem_finRange j)
  rw [if_pos hij] at h1
  exact covers_sound h1 (hR.e_mem i j hij x hx)

/-! ## Per-op soundness -/

theorem const_sound {n : Nat} {B : Box n} (q : QR) :
    Encl B ⟨QI.const q, (fun _ => dZeroI), (fun _ _ => dZeroI)⟩ (fun _ => (q.toQ : ℝ)) := by
  have hq : (QI.const q).toQI.mem (q.toQ : ℝ) := by
    rw [toQI_const]
    simpa using QInterval.mem_const (q := q.toQ)
  refine ⟨fun _ _ => hq, ?_, ?_, ?_⟩
  · intro i x hx
    rw [partial1_const]
    exact zeroI_mem
  · intro i j hij x hx
    rw [partial2_const]
    exact zeroI_mem
  · intro x hx
    exact contDiffAt_const

theorem pi_sound {n : Nat} {B : Box n} :
    Encl B ⟨jpiV, (fun _ => dZeroI), (fun _ _ => dZeroI)⟩ (fun _ => Real.pi) := by
  refine ⟨fun _ _ => jpiV_mem, ?_, ?_, ?_⟩
  · intro i x hx
    rw [partial1_const]
    exact zeroI_mem
  · intro i j hij x hx
    rw [partial2_const]
    exact zeroI_mem
  · intro x hx
    exact contDiffAt_const

theorem coord_sound {n : Nat} {B : Box n} (i : Fin n) :
    Encl B ⟨⟨B.lo i, B.hi i⟩, (fun m => if m = i then QI.const dOne else dZeroI),
      (fun _ _ => dZeroI)⟩ (fun x => x i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (hx i)
  · intro m x hx
    rw [partial1_coord]
    by_cases h : i = m
    · simp only [if_pos h, if_pos h.symm]
      exact oneI_mem
    · simp only [if_neg h, if_neg (Ne.symm h)]
      exact zeroI_mem
  · intro i' j hij x hx
    rw [partial2_coord]
    exact zeroI_mem
  · intro x hx
    fun_prop

theorem add_sound {n : Nat} {B : Box n} {A C : JetQI n} {FA FC : Fn n}
    (hA : Encl B A FA) (hC : Encl B C FC) :
    Encl B ⟨A.v.add C.v, (fun i => (A.g i).add (C.g i)),
      (fun i j => (A.e i j).add (C.e i j))⟩ (fun x => FA x + FC x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [toQI_add]
    exact QInterval.mem_add (hA.v_mem x hx) (hC.v_mem x hx)
  · intro i x hx
    rw [partial1_add (hA.diff2c x hx |>.of_le (by norm_num))
      (hC.diff2c x hx |>.of_le (by norm_num)) i]
    simp only [toQI_add]
    exact QInterval.mem_add (hA.g_mem i x hx) (hC.g_mem i x hx)
  · intro i j hij x hx
    rw [partial2_add (hA.diff2c x hx) (hC.diff2c x hx) j i]
    simp only [toQI_add]
    exact QInterval.mem_add (hA.e_mem i j hij x hx) (hC.e_mem i j hij x hx)
  · intro x hx
    exact ContDiffAt.add (hA.diff2c x hx) (hC.diff2c x hx)

theorem sub_sound {n : Nat} {B : Box n} {A C : JetQI n} {FA FC : Fn n}
    (hA : Encl B A FA) (hC : Encl B C FC) :
    Encl B ⟨A.v.sub C.v, (fun i => (A.g i).sub (C.g i)),
      (fun i j => (A.e i j).sub (C.e i j))⟩ (fun x => FA x - FC x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [toQI_sub]
    exact QInterval.mem_sub (hA.v_mem x hx) (hC.v_mem x hx)
  · intro i x hx
    rw [partial1_sub (hA.diff2c x hx |>.of_le (by norm_num))
      (hC.diff2c x hx |>.of_le (by norm_num)) i]
    simp only [toQI_sub]
    exact QInterval.mem_sub (hA.g_mem i x hx) (hC.g_mem i x hx)
  · intro i j hij x hx
    rw [partial2_sub (hA.diff2c x hx) (hC.diff2c x hx) j i]
    simp only [toQI_sub]
    exact QInterval.mem_sub (hA.e_mem i j hij x hx) (hC.e_mem i j hij x hx)
  · intro x hx
    exact ContDiffAt.sub (hA.diff2c x hx) (hC.diff2c x hx)

theorem mul_sound {n : Nat} {B : Box n} {A C : JetQI n} {FA FC : Fn n}
    (hA : Encl B A FA) (hC : Encl B C FC) :
    Encl B ⟨A.v.mul C.v,
      (fun i => (A.v.mul (C.g i)).add (C.v.mul (A.g i))),
      (fun i j => ((A.v.mul (C.e i j)).add ((C.g i).mul (A.g j))).add
        ((C.v.mul (A.e i j)).add ((A.g i).mul (C.g j))))⟩
      (fun x => FA x * FC x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [toQI_mul]
    exact QInterval.mem_mul (hA.v_mem x hx) (hC.v_mem x hx)
  · intro i x hx
    rw [partial1_mul (hA.diff2c x hx |>.of_le (by norm_num))
      (hC.diff2c x hx |>.of_le (by norm_num)) i]
    simp only [toQI_add, toQI_mul]
    exact QInterval.mem_add (QInterval.mem_mul (hA.v_mem x hx) (hC.g_mem i x hx))
      (QInterval.mem_mul (hC.v_mem x hx) (hA.g_mem i x hx))
  · intro i j hij x hx
    rw [partial2_mul (hA.diff2c x hx) (hC.diff2c x hx) j i]
    simp only [toQI_add, toQI_mul]
    exact QInterval.mem_add
      (QInterval.mem_add
        (QInterval.mem_mul (hA.v_mem x hx) (hC.e_mem i j hij x hx))
        (QInterval.mem_mul (hC.g_mem i x hx) (hA.g_mem j x hx)))
      (QInterval.mem_add
        (QInterval.mem_mul (hC.v_mem x hx) (hA.e_mem i j hij x hx))
        (QInterval.mem_mul (hA.g_mem i x hx) (hC.g_mem j x hx)))
  · intro x hx
    exact ContDiffAt.mul (hA.diff2c x hx) (hC.diff2c x hx)

theorem inv_sound {n : Nat} {B : Box n} {A : JetQI n} {FA : Fn n}
    (hA : Encl B A FA) (hok : dInvOK A.v = true) :
    Encl B ⟨A.v.inv, (fun i => (invFirst A.v).mul (A.g i)),
      (fun i j => (((invSecond A.v).mul (A.g j)).mul (A.g i)).add
        ((invFirst A.v).mul (A.e i j)))⟩ (fun x => (FA x)⁻¹) := by
  have hs : 0 < A.v.lo.toQ ∨ A.v.hi.toQ < 0 := dInvOK_sound hok
  have hne : ∀ x ∈ B.toSet, FA x ≠ 0 := by
    intro x hx
    have hmem := hA.v_mem x hx
    rcases hs with h | h
    · have hR : ((A.v.lo.toQ : ℚ) : ℝ) ≤ FA x := hmem.1
      have : (0 : ℝ) < (A.v.lo.toQ : ℚ) := by exact_mod_cast h
      linarith
    · have hR : FA x ≤ ((A.v.hi.toQ : ℚ) : ℝ) := hmem.2
      have : ((A.v.hi.toQ : ℚ) : ℝ) < 0 := by exact_mod_cast h
      linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [toQI_inv]
    exact QInterval.mem_inv (hA.v_mem x hx) hs
  · intro i x hx
    rw [partial1_inv (hA.diff2c x hx |>.of_le (by norm_num)) (hne x hx) i]
    simp only [toQI_mul]
    exact QInterval.mem_mul (invFirst_mem (hA.v_mem x hx) hs) (hA.g_mem i x hx)
  · intro i j hij x hx
    rw [partial2_inv (hA.diff2c x hx) (hne x hx) j i]
    simp only [toQI_add, toQI_mul]
    exact QInterval.mem_add
      (QInterval.mem_mul
        (QInterval.mem_mul (invSecond_mem (hA.v_mem x hx) hs) (hA.g_mem j x hx))
        (hA.g_mem i x hx))
      (QInterval.mem_mul (invFirst_mem (hA.v_mem x hx) hs) (hA.e_mem i j hij x hx))
  · intro x hx
    exact ContDiffAt.inv (hA.diff2c x hx) (hne x hx)

theorem sqrt_sound {n : Nat} {B : Box n} {A : JetQI n} {FA : Fn n} (V : QI)
    (hA : Encl B A FA) (h1 : dPos A.v.lo = true) (h2 : dPos V.lo = true)
    (h3 : QR.le V.lo V.hi = true) (h3' : QR.le A.v.lo A.v.hi = true)
    (h4 : QR.le (V.lo.mul V.lo) A.v.lo = true)
    (h5 : QR.le A.v.hi (V.hi.mul V.hi) = true) :
    Encl B ⟨V, (fun i => (sqFirst V).mul (A.g i)),
      (fun i j => (((sqSecond V A.v).mul (A.g j)).mul (A.g i)).add
        ((sqFirst V).mul (A.e i j)))⟩ (fun x => Real.sqrt (FA x)) := by
  have hIpos : 0 < A.v.lo.toQ := dPos_sound h1
  have hVpos : 0 < V.lo.toQ := dPos_sound h2
  have hVle : V.lo.toQ ≤ V.hi.toQ := (toQ_le _ _).mp h3
  have hAle : A.v.lo.toQ ≤ A.v.hi.toQ := (toQ_le _ _).mp h3'
  have hVhi : (0 : ℚ) ≤ V.hi.toQ := le_trans (le_of_lt hVpos) hVle
  have hsq1 : V.lo.toQ ^ 2 ≤ A.v.lo.toQ := by
    have h : V.lo.toQ * V.lo.toQ ≤ A.v.lo.toQ := by
      have h' := (toQ_le _ _).mp h4
      rwa [toQ_mul] at h'
    simpa only [sq] using h
  have hsq2 : A.v.hi.toQ ≤ V.hi.toQ ^ 2 := by
    have h : A.v.hi.toQ ≤ V.hi.toQ * V.hi.toQ := by
      have h' := (toQ_le _ _).mp h5
      rwa [toQ_mul] at h'
    simpa only [sq] using h
  have hsqrtpos : ∀ x ∈ B.toSet, 0 < FA x := by
    intro x hx
    have hR : ((A.v.lo.toQ : ℚ) : ℝ) ≤ FA x := (hA.v_mem x hx).1
    have : (0 : ℝ) < (A.v.lo.toQ : ℚ) := by exact_mod_cast hIpos
    linarith
  have hv : ∀ x ∈ B.toSet, V.toQI.mem (Real.sqrt (FA x)) := by
    intro x hx
    exact sqrtV_mem (I := A.v.toQI) (V := V.toQI) (by simpa only [QI.toQI] using hIpos)
      (le_of_lt hVpos) hVhi hsq1 hsq2 (FA x) (hA.v_mem x hx)
  refine ⟨hv, ?_, ?_, ?_⟩
  · intro i x hx
    rw [partial1_sqrt (hA.diff2c x hx |>.of_le (by norm_num)) (hsqrtpos x hx) i]
    simp only [toQI_mul]
    exact QInterval.mem_mul (sqFirst_mem (hv x hx) hVpos hVle) (hA.g_mem i x hx)
  · intro i j hij x hx
    rw [partial2_sqrt (hA.diff2c x hx) (hsqrtpos x hx) j i]
    simp only [toQI_add, toQI_mul]
    exact QInterval.mem_add
      (QInterval.mem_mul
        (QInterval.mem_mul (sqSecond_mem (hv x hx) (hA.v_mem x hx) hVpos hIpos hVle hAle)
          (hA.g_mem j x hx))
        (hA.g_mem i x hx))
      (QInterval.mem_mul (sqFirst_mem (hv x hx) hVpos hVle) (hA.e_mem i j hij x hx))
  · intro x hx
    exact ContDiffAt.sqrt (hA.diff2c x hx) (hsqrtpos x hx).ne'

theorem atan_sound {n : Nat} {B : Box n} {A : JetQI n} {FA : Fn n}
    (hA : Encl B A FA) (hsign : (dPos A.v.lo || dNeg A.v.hi) = true)
    (hR : (atanR A.v).toQ ≤ 1) :
    Encl B ⟨atanValue A.v, (fun i => (atanFirst A.v).mul (A.g i)),
      (fun i j => (((atanSecond A.v).mul (A.g j)).mul (A.g i)).add
        ((atanFirst A.v).mul (A.e i j)))⟩ (fun x => Real.arctan (FA x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact atanValue_mem hsign (FA x) (hA.v_mem x hx)
  · intro i x hx
    rw [partial1_atan (hA.diff2c x hx |>.of_le (by norm_num)) i, toQI_mul]
    exact QInterval.mem_mul (atanFirst_mem (hA.v_mem x hx)) (hA.g_mem i x hx)
  · intro i j hij x hx
    rw [partial2_atan (hA.diff2c x hx) j i, toQI_add, toQI_mul, toQI_mul, toQI_mul]
    exact QInterval.mem_add
      (QInterval.mem_mul
        (QInterval.mem_mul (atanSecond_mem hR (hA.v_mem x hx)) (hA.g_mem j x hx))
        (hA.g_mem i x hx))
      (QInterval.mem_mul (atanFirst_mem (hA.v_mem x hx)) (hA.e_mem i j hij x hx))
  · intro x hx
    exact ContDiffAt.arctan (hA.diff2c x hx)

end JetTrace
end Kepler.Text.TaylorCert
