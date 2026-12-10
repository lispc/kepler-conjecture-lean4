/-
Kepler.Text.TaylorSecond.Hess829.DihVal — lane `829-hessian-lean-w1` (2026-12-03).

The dih value channel (L0.3 of the soundness spec): rational enclosures of
`arctan` at rational points (series order 19/17 of `QitnpeaKit6` with the
shift `arctan q = π/4 + arctan((q−1)/(q+1))` and reciprocal
`arctan q = π/2 − arctan(q⁻¹)` reductions), and box/point enclosures of
`dih_i = π/2 + arctan(−d4_i/√P_i)` by monotonicity.

The QR-level series are bridged to `atanLoQ`/`atanHiQ` (whose arctan bounds
are the proven `atanLo_le_arctan_of_nonneg` / `arctan_le_atanHi_of_nonneg`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.Hess829.PolyEnc

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet
open Filter
open scoped Topology ContDiff

set_option autoImplicit false

section Reductions

/-- Slope-zero helper: if `F` has derivative `0` on `(a,b)` and is continuous
on `[a,b]`, then `F a = F b`. -/
private theorem eq_of_slope_zero {F : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn F (Set.Icc a b))
    (hder : ∀ t ∈ Set.Ioo a b, HasDerivAt F 0 t) : F a = F b := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F (fun _ => (0:ℝ)) hab hcont hder
  have hslope' := hslope.symm
  rw [div_eq_zero_iff] at hslope'
  rcases hslope' with h | h
  · linarith
  · exact absurd h (ne_of_gt (sub_pos.mpr hab))

/-- `arctan q = π/4 + arctan((q−1)/(q+1))` for `q ≥ 0`. -/
theorem atan_shift (q : ℝ) (hq : 0 ≤ q) :
    Real.arctan q = Real.pi / 4 + Real.arctan ((q - 1) / (q + 1)) := by
  have hder : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun t => Real.arctan t - Real.arctan ((t - 1) / (t + 1))) 0 t := by
    intro t ht
    have ht1 : (0:ℝ) < t + 1 := by linarith
    have h1 := Real.hasDerivAt_arctan t
    have hinner : HasDerivAt (fun t : ℝ => (t - 1) / (t + 1))
        (2 / (t + 1) ^ 2) t := by
      have h := (hasDerivAt_id' (x := t)).sub_const 1 |>.div
        ((hasDerivAt_id' (x := t)).add_const 1) (ne_of_gt ht1)
      refine h.congr_deriv ?_
      field_simp
      ring
    have h2 := (Real.hasDerivAt_arctan ((t - 1) / (t + 1))).comp t hinner
    have h3 := h1.sub h2
    refine h3.congr_deriv ?_
    have hne : (1:ℝ) + ((t - 1) / (t + 1)) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hcont : ∀ t : ℝ, 0 ≤ t →
      ContinuousAt (fun t => Real.arctan t - Real.arctan ((t - 1) / (t + 1))) t :=
    fun t ht => (hder t ht).continuousAt
  have hbase : Real.arctan 1 - Real.arctan (((1:ℝ) - 1) / ((1:ℝ) + 1))
      = Real.pi / 4 := by
    rw [show ((1:ℝ) - 1) / ((1:ℝ) + 1) = 0 by norm_num, Real.arctan_zero,
      Real.arctan_one]
    ring
  rcases le_total q 1 with hq1 | hq1
  · rcases eq_or_lt_of_le hq1 with rfl | hq1
    · rw [show ((1:ℝ) - 1) / ((1:ℝ) + 1) = 0 by norm_num, Real.arctan_zero,
        Real.arctan_one]
      ring
    · have key := eq_of_slope_zero (F := fun t => Real.arctan t
          - Real.arctan ((t - 1) / (t + 1))) hq1
        (fun t ht => (hcont t (by
          have h1 := ht.1
          linarith)).continuousWithinAt)
        (fun t ht => hder t (by
          have h1 := ht.1
          linarith))

      linarith [key, hbase]
  · rcases eq_or_lt_of_le hq1 with rfl | hq1
    · rw [show ((1:ℝ) - 1) / ((1:ℝ) + 1) = 0 by norm_num, Real.arctan_zero,
        Real.arctan_one]
      ring
    · have key := eq_of_slope_zero (F := fun t => Real.arctan t
          - Real.arctan ((t - 1) / (t + 1))) hq1
        (fun t ht => (hcont t (by
          have h1 := ht.1
          linarith)).continuousWithinAt)
        (fun t ht => hder t (by
          have h1 := ht.1
          linarith))

      linarith [key, hbase]

/-- `arctan q = π/2 − arctan(q⁻¹)` for `q > 0`. -/
theorem atan_recip (q : ℝ) (hq : 0 < q) :
    Real.arctan q = Real.pi / 2 - Real.arctan q⁻¹ := by
  have hder : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun t => Real.arctan t + Real.arctan t⁻¹) 0 t := by
    intro t ht
    have h1 := Real.hasDerivAt_arctan t
    have h2 := (Real.hasDerivAt_arctan t⁻¹).comp t
      ((hasDerivAt_id' (x := t)).inv (ne_of_gt ht))
    have h3 := h1.add h2
    refine h3.congr_deriv ?_
    have hne : (1:ℝ) + (t⁻¹) ^ 2 ≠ 0 := by positivity
    have hne2 : (1:ℝ) + t ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hcont : ∀ t : ℝ, 0 < t →
      ContinuousAt (fun t => Real.arctan t + Real.arctan t⁻¹) t :=
    fun t ht => (hder t ht).continuousAt
  have hbase : Real.arctan 1 + Real.arctan ((1:ℝ)⁻¹) = Real.pi / 2 := by
    rw [inv_one, Real.arctan_one]
    ring
  rcases le_total q 1 with hq1 | hq1
  · rcases eq_or_lt_of_le hq1 with rfl | hq1
    · rw [inv_one, Real.arctan_one]
      ring
    · have key := eq_of_slope_zero (F := fun t => Real.arctan t + Real.arctan t⁻¹)
        hq1
        (fun t ht => (hcont t (by
          have h1 := ht.1
          linarith)).continuousWithinAt)
        (fun t ht => hder t (by
          have h1 := ht.1
          linarith))

      linarith [key, hbase]
  · rcases eq_or_lt_of_le hq1 with rfl | hq1
    · rw [inv_one, Real.arctan_one]
      ring
    · have key := eq_of_slope_zero (F := fun t => Real.arctan t + Real.arctan t⁻¹)
        hq1
        (fun t ht => (hcont t (by
          have h1 := ht.1
          linarith)).continuousWithinAt)
        (fun t ht => hder t (by
          have h1 := ht.1
          linarith))

      linarith [key, hbase]

end Reductions

section Brackets

/-- `π` lower/upper at `1e-20` (matches `HOL26.pi_mem`). -/
def dPIlo20 : QR := ⟨314159265358979323846, 10 ^ 20 - 1⟩

/-- `π` upper. -/
def dPIhi20 : QR := ⟨314159265358979323847, 10 ^ 20 - 1⟩

theorem toQ_dPIlo20 : dPIlo20.toQ = (314159265358979323846 : ℚ) / 10 ^ 20 := by
  norm_num [dPIlo20, QR.toQ]

theorem toQ_dPIhi20 : dPIhi20.toQ = (314159265358979323847 : ℚ) / 10 ^ 20 := by
  norm_num [dPIhi20, QR.toQ]

theorem dPIlo20_mem : ((dPIlo20.toQ : ℚ) : ℝ) ≤ Real.pi := by
  rw [toQ_dPIlo20]
  exact_mod_cast HOL26.pi_mem.1

theorem dPIhi20_mem : Real.pi ≤ ((dPIhi20.toQ : ℚ) : ℝ) := by
  rw [toQ_dPIhi20]
  exact_mod_cast HOL26.pi_mem.2

/-- QR series, lower (order 19; Horner in `q²`). -/
def atanLoQR (q : QR) : QR :=
  let q2 := q.mul q
  q.mul ((⟨1, 0⟩ : QR).add (q2.mul ((⟨-1, 2⟩ : QR).add (q2.mul ((⟨1, 4⟩ : QR).add (q2.mul ((⟨-1, 6⟩ : QR).add (q2.mul ((⟨1, 8⟩ : QR).add (q2.mul ((⟨-1, 10⟩ : QR).add (q2.mul ((⟨1, 12⟩ : QR).add (q2.mul ((⟨-1, 14⟩ : QR).add (q2.mul ((⟨1, 16⟩ : QR).add (q2.mul ((⟨-1, 18⟩ : QR))))))))))))))))))))

/-- QR series, upper (order 17). -/
def atanHiQR (q : QR) : QR :=
  let q2 := q.mul q
  q.mul ((⟨1, 0⟩ : QR).add (q2.mul ((⟨-1, 2⟩ : QR).add (q2.mul ((⟨1, 4⟩ : QR).add (q2.mul ((⟨-1, 6⟩ : QR).add (q2.mul ((⟨1, 8⟩ : QR).add (q2.mul ((⟨-1, 10⟩ : QR).add (q2.mul ((⟨1, 12⟩ : QR).add (q2.mul ((⟨-1, 14⟩ : QR).add (q2.mul ((⟨1, 16⟩ : QR))))))))))))))))))

theorem atanLoQR_toQ (q : QR) : (atanLoQR q).toQ = HOL26.atanLoQ q.toQ := by
  simp only [atanLoQR, toQ_mul, toQ_add]
  simp only [HOL26.atanLoQ]
  norm_num [QR.toQ]
  ring

theorem atanHiQR_toQ (q : QR) : (atanHiQR q).toQ = HOL26.atanHiQ q.toQ := by
  simp only [atanHiQR, toQ_mul, toQ_add]
  simp only [HOL26.atanHiQ]
  norm_num [QR.toQ]
  ring

/-- `π/4` brackets. -/
def dPIlo4 : QR := dPIlo20.mul ⟨1, 3⟩
def dPIhi4 : QR := dPIhi20.mul ⟨1, 3⟩
/-- `π/2` brackets. -/
def dPIlo2 : QR := dPIlo20.mul ⟨1, 1⟩
def dPIhi2 : QR := dPIhi20.mul ⟨1, 1⟩

theorem toQ_dPIlo4 : dPIlo4.toQ = (314159265358979323846 : ℚ) / 10 ^ 20 / 4 := by
  rw [dPIlo4, toQ_mul, toQ_dPIlo20]
  norm_num [QR.toQ]

theorem toQ_dPIhi4 : dPIhi4.toQ = (314159265358979323847 : ℚ) / 10 ^ 20 / 4 := by
  rw [dPIhi4, toQ_mul, toQ_dPIhi20]
  norm_num [QR.toQ]

theorem toQ_dPIlo2 : dPIlo2.toQ = (314159265358979323846 : ℚ) / 10 ^ 20 / 2 := by
  rw [dPIlo2, toQ_mul, toQ_dPIlo20]
  norm_num [QR.toQ]

theorem toQ_dPIhi2 : dPIhi2.toQ = (314159265358979323847 : ℚ) / 10 ^ 20 / 2 := by
  rw [dPIhi2, toQ_mul, toQ_dPIhi20]
  norm_num [QR.toQ]

/-- The series bracket, valid for `0 ≤ q` (any size; tight for `q ≤ 3/7`). -/
def atanSeriesBrack (q : QR) : QI := ⟨atanLoQR q, atanHiQR q⟩

theorem mem_atanSeriesBrack (q : QR) (hq : (0:ℚ) ≤ q.toQ) :
    (atanSeriesBrack q).toQI.mem (Real.arctan ((q.toQ : ℚ) : ℝ)) := by
  constructor
  · have h1 : ((atanLoQR q).toQ : ℚ) = HOL26.atanLoQ q.toQ := atanLoQR_toQ q
    have h2 : (HOL26.atanLoQ q.toQ : ℝ) = HOL26.atanLo ((q.toQ : ℚ) : ℝ) :=
      HOL26.atanLoQ_cast q.toQ
    have h3 : HOL26.atanLo ((q.toQ : ℚ) : ℝ) ≤ Real.arctan ((q.toQ : ℚ) : ℝ) :=
      HOL26.atanLo_le_arctan_of_nonneg (by exact_mod_cast hq)
    have h4 : (((atanLoQR q).toQ : ℚ) : ℝ) ≤ Real.arctan ((q.toQ : ℚ) : ℝ) := by
      rw [h1]
      rw [← h2] at h3
      exact h3
    simpa [atanSeriesBrack, QI.toQI] using h4
  · have h1 : ((atanHiQR q).toQ : ℚ) = HOL26.atanHiQ q.toQ := atanHiQR_toQ q
    have h2 : (HOL26.atanHiQ q.toQ : ℝ) = HOL26.atanHi ((q.toQ : ℚ) : ℝ) :=
      HOL26.atanHiQ_cast q.toQ
    have h3 : Real.arctan ((q.toQ : ℚ) : ℝ) ≤ HOL26.atanHi ((q.toQ : ℚ) : ℝ) :=
      HOL26.arctan_le_atanHi_of_nonneg (by exact_mod_cast hq)
    have h4 : Real.arctan ((q.toQ : ℚ) : ℝ) ≤ (((atanHiQR q).toQ : ℚ) : ℝ) := by
      rw [h1]
      rw [← h2] at h3
      exact h3
    simpa [atanSeriesBrack, QI.toQI] using h4

/-- Shifted bracket for `3/7 < q ≤ 1`: `π/4 + arctan((q−1)/(q+1))`. -/
def atanShiftBrack (q : QR) : QI :=
  let s := (q.sub ⟨1, 0⟩).mul (q.add ⟨1, 0⟩).inv
  ⟨dPIlo4.sub (atanHiQR s.neg), dPIhi4.sub (atanLoQR s.neg)⟩

/-- Reciprocal bracket for `q > 1`: `π/2 − arctan(q⁻¹)`, with the inner
bracket chosen by size. -/
def atanRecipBrack (q : QR) : QI :=
  let s := q.inv
  let r := if s.le ⟨3, 6⟩ then atanSeriesBrack s else atanShiftBrack s
  ⟨dPIlo2.sub r.hi, dPIhi2.sub r.lo⟩

/-- Nonnegative-argument worker. -/
def atanBrackNN (q : QR) : QI :=
  if q.le ⟨3, 6⟩ then atanSeriesBrack q
  else if q.le ⟨1, 0⟩ then atanShiftBrack q
  else atanRecipBrack q

/-- The full atan bracket at a rational point. -/
def atanBrack (q : QR) : QI :=
  if q.n < 0 then (atanBrackNN q.neg).neg else atanBrackNN q

theorem shift_s_toQ (q : QR) :
    ((q.sub ⟨1, 0⟩).mul (q.add ⟨1, 0⟩).inv).toQ = (q.toQ - 1) / (q.toQ + 1) := by
  rw [toQ_mul, toQ_sub, toQ_inv, toQ_add, div_eq_mul_inv]
  norm_num [QR.toQ]

theorem dPIlo4_le : ((dPIlo4.toQ : ℚ) : ℝ) ≤ Real.pi / 4 := by
  have h : ((dPIlo4.toQ : ℚ) : ℝ) = ((dPIlo20.toQ : ℚ) : ℝ) / 4 := by
    rw [toQ_dPIlo4, toQ_dPIlo20]
    push_cast
    ring
  rw [h]
  linarith [dPIlo20_mem]

theorem dPIhi4_ge : Real.pi / 4 ≤ ((dPIhi4.toQ : ℚ) : ℝ) := by
  have h : ((dPIhi4.toQ : ℚ) : ℝ) = ((dPIhi20.toQ : ℚ) : ℝ) / 4 := by
    rw [toQ_dPIhi4, toQ_dPIhi20]
    push_cast
    ring
  rw [h]
  linarith [dPIhi20_mem]

theorem dPIlo2_le : ((dPIlo2.toQ : ℚ) : ℝ) ≤ Real.pi / 2 := by
  have h : ((dPIlo2.toQ : ℚ) : ℝ) = ((dPIlo20.toQ : ℚ) : ℝ) / 2 := by
    rw [toQ_dPIlo2, toQ_dPIlo20]
    push_cast
    ring
  rw [h]
  linarith [dPIlo20_mem]

theorem dPIhi2_ge : Real.pi / 2 ≤ ((dPIhi2.toQ : ℚ) : ℝ) := by
  have h : ((dPIhi2.toQ : ℚ) : ℝ) = ((dPIhi20.toQ : ℚ) : ℝ) / 2 := by
    rw [toQ_dPIhi2, toQ_dPIhi20]
    push_cast
    ring
  rw [h]
  linarith [dPIhi20_mem]

theorem mem_atanShiftBrack (q : QR) (hq0 : (0:ℚ) ≤ q.toQ) (hq1 : q.toQ ≤ 1) :
    (atanShiftBrack q).toQI.mem (Real.arctan ((q.toQ : ℚ) : ℝ)) := by
  have hq1' : ((q.toQ : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hq1
  have hq0' : (0:ℝ) ≤ ((q.toQ : ℚ) : ℝ) := by exact_mod_cast hq0
  set s : QR := (q.sub ⟨1, 0⟩).mul (q.add ⟨1, 0⟩).inv with hsdef
  have hsQ : s.toQ = (q.toQ - 1) / (q.toQ + 1) := shift_s_toQ q
  have hsQR : ((s.toQ : ℚ) : ℝ) = (((q.toQ : ℚ) : ℝ) - 1) / (((q.toQ : ℚ) : ℝ) + 1) := by
    rw [hsQ]
    push_cast
    ring
  have hsneg : ((s.toQ : ℚ) : ℝ) ≤ 0 := by
    rw [hsQR]
    apply div_nonpos_of_nonpos_of_nonneg
    · linarith
    · linarith
  have hsnegQ : (0:ℚ) ≤ s.neg.toQ := by
    rw [toQ_neg]
    have : s.toQ ≤ 0 := by exact_mod_cast hsneg
    linarith
  have hser := mem_atanSeriesBrack s.neg hsnegQ
  have hnegval : ((s.neg.toQ : ℚ) : ℝ) = -((s.toQ : ℚ) : ℝ) := by
    rw [toQ_neg]
    push_cast
    ring
  rw [hnegval] at hser
  have hshift : Real.arctan ((q.toQ : ℚ) : ℝ)
      = Real.pi / 4 + Real.arctan ((s.toQ : ℚ) : ℝ) := by
    rw [atan_shift _ hq0', ← hsQR]
  have hodd : Real.arctan ((s.toQ : ℚ) : ℝ)
      = -Real.arctan (-((s.toQ : ℚ) : ℝ)) := by
    have h2 := Real.arctan_neg ((s.toQ : ℚ) : ℝ)
    linarith [h2]
  have hnegv : ((s.neg.toQ : ℚ) : ℝ) = -((s.toQ : ℚ) : ℝ) := hnegval
  rw [hshift, hodd]
  constructor
  · have h1 : (((dPIlo4.sub (atanHiQR s.neg)).toQ : ℚ) : ℝ)
        = ((dPIlo4.toQ : ℚ) : ℝ) - (((atanHiQR s.neg).toQ : ℚ) : ℝ) := by
      rw [toQ_sub]
      push_cast
      ring
    have h2 : Real.arctan (-((s.toQ : ℚ) : ℝ))
        ≤ (((atanHiQR s.neg).toQ : ℚ) : ℝ) := hser.2
    have h3 := dPIlo4_le
    show (((dPIlo4.sub (atanHiQR s.neg)).toQ : ℚ) : ℝ)
        ≤ Real.pi / 4 + -Real.arctan (-((s.toQ : ℚ) : ℝ))
    rw [h1]
    linarith
  · have h1 : (((dPIhi4.sub (atanLoQR s.neg)).toQ : ℚ) : ℝ)
        = ((dPIhi4.toQ : ℚ) : ℝ) - (((atanLoQR s.neg).toQ : ℚ) : ℝ) := by
      rw [toQ_sub]
      push_cast
      ring
    have h2 : (((atanLoQR s.neg).toQ : ℚ) : ℝ)
        ≤ Real.arctan (-((s.toQ : ℚ) : ℝ)) := hser.1
    have h3 := dPIhi4_ge
    show Real.pi / 4 + -Real.arctan (-((s.toQ : ℚ) : ℝ))
        ≤ (((dPIhi4.sub (atanLoQR s.neg)).toQ : ℚ) : ℝ)
    rw [h1]
    linarith

theorem mem_atanRecipBrack (q : QR) (hq1 : (1:ℚ) < q.toQ) :
    (atanRecipBrack q).toQI.mem (Real.arctan ((q.toQ : ℚ) : ℝ)) := by
  have hq0 : (0:ℚ) ≤ q.toQ := by linarith
  have hq0' : (0:ℝ) < ((q.toQ : ℚ) : ℝ) := by
    have : (1:ℝ) < ((q.toQ : ℚ) : ℝ) := by exact_mod_cast hq1
    linarith
  set s : QR := q.inv with hsdef
  have hsQ : s.toQ = (q.toQ)⁻¹ := toQ_inv q
  have hsQR : ((s.toQ : ℚ) : ℝ) = (((q.toQ : ℚ) : ℝ))⁻¹ := by
    rw [hsQ]
    push_cast
    ring
  have hs0 : (0:ℚ) ≤ s.toQ := by
    rw [hsQ]
    have : (0:ℚ) < q.toQ := by linarith
    exact le_of_lt (inv_pos_of_pos this)
  have hrec : Real.arctan ((q.toQ : ℚ) : ℝ)
      = Real.pi / 2 - Real.arctan ((s.toQ : ℚ) : ℝ) := by
    rw [hsQR]
    exact atan_recip _ hq0'
  by_cases hle : s.le ⟨3, 6⟩ = true
  · have hser := mem_atanSeriesBrack s hs0
    have h1 : (((dPIlo2.sub (atanSeriesBrack s).hi).toQ : ℚ) : ℝ)
        = ((dPIlo2.toQ : ℚ) : ℝ) - (((atanSeriesBrack s).toQI.hi : ℚ) : ℝ) := by
      simp only [QI.toQI]
      rw [toQ_sub]
      push_cast
      ring
    have h2 : (((dPIhi2.sub (atanSeriesBrack s).lo).toQ : ℚ) : ℝ)
        = ((dPIhi2.toQ : ℚ) : ℝ) - (((atanSeriesBrack s).toQI.lo : ℚ) : ℝ) := by
      simp only [QI.toQI]
      rw [toQ_sub]
      push_cast
      ring
    constructor
    · show (((dPIlo2.sub (if s.le ⟨3, 6⟩ then atanSeriesBrack s
          else atanShiftBrack s).hi).toQ : ℚ) : ℝ) ≤ Real.arctan ((q.toQ : ℚ) : ℝ)
      rw [if_pos hle, h1, hrec]
      linarith [hser.2, dPIlo2_le]
    · show Real.arctan ((q.toQ : ℚ) : ℝ)
          ≤ (((dPIhi2.sub (if s.le ⟨3, 6⟩ then atanSeriesBrack s
          else atanShiftBrack s).lo).toQ : ℚ) : ℝ)
      rw [if_pos hle, h2, hrec]
      linarith [hser.1, dPIhi2_ge]
  · have hs1 : s.toQ ≤ 1 := by
      rw [hsQ]
      have hq1' : (1:ℚ) < q.toQ := hq1
      have : (0:ℚ) < q.toQ := by linarith
      rw [inv_le_one_iff₀]
      right
      exact le_of_lt hq1'
    have hser := mem_atanShiftBrack s hs0 hs1
    have h1 : (((dPIlo2.sub (atanShiftBrack s).hi).toQ : ℚ) : ℝ)
        = ((dPIlo2.toQ : ℚ) : ℝ) - (((atanShiftBrack s).toQI.hi : ℚ) : ℝ) := by
      simp only [QI.toQI]
      rw [toQ_sub]
      push_cast
      ring
    have h2 : (((dPIhi2.sub (atanShiftBrack s).lo).toQ : ℚ) : ℝ)
        = ((dPIhi2.toQ : ℚ) : ℝ) - (((atanShiftBrack s).toQI.lo : ℚ) : ℝ) := by
      simp only [QI.toQI]
      rw [toQ_sub]
      push_cast
      ring
    constructor
    · show (((dPIlo2.sub (if s.le ⟨3, 6⟩ then atanSeriesBrack s
          else atanShiftBrack s).hi).toQ : ℚ) : ℝ) ≤ Real.arctan ((q.toQ : ℚ) : ℝ)
      rw [if_neg hle, h1, hrec]
      linarith [hser.2, dPIlo2_le]
    · show Real.arctan ((q.toQ : ℚ) : ℝ)
          ≤ (((dPIhi2.sub (if s.le ⟨3, 6⟩ then atanSeriesBrack s
          else atanShiftBrack s).lo).toQ : ℚ) : ℝ)
      rw [if_neg hle, h2, hrec]
      linarith [hser.1, dPIhi2_ge]

theorem mem_atanBrackNN (q : QR) (hq : (0:ℚ) ≤ q.toQ) :
    (atanBrackNN q).toQI.mem (Real.arctan ((q.toQ : ℚ) : ℝ)) := by
  by_cases h1 : q.le ⟨3, 6⟩ = true
  · have hq37 : q.toQ ≤ 3 / 7 := by
      have h := (toQ_le q ⟨3, 6⟩).mp h1
      rwa [show ((⟨3, 6⟩ : QR).toQ) = 3 / 7 by norm_num [QR.toQ]] at h
    rw [atanBrackNN, if_pos h1]
    exact mem_atanSeriesBrack q hq
  · by_cases h2 : q.le ⟨1, 0⟩ = true
    · have hq1 : q.toQ ≤ 1 := by
        have h := (toQ_le q ⟨1, 0⟩).mp h2
        rwa [show ((⟨1, 0⟩ : QR).toQ) = 1 by norm_num [QR.toQ]] at h
      rw [atanBrackNN, if_neg h1, if_pos h2]
      exact mem_atanShiftBrack q hq hq1
    · have hq1 : (1:ℚ) < q.toQ := by
        have h : ¬ q.toQ ≤ 1 := by
          intro hc
          exact h2 ((toQ_le q ⟨1, 0⟩).mpr (by
            rwa [show ((⟨1, 0⟩ : QR).toQ) = 1 by norm_num [QR.toQ]]))
        exact not_le.mp h
      rw [atanBrackNN, if_neg h1, if_neg h2]
      exact mem_atanRecipBrack q hq1

theorem mem_atanBrack (q : QR) :
    (atanBrack q).toQI.mem (Real.arctan ((q.toQ : ℚ) : ℝ)) := by
  by_cases h : q.n < 0
  · rw [atanBrack, if_pos h]
    have hneg : (0:ℚ) ≤ q.neg.toQ := by
      rw [toQ_neg]
      have : q.toQ < 0 := by
        have h' : (q.n : ℚ) < 0 := by exact_mod_cast h
        rw [QR.toQ]
        have hd : (0:ℚ) < (q.d : ℚ) + 1 := by positivity
        exact div_neg_of_neg_of_pos h' hd
      linarith
    have hm := mem_atanBrackNN q.neg hneg
    have hval : ((q.neg.toQ : ℚ) : ℝ) = -((q.toQ : ℚ) : ℝ) := by
      rw [toQ_neg]
      push_cast
      ring
    rw [hval] at hm
    have hodd : Real.arctan ((q.toQ : ℚ) : ℝ)
        = -Real.arctan (-((q.toQ : ℚ) : ℝ)) := by
      have h2 := Real.arctan_neg ((q.toQ : ℚ) : ℝ)
      linarith [h2]
    rw [show (atanBrackNN q.neg).neg = qneg (atanBrackNN q.neg) from rfl]
    rw [hodd]
    exact mem_qneg hm
  · rw [atanBrack, if_neg h]
    have hq : (0:ℚ) ≤ q.toQ := by
      have h' : (0:ℚ) ≤ (q.n : ℚ) := by
        have : (0:ℤ) ≤ q.n := by
          by_contra hc
          exact h (by omega)
        exact_mod_cast this
      rw [QR.toQ]
      have hd : (0:ℚ) < (q.d : ℚ) + 1 := by positivity
      exact div_nonneg h' (le_of_lt hd)
    exact mem_atanBrackNN q hq

end Brackets

section DihEncl

/-- dih enclosure: `P = 4·x_i·D`, sqrt bracket searched from the
certificate, `u = (−d4)·sp⁻¹`, atan by monotonicity. -/
def dihEncl (xiv D d4 : QI) (brs : List QI) : Option QI :=
  let P := qscale ⟨4, 0⟩ (qmul xiv D)
  match brs.find? (fun V => dSqrtOK P V) with
  | none => none
  | some sp =>
    some (roundQI ⟨dPIlo2.add (atanBrack (qmul (qneg d4) (qinv sp)).lo).lo,
      dPIhi2.add (atanBrack (qmul (qneg d4) (qinv sp)).hi).hi⟩)

theorem dihEncl_sound (i : Fin 3) (x : Fin 6 → ℝ) (h : GoodAt i x)
    (xiv D d4 V : QI) (brs : List QI)
    (hx : xiv.toQI.mem (x (ax i)))
    (hD : D.toQI.mem (Df x)) (hd4 : d4.toQI.mem (d4f i x))
    (hencl : dihEncl xiv D d4 brs = some V) :
    V.toQI.mem (dihF i x) := by
  simp only [dihEncl] at hencl
  split at hencl
  · exact absurd hencl (by simp)
  · rename_i sp hfind
    obtain rfl := Option.some_injective _ hencl
    have hok : dSqrtOK (qscale ⟨4, 0⟩ (qmul xiv D)) sp = true := List.find?_some hfind
    have hP : (qscale ⟨4, 0⟩ (qmul xiv D)).toQI.mem (Pf i x) := by
      have h1 := mem_qscale ⟨4, 0⟩ (mem_qmul hx hD)
      have h4 : ((⟨4, 0⟩ : QR).toQ : ℝ) = 4 := by norm_num [QR.toQ]
      rw [h4] at h1
      have hval : (4:ℝ) * (x (ax i) * Df x) = Pf i x := by
        simp only [Pf]
        ring
      rwa [hval] at h1
    have hside : SqrtSide (qscale ⟨4, 0⟩ (qmul xiv D)) sp := dSqrtOK_sound hok
    have hspmem : sp.toQI.mem (Real.sqrt (Pf i x)) := by
      apply sqrtV_mem (I := (qscale ⟨4, 0⟩ (qmul xiv D)).toQI) (V := sp.toQI)
        (by exact_mod_cast hside.lo_pos) (le_of_lt hside.Vlo_pos)
        (hside.Vlo_pos.le.trans hside.Vlo_hi) hside.sq_lo hside.hi_sq
      exact hP
    have hsp_pos : (0:ℚ) < sp.toQI.lo := hside.Vlo_pos
    have humem : (qmul (qneg d4) (qinv sp)).toQI.mem
        (-(d4f i x) / Real.sqrt (Pf i x)) := by
      have h1 := mem_qmul (mem_qneg hd4) (mem_qinv hspmem (Or.inl hsp_pos))
      have hval : -(d4f i x) * (Real.sqrt (Pf i x))⁻¹
          = -(d4f i x) / Real.sqrt (Pf i x) := by
        rw [div_eq_mul_inv]
      rwa [hval] at h1
    apply mem_roundQI
    set u := qmul (qneg d4) (qinv sp) with hu
    have hulo := humem.1
    have huhi := humem.2
    have hmono := Real.arctan_strictMono.monotone
    have hbrlo := mem_atanBrack u.lo
    have hbrhi := mem_atanBrack u.hi
    have hdih : dihF i x = Real.pi / 2 + Real.arctan (-(d4f i x) / Real.sqrt (Pf i x)) :=
      rfl
    constructor
    · have h1 : (((dPIlo2.add (atanBrack u.lo).lo).toQ : ℚ) : ℝ)
          = ((dPIlo2.toQ : ℚ) : ℝ) + (((atanBrack u.lo).lo.toQ : ℚ) : ℝ) := by
        rw [toQ_add]
        push_cast
        ring
      have h2 : ((dPIlo2.toQ : ℚ) : ℝ) ≤ Real.pi / 2 := dPIlo2_le
      have h3 : (((atanBrack u.lo).lo.toQ : ℚ) : ℝ)
          ≤ Real.arctan ((u.lo.toQ : ℚ) : ℝ) := hbrlo.1
      have h4 : Real.arctan ((u.lo.toQ : ℚ) : ℝ)
          ≤ Real.arctan (-(d4f i x) / Real.sqrt (Pf i x)) := hmono hulo
      show (((dPIlo2.add (atanBrack u.lo).lo).toQ : ℚ) : ℝ) ≤ dihF i x
      rw [hdih, h1]
      linarith
    · have h1 : (((dPIhi2.add (atanBrack u.hi).hi).toQ : ℚ) : ℝ)
          = ((dPIhi2.toQ : ℚ) : ℝ) + (((atanBrack u.hi).hi.toQ : ℚ) : ℝ) := by
        rw [toQ_add]
        push_cast
        ring
      have h2 : Real.pi / 2 ≤ ((dPIhi2.toQ : ℚ) : ℝ) := dPIhi2_ge
      have h3 : Real.arctan ((u.hi.toQ : ℚ) : ℝ)
          ≤ (((atanBrack u.hi).hi.toQ : ℚ) : ℝ) := hbrhi.2
      have h4 : Real.arctan (-(d4f i x) / Real.sqrt (Pf i x))
          ≤ Real.arctan ((u.hi.toQ : ℚ) : ℝ) := hmono huhi
      show dihF i x ≤ (((dPIhi2.add (atanBrack u.hi).hi).toQ : ℚ) : ℝ)
      rw [hdih, h1]
      linarith

end DihEncl

#print axioms atan_shift
#print axioms atan_recip
#print axioms mem_atanBrack
#print axioms dihEncl_sound

end Hess829
end Kepler.Text.TaylorSecond
