/-
Kepler.Text.TaylorSecond.Hess829.CheckF2C — lane `829-f2c-checker-w1` (2026-12-04).

The **hypothesis-carrying f2 checker** of the 829 channel: on the region
`{f1 ≥ 0}` the disjunct `f1 = 4 x₀ Δ − (833/1000) δ4₁² ≥ 0` implies a
certified lower bound for `Δ` (C1) and for every dihedral angle (C2/C3);
with `ρ > 0` this turns `f2 = π(1+c1) − 0.026 − Σ ρ_k dih_k` into a closed
rational form:

    f2 ≤ C − Σ_k ρlo_k · L_k            (C = π(1+c1) − 0.026)

Numerical source (`829-aware-m4-w1/scripts/ctx829.py`, `scan_aware_m4.aware_upper`):

  C1   Δ ≥ lb := (833/1000)·dlo²/(4·hi x₀)          (`f1 ≥ 0`, `δ4₁ ≥ dlo > 0`)
  C2   dih₀ ≥ θ := atan(√(833/1000))                (`π/2 + atan(−1/√b)` form)
  C3   δ4_k > 0 : dih_k ≥ π/2 + atan(−d4hi_k/√(4·lo x_k·lb))
       δ4_k ≤ 0 : dih_k ≥ π/2 + atan(−d4hi_k/√(4·hi x_k·Dhi))
  ρ    ρ(x_k) ≥ 1 + c1lo·(√(lo x_k) − 2)·(25/13)    (needs `lo x_k ≥ 4`)

Differences from the float engine (both *tighten*; §2 of `Evidence.md`):
* the sign region `δ4_k ≤ 0` is a real lower-bound channel here (`dih_k ≥ π/2`),
  which the float engine dropped — it is what closes the tight aware leaves;
* that branch needs the Δ **upper** bound (`√(4·x_k·Δ) ≤ √(4·hi x_k·Dhi)`);
  substituting the lower bound there is unsound (probe in `Evidence.md` §2.2).

Checker shape: δ4_k atoms by `pevT1D 1`, the Δ atom by `pevT1D 2`; every
verdict is an exact rational comparison (`QR`/`QI` layer); acceptance is the
Bool guard `f2cOk`.

Soundness `checkF2C_sound`:
`checkF2C bx = some c → ∀ x ∈ bx.set, 0 ≤ f1F x → f2F x < 0`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Hess829.Checker
import Kepler.Text.TaylorSecond.Hess829.CheckF1

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet
open Filter
open scoped Topology ContDiff

set_option autoImplicit false

/-! ## Rational floor/ceil square roots -/

/-- `⌊√q⌋` on the grid of `q`'s own denominator: `s = √⌊n(d+1)⌋/(d+1)`
satisfies `s² ≤ q` and `s ≥ 0` (and `0` for `q < 0`). -/
def qsqrtDown (q : QR) : QR :=
  if q.n < 0 then ⟨0, 0⟩
  else ⟨(Nat.sqrt (q.n.toNat * (q.d + 1)) : Int), q.d⟩

/-- Ceiling root of a natural number on the integer grid. -/
def ceilSqrt (m : ℕ) : ℕ :=
  if Nat.sqrt m * Nat.sqrt m < m then Nat.sqrt m + 1 else Nat.sqrt m

theorem ceilSqrt_sq_ge (m : ℕ) : m ≤ ceilSqrt m * ceilSqrt m := by
  unfold ceilSqrt
  split
  · exact le_of_lt (Nat.lt_succ_sqrt m)
  · rename_i h
    omega

/-- `⌈√q⌉` on the grid: `q ≤ s²` and `s ≥ 0` (and `0` for `q ≤ 0`). -/
def qsqrtUp (q : QR) : QR :=
  if q.n ≤ 0 then ⟨0, 0⟩
  else ⟨(ceilSqrt (q.n.toNat * (q.d + 1)) : Int), q.d⟩

theorem qsqrtDown_nonneg (q : QR) : (0:ℚ) ≤ (qsqrtDown q).toQ := by
  unfold qsqrtDown
  split
  · simp [QR.toQ]
  · simp only [QR.toQ]
    have h1 : (0:ℚ) ≤ ((Nat.sqrt (q.n.toNat * (q.d + 1)) : Int) : ℚ) := by
      have h : (0:Int) ≤ (Nat.sqrt (q.n.toNat * (q.d + 1)) : Int) := by
        exact_mod_cast Nat.zero_le _
      exact_mod_cast h
    have h2 : (0:ℚ) < ((q.d : ℚ) + 1) := by positivity
    exact div_nonneg h1 (le_of_lt h2)

theorem qsqrtUp_nonneg (q : QR) : (0:ℚ) ≤ (qsqrtUp q).toQ := by
  unfold qsqrtUp
  split
  · simp [QR.toQ]
  · simp only [QR.toQ]
    have h1 : (0:ℚ) ≤ ((ceilSqrt (q.n.toNat * (q.d + 1)) : Int) : ℚ) := by
      have h : (0:Int) ≤ (ceilSqrt (q.n.toNat * (q.d + 1)) : Int) := by
        exact_mod_cast Nat.zero_le _
      exact_mod_cast h
    have h2 : (0:ℚ) < ((q.d : ℚ) + 1) := by positivity
    exact div_nonneg h1 (le_of_lt h2)

/-- Grid-sqrt core (floor side): `s² ≤ m` gives `(s/(d+1))² ≤ m/(d+1)²`. -/
private theorem grid_sqrt_le {s m : ℕ} (d : ℕ) (h : s * s ≤ m) :
    ((s : ℚ) / ((d : ℚ) + 1)) ^ 2 ≤ (m : ℚ) / ((d : ℚ) + 1) ^ 2 := by
  have hd : (0:ℚ) < ((d : ℚ) + 1) ^ 2 := by positivity
  have h1 : ((s : ℚ)) ^ 2 ≤ (m : ℚ) := by
    have h2 : ((s * s : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast h
    have h3 : ((s * s : ℕ) : ℚ) = ((s : ℚ)) ^ 2 := by push_cast; ring
    rwa [h3] at h2
  rw [div_pow]
  gcongr

/-- Grid-sqrt core (ceil side): `m ≤ s²` gives `m/(d+1)² ≤ (s/(d+1))²`. -/
private theorem grid_sqrt_ge {s m : ℕ} (d : ℕ) (h : m ≤ s * s) :
    (m : ℚ) / ((d : ℚ) + 1) ^ 2 ≤ ((s : ℚ) / ((d : ℚ) + 1)) ^ 2 := by
  have hd : (0:ℚ) < ((d : ℚ) + 1) ^ 2 := by positivity
  have h1 : (m : ℚ) ≤ ((s : ℚ)) ^ 2 := by
    have h2 : (m : ℚ) ≤ ((s * s : ℕ) : ℚ) := by exact_mod_cast h
    have h3 : ((s * s : ℕ) : ℚ) = ((s : ℚ)) ^ 2 := by push_cast; ring
    rwa [h3] at h2
  rw [div_pow]
  gcongr

private theorem natAbs_cast {z : ℤ} (h : 0 ≤ z) : (z.toNat : ℚ) = (z : ℚ) := by
  have h1 : (z.toNat : ℤ) = z := Int.toNat_of_nonneg h
  calc (z.toNat : ℚ) = ((z.toNat : ℤ) : ℚ) := by norm_cast
    _ = (z : ℚ) := by rw [h1]

theorem qsqrtDown_sq_le {q : QR} (hq : (0:ℚ) ≤ q.toQ) : (qsqrtDown q).toQ ^ 2 ≤ q.toQ := by
  unfold qsqrtDown
  split
  · rename_i hn
    have hn' : (q.n : ℚ) < 0 := by exact_mod_cast hn
    have hd : (0:ℚ) < (q.d : ℚ) + 1 := by positivity
    have hneg : (q.n : ℚ) / ((q.d : ℚ) + 1) < 0 := div_neg_of_neg_of_pos hn' hd
    exact absurd hq (not_le.mpr hneg)
  · rename_i hn
    have hn' : (0:ℤ) ≤ q.n := by omega
    have hnabs := natAbs_cast hn'
    have hd : (0:ℚ) < (q.d : ℚ) + 1 := by positivity
    have hgrid := grid_sqrt_le q.d (Nat.sqrt_le (q.n.toNat * (q.d + 1)))
    have hmcast : (((q.n.toNat * (q.d + 1) : ℕ)) : ℚ) / ((q.d : ℚ) + 1) ^ 2
        = (q.n : ℚ) / ((q.d : ℚ) + 1) := by
      push_cast [hnabs]
      field_simp
    rw [hmcast] at hgrid
    exact hgrid

theorem qsqrtUp_sq_ge (q : QR) : q.toQ ≤ (qsqrtUp q).toQ ^ 2 := by
  by_cases h : q.n ≤ 0
  · have hq : q.toQ ≤ 0 := by
      simp only [QR.toQ]
      exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (by positivity)
    have hval : (qsqrtUp q).toQ = 0 := by
      simp only [qsqrtUp, if_pos h, QR.toQ]
      norm_num
    rw [hval]
    simpa using hq
  · push Not at h
    have hnabs := natAbs_cast (le_of_lt h)
    have hval : (qsqrtUp q).toQ
        = ((ceilSqrt (q.n.toNat * (q.d + 1)) : ℕ) : ℚ) / ((q.d : ℚ) + 1) := by
      simp only [qsqrtUp, if_neg (not_le.mpr h), QR.toQ, Int.cast_natCast]
    rw [hval]
    simp only [QR.toQ]
    have hd : (0:ℚ) < (q.d : ℚ) + 1 := by positivity
    have hd1 : (0:ℚ) < ((q.d : ℚ) + 1) ^ 2 := by positivity
    have h1 : (q.n : ℚ) * ((q.d : ℚ) + 1)
        ≤ ((ceilSqrt (q.n.toNat * (q.d + 1)) : ℕ) : ℚ) ^ 2 := by
      have hh := ceilSqrt_sq_ge (q.n.toNat * (q.d + 1))
      have h2 : (((q.n.toNat * (q.d + 1) : ℕ)) : ℚ)
          ≤ (((ceilSqrt (q.n.toNat * (q.d + 1)) * ceilSqrt (q.n.toNat * (q.d + 1)) : ℕ)) : ℚ) := by
        exact_mod_cast hh
      have h3 : (q.n : ℚ) * ((q.d : ℚ) + 1) = (((q.n.toNat * (q.d + 1) : ℕ)) : ℚ) := by
        push_cast [hnabs]; ring
      have h4 : (((ceilSqrt (q.n.toNat * (q.d + 1)) * ceilSqrt (q.n.toNat * (q.d + 1)) : ℕ)) : ℚ)
          = ((ceilSqrt (q.n.toNat * (q.d + 1)) : ℕ) : ℚ) ^ 2 := by push_cast; ring
      rw [h4] at h2
      rwa [h3]
    rw [div_pow, le_div_iff₀ hd1]
    have h2 : (q.n : ℚ) / ((q.d : ℚ) + 1) * ((q.d : ℚ) + 1) ^ 2
        = (q.n : ℚ) * ((q.d : ℚ) + 1) := by
      field_simp
    rw [h2]
    exact h1

/-- From `4 ≤ q` the floor root is at least `2`. -/
theorem two_le_qsqrtDown {q : QR} (h4 : (4:ℚ) ≤ q.toQ) :
    (2:ℚ) ≤ (qsqrtDown q).toQ := by
  have hq0 : ¬ q.n < 0 := by
    intro h
    have h1 : (q.n : ℚ) < 0 := by exact_mod_cast h
    have hd : (0:ℚ) < (q.d : ℚ) + 1 := by positivity
    have h2 : (q.n : ℚ) / ((q.d : ℚ) + 1) < 0 := div_neg_of_neg_of_pos h1 hd
    have h3 : (q.n : ℚ) / ((q.d : ℚ) + 1) = q.toQ := rfl
    linarith [h4, h3]
  unfold qsqrtDown
  rw [if_neg hq0]
  simp only [QR.toQ]
  have hd : (0:ℚ) < (q.d : ℚ) + 1 := by positivity
  have hq : (4:ℚ) ≤ (q.n : ℚ) / ((q.d : ℚ) + 1) := h4
  have hmul : 4 * ((q.d : ℚ) + 1) ≤ (q.n : ℚ) := by
    rw [le_div_iff₀ hd] at hq
    linarith
  have hn0 : (0:ℤ) ≤ q.n := by
    have h0 : (0:ℚ) ≤ (q.n : ℚ) := by
      have hp : (0:ℚ) < 4 * ((q.d : ℚ) + 1) := by positivity
      linarith
    exact_mod_cast h0
  have hnabs : (q.n.toNat : ℚ) = (q.n : ℚ) := natAbs_cast hn0
  have hmulN : 4 * (q.d + 1) ≤ q.n.toNat := by
    have hc : ((4 * (q.d + 1) : ℕ) : ℚ) ≤ (q.n.toNat : ℚ) := by
      rw [hnabs]; push_cast; linarith
    exact_mod_cast hc
  have hsq : (2 * (q.d + 1)) * (2 * (q.d + 1)) ≤ q.n.toNat * (q.d + 1) := by
    have he : 2 * (q.d + 1) * (2 * (q.d + 1)) = 4 * (q.d + 1) * (q.d + 1) := by ring
    rw [he]
    exact Nat.mul_le_mul_right _ hmulN
  have h2 : 2 * (q.d + 1) ≤ Nat.sqrt (q.n.toNat * (q.d + 1)) := by
    rw [Nat.le_sqrt]
    exact hsq
  have hkey : (2:ℚ) ≤ ((Nat.sqrt (q.n.toNat * (q.d + 1)) : ℕ) : ℚ) / ((q.d : ℚ) + 1) := by
    rw [le_div_iff₀ hd]
    have hc : ((2 * (q.d + 1) : ℕ) : ℚ) ≤ ((Nat.sqrt (q.n.toNat * (q.d + 1)) : ℕ) : ℚ) := by
      exact_mod_cast h2
    push_cast at hc ⊢
    linarith
  simpa only [Int.cast_natCast] using hkey

/-! ## The `θ` constant: a rational lower bound of `atan √(833/1000)` -/

/-- `s = ⌊√(833/1000)·2^128⌋ / 2^128` — a rational with `s² ≤ 833/1000`. -/
def dSqrtB : QR := ⟨310571747483064516416690188324416842041, 2 ^ 128 - 1⟩

theorem dSqrtB_real : ((dSqrtB.toQ : ℚ) : ℝ)
    = 310571747483064516416690188324416842041 / 2 ^ 128 := by
  simp only [dSqrtB, QR.toQ]
  push_cast
  norm_num

theorem dSqrtB_sq_le : ((dSqrtB.toQ : ℚ) : ℝ) ^ 2 ≤ (833:ℝ)/1000 := by
  rw [dSqrtB_real]
  norm_num

theorem dSqrtB_pos : (0:ℚ) < dSqrtB.toQ := by
  simp only [dSqrtB, QR.toQ]
  norm_num

/-- `u₀ = −1/s`. -/
def dThetaU : QR := (⟨-1, 0⟩ : QR).mul dSqrtB.inv

theorem dThetaU_toQ : dThetaU.toQ = -1 / dSqrtB.toQ := by
  have h1 : (⟨-1, 0⟩ : QR).toQ = (-1:ℚ) := by norm_num [QR.toQ]
  have h2 : (dSqrtB.inv).toQ = (dSqrtB.toQ)⁻¹ := toQ_inv dSqrtB
  rw [dThetaU, toQ_mul, h1, h2, div_eq_mul_inv]

/-- `θ = π/2_lo + ⌊atan(−1/s)⌋` — a rational lower bound of `atan √(833/1000)`. -/
def thetaQR : QR := dPIlo2.add (atanBrack dThetaU).lo

theorem thetaQR_le_sqrt : ((thetaQR.toQ : ℚ) : ℝ) ≤ Real.arctan (Real.sqrt ((833:ℝ)/1000)) := by
  have hb0 : (0:ℝ) < (833:ℝ)/1000 := by norm_num
  have hs0 : (0:ℚ) < dSqrtB.toQ := dSqrtB_pos
  have hsR : (0:ℝ) < ((dSqrtB.toQ : ℚ) : ℝ) := by exact_mod_cast hs0
  have hsqR : ((dSqrtB.toQ : ℚ) : ℝ) ^ 2 ≤ (833:ℝ)/1000 := dSqrtB_sq_le
  have hsb : ((dSqrtB.toQ : ℚ) : ℝ) ≤ Real.sqrt ((833:ℝ)/1000) :=
    Real.le_sqrt_of_sq_le hsqR
  have hsbinv : 1 / Real.sqrt ((833:ℝ)/1000) ≤ 1 / ((dSqrtB.toQ : ℚ) : ℝ) :=
    one_div_le_one_div_of_le hsR hsb
  have hu : -(1 / ((dSqrtB.toQ : ℚ) : ℝ)) ≤ -(1 / Real.sqrt ((833:ℝ)/1000)) := by linarith
  have hmem := mem_atanBrack dThetaU
  have hcast : ((dThetaU.toQ : ℚ) : ℝ) = -(1 / ((dSqrtB.toQ : ℚ) : ℝ)) := by
    rw [dThetaU_toQ]
    push_cast
    ring
  have h1 : ((thetaQR.toQ : ℚ) : ℝ)
      = ((dPIlo2.toQ : ℚ) : ℝ) + (((atanBrack dThetaU).lo.toQ : ℚ) : ℝ) := by
    simp only [thetaQR, toQ_add]
    push_cast
    ring
  have hstep : ((thetaQR.toQ : ℚ) : ℝ)
      ≤ Real.pi / 2 + Real.arctan (-(1 / ((dSqrtB.toQ : ℚ) : ℝ))) := by
    have hmemlo : (((atanBrack dThetaU).lo.toQ : ℚ) : ℝ)
        ≤ Real.arctan (-(1 / ((dSqrtB.toQ : ℚ) : ℝ))) := by
      have h2 := hmem.1
      rw [hcast] at h2
      simpa only [QI.toQI] using h2
    rw [h1]
    linarith [dPIlo2_le]
  have hmono := Real.arctan_strictMono.monotone hu
  have hid : Real.pi / 2 + Real.arctan (-(1 / Real.sqrt ((833:ℝ)/1000)))
      = Real.arctan (Real.sqrt ((833:ℝ)/1000)) := by
    have hrec := atan_recip (Real.sqrt ((833:ℝ)/1000)) (Real.sqrt_pos.mpr hb0)
    rw [Real.arctan_neg, one_div, hrec]
    ring
  calc ((thetaQR.toQ : ℚ) : ℝ)
      ≤ Real.pi / 2 + Real.arctan (-(1 / ((dSqrtB.toQ : ℚ) : ℝ))) := hstep
    _ ≤ Real.pi / 2 + Real.arctan (-(1 / Real.sqrt ((833:ℝ)/1000))) := by linarith
    _ = Real.arctan (Real.sqrt ((833:ℝ)/1000)) := hid


/-! ## C1: `f1 ≥ 0` and `δ4₁ ≥ dlo > 0` give `Δ ≥ lb` -/

theorem Df_ge_lb {x : Fin 6 → ℝ} {dlo xhi : ℚ}
    (hdlo : 0 < dlo) (hx0pos : 0 < x 0) (hxhi : x 0 ≤ (xhi : ℝ))
    (hd4 : (dlo : ℝ) ≤ d4f 0 x) (hf1 : 0 ≤ f1F x) :
    ((833:ℚ)/1000 : ℝ) * (dlo : ℝ) ^ 2 / (4 * (xhi : ℝ)) ≤ Df x := by
  have hf1' : 0 ≤ 4 * x 0 * Df x - ((833:ℚ)/1000 : ℝ) * (d4f 0 x) ^ 2 := hf1
  have hbpos : (0:ℝ) < ((833:ℚ)/1000 : ℝ) * (dlo : ℝ) ^ 2 := by
    have h : (0:ℝ) < (dlo : ℝ) := by exact_mod_cast hdlo
    positivity
  have hsq : (dlo : ℝ) ^ 2 ≤ (d4f 0 x) ^ 2 := by
    have h0 : (0:ℝ) ≤ (dlo : ℝ) := le_of_lt (by exact_mod_cast hdlo)
    nlinarith [h0, hd4]
  have hkey : ((833:ℚ)/1000 : ℝ) * (dlo : ℝ) ^ 2 ≤ 4 * x 0 * Df x := by nlinarith
  have hDfpos : (0:ℝ) < Df x := by nlinarith
  have hxhi0 : (0:ℝ) < (xhi : ℝ) := lt_of_lt_of_le hx0pos hxhi
  have h4xhi : (0:ℝ) < 4 * (xhi : ℝ) := by linarith
  rw [div_le_iff₀ h4xhi]
  nlinarith [hkey, hxhi, hDfpos]

/-! ## C2: `f1 ≥ 0` and `δ4₁ > 0` give `dih₀ ≥ θ` -/

theorem dihF_ge_theta {x : Fin 6 → ℝ} {dlo : ℚ}
    (hdlo : 0 < dlo) (hd4 : (dlo : ℝ) ≤ d4f 0 x) (hf1 : 0 ≤ f1F x) :
    ((thetaQR.toQ : ℚ) : ℝ) ≤ dihF 0 x := by
  have hb : (0:ℝ) < (833:ℝ)/1000 := by norm_num
  have hd4r : (0:ℝ) < (dlo : ℝ) := by exact_mod_cast hdlo
  have hd4pos : (0:ℝ) < d4f 0 x := lt_of_lt_of_le hd4r hd4
  have hf1' : 0 ≤ 4 * x 0 * Df x - ((833:ℚ)/1000 : ℝ) * (d4f 0 x) ^ 2 := hf1
  have hprod : (0:ℝ) < 4 * x 0 * Df x := by
    have h2 : (0:ℝ) < ((833:ℚ)/1000 : ℝ) * (d4f 0 x) ^ 2 := by positivity
    linarith
  have hbd : ((833:ℚ)/1000 : ℝ) = (833:ℝ)/1000 := by norm_num
  rw [hbd] at hf1'
  -- √(b) ≤ 1
  have hsqrtb1 : Real.sqrt ((833:ℝ)/1000) ≤ 1 := by
    rw [show (1:ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrtb0 : (0:ℝ) < Real.sqrt ((833:ℝ)/1000) := Real.sqrt_pos.mpr hb
  -- √(b·d4²) = √b·d4
  have hsqrteq : Real.sqrt (((833:ℝ)/1000) * (d4f 0 x) ^ 2)
      = Real.sqrt ((833:ℝ)/1000) * d4f 0 x := by
    rw [Real.sqrt_mul (le_of_lt hb), Real.sqrt_sq (le_of_lt hd4pos)]
  have hmono : Real.sqrt ((833:ℝ)/1000) * d4f 0 x ≤ Real.sqrt (4 * x 0 * Df x) := by
    rw [← hsqrteq]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrtPpos : (0:ℝ) < Real.sqrt (4 * x 0 * Df x) := Real.sqrt_pos.mpr hprod
  -- d4/√P ≤ 1/√b
  have hquot : d4f 0 x / Real.sqrt (4 * x 0 * Df x) ≤ 1 / Real.sqrt ((833:ℝ)/1000) := by
    rw [div_le_div_iff₀ hsqrtPpos hsqrtb0]
    calc d4f 0 x * Real.sqrt ((833:ℝ)/1000) = Real.sqrt ((833:ℝ)/1000) * d4f 0 x := by ring
      _ ≤ Real.sqrt (4 * x 0 * Df x) := hmono
      _ = 1 * Real.sqrt (4 * x 0 * Df x) := by ring
  -- hence u ≥ -1/√b
  have hu : -(1 / Real.sqrt ((833:ℝ)/1000))
      ≤ -(d4f 0 x) / Real.sqrt (4 * x 0 * Df x) := by
    have h2 : -(d4f 0 x) / Real.sqrt (4 * x 0 * Df x)
        = -(d4f 0 x / Real.sqrt (4 * x 0 * Df x)) := by ring
    rw [h2]
    exact neg_le_neg hquot
  have hdihval : dihF 0 x = Real.pi / 2
      + Real.arctan (-(d4f 0 x) / Real.sqrt (Pf 0 x)) := rfl
  have hPf : Pf 0 x = 4 * x 0 * Df x := by simp only [Pf, ax]
  rw [hdihval, hPf]
  have hatan : Real.arctan (-(1 / Real.sqrt ((833:ℝ)/1000)))
      ≤ Real.arctan (-(d4f 0 x) / Real.sqrt (4 * x 0 * Df x)) :=
    Real.arctan_strictMono.monotone hu
  have hid : Real.pi / 2 + Real.arctan (-(1 / Real.sqrt ((833:ℝ)/1000)))
      = Real.arctan (Real.sqrt ((833:ℝ)/1000)) := by
    have hrec := atan_recip (Real.sqrt ((833:ℝ)/1000)) hsqrtb0
    rw [Real.arctan_neg, one_div, hrec]
    ring
  have hth := thetaQR_le_sqrt
  rw [show ((833:ℝ)/1000) = (833:ℝ)/1000 by rfl] at hth
  linarith [hth, hatan, hid]

/-! ## C3: box-data dih lower bounds -/

/-- The certified dih lower bound `π/2_lo + ⌊atan(−d4hi/s)⌋` (`s > 0`). -/
def dihLoQR (d4hi s : QR) : QR :=
  dPIlo2.add (atanBrack (d4hi.neg.mul s.inv)).lo

/-- **C3, `δ4_k ≥ 0` branch** (`u ≥ −d4hi/√(4·xlo·Dlo)`). -/
theorem dihLoQR_le_dihF_low (k : Fin 3) (x : Fin 6 → ℝ) (d4hi s : QR)
    (xlo Dlo : ℚ)
    (hΔ : 0 < Df x) (hxk : 0 < x (ax k))
    (hDlo : (Dlo : ℝ) ≤ Df x) (hxklo : (xlo : ℝ) ≤ x (ax k)) (hxlo : 0 < xlo)
    (hd4 : d4f k x ≤ ((d4hi.toQ : ℚ) : ℝ)) (hd4nn : (0:ℚ) ≤ d4hi.toQ)
    (hs : 0 < s.toQ) (hssq : ((s.toQ : ℚ) : ℝ) ^ 2 ≤ 4 * (xlo : ℝ) * (Dlo : ℝ)) :
    ((dihLoQR d4hi s).toQ : ℚ) ≤ dihF k x := by
  have hPf : Pf k x = 4 * x (ax k) * Df x := rfl
  have hPfpos : (0:ℝ) < Pf k x := by
    rw [hPf]; positivity
  have hsqrtPpos : (0:ℝ) < Real.sqrt (Pf k x) := Real.sqrt_pos.mpr hPfpos
  have hsR : (0:ℝ) < ((s.toQ : ℚ) : ℝ) := by exact_mod_cast hs
  have h4D : 4 * (xlo : ℝ) * (Dlo : ℝ) ≤ Pf k x := by
    rw [hPf]
    have h1 : (0:ℝ) < (xlo : ℝ) := by exact_mod_cast hxlo
    nlinarith [hxklo, hDlo, hΔ, hxk, h1]
  have hsP : ((s.toQ : ℚ) : ℝ) ≤ Real.sqrt (Pf k x) := by
    refine le_trans (Real.le_sqrt_of_sq_le hssq) (Real.sqrt_le_sqrt h4D)
  -- u comparison
  have hu1 : -(((d4hi.toQ : ℚ) : ℝ)) / Real.sqrt (Pf k x)
      ≤ -(d4f k x) / Real.sqrt (Pf k x) := by
    have : -(((d4hi.toQ : ℚ) : ℝ)) ≤ -(d4f k x) := by linarith
    exact div_le_div_of_nonneg_right this (le_of_lt hsqrtPpos)
  have hu2 : -(((d4hi.toQ : ℚ) : ℝ)) / ((s.toQ : ℚ) : ℝ)
      ≤ -(((d4hi.toQ : ℚ) : ℝ)) / Real.sqrt (Pf k x) := by
    have hnn : (0:ℝ) ≤ ((d4hi.toQ : ℚ) : ℝ) := by exact_mod_cast hd4nn
    rw [neg_div, neg_div]
    gcongr
  have hu : -(((d4hi.toQ : ℚ) : ℝ)) / ((s.toQ : ℚ) : ℝ)
      ≤ -(d4f k x) / Real.sqrt (Pf k x) := le_trans hu2 hu1
  -- atan monotone + bracket
  have hatan : Real.arctan (-(((d4hi.toQ : ℚ) : ℝ)) / ((s.toQ : ℚ) : ℝ))
      ≤ Real.arctan (-(d4f k x) / Real.sqrt (Pf k x)) :=
    Real.arctan_strictMono.monotone hu
  have hmem := mem_atanBrack (d4hi.neg.mul s.inv)
  have hcast : ((((d4hi.neg.mul s.inv).toQ : ℚ)) : ℝ)
      = -(((d4hi.toQ : ℚ) : ℝ)) / ((s.toQ : ℚ) : ℝ) := by
    have h2 : (d4hi.neg.mul s.inv).toQ = -((d4hi.toQ)) * ((s.toQ))⁻¹ := by
      rw [toQ_mul, toQ_neg, toQ_inv]
    rw [h2, div_eq_mul_inv]
    push_cast
    ring
  have hlo : ((((atanBrack (d4hi.neg.mul s.inv)).lo.toQ : ℚ)) : ℝ)
      ≤ Real.arctan (-(((d4hi.toQ : ℚ) : ℝ)) / ((s.toQ : ℚ) : ℝ)) := by
    have h2 := hmem.1
    rw [hcast] at h2
    simpa only [QI.toQI] using h2
  have h1 : (((dihLoQR d4hi s).toQ : ℚ) : ℝ)
      = ((dPIlo2.toQ : ℚ) : ℝ) + ((((atanBrack (d4hi.neg.mul s.inv)).lo.toQ : ℚ)) : ℝ) := by
    simp only [dihLoQR, toQ_add]
    push_cast
    ring
  have hdihval : dihF k x = Real.pi / 2
      + Real.arctan (-(d4f k x) / Real.sqrt (Pf k x)) := rfl
  rw [hdihval]
  linarith [dPIlo2_le, hlo, hatan]


/-- `π/2 + ⌊atan(ub)⌋ ≤ dih_k` from `ub ≤ u` (the C3 assembly). -/
theorem dihLoQR_le_of_u (k : Fin 3) (x : Fin 6 → ℝ) (d4hi s : QR)
    (hu : -(((d4hi.toQ : ℚ) : ℝ)) / ((s.toQ : ℚ) : ℝ)
      ≤ -(d4f k x) / Real.sqrt (Pf k x)) :
    ((dihLoQR d4hi s).toQ : ℚ) ≤ dihF k x := by
  have hatan : Real.arctan (-(((d4hi.toQ : ℚ) : ℝ)) / ((s.toQ : ℚ) : ℝ))
      ≤ Real.arctan (-(d4f k x) / Real.sqrt (Pf k x)) :=
    Real.arctan_strictMono.monotone hu
  have hmem := mem_atanBrack (d4hi.neg.mul s.inv)
  have hcast : ((((d4hi.neg.mul s.inv).toQ : ℚ)) : ℝ)
      = -(((d4hi.toQ : ℚ) : ℝ)) / ((s.toQ : ℚ) : ℝ) := by
    have h2 : (d4hi.neg.mul s.inv).toQ = -((d4hi.toQ)) * ((s.toQ))⁻¹ := by
      rw [toQ_mul, toQ_neg, toQ_inv]
    rw [h2, div_eq_mul_inv]
    push_cast
    ring
  have hlo : ((((atanBrack (d4hi.neg.mul s.inv)).lo.toQ : ℚ)) : ℝ)
      ≤ Real.arctan (-(((d4hi.toQ : ℚ) : ℝ)) / ((s.toQ : ℚ) : ℝ)) := by
    have h2 := hmem.1
    rw [hcast] at h2
    simpa only [QI.toQI] using h2
  have h1 : (((dihLoQR d4hi s).toQ : ℚ) : ℝ)
      = ((dPIlo2.toQ : ℚ) : ℝ) + ((((atanBrack (d4hi.neg.mul s.inv)).lo.toQ : ℚ)) : ℝ) := by
    simp only [dihLoQR, toQ_add]
    push_cast
    ring
  have hdihval : dihF k x = Real.pi / 2
      + Real.arctan (-(d4f k x) / Real.sqrt (Pf k x)) := rfl
  rw [hdihval]
  linarith [dPIlo2_le, hlo, hatan]

/-- **C3, `δ4_k ≤ 0` sign branch** (`u ≥ −d4hi/√(4·xhi·Dhi)`). -/
theorem dihLoQR_le_dihF_sign (k : Fin 3) (x : Fin 6 → ℝ) (d4hi s : QR)
    (xhi Dhi : ℚ)
    (hΔ : 0 < Df x) (hxk : 0 < x (ax k))
    (hDhi : Df x ≤ (Dhi : ℝ)) (hxkhi : x (ax k) ≤ (xhi : ℝ)) (hxhi : 0 < xhi)
    (hd4 : d4f k x ≤ ((d4hi.toQ : ℚ) : ℝ)) (hd4np : d4hi.toQ ≤ 0)
    (hs : 0 < s.toQ) (hssq : 4 * (xhi : ℝ) * (Dhi : ℝ) ≤ ((s.toQ : ℚ) : ℝ) ^ 2) :
    ((dihLoQR d4hi s).toQ : ℚ) ≤ dihF k x := by
  have hPf : Pf k x = 4 * x (ax k) * Df x := rfl
  have hPfpos : (0:ℝ) < Pf k x := by rw [hPf]; positivity
  have hsqrtPpos : (0:ℝ) < Real.sqrt (Pf k x) := Real.sqrt_pos.mpr hPfpos
  have hsR : (0:ℝ) < ((s.toQ : ℚ) : ℝ) := by exact_mod_cast hs
  have hd4nn : ((d4hi.toQ : ℚ) : ℝ) ≤ 0 := by exact_mod_cast hd4np
  have hnegd4 : (0:ℝ) ≤ -d4f k x := by
    have : ((d4hi.toQ : ℚ) : ℝ) ≤ 0 := hd4nn
    linarith
  -- √Pf ≤ s
  have hPfup : Pf k x ≤ 4 * (xhi : ℝ) * (Dhi : ℝ) := by
    rw [hPf]
    have h1 : (0:ℝ) < (xhi : ℝ) := by exact_mod_cast hxhi
    nlinarith [hxk, hxkhi, hDhi, hΔ]
  have hsqrt_le : Real.sqrt (Pf k x) ≤ ((s.toQ : ℚ) : ℝ) := by
    have h2 : Real.sqrt (Pf k x) ≤ Real.sqrt (4 * (xhi : ℝ) * (Dhi : ℝ)) :=
      Real.sqrt_le_sqrt hPfup
    have h3 : Real.sqrt (4 * (xhi : ℝ) * (Dhi : ℝ)) ≤ ((s.toQ : ℚ) : ℝ) := by
      rw [Real.sqrt_le_left (le_of_lt hsR)]
      exact hssq
    linarith
  -- u ≥ -d4f/s ≥ -d4hi/s
  have step1 : -d4f k x / ((s.toQ : ℚ) : ℝ) ≤ -d4f k x / Real.sqrt (Pf k x) := by
    rw [div_le_div_iff₀ hsR hsqrtPpos]
    nlinarith [hnegd4, hsqrt_le, hsR, hsqrtPpos]
  have step2 : -(((d4hi.toQ : ℚ) : ℝ)) / ((s.toQ : ℚ) : ℝ)
      ≤ -d4f k x / ((s.toQ : ℚ) : ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hsR)
    linarith
  exact dihLoQR_le_of_u k x d4hi s (le_trans step2 step1)

/-! ## `ρ` lower bound -/

/-- `ρ` lower bound on the box: `1 + c1lo·(⌊√xlo⌋ − 2)·(25/13)`. -/
def rhoLoQR (xlo : QR) : QR :=
  (⟨1, 0⟩ : QR).add ((dC1lo.mul ((qsqrtDown xlo).sub ⟨2, 0⟩)).mul ⟨25, 12⟩)

theorem rhoLoQR_toQ (xlo : QR) :
    (rhoLoQR xlo).toQ = 1 + dC1lo.toQ * ((qsqrtDown xlo).toQ - 2) * (25/13) := by
  have h1 : (⟨1, 0⟩ : QR).toQ = (1:ℚ) := by norm_num [QR.toQ]
  have h2 : (⟨2, 0⟩ : QR).toQ = (2:ℚ) := by norm_num [QR.toQ]
  have h3 : (⟨25, 12⟩ : QR).toQ = (25:ℚ)/13 := by norm_num [QR.toQ]
  simp only [rhoLoQR, toQ_add, toQ_mul, toQ_sub, h1, h2, h3]

theorem rhoF_ge_rhoLoQR (x : ℝ) (xlo : QR)
    (hx : ((xlo.toQ : ℚ) : ℝ) ≤ x) (h4 : (4:ℚ) ≤ xlo.toQ) :
    ((rhoLoQR xlo).toQ : ℚ) ≤ rhoF x ∧ (0:ℚ) ≤ (rhoLoQR xlo).toQ := by
  have hxlo0q : (0:ℚ) < xlo.toQ := lt_of_lt_of_le (by norm_num) h4
  have hs2 : (qsqrtDown xlo).toQ ^ 2 ≤ xlo.toQ :=
    qsqrtDown_sq_le (le_of_lt hxlo0q)
  have hs2' : (2:ℚ) ≤ (qsqrtDown xlo).toQ := two_le_qsqrtDown h4
  have hs0' : (0:ℚ) ≤ (qsqrtDown xlo).toQ := le_trans (by norm_num) hs2'
  have hxlo0 : (0:ℝ) < ((xlo.toQ : ℚ) : ℝ) := by exact_mod_cast hxlo0q
  have hsqrtx : ((qsqrtDown xlo).toQ : ℝ) ≤ Real.sqrt x := by
    have h1 : ((qsqrtDown xlo).toQ : ℝ) ≤ Real.sqrt ((xlo.toQ : ℚ) : ℝ) := by
      have h2R : ((qsqrtDown xlo).toQ : ℝ) ^ 2 ≤ ((xlo.toQ : ℚ) : ℝ) := by
        exact_mod_cast hs2
      exact Real.le_sqrt_of_sq_le h2R
    exact le_trans h1 (Real.sqrt_le_sqrt hx)
  have hs2R : (2:ℝ) ≤ ((qsqrtDown xlo).toQ : ℝ) := by exact_mod_cast hs2'
  have hs0R : (0:ℝ) ≤ ((qsqrtDown xlo).toQ : ℝ) := by exact_mod_cast hs0'
  have hsub : ((qsqrtDown xlo).toQ : ℝ) - 2 ≤ Real.sqrt x - 2 := by linarith
  have hsubnn : (0:ℝ) ≤ ((qsqrtDown xlo).toQ : ℝ) - 2 := by linarith
  have hc1le : ((dC1lo.toQ : ℚ) : ℝ) ≤ HOL26.const1r := c1QI_mem.1
  have hc1l0 : (0:ℝ) ≤ ((dC1lo.toQ : ℚ) : ℝ) := by exact_mod_cast dC1lo_nonneg
  have h2513 : (0:ℝ) ≤ (25/13 : ℝ) := by norm_num
  have hprod : ((dC1lo.toQ : ℚ) : ℝ) * (((qsqrtDown xlo).toQ : ℝ) - 2) * (25/13)
      ≤ HOL26.const1r * (Real.sqrt x - 2) * (25/13) := by
    have h1 : ((dC1lo.toQ : ℚ) : ℝ) * (((qsqrtDown xlo).toQ : ℝ) - 2)
        ≤ HOL26.const1r * (Real.sqrt x - 2) :=
      mul_le_mul hc1le hsub hsubnn (le_trans hc1l0 hc1le)
    exact mul_le_mul_of_nonneg_right h1 h2513
  have hval : ((rhoLoQR xlo).toQ : ℚ) = 1 + dC1lo.toQ * ((qsqrtDown xlo).toQ - 2) * (25/13) :=
    rhoLoQR_toQ xlo
  have hval2 : rhoF x = 1 + HOL26.const1r * (Real.sqrt x - 2) * (25/13) := rfl
  constructor
  · rw [hval, hval2]
    push_cast
    linarith
  · rw [hval]
    have h1 : (0:ℚ) ≤ dC1lo.toQ * ((qsqrtDown xlo).toQ - 2) * (25/13) := by
      apply mul_nonneg (mul_nonneg dC1lo_nonneg _) (by norm_num)
      linarith
    linarith

/-! ## `f2 ≤ C_hi − Σ ρlo·L` -/

theorem dihF_pos (i : Fin 3) (x : Fin 6 → ℝ) : (0:ℝ) < dihF i x := by
  have h1 := Real.neg_pi_div_two_lt_arctan (-(d4f i x) / Real.sqrt (Pf i x))
  have h2 := Real.arctan_lt_pi_div_two (-(d4f i x) / Real.sqrt (Pf i x))
  simp only [dihF]
  linarith

theorem f2F_le_sum (x : Fin 6 → ℝ) (L0 L1 L2 r0 r1 r2 : ℚ)
    (h0 : (L0 : ℝ) ≤ dihF 0 x) (h1 : (L1 : ℝ) ≤ dihF 1 x) (h2 : (L2 : ℝ) ≤ dihF 2 x)
    (hL0 : (0:ℚ) ≤ L0) (hL1 : (0:ℚ) ≤ L1) (hL2 : (0:ℚ) ≤ L2)
    (hr0 : (r0 : ℝ) ≤ rhoF (x 0)) (hr1 : (r1 : ℝ) ≤ rhoF (x 1)) (hr2 : (r2 : ℝ) ≤ rhoF (x 2))
    (hr00 : (0:ℚ) ≤ r0) (hr10 : (0:ℚ) ≤ r1) (hr20 : (0:ℚ) ≤ r2) :
    f2F x ≤ ((vConstQI.hi.toQ : ℚ) : ℝ)
      - ((r0 : ℝ) * (L0 : ℝ) + (r1 : ℝ) * (L1 : ℝ) + (r2 : ℝ) * (L2 : ℝ)) := by
  have hC : Real.pi * (1 + HOL26.const1r) - 0.026 ≤ ((vConstQI.hi.toQ : ℚ) : ℝ) := vConst_mem.2
  have hρ0 : (0:ℝ) ≤ rhoF (x 0) := le_trans (by exact_mod_cast hr00) hr0
  have hρ1 : (0:ℝ) ≤ rhoF (x 1) := le_trans (by exact_mod_cast hr10) hr1
  have hρ2 : (0:ℝ) ≤ rhoF (x 2) := le_trans (by exact_mod_cast hr20) hr2
  have hp0 : (r0 : ℝ) * (L0 : ℝ) ≤ rhoF (x 0) * dihF 0 x :=
    mul_le_mul hr0 h0 (by exact_mod_cast hL0) hρ0
  have hp1 : (r1 : ℝ) * (L1 : ℝ) ≤ rhoF (x 1) * dihF 1 x :=
    mul_le_mul hr1 h1 (by exact_mod_cast hL1) hρ1
  have hp2 : (r2 : ℝ) * (L2 : ℝ) ≤ rhoF (x 2) * dihF 2 x :=
    mul_le_mul hr2 h2 (by exact_mod_cast hL2) hρ2
  simp only [f2F]
  linarith



/-! ## The checker -/

/-- `lb = (833/1000)·d0.lo² / (4·bx.hi 0)` (C1, exact rationals). -/
def f2cLb (bx : QBox) (d0 : QI) : QR :=
  (((⟨833, 999⟩ : QR).mul d0.lo).mul d0.lo).mul (((⟨4, 0⟩ : QR).mul (bx.hi 0)).inv)

theorem f2cLb_toQ (bx : QBox) (d0 : QI) :
    ((f2cLb bx d0).toQ : ℚ) = (833:ℚ)/1000 * d0.lo.toQ ^ 2 / (4 * (bx.hi 0).toQ) := by
  have h1 : (⟨833, 999⟩ : QR).toQ = (833:ℚ)/1000 := by norm_num [QR.toQ]
  have h2 : (⟨4, 0⟩ : QR).toQ = (4:ℚ) := by norm_num [QR.toQ]
  simp only [f2cLb, toQ_mul, toQ_inv, h1, h2, div_eq_mul_inv]
  ring

theorem f2cLb_toQ_real (bx : QBox) (d0 : QI) :
    (((f2cLb bx d0).toQ : ℚ) : ℝ)
      = (833:ℝ)/1000 * (((d0.lo.toQ : ℚ) : ℝ)) ^ 2 / (4 * (((bx.hi 0).toQ : ℚ) : ℝ)) := by
  rw [f2cLb_toQ]
  push_cast
  ring

/-- `s^lo_k = ⌊√(4·lo x_k·Dlo)⌋`. -/
def f2cSlo (bx : QBox) (Dlo : QR) (k : Fin 3) : QR :=
  qsqrtDown (((⟨4, 0⟩ : QR).mul (bx.lo (ax k))).mul Dlo)

/-- `s^hi_k = ⌈√(4·hi x_k·Dhi)⌉`. -/
def f2cShi (bx : QBox) (Dhi : QR) (k : Fin 3) : QR :=
  qsqrtUp (((⟨4, 0⟩ : QR).mul (bx.hi (ax k))).mul Dhi)

theorem f2cSlo_spec (bx : QBox) (Dlo : QR) (k : Fin 3)
    (hx : (0:ℚ) < (bx.lo (ax k)).toQ) (hD : (0:ℚ) < Dlo.toQ) :
    ((f2cSlo bx Dlo k).toQ : ℚ) ^ 2 ≤ 4 * (bx.lo (ax k)).toQ * Dlo.toQ := by
  have h1 : (⟨4, 0⟩ : QR).toQ = (4:ℚ) := by norm_num [QR.toQ]
  have hq : (0:ℚ) ≤ (((⟨4, 0⟩ : QR).mul (bx.lo (ax k))).mul Dlo).toQ := by
    rw [toQ_mul, toQ_mul, h1]
    exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hx)) (le_of_lt hD)
  have h := qsqrtDown_sq_le (q := ((⟨4, 0⟩ : QR).mul (bx.lo (ax k))).mul Dlo) hq
  rw [toQ_mul, toQ_mul, h1] at h
  exact h

theorem f2cShi_spec (bx : QBox) (Dhi : QR) (k : Fin 3) :
    4 * (bx.hi (ax k)).toQ * Dhi.toQ ≤ ((f2cShi bx Dhi k).toQ : ℚ) ^ 2 := by
  have h1 : (⟨4, 0⟩ : QR).toQ = (4:ℚ) := by norm_num [QR.toQ]
  have h := qsqrtUp_sq_ge (q := ((⟨4, 0⟩ : QR).mul (bx.hi (ax k))).mul Dhi)
  rw [toQ_mul, toQ_mul, h1] at h
  exact h

/-- The per-rotation certified dih lower bound (sign-region dispatch). -/
def f2cL3 (d0 d1 d2 : QI) (slo shi : Fin 3 → QR) (k : Fin 3) : QR :=
  let dk : QI := match k with
    | 0 => d0
    | 1 => d1
    | 2 => d2
  let s : QR := if dk.hi.le (⟨0, 0⟩ : QR) then shi k else slo k
  QR.max (⟨0, 0⟩ : QR) (dihLoQR dk.hi s)

/-- `ρ` lower bounds from the box (`fun`-form: cheaper to elaborate). -/
def f2cRhoFam (bx : QBox) : Fin 3 → QR := fun k => rhoLoQR (bx.lo (ax k))

/-! ### The concrete components -/

def f2cD0 (bx : QBox) : QI := pevT1D 1 bx (d4T 0)
def f2cD1 (bx : QBox) : QI := pevT1D 1 bx (d4T 1)
def f2cD2 (bx : QBox) : QI := pevT1D 1 bx (d4T 2)
def f2cDm (bx : QBox) : QI := pevT1D 2 bx deltaT
def f2cLbF (bx : QBox) : QR := f2cLb bx (f2cD0 bx)
def f2cDloF (bx : QBox) : QR := QR.max (f2cLbF bx) (f2cDm bx).lo
def f2cDhiF (bx : QBox) : QR := (f2cDm bx).hi
def f2cSloF (bx : QBox) (k : Fin 3) : QR := f2cSlo bx (f2cDloF bx) k
def f2cShiF (bx : QBox) (k : Fin 3) : QR := f2cShi bx (f2cDhiF bx) k
def f2cLF (bx : QBox) (k : Fin 3) : QR :=
  f2cL3 (f2cD0 bx) (f2cD1 bx) (f2cD2 bx) (f2cSloF bx) (f2cShiF bx) k
def f2cRhoF (bx : QBox) (k : Fin 3) : QR := f2cRhoFam bx k
def f2cSF (bx : QBox) : QR :=
  ((f2cRhoF bx 0).mul (f2cLF bx 0)).add
    (((f2cRhoF bx 1).mul (f2cLF bx 1)).add ((f2cRhoF bx 2).mul (f2cLF bx 2)))

/-- The acceptance guard (all exact rational decisions). -/
def f2cOk (bx : QBox) : Bool :=
  dPos (f2cD0 bx).lo && dPos (bx.hi 0) && dPos (f2cLbF bx) && dPos (f2cDloF bx) &&
  dPos (f2cDhiF bx) && dPos (f2cSloF bx 0) && dPos (f2cSloF bx 1) && dPos (f2cSloF bx 2) &&
  dPos (f2cShiF bx 0) && dPos (f2cShiF bx 1) && dPos (f2cShiF bx 2) &&
  QR.le (⟨4, 0⟩ : QR) (bx.lo 0) && QR.le (⟨4, 0⟩ : QR) (bx.lo 1) &&
  QR.le (⟨4, 0⟩ : QR) (bx.lo 2) && vConstQI.hi.lt (f2cSF bx)

/-- **The f2c checker**: the certified rational bound `S` when the guard accepts. -/
def checkF2C (bx : QBox) : Option QR :=
  if f2cOk bx then some (f2cSF bx) else none

/-- Per-rotation `L` values (definitional unfoldings, cheap by construction). -/
theorem f2cLF_zero (bx : QBox) :
    f2cLF bx 0 = QR.max (⟨0, 0⟩ : QR) (dihLoQR (f2cD0 bx).hi
      (if (f2cD0 bx).hi.le (⟨0, 0⟩ : QR) then f2cShiF bx 0 else f2cSloF bx 0)) := rfl

theorem f2cLF_one (bx : QBox) :
    f2cLF bx 1 = QR.max (⟨0, 0⟩ : QR) (dihLoQR (f2cD1 bx).hi
      (if (f2cD1 bx).hi.le (⟨0, 0⟩ : QR) then f2cShiF bx 1 else f2cSloF bx 1)) := rfl

theorem f2cLF_two (bx : QBox) :
    f2cLF bx 2 = QR.max (⟨0, 0⟩ : QR) (dihLoQR (f2cD2 bx).hi
      (if (f2cD2 bx).hi.le (⟨0, 0⟩ : QR) then f2cShiF bx 2 else f2cSloF bx 2)) := rfl

theorem f2cSF_toQ (bx : QBox) :
    ((f2cSF bx).toQ : ℚ)
      = (f2cRhoF bx 0).toQ * (f2cLF bx 0).toQ + (f2cRhoF bx 1).toQ * (f2cLF bx 1).toQ
        + (f2cRhoF bx 2).toQ * (f2cLF bx 2).toQ := by
  simp only [f2cSF, toQ_add, toQ_mul]
  ring

private theorem four_le_of (q : QR) (h : (⟨4, 0⟩ : QR).le q = true) : (4:ℚ) ≤ q.toQ := by
  have h1 : (⟨4, 0⟩ : QR).toQ = (4:ℚ) := by norm_num [QR.toQ]
  have h2 := (toQ_le _ _).mp h
  rwa [h1] at h2

theorem f2cOk_spec {bx : QBox} (h : f2cOk bx = true) :
    (0:ℚ) < (f2cD0 bx).lo.toQ ∧ (0:ℚ) < (bx.hi 0).toQ ∧ (0:ℚ) < (f2cLbF bx).toQ ∧
    (0:ℚ) < (f2cDloF bx).toQ ∧ (0:ℚ) < (f2cDhiF bx).toQ ∧
    (0:ℚ) < (f2cSloF bx 0).toQ ∧ (0:ℚ) < (f2cSloF bx 1).toQ ∧ (0:ℚ) < (f2cSloF bx 2).toQ ∧
    (0:ℚ) < (f2cShiF bx 0).toQ ∧ (0:ℚ) < (f2cShiF bx 1).toQ ∧ (0:ℚ) < (f2cShiF bx 2).toQ ∧
    (4:ℚ) ≤ (bx.lo 0).toQ ∧ (4:ℚ) ≤ (bx.lo 1).toQ ∧ (4:ℚ) ≤ (bx.lo 2).toQ ∧
    vConstQI.hi.toQ < (f2cSF bx).toQ := by
  simp only [f2cOk, Bool.and_eq_true, and_assoc] at h
  exact ⟨
    dPos_sound h.1,
    dPos_sound h.2.1,
    dPos_sound h.2.2.1,
    dPos_sound h.2.2.2.1,
    dPos_sound h.2.2.2.2.1,
    dPos_sound h.2.2.2.2.2.1,
    dPos_sound h.2.2.2.2.2.2.1,
    dPos_sound h.2.2.2.2.2.2.2.1,
    dPos_sound h.2.2.2.2.2.2.2.2.1,
    dPos_sound h.2.2.2.2.2.2.2.2.2.1,
    dPos_sound h.2.2.2.2.2.2.2.2.2.2.1,
    four_le_of _ h.2.2.2.2.2.2.2.2.2.2.2.1,
    four_le_of _ h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    four_le_of _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (toQ_lt _ _).mp h.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem zero_le_max0 (q : QR) : (0:ℚ) ≤ (QR.max (⟨0, 0⟩ : QR) q).toQ := by
  rw [toQ_max]
  have h : (⟨0, 0⟩ : QR).toQ = (0:ℚ) := by norm_num [QR.toQ]
  rw [h]
  exact le_max_left _ _

/-- The `max 0 (dihLoQR …)` dispatch: both branches of the sign test are sound. -/
theorem ite_dihLoQR_le (k : Fin 3) (x : Fin 6 → ℝ) (dk : QI) (slo shi : QR)
    (xlo xhi Dlo Dhi : ℚ)
    (hΔ : 0 < Df x) (hxk : 0 < x (ax k))
    (hxklo : (xlo : ℝ) ≤ x (ax k)) (hxlo : 0 < xlo)
    (hxkhi : x (ax k) ≤ (xhi : ℝ)) (hxhi : 0 < xhi)
    (hDlo : (Dlo : ℝ) ≤ Df x) (hDhi : Df x ≤ (Dhi : ℝ))
    (hd4 : d4f k x ≤ ((dk.hi.toQ : ℚ) : ℝ))
    (hslo : 0 < slo.toQ) (hslosq : ((slo.toQ : ℚ) : ℝ) ^ 2 ≤ 4 * (xlo : ℝ) * (Dlo : ℝ))
    (hshi : 0 < shi.toQ) (hshisq : 4 * (xhi : ℝ) * (Dhi : ℝ) ≤ ((shi.toQ : ℚ) : ℝ) ^ 2) :
    ((QR.max (⟨0, 0⟩ : QR) (dihLoQR dk.hi
        (if dk.hi.le (⟨0, 0⟩ : QR) then shi else slo))).toQ : ℚ) ≤ dihF k x := by
  rw [toQ_max]
  have h0 : (⟨0, 0⟩ : QR).toQ = (0:ℚ) := by norm_num [QR.toQ]
  rw [h0]
  push_cast
  refine max_le (le_of_lt (dihF_pos k x)) ?_
  by_cases hsgn : dk.hi.le (⟨0, 0⟩ : QR) = true
  · rw [if_pos hsgn]
    have hnp : dk.hi.toQ ≤ (0:ℚ) := by
      have h2 := (toQ_le _ _).mp hsgn
      have h0' : (⟨0, 0⟩ : QR).toQ = (0:ℚ) := by norm_num [QR.toQ]
      rwa [h0'] at h2
    exact dihLoQR_le_dihF_sign k x dk.hi shi xhi Dhi hΔ hxk hDhi hxkhi hxhi hd4
      hnp hshi hshisq
  · rw [if_neg hsgn]
    have hd4nn : (0:ℚ) ≤ dk.hi.toQ := by
      rw [toQ_le] at hsgn
      have h0' : (⟨0, 0⟩ : QR).toQ = (0:ℚ) := by norm_num [QR.toQ]
      rw [h0'] at hsgn
      linarith
    exact dihLoQR_le_dihF_low k x dk.hi slo xlo Dlo hΔ hxk hDlo hxklo hxlo hd4 hd4nn
      hslo hslosq

/-! ### Soundness layers -/

theorem f2cD0_mem (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ) {x : Fin 6 → ℝ} (hx : x ∈ bx.set) :
    (f2cD0 bx).toQI.mem (d4f 0 x) :=
  pevT1D_sound 1 bx hpos hne (d4T 0) hx

theorem f2cD1_mem (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ) {x : Fin 6 → ℝ} (hx : x ∈ bx.set) :
    (f2cD1 bx).toQI.mem (d4f 1 x) :=
  pevT1D_sound 1 bx hpos hne (d4T 1) hx

theorem f2cD2_mem (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ) {x : Fin 6 → ℝ} (hx : x ∈ bx.set) :
    (f2cD2 bx).toQI.mem (d4f 2 x) :=
  pevT1D_sound 1 bx hpos hne (d4T 2) hx

theorem f2cDm_mem (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ) {x : Fin 6 → ℝ} (hx : x ∈ bx.set) :
    (f2cDm bx).toQI.mem (Df x) :=
  pevT1D_sound 2 bx hpos hne deltaT hx

/-- C1 on the certificate's `lb`. -/
theorem f2cLbF_le_Df (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ) (hok : f2cOk bx = true)
    {x : Fin 6 → ℝ} (hx : x ∈ bx.set) (hf1 : 0 ≤ f1F x) :
    (((f2cLbF bx).toQ : ℚ) : ℝ) ≤ Df x := by
  obtain ⟨hd0pos, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := f2cOk_spec hok
  have hm0 : (f2cD0 bx).toQI.mem (d4f 0 x) := f2cD0_mem bx hpos hne hx
  have hx0pos : (0:ℝ) < x 0 := by
    have h1 : (((bx.lo 0).toQ : ℚ) : ℝ) ≤ x 0 := (hx 0).1
    have h2 : (0:ℝ) < (((bx.lo 0).toQ : ℚ) : ℝ) := by exact_mod_cast hpos 0
    linarith
  rw [f2cLbF, f2cLb_toQ_real]
  exact Df_ge_lb (x := x) hd0pos hx0pos (hx 0).2 hm0.1 hf1

/-- `Δ` lower bound (`max lb Dm.lo`). -/
theorem f2cDloF_ge (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ) (hok : f2cOk bx = true)
    {x : Fin 6 → ℝ} (hx : x ∈ bx.set) (hf1 : 0 ≤ f1F x) :
    (((f2cDloF bx).toQ : ℚ) : ℝ) ≤ Df x := by
  have hlb := f2cLbF_le_Df bx hpos hne hok hx hf1
  have hmD : (f2cDm bx).toQI.mem (Df x) := f2cDm_mem bx hpos hne hx
  have hmax : (f2cDloF bx).toQ = max (f2cLbF bx).toQ (f2cDm bx).lo.toQ := by
    rw [f2cDloF, toQ_max]
  rw [hmax]
  push_cast
  exact max_le hlb hmD.1

/-- `Δ` upper bound. -/
theorem f2cDhiF_ge (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ) {x : Fin 6 → ℝ} (hx : x ∈ bx.set) :
    Df x ≤ (((f2cDhiF bx).toQ : ℚ) : ℝ) := by
  have hmD : (f2cDm bx).toQI.mem (Df x) := f2cDm_mem bx hpos hne hx
  rw [f2cDhiF]
  exact hmD.2

/-- `s^lo` specification from the guard. -/
theorem f2cSloF_sq (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ) (hok : f2cOk bx = true)
    (k : Fin 3) :
    (((f2cSloF bx k).toQ : ℚ) : ℝ) ^ 2
      ≤ 4 * (((bx.lo (ax k)).toQ : ℚ) : ℝ) * (((f2cDloF bx).toQ : ℚ) : ℝ) := by
  obtain ⟨-, -, -, hD, -, -, -, -, -, -, -, -, -, -, -⟩ := f2cOk_spec hok
  have h := f2cSlo_spec bx (f2cDloF bx) k (hpos (ax k)) hD
  rw [f2cSloF]
  exact_mod_cast h

/-- `s^hi` specification from the guard. -/
theorem f2cShiF_sq (bx : QBox) (hok : f2cOk bx = true) (k : Fin 3) :
    4 * (((bx.hi (ax k)).toQ : ℚ) : ℝ) * (((f2cDhiF bx).toQ : ℚ) : ℝ)
      ≤ (((f2cShiF bx k).toQ : ℚ) : ℝ) ^ 2 := by
  have h := f2cShi_spec bx (f2cDhiF bx) k
  rw [f2cShiF]
  exact_mod_cast h

/-- The per-rotation dih lower bound from the certificate. -/
theorem f2cLF_le_dihF (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ) (hok : f2cOk bx = true)
    {x : Fin 6 → ℝ} (hx : x ∈ bx.set) (hf1 : 0 ≤ f1F x) (k : Fin 3) :
    ((f2cLF bx k).toQ : ℚ) ≤ dihF k x := by
  have hm0 : (f2cD0 bx).toQI.mem (d4f 0 x) := f2cD0_mem bx hpos hne hx
  have hm1 : (f2cD1 bx).toQI.mem (d4f 1 x) := f2cD1_mem bx hpos hne hx
  have hm2 : (f2cD2 bx).toQI.mem (d4f 2 x) := f2cD2_mem bx hpos hne hx
  obtain ⟨-, -, -, hDlopos, -, hs0, hs1, hs2, ht0, ht1, ht2, -, -, -, -⟩ := f2cOk_spec hok
  have hlo : (((f2cDloF bx).toQ : ℚ) : ℝ) ≤ Df x := f2cDloF_ge bx hpos hne hok hx hf1
  have hhi : Df x ≤ (((f2cDhiF bx).toQ : ℚ) : ℝ) := f2cDhiF_ge bx hpos hne hx
  have hDpos : (0:ℝ) < Df x := lt_of_lt_of_le (by exact_mod_cast hDlopos) hlo
  have hslo := f2cSloF_sq bx hpos hok
  have hshi := f2cShiF_sq bx hok
  have hxkpos : (0:ℝ) < x (ax k) := by
    have h1 : (((bx.lo (ax k)).toQ : ℚ) : ℝ) ≤ x (ax k) := (hx (ax k)).1
    have h2 : (0:ℝ) < (((bx.lo (ax k)).toQ : ℚ) : ℝ) := by exact_mod_cast hpos (ax k)
    linarith
  have hxklo : (((bx.lo (ax k)).toQ : ℚ) : ℝ) ≤ x (ax k) := (hx (ax k)).1
  have hxkhi : x (ax k) ≤ (((bx.hi (ax k)).toQ : ℚ) : ℝ) := (hx (ax k)).2
  have hxlo4 : (0:ℚ) < (bx.lo (ax k)).toQ := hpos (ax k)
  have hxhi4 : (0:ℚ) < (bx.hi (ax k)).toQ := lt_of_lt_of_le (hpos (ax k)) (hne (ax k))
  fin_cases k
  · show ((f2cLF bx 0).toQ : ℚ) ≤ dihF 0 x
    rw [f2cLF_zero]
    exact ite_dihLoQR_le 0 x (f2cD0 bx) (f2cSloF bx 0) (f2cShiF bx 0)
      ((bx.lo (ax 0)).toQ) ((bx.hi (ax 0)).toQ) ((f2cDloF bx).toQ) ((f2cDhiF bx).toQ)
      hDpos hxkpos hxklo hxlo4 hxkhi hxhi4 hlo hhi hm0.2 hs0 (hslo 0) ht0 (hshi 0)
  · show ((f2cLF bx 1).toQ : ℚ) ≤ dihF 1 x
    rw [f2cLF_one]
    exact ite_dihLoQR_le 1 x (f2cD1 bx) (f2cSloF bx 1) (f2cShiF bx 1)
      ((bx.lo (ax 1)).toQ) ((bx.hi (ax 1)).toQ) ((f2cDloF bx).toQ) ((f2cDhiF bx).toQ)
      hDpos hxkpos hxklo hxlo4 hxkhi hxhi4 hlo hhi hm1.2 hs1 (hslo 1) ht1 (hshi 1)
  · show ((f2cLF bx 2).toQ : ℚ) ≤ dihF 2 x
    rw [f2cLF_two]
    exact ite_dihLoQR_le 2 x (f2cD2 bx) (f2cSloF bx 2) (f2cShiF bx 2)
      ((bx.lo (ax 2)).toQ) ((bx.hi (ax 2)).toQ) ((f2cDloF bx).toQ) ((f2cDhiF bx).toQ)
      hDpos hxkpos hxklo hxlo4 hxkhi hxhi4 hlo hhi hm2.2 hs2 (hslo 2) ht2 (hshi 2)

/-- **Checker soundness**: an accepted box proves `f2 < 0` on `{f1 ≥ 0}`. -/
theorem checkF2C_sound (bx : QBox) (hpos : ∀ j, (0:ℚ) < (bx.lo j).toQ)
    (hne : ∀ j, (bx.lo j).toQ ≤ (bx.hi j).toQ)
    (S : QR) (h : checkF2C bx = some S) :
    ∀ x ∈ bx.set, 0 ≤ f1F x → f2F x < 0 := by
  intro x hx hf1
  simp only [checkF2C] at h
  split at h
  · rename_i hok
    obtain rfl := Option.some_injective _ h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hlo0_4, hlo1_4, hlo2_4, hS_gt⟩ := f2cOk_spec hok
    have key : ∀ k : Fin 3, ((f2cLF bx k).toQ : ℚ) ≤ dihF k x :=
      fun k => f2cLF_le_dihF bx hpos hne hok hx hf1 k
    have hL0nn : (0:ℚ) ≤ (f2cLF bx 0).toQ := by rw [f2cLF_zero]; exact zero_le_max0 _
    have hL1nn : (0:ℚ) ≤ (f2cLF bx 1).toQ := by rw [f2cLF_one]; exact zero_le_max0 _
    have hL2nn : (0:ℚ) ≤ (f2cLF bx 2).toQ := by rw [f2cLF_two]; exact zero_le_max0 _
    have hrho0 : (((f2cRhoF bx 0).toQ : ℚ) : ℝ) ≤ rhoF (x 0) := by
      rw [f2cRhoF, f2cRhoFam]
      exact_mod_cast (rhoF_ge_rhoLoQR (x 0) (bx.lo (ax 0)) (hx (ax 0)).1 hlo0_4).1
    have hrho1 : (((f2cRhoF bx 1).toQ : ℚ) : ℝ) ≤ rhoF (x 1) := by
      rw [f2cRhoF, f2cRhoFam]
      exact_mod_cast (rhoF_ge_rhoLoQR (x 1) (bx.lo (ax 1)) (hx (ax 1)).1 hlo1_4).1
    have hrho2 : (((f2cRhoF bx 2).toQ : ℚ) : ℝ) ≤ rhoF (x 2) := by
      rw [f2cRhoF, f2cRhoFam]
      exact_mod_cast (rhoF_ge_rhoLoQR (x 2) (bx.lo (ax 2)) (hx (ax 2)).1 hlo2_4).1
    have hrho0nn : (0:ℚ) ≤ (f2cRhoF bx 0).toQ := by
      rw [f2cRhoF, f2cRhoFam]
      exact (rhoF_ge_rhoLoQR (x 0) (bx.lo (ax 0)) (hx (ax 0)).1 hlo0_4).2
    have hrho1nn : (0:ℚ) ≤ (f2cRhoF bx 1).toQ := by
      rw [f2cRhoF, f2cRhoFam]
      exact (rhoF_ge_rhoLoQR (x 1) (bx.lo (ax 1)) (hx (ax 1)).1 hlo1_4).2
    have hrho2nn : (0:ℚ) ≤ (f2cRhoF bx 2).toQ := by
      rw [f2cRhoF, f2cRhoFam]
      exact (rhoF_ge_rhoLoQR (x 2) (bx.lo (ax 2)) (hx (ax 2)).1 hlo2_4).2
    have hf2 := f2F_le_sum x ((f2cLF bx 0).toQ) ((f2cLF bx 1).toQ) ((f2cLF bx 2).toQ)
      ((f2cRhoF bx 0).toQ) ((f2cRhoF bx 1).toQ) ((f2cRhoF bx 2).toQ)
      (by exact_mod_cast key 0) (by exact_mod_cast key 1) (by exact_mod_cast key 2)
      hL0nn hL1nn hL2nn hrho0 hrho1 hrho2 hrho0nn hrho1nn hrho2nn
    have hS : (((f2cSF bx).toQ : ℚ) : ℝ)
        = (f2cRhoF bx 0).toQ * (f2cLF bx 0).toQ + (f2cRhoF bx 1).toQ * (f2cLF bx 1).toQ
          + (f2cRhoF bx 2).toQ * (f2cLF bx 2).toQ := by
      rw [f2cSF_toQ]
      push_cast
      ring
    have hSgt : (((vConstQI.hi.toQ : ℚ) : ℝ)) < (((f2cSF bx).toQ : ℚ) : ℝ) := by
      exact_mod_cast hS_gt
    linarith [hf2, hS, hSgt]
  · exact absurd h (by simp)

/-! ## Axiom audit -/

#print axioms qsqrtDown_sq_le
#print axioms qsqrtUp_sq_ge
#print axioms thetaQR_le_sqrt
#print axioms Df_ge_lb
#print axioms dihF_ge_theta
#print axioms dihLoQR_le_dihF_low
#print axioms dihLoQR_le_dihF_sign
#print axioms rhoF_ge_rhoLoQR
#print axioms f2F_le_sum
#print axioms f2cOk_spec
#print axioms f2cLF_le_dihF
#print axioms checkF2C_sound

end Hess829
end Kepler.Text.TaylorSecond
