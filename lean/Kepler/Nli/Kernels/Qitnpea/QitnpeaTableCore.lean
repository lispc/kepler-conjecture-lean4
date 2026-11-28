/-
Kepler.Nli.Kernels.Qitnpea.QitnpeaTableCore — QITNPEA corner table, part 1/4:
the numeric core.

* `isqrt` — a kernel-reducible integer square root (fuel binary search over
  bits; `Nat.sqrt` does not reduce and `Rat` does not reduce at all);
* `sqrtD` / `sqrtDI` — feed the computed mantissa to the landed
  certificate-based `Kepler.Interval.Dyadic.sqrtI`, so square-root soundness is
  the landed `sqrtI_sound` (the kernel only *verifies*);
* table arithmetic at scale `2^-80` from rational `(num, den)` pairs.

Provenance: verbatim body of the `qitnpea-table-probe-w1` sample part
`T1_core.lean` (`~/c17_backup/lane_snapshots/qitnpea-table-probe-w1/src/`),
lane `nli-corner-table-w1`.  The namespace `QITNPEATable` and every statement
are kept byte-identical; only this module header, the imports and the
`namespace`/`open` preamble are new.  The probe header's `Gamma4ValP` rebuild
note is obsolete (`ORCH_ERRATA.md` section 2: `Kepler.Text.Gamma4Val` imports
cleanly on 4.32.2) and is not used here.

No `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Interval.Trans
import Kepler.Interval.Sqrt
import Kepler.Text.SphereKit
import Kepler.Text.PackingAuto20
import Kepler.Text.PackingAuto2

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000000

namespace QITNPEATable

open Kepler.Interval
open Kepler.Text

/-- Namespace-safe alias for the interval layer's dyadic type. -/
abbrev Dy := Kepler.Interval.Dyadic

/-! ## 1. Kernel-reducible integer square root -/

/-- One binary-search step at bit `k`: set the bit iff it stays a lower bound. -/
def istep (n r k : ℕ) : ℕ :=
  let c := r + 2 ^ k
  if c * c ≤ n then c else r

/-- Fuel-driven binary search (`Nat.rec` on the fuel, hence kernel-reducible). -/
def isqrtAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | k + 1, r => isqrtAux n k (istep n r k)

/-- `isqrt b n` = ⌊√n⌋ provided `n < 2^(2(b+1))`. -/
def isqrt (b : ℕ) (n : ℕ) : ℕ := isqrtAux n (b + 1) 0

theorem isqrtAux_spec (n : ℕ) : ∀ (f r : ℕ), r * r ≤ n →
    n < (r + 2 ^ f) * (r + 2 ^ f) →
    let s := isqrtAux n f r
    s * s ≤ n ∧ n < (s + 1) * (s + 1) := by
  intro f
  induction f with
  | zero =>
    intro r h1 h2
    show isqrtAux n 0 r * isqrtAux n 0 r ≤ n ∧
      n < (isqrtAux n 0 r + 1) * (isqrtAux n 0 r + 1)
    simpa [isqrtAux] using ⟨h1, h2⟩
  | succ m ih =>
    intro r h1 h2
    have hpow : (2 : ℕ) ^ (m + 1) = 2 ^ m + 2 ^ m := by
      rw [pow_succ]; ring
    have h2' : n < (r + 2 ^ m + 2 ^ m) * (r + 2 ^ m + 2 ^ m) := by
      rw [hpow] at h2
      convert h2 using 2 <;> ring
    by_cases hc : (r + 2 ^ m) * (r + 2 ^ m) ≤ n
    · have hstep : istep n r m = r + 2 ^ m := by simp [istep, hc]
      show isqrtAux n m (istep n r m) * isqrtAux n m (istep n r m) ≤ n ∧
        n < (isqrtAux n m (istep n r m) + 1) * (isqrtAux n m (istep n r m) + 1)
      rw [hstep]
      exact ih (r + 2 ^ m) hc h2'
    · have hstep : istep n r m = r := by simp [istep, hc]
      show isqrtAux n m (istep n r m) * isqrtAux n m (istep n r m) ≤ n ∧
        n < (isqrtAux n m (istep n r m) + 1) * (isqrtAux n m (istep n r m) + 1)
      rw [hstep]
      exact ih r h1 (by push Not at hc; exact hc)

theorem isqrt_spec {b n : ℕ} (hn : n < 2 ^ (2 * (b + 1))) :
    let s := isqrt b n
    s * s ≤ n ∧ n < (s + 1) * (s + 1) := by
  have hn' : n < 2 ^ (b + 1) * 2 ^ (b + 1) := by
    have hm : 2 * (b + 1) = (b + 1) * 2 := by ring
    rw [hm, pow_mul, pow_two] at hn
    exact hn
  have h := isqrtAux_spec n (b + 1) 0 (by positivity) (by simpa using hn')
  simpa [isqrt] using h

/-! ## 2. The computable square-root bracket -/

/-- **Computable dyadic square root.**  `b` is the bit budget of the radicand
mantissa; the root mantissa is *computed* by `isqrt` and then handed to the
landed certificate checker `Dyadic.sqrtI` (which re-verifies
`s² ≤ n < (s+1)²` in `Int`, so soundness is `sqrtI_sound` — nothing is
trusted, the kernel only *verifies*). -/
def sqrtD (b : ℕ) (d : Dy) : Option DInterval :=
  Dyadic.sqrtI d (isqrt b (d.m * 2 ^ (d.e % 2).toNat).toNat)

theorem sqrtD_sound {b : ℕ} {d : Dy} {I : DInterval} (h : sqrtD b d = some I) :
    I.mem (Real.sqrt d.toReal) :=
  Dyadic.sqrtI_sound h

/-- Completeness: on a nonnegative radicand inside the bit budget the check
always accepts (via `isqrt_spec`). -/
theorem sqrtD_isSome {b : ℕ} {d : Dy} (hm : 0 ≤ d.m)
    (hn : (d.m * 2 ^ (d.e % 2).toNat).toNat < 2 ^ (2 * (b + 1))) :
    (sqrtD b d).isSome = true := by
  obtain ⟨h1, h2⟩ := isqrt_spec (b := b) hn
  have hs : (0 : ℤ) ≤ ((isqrt b (d.m * 2 ^ (d.e % 2).toNat).toNat : ℕ) : ℤ) :=
    Int.natCast_nonneg _
  have hNZ : ((d.m * 2 ^ (d.e % 2).toNat).toNat : ℤ) = d.m * 2 ^ (d.e % 2).toNat :=
    Int.toNat_of_nonneg (by positivity)
  have e1 : ((isqrt b (d.m * 2 ^ (d.e % 2).toNat).toNat : ℕ) : ℤ)
      * ((isqrt b (d.m * 2 ^ (d.e % 2).toNat).toNat : ℕ) : ℤ)
      ≤ d.m * 2 ^ (d.e % 2).toNat := by
    have hcast : (((isqrt b (d.m * 2 ^ (d.e % 2).toNat).toNat : ℕ) : ℤ)
        * ((isqrt b (d.m * 2 ^ (d.e % 2).toNat).toNat : ℕ) : ℤ))
        = (((isqrt b (d.m * 2 ^ (d.e % 2).toNat).toNat
            * isqrt b (d.m * 2 ^ (d.e % 2).toNat).toNat : ℕ)) : ℤ) := by
      push_cast; ring
    rw [hcast, ← hNZ]
    exact_mod_cast h1
  have e2 : d.m * 2 ^ (d.e % 2).toNat
      < (((isqrt b (d.m * 2 ^ (d.e % 2).toNat).toNat : ℕ) : ℤ) + 1)
        * (((isqrt b (d.m * 2 ^ (d.e % 2).toNat).toNat : ℕ) : ℤ) + 1) := by
    have h2' : ((d.m * 2 ^ (d.e % 2).toNat).toNat : ℤ)
        < (((isqrt b (d.m * 2 ^ (d.e % 2).toNat).toNat : ℕ) : ℤ) + 1)
          * (((isqrt b (d.m * 2 ^ (d.e % 2).toNat).toNat : ℕ) : ℤ) + 1) := by
      push_cast
      exact_mod_cast h2
    rwa [Int.toNat_of_nonneg (by positivity)] at h2'
  have hmem : 0 ≤ (isqrt b (d.m * 2 ^ (d.e % 2).toNat).toNat : ℕ) := by positivity
  unfold sqrtD Dyadic.sqrtI
  rw [dif_pos ⟨hs, hm, e1, e2⟩]
  rfl

/-- Square root of an interval: both ends, by monotonicity of `√`. -/
def sqrtDI (b : ℕ) (J : DInterval) : Option DInterval :=
  match sqrtD b J.lo, sqrtD b J.hi with
  | some L, some H => some ⟨L.lo, H.hi⟩
  | _, _ => none

theorem sqrtDI_mem {b : ℕ} {J : DInterval} {I : DInterval} {x : ℝ}
    (h : sqrtDI b J = some I) (hx : J.mem x) : I.mem (Real.sqrt x) := by
  obtain ⟨hxl, hxu⟩ := hx
  unfold sqrtDI at h
  split at h
  · next L H hL hH =>
    obtain rfl : I = ⟨L.lo, H.hi⟩ := (Option.some.inj h).symm
    obtain ⟨hLl, hLu⟩ := sqrtD_sound hL
    obtain ⟨hHl, hHu⟩ := sqrtD_sound hH
    exact ⟨le_trans hLl (Real.sqrt_le_sqrt hxl), le_trans (Real.sqrt_le_sqrt hxu) hHu⟩
  · exact absurd h (by simp)

/-! ## 3. Table arithmetic: rationals to dyadic brackets at scale `2^-80` -/

/-- The fixed scale of the table's coordinates (`2^-80`: 24 decimal digits). -/
def TSC : ℤ := -80

/-- `2^80` as an `ℤ` literal, so every cast is a numeral. -/
def P80 : ℤ := 2 ^ 80

theorem P80_real : ((P80 : ℤ) : ℝ) = (2 : ℝ) ^ (80 : ℤ) := by
  norm_num [P80]

/-- `⌊n / d⌋` at scale `2^TSC` — a dyadic lower bracket of `n/d`. -/
def qLo (n d : ℤ) : Dy := ⟨n * P80 / d, TSC⟩

/-- `⌊n / d⌋ + 1` at scale `2^TSC` — a dyadic upper bracket of `n/d`. -/
def qHi (n d : ℤ) : Dy := ⟨n * P80 / d + 1, TSC⟩

theorem ediv_cast_le_div {a : ℤ} {b : ℤ} (hb : 0 < b) :
    (((a / b : ℤ)) : ℝ) ≤ (a : ℝ) / b := by
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hb']
  exact Int_ediv_mul_le a (b := b) (by omega)

theorem div_le_ediv_succ {a : ℤ} {b : ℤ} (hb : 0 < b) :
    (a : ℝ) / b ≤ (((a / b : ℤ)) : ℝ) + 1 := by
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have h := Int_lt_succ_ediv_mul a (b := b) hb
  push_cast at h ⊢
  linarith

theorem qLo_le {n d : ℤ} (hd : 0 < d) : (qLo n d).toReal ≤ (n : ℝ) / d := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1 : (((n * P80 / d : ℤ)) : ℝ) ≤ ((n : ℝ) * P80) / d := by
    have h := ediv_cast_le_div (a := n * P80) (b := d) hd
    push_cast at h ⊢
    exact h
  have h2 : (qLo n d).toReal = (((n * P80 / d : ℤ)) : ℝ) * (2 : ℝ) ^ (TSC : ℤ) := by
    simp only [qLo, Dyadic.toReal_def]
  have hP : ((P80 : ℤ) : ℝ) * (2 : ℝ) ^ (TSC : ℤ) = 1 := by
    rw [P80_real]
    have hT : (TSC : ℤ) = (-80 : ℤ) := rfl
    rw [hT, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (TSC : ℤ) := zpow_nonneg (by norm_num) _
  rw [h2]
  calc (((n * P80 / d : ℤ)) : ℝ) * (2 : ℝ) ^ (TSC : ℤ)
      ≤ (((n : ℝ) * P80) / d) * (2 : ℝ) ^ (TSC : ℤ) :=
        mul_le_mul_of_nonneg_right h1 hpos
    _ = (n : ℝ) / d := by
        rw [show (((n : ℝ) * P80) / d) * (2 : ℝ) ^ (TSC : ℤ)
            = ((n : ℝ) / d) * (((P80 : ℤ) : ℝ) * (2 : ℝ) ^ (TSC : ℤ)) by ring]
        rw [hP, mul_one]

theorem qHi_ge {n d : ℤ} (hd : 0 < d) : (n : ℝ) / d ≤ (qHi n d).toReal := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1 : ((n : ℝ) * P80) / d ≤ (((n * P80 / d : ℤ)) : ℝ) + 1 := by
    have h := div_le_ediv_succ (a := n * P80) (b := d) hd
    push_cast at h ⊢
    exact h
  have h2 : (qHi n d).toReal
      = ((((n * P80 / d : ℤ)) : ℝ) + 1) * (2 : ℝ) ^ (TSC : ℤ) := by
    simp only [qHi, Dyadic.toReal_def]
    push_cast
    ring
  have hP : ((P80 : ℤ) : ℝ) * (2 : ℝ) ^ (TSC : ℤ) = 1 := by
    rw [P80_real]
    have hT : (TSC : ℤ) = (-80 : ℤ) := rfl
    rw [hT, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (TSC : ℤ) := zpow_nonneg (by norm_num) _
  rw [h2]
  calc (n : ℝ) / d
      = ((n : ℝ) / d) * (((P80 : ℤ) : ℝ) * (2 : ℝ) ^ (TSC : ℤ)) := by rw [hP, mul_one]
    _ = (((n : ℝ) * P80) / d) * (2 : ℝ) ^ (TSC : ℤ) := by ring
    _ ≤ ((((n * P80 / d : ℤ)) : ℝ) + 1) * (2 : ℝ) ^ (TSC : ℤ) :=
        mul_le_mul_of_nonneg_right h1 hpos

/-- A rational becomes a table interval. -/
def qI (n d : ℤ) : DInterval := ⟨qLo n d, qHi n d⟩

theorem qI_mem {n d : ℤ} (hd : 0 < d) : (qI n d).mem ((n : ℝ) / d) :=
  ⟨qLo_le hd, qHi_ge hd⟩

end QITNPEATable
