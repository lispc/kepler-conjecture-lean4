/-
Kepler.Text.TaylorCert.Wt1LitCheck — lane `wt1-litcheck-pilot-w1` (2026-12-03).

**A generic literal checker for the wt1 `DCJet` leaves' per-leaf literals.**

The wt1 leaves certify positivity through `matan` / `Dlt` / constant literals;
each leaf carries ~1,350 lines of `JetMem` proofs for 20 such literals.  Every
one of those proofs has the same shape: a *data* fact (a `DC` literal, an arm
choice, a `dSqrt` result) plus a finite list of kernel-decidable side
conditions (integer comparisons, Nat square bounds, gate `Bool`s).  This module
moves that shape into one place:

* `SqrtData` / `sqrtCheck` / `sqrtCheck_sound` — a declared `dSqrt` literal
  checked by the two Nat square-bracketing facts (`Nat.sqrt` never reaches the
  kernel; the repair is `DCSqrtLit.dSqrt_val` + `nat_sqrt_eq_of_sq`);
* `ConstData` / `constCheck` / `constCheck_sound` — the 13 shared constant
  jets: pure rational brackets (`memRat`), the `√2` square bracket, and the
  landed `π`/`mm1`/`mm2` rational brackets;
* `ArmData` / `armCheck` / `armCheck_sound` — one `matan` endpoint arm
  (`dMatan9` / `dMatanWp` / `dMatanU9` / `dMatanMir`+`dMatanTightW`): the arm
  is replayed with the *declared* sqrt output substituted for `dSqrt`, so the
  kernel can evaluate it, and the declared bracket is compared by `dcEq`;
* `MatanData` / `matanCheck` / `matanCheck_sound` — a whole `matan` node
  (endpoint brackets + monotone value hull + gradient hull): the value and
  gradient hull literals are checked by `dcEq` against `dMatanMono` /
  `dMatanDHull{Pos,Neg,Cross}`, and the hull gates are pure `Bool` facts;
* `DltData` / `dltCheck` / `dltCheck_sound` — the `Dlt` corner bracket: the
  two corner values are declared at the `2^-1200` grid and checked against a
  pure-`Int` `deltaZ` (the `nb21_dlt_eq` symmetric polynomial), and the bracket
  is checked by integer scaling; monotonicity is the landed
  `delta_mono_y4_wide` / `M8Kit.delta_mono_y5_wide` / `delta_mono_y6_wide`.

Design rule: **all checks are functions `Data → Bool` on numbers**, and every
literal used by the leaf has nonnegative scale (`0 ≤ k`), so the real scale
`2^-k` is `1/2^k` and the checks stay in `ℤ`.  The soundness theorems are
generic in the data and extract the checked facts with `of_decide_eq_true` /
`beq_iff_eq`, then apply the landed `_mem` lemmas.  No `Nat.sqrt` / `dSqrt`
ever has to reduce inside the checker; a `dSqrt` literal is justified by two
`Nat` multiplications.  Nothing here changes an existing definition or
statement.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.DCJet
import Kepler.Text.TaylorSecond.DCMatanMono
import Kepler.Text.TaylorSecond.DCSqrtLit
import Kepler.Text.TaylorSecond.MatanC1
import Kepler.Text.TaylorSecond.M8Kit
import Kepler.Text.TaylorSecond.DltCornerWide
import Kepler.Text.TaylorCert.DcT2

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option linter.unusedVariables false

namespace Kepler.Text.TaylorCert
namespace Wt1LitCheck

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.DCKit
open Kepler.Text.TaylorSecond.DCJetKit
open Kepler.Text.TaylorSecond.DCMatan
open Kepler.Text.TaylorSecond.DCMatanMono
open Kepler.Text.TaylorSecond.M8Kit
open Kepler.Text.TaylorCert.DcT2

/-! ## §0 Scale bridge for nonnegative scales -/

/-- `2^-k = (2^(k.toNat))⁻¹` for `k ≥ 0`. -/
theorem zpow_neg_natCast {k : ℤ} (hk : 0 ≤ k) :
    (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ) ^ k.toNat)⁻¹ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg hk⟩
  rw [← hn, zpow_neg, zpow_natCast, Int.toNat_natCast]

/-! ## §1 `dSqrt` literals -/

/-- A declared `dSqrt A` literal: the output scale `K`, the two output
mantissas (`out.hi = rhi + 1`), and the two shifted input mantissas. -/
structure SqrtData where
  A : DC
  K : ℤ
  rlo : ℕ
  rhi : ℕ
  nlo : ℕ
  nhi : ℕ

/-- The declared output literal. -/
def SqrtData.out (d : SqrtData) : DC := ⟨d.K, (d.rlo : ℤ), (d.rhi : ℤ) + 1⟩

/-- **The pure-integer sqrt check**: scale equation, both shifted mantissas,
and the two square brackets on each end.  `Nat.sqrt` is never evaluated. -/
def sqrtCheck (d : SqrtData) : Bool :=
  decide (((dClamp0 d.A).k + 201) / 2 = d.K) &&
  decide (((dClamp0 d.A).lo <<< (2 * d.K - (dClamp0 d.A).k).toNat).toNat = d.nlo) &&
  decide (((dClamp0 d.A).hi <<< (2 * d.K - (dClamp0 d.A).k).toNat).toNat = d.nhi) &&
  decide (d.rlo * d.rlo ≤ d.nlo) &&
  decide (d.nlo < (d.rlo + 1) * (d.rlo + 1)) &&
  decide (d.rhi * d.rhi ≤ d.nhi) &&
  decide (d.nhi < (d.rhi + 1) * (d.rhi + 1))

/-- **Sqrt literal soundness**: the check yields the `DCSqrtLit.dSqrt_val`
side conditions and hence the literal equality. -/
theorem sqrtCheck_sound (d : SqrtData) (h : sqrtCheck d = true) :
    dSqrt d.A = d.out := by
  simp only [sqrtCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hK, hnlo⟩, hnhi⟩, hslo1⟩, hslo2⟩, hshi1⟩, hshi2⟩ := h
  have h1 : Nat.sqrt d.nlo = d.rlo := DCSqrtLit.nat_sqrt_eq_of_sq hslo1 hslo2
  have h2 : Nat.sqrt d.nhi = d.rhi := DCSqrtLit.nat_sqrt_eq_of_sq hshi1 hshi2
  refine DCSqrtLit.dSqrt_val (A := d.A) (K := d.K) (rlo := (d.rlo : ℤ))
    (rhi := (d.rhi : ℤ)) (nlo := d.nlo) (nhi := d.nhi) hK hnlo hnhi ?_ ?_ ?_ ?_
  · rw [Int.toNat_natCast]; exact h1
  · rw [Int.toNat_natCast]; exact h2
  · exact Int.natCast_nonneg d.rlo
  · exact Int.natCast_nonneg d.rhi


/-! ## §2 Rational bracket checks (`V.mem (p/q)`, `0 ≤ k`) -/

/-- `V.lo · 2^-k ≤ p/q` as a pure-integer check (`q > 0`, `0 ≤ k`). -/
def leRat (V : DC) (p q : ℤ) : Bool :=
  decide (0 < q) && decide (0 ≤ V.k) &&
    decide (V.lo * q ≤ p * (2 : ℤ) ^ V.k.toNat)

theorem leRat_sound {V : DC} {p q : ℤ} (h : leRat V p q = true) :
    (V.lo : ℝ) * (2 : ℝ) ^ (-(V.k : ℤ)) ≤ (p : ℝ) / (q : ℝ) := by
  simp only [leRat, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hq, hk⟩, hle⟩ := h
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hP : (0 : ℝ) < (2 : ℝ) ^ V.k.toNat := by positivity
  have hcast : ((V.lo : ℝ) * (q : ℝ)) ≤ ((p : ℝ) * (2 : ℝ) ^ V.k.toNat) := by
    have h' : ((V.lo * q : ℤ) : ℝ) ≤ ((p * (2 : ℤ) ^ V.k.toNat : ℤ) : ℝ) := by
      exact_mod_cast hle
    push_cast at h'
    exact h'
  have h1 : (V.lo : ℝ) ≤ ((p : ℝ) * (2 : ℝ) ^ V.k.toNat) / (q : ℝ) :=
    (le_div_iff₀ hqR).mpr hcast
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos.mpr hP))
  have h3 : (((p : ℝ) * (2 : ℝ) ^ V.k.toNat) / (q : ℝ)) * ((2 : ℝ) ^ V.k.toNat)⁻¹
      = (p : ℝ) / (q : ℝ) := by field_simp
  rw [h3] at h2
  rwa [zpow_neg_natCast hk]

/-- `p/q ≤ V.hi · 2^-k` as a pure-integer check (`q > 0`, `0 ≤ k`). -/
def geRat (V : DC) (p q : ℤ) : Bool :=
  decide (0 < q) && decide (0 ≤ V.k) &&
    decide (p * (2 : ℤ) ^ V.k.toNat ≤ V.hi * q)

theorem geRat_sound {V : DC} {p q : ℤ} (h : geRat V p q = true) :
    (p : ℝ) / (q : ℝ) ≤ (V.hi : ℝ) * (2 : ℝ) ^ (-(V.k : ℤ)) := by
  simp only [geRat, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hq, hk⟩, hle⟩ := h
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hP : (0 : ℝ) < (2 : ℝ) ^ V.k.toNat := by positivity
  have hcast : ((p : ℝ) * (2 : ℝ) ^ V.k.toNat) ≤ ((V.hi : ℝ) * (q : ℝ)) := by
    have h' : ((p * (2 : ℤ) ^ V.k.toNat : ℤ) : ℝ) ≤ ((V.hi * q : ℤ) : ℝ) := by
      exact_mod_cast hle
    push_cast at h'
    exact h'
  have h1 : ((p : ℝ) * (2 : ℝ) ^ V.k.toNat) / (q : ℝ) ≤ (V.hi : ℝ) :=
    (div_le_iff₀ hqR).mpr hcast
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos.mpr hP))
  have h3 : (((p : ℝ) * (2 : ℝ) ^ V.k.toNat) / (q : ℝ)) * ((2 : ℝ) ^ V.k.toNat)⁻¹
      = (p : ℝ) / (q : ℝ) := by field_simp
  rw [h3] at h2
  rwa [zpow_neg_natCast hk]

/-- `V.mem (p/q)` as a pure-integer check. -/
def memRat (V : DC) (p q : ℤ) : Bool := leRat V p q && geRat V p q

theorem memRat_sound {V : DC} {p q : ℤ} (h : memRat V p q = true) :
    V.mem ((p : ℝ) / (q : ℝ)) := by
  simp only [memRat, Bool.and_eq_true] at h
  exact ⟨leRat_sound h.1, geRat_sound h.2⟩


/-! ## §3 Constant jets -/

/-- The source of a shared constant jet of a wt1 leaf. -/
inductive ConstSrc where
  | rat (p q : ℤ)
  | int (n : ℤ)
  | ratN (p q : ℕ)
  | sqrt2
  | pi
  | mm1
  | mm2

/-- The real value of a constant source. -/
noncomputable def ConstSrc.val : ConstSrc → ℝ
  | .rat p q => (p : ℝ) / (q : ℝ)
  | .int n => (n : ℝ)
  | .ratN p q => (p : ℝ) / (q : ℝ)
  | .sqrt2 => Real.sqrt 2
  | .pi => Real.pi
  | .mm1 => Kepler.Text.mm1
  | .mm2 => Kepler.Text.mm2

/-- The (constant) tree function of a constant source. -/
noncomputable def ConstSrc.toFun (s : ConstSrc) : (Fin 3 → ℝ) → ℝ := fun _ => s.val

/-- A constant literal: a `DC` bracket plus its source. -/
structure ConstData where
  V : DC
  src : ConstSrc

/-- **The constant check**: rational bracket / `√2` square bracket / the
landed `π`,`mm1`,`mm2` rational brackets.  (`0 ≤ k` is checked for `√2`.) -/
def constCheck (d : ConstData) : Bool :=
  match d.src with
  | .rat p q => memRat d.V p q
  | .int n => memRat d.V n 1
  | .ratN p q => memRat d.V (p : ℤ) (q : ℤ)
  | .sqrt2 =>
      decide (0 ≤ d.V.k) &&
      decide (d.V.lo * d.V.lo ≤ 2 * (2 : ℤ) ^ (2 * d.V.k.toNat)) &&
      decide (2 * (2 : ℤ) ^ (2 * d.V.k.toNat) ≤ d.V.hi * d.V.hi) &&
      decide (0 ≤ d.V.hi)
  | .pi => leRat d.V 314159265358979323846 100000000000000000000 &&
      geRat d.V 314159265358979323847 100000000000000000000
  | .mm1 => leRat d.V 10120808 10000000 && geRat d.V 10120809 10000000
  | .mm2 => leRat d.V 2541450 100000000 && geRat d.V 2541451 100000000

/-- The constant jet: value bracket `V`, zero partials. -/
def ConstData.toJet (d : ConstData) : DCJet := ⟨d.V, fun _ => dInt 0⟩

/-- `constDC_mem`, restated in this module (leaf-local today). -/
theorem constJet_mem (V : DC) (v : ℝ) (h : V.mem v) (E : Set (Fin 3 → ℝ)) :
    JetMem (⟨V, fun _ => dInt 0⟩ : DCJet) (fun _ : Fin 3 → ℝ => v) E := by
  refine ⟨fun _ _ => contDiffAt_const, fun _ _ => h, fun x _ i => ?_⟩
  have h0 : partial1 i (fun _ : Fin 3 → ℝ => v) x = 0 := by simp [partial1]
  rw [h0]
  show (dInt 0).mem (0 : ℝ)
  simpa using dInt_mem 0

/-- The `√2` square bracket from the check. -/
theorem sqrt2_bracket {V : DC}
    (h : (decide (0 ≤ V.k) &&
        decide (V.lo * V.lo ≤ 2 * (2 : ℤ) ^ (2 * V.k.toNat)) &&
        decide (2 * (2 : ℤ) ^ (2 * V.k.toNat) ≤ V.hi * V.hi) &&
        decide (0 ≤ V.hi)) = true) :
    V.mem (Real.sqrt 2) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk, hlo⟩, hhi⟩, hhi0⟩ := h
  have hP : (0 : ℝ) < (2 : ℝ) ^ V.k.toNat := by positivity
  have h2P : (0 : ℝ) < (2 : ℝ) ^ (2 * V.k.toNat) := by positivity
  have hsplit : (2 : ℝ) ^ (2 * V.k.toNat)
      = (2 : ℝ) ^ V.k.toNat * (2 : ℝ) ^ V.k.toNat := by
    rw [show 2 * V.k.toNat = V.k.toNat + V.k.toNat by ring, pow_add]
  have hcast1 : ((V.lo : ℝ) * (V.lo : ℝ)) ≤ (2 : ℝ) ^ (2 * V.k.toNat) * 2 := by
    have h' : ((V.lo * V.lo : ℤ) : ℝ)
        ≤ ((2 * (2 : ℤ) ^ (2 * V.k.toNat) : ℤ) : ℝ) := by exact_mod_cast hlo
    push_cast at h'
    linarith
  have hcast2 : (2 : ℝ) ^ (2 * V.k.toNat) * 2 ≤ ((V.hi : ℝ) * (V.hi : ℝ)) := by
    have h' : ((2 * (2 : ℤ) ^ (2 * V.k.toNat) : ℤ) : ℝ)
        ≤ ((V.hi * V.hi : ℤ) : ℝ) := by exact_mod_cast hhi
    push_cast at h'
    linarith
  have hx2 : ((V.lo : ℝ) * (2 : ℝ) ^ (-(V.k : ℤ)))
      * ((V.lo : ℝ) * (2 : ℝ) ^ (-(V.k : ℤ))) ≤ 2 := by
    rw [zpow_neg_natCast hk]
    have e : (V.lo : ℝ) * ((2 : ℝ) ^ V.k.toNat)⁻¹ * ((V.lo : ℝ) * ((2 : ℝ) ^ V.k.toNat)⁻¹)
        = ((V.lo : ℝ) * V.lo) * (((2 : ℝ) ^ V.k.toNat) * (2 : ℝ) ^ V.k.toNat)⁻¹ := by
      field_simp
    rw [e, ← hsplit]
    have h2' : (0 : ℝ) < ((2 : ℝ) ^ (2 * V.k.toNat))⁻¹ := inv_pos.mpr h2P
    calc ((V.lo : ℝ) * V.lo) * ((2 : ℝ) ^ (2 * V.k.toNat))⁻¹
        ≤ (((2 : ℝ) ^ (2 * V.k.toNat)) * 2) * ((2 : ℝ) ^ (2 * V.k.toNat))⁻¹ :=
          mul_le_mul_of_nonneg_right hcast1 h2'.le
      _ = 2 := by field_simp
  have hy2 : 2 ≤ ((V.hi : ℝ) * (2 : ℝ) ^ (-(V.k : ℤ)))
      * ((V.hi : ℝ) * (2 : ℝ) ^ (-(V.k : ℤ))) := by
    rw [zpow_neg_natCast hk]
    have e : (V.hi : ℝ) * ((2 : ℝ) ^ V.k.toNat)⁻¹ * ((V.hi : ℝ) * ((2 : ℝ) ^ V.k.toNat)⁻¹)
        = ((V.hi : ℝ) * V.hi) * (((2 : ℝ) ^ V.k.toNat) * (2 : ℝ) ^ V.k.toNat)⁻¹ := by
      field_simp
    rw [e, ← hsplit]
    have h2' : (0 : ℝ) < ((2 : ℝ) ^ (2 * V.k.toNat))⁻¹ := inv_pos.mpr h2P
    calc 2 = (((2 : ℝ) ^ (2 * V.k.toNat)) * 2) * ((2 : ℝ) ^ (2 * V.k.toNat))⁻¹ := by
          field_simp
      _ ≤ ((V.hi : ℝ) * V.hi) * ((2 : ℝ) ^ (2 * V.k.toNat))⁻¹ :=
          mul_le_mul_of_nonneg_right hcast2 h2'.le
  constructor
  · by_cases hx0 : (V.lo : ℝ) * (2 : ℝ) ^ (-(V.k : ℤ)) ≤ 0
    · exact le_trans hx0 (Real.sqrt_nonneg 2)
    · push_neg at hx0
      exact Real.le_sqrt_of_sq_le (by simpa [sq] using hx2)
  · have hy0 : (0 : ℝ) ≤ (V.hi : ℝ) * (2 : ℝ) ^ (-(V.k : ℤ)) :=
      mul_nonneg (by exact_mod_cast hhi0) (zpow_pos (by norm_num) _).le
    exact (Real.sqrt_le_left hy0).mpr (by simpa [sq] using hy2)

/-- **Constant soundness**: the check yields `JetMem` of the constant jet. -/
theorem constCheck_sound (d : ConstData) (h : constCheck d = true)
    (E : Set (Fin 3 → ℝ)) :
    JetMem d.toJet d.src.toFun E := by
  obtain ⟨V, src⟩ := d
  have key : ∀ (v : ℝ), V.mem v →
      JetMem (⟨V, fun _ => dInt 0⟩ : DCJet) (fun _ : Fin 3 → ℝ => v) E :=
    fun v hv => constJet_mem V v hv E
  cases src with
  | rat p q =>
    simp only [constCheck] at h
    exact key _ (memRat_sound h)
  | int n =>
    simp only [constCheck] at h
    refine key _ ?_
    show V.mem ((n : ℤ) : ℝ)
    simpa using memRat_sound (p := n) (q := 1) h
  | ratN p q =>
    simp only [constCheck] at h
    refine key _ ?_
    show V.mem ((p : ℝ) / (q : ℝ))
    simpa using memRat_sound (p := (p : ℤ)) (q := (q : ℤ)) h
  | sqrt2 =>
    simp only [constCheck] at h
    exact key _ (sqrt2_bracket h)
  | pi =>
    simp only [constCheck, Bool.and_eq_true] at h
    have e1 : (((314159265358979323846 : ℤ) : ℝ) / ((100000000000000000000 : ℤ) : ℝ))
        = (3.14159265358979323846 : ℝ) := by norm_num
    have e2 : (((314159265358979323847 : ℤ) : ℝ) / ((100000000000000000000 : ℤ) : ℝ))
        = (3.14159265358979323847 : ℝ) := by norm_num
    refine key _ ⟨le_trans (leRat_sound h.1) ?_, le_trans ?_ (geRat_sound h.2)⟩
    · rw [e1]; exact le_of_lt Real.pi_gt_d20
    · rw [e2]; exact le_of_lt Real.pi_lt_d20
  | mm1 =>
    simp only [constCheck, Bool.and_eq_true] at h
    have e1 : (((10120808 : ℤ) : ℝ) / ((10000000 : ℤ) : ℝ)) = ((1.0120808 : ℚ) : ℝ) := by
      norm_num
    have e2 : (((10120809 : ℤ) : ℝ) / ((10000000 : ℤ) : ℝ)) = ((1.0120809 : ℚ) : ℝ) := by
      norm_num
    refine key _ ⟨le_trans (leRat_sound h.1) ?_, le_trans ?_ (geRat_sound h.2)⟩
    · rw [e1]; exact lk_mm1_mem.1
    · rw [e2]; exact lk_mm1_mem.2
  | mm2 =>
    simp only [constCheck, Bool.and_eq_true] at h
    have e1 : (((2541450 : ℤ) : ℝ) / ((100000000 : ℤ) : ℝ)) = ((0.02541450 : ℚ) : ℝ) := by
      norm_num
    have e2 : (((2541451 : ℤ) : ℝ) / ((100000000 : ℤ) : ℝ)) = ((0.02541451 : ℚ) : ℝ) := by
      norm_num
    refine key _ ⟨le_trans (leRat_sound h.1) ?_, le_trans ?_ (geRat_sound h.2)⟩
    · rw [e1]; exact lk_mm2_mem.1
    · rw [e2]; exact lk_mm2_mem.2

/-- Constant soundness with the leaf's own tree function tied by `hf`. -/
theorem constCheck_sound' (d : ConstData) (h : constCheck d = true)
    (f : (Fin 3 → ℝ) → ℝ) (hf : f = d.src.toFun) (E : Set (Fin 3 → ℝ)) :
    JetMem d.toJet f E := by
  rw [hf]
  exact constCheck_sound d h E



/-! ## §4 `matan` endpoint arms -/

/-- One endpoint arm of a `matan` node. -/
inductive ArmKind where
  | d9
  | wp
  | u9
  | mir

/-- An endpoint literal: the arm kind, the (point) argument bracket, the
declared output bracket, and the sqrt literals the arm consumes. -/
structure ArmData where
  kind : ArmKind
  A : DC
  Mv : DC
  S : SqrtData
  Si : SqrtData

open DCMatan in
/-- `dMatanWp` with the `dSqrt A` slot replaced by the declared literal `S`. -/
def wpArm (A S : DC) : DC :=
  let W := dDiv (dSub S ONE) (dAdd S ONE)
  let W2 := dMul W W
  let X := dAdd (dMul QUARTER PIbr) (dMul W (evalA7 W2))
  let Y := dAdd (dMul QUARTER PIbr) (dMul W (evalA5 W2))
  dJoin (dDiv X S) (dDiv Y S)

open DCMatan in
/-- `dMatanU9` with the `dSqrt A` slot replaced by the declared literal `S`. -/
def u9Arm (A S : DC) : DC :=
  let R := dInv S
  let R2 := dMul R R
  let X := dSub (dMul HALF PIbr) (dMul R (evalA9 R2))
  let Y := dSub (dMul HALF PIbr) (dMul R (evalP9 R2))
  dJoin (dDiv X S) (dDiv Y S)

open DCMatan in
/-- `dMatanTightW` with the inner `dSqrt (dInv A)` replaced by `S` and the two
`Bool` branch tests passed explicitly (so the kernel can evaluate it). -/
def tightArm (A S : DC) (b1 b2 : Bool) : DC :=
  if b1 then (if b2 then wpArm (dInv A) S else u9Arm (dInv A) S)
  else u9Arm (dInv A) S

open DCMatan in
/-- `dMatanMir` with the `dSqrt A` slot replaced by `S`. -/
def mirArm (A S Minner : DC) : DC :=
  dSub (dDiv (dMul HALF PIbr) S) (dDiv Minner A)

/-- The declared arm output, with every `dSqrt` replaced by its literal. -/
def ArmData.armOut (d : ArmData) : DC :=
  match d.kind with
  | .d9 => dMatan9 d.A
  | .wp => wpArm d.A d.S.out
  | .u9 => u9Arm d.A d.S.out
  | .mir => mirArm d.A d.S.out
      (tightArm d.A d.Si.out (dLoGt (dInv d.A) ONE) (dHiLt (dInv d.A) (dInt 4)))

/-- The endpoints' arm-to-`dMatan*` bridges (rfl: only the sqrt slot differs). -/
theorem dMatan9_eq (A : DC) : dMatan9 A = dMatan9 A := rfl
theorem dMatanWp_eq {A S : DC} (h : S = dSqrt A) : wpArm A S = dMatanWp A := by
  rw [h]; rfl
theorem dMatanU9_eq {A S : DC} (h : S = dSqrt A) : u9Arm A S = dMatanU9 A := by
  rw [h]; rfl
theorem dMatanTightW_eq {A S : DC} (h : S = dSqrt (dInv A)) :
    tightArm A S (dLoGt (dInv A) ONE) (dHiLt (dInv A) (dInt 4)) = dMatanTightW A := by
  rw [h]; rfl
theorem dMatanMir_eq {A S Minner : DC} (h : S = dSqrt A) :
    mirArm A S Minner = dMatanMir A Minner := by
  rw [h]; rfl

theorem dMatanMir_to {A S Minner : DC} (h : S = dSqrt A) :
    dMatanMir A Minner = mirArm A S Minner := by
  rw [h]; rfl

/-- **The arm check.**  `sqrtCheck` supplies the `dSqrt` literals; the gates are
the landed `_mem` hypotheses; `dcEq (armOut) Mv` is the per-leaf arithmetic. -/
def armCheck (d : ArmData) : Bool :=
  match d.kind with
  | .d9 => dLoBig d.A && dcEq (dMatan9 d.A) d.Mv
  | .wp => sqrtCheck d.S && dcEq d.S.A d.A && dLoBig d.A && dLoGt d.A ONE &&
      dLoBig (dAdd d.S.out ONE) && dcEq (wpArm d.A d.S.out) d.Mv
  | .u9 => sqrtCheck d.S && dcEq d.S.A d.A && dLoBig d.A &&
      dcEq (u9Arm d.A d.S.out) d.Mv
  | .mir => sqrtCheck d.S && sqrtCheck d.Si && dcEq d.S.A d.A &&
      dcEq d.Si.A (dInv d.A) && dLoBig d.A && dLoGt (dInv d.A) ONE &&
      dLoBig (dInv d.A) && dLoBig (dAdd d.Si.out ONE) &&
      dcEq (d.armOut) d.Mv

/-- Per-kind unfolding of `armCheck` (rfl; keeps the soundness proofs from
comparing two unfolded `dcEq` bodies). -/
theorem armCheck_d9 (A Mv : DC) (S Si : SqrtData) :
    armCheck ⟨ArmKind.d9, A, Mv, S, Si⟩ =
      (dLoBig A && dcEq (dMatan9 A) Mv) := rfl

theorem armCheck_wp (A Mv : DC) (S Si : SqrtData) :
    armCheck ⟨ArmKind.wp, A, Mv, S, Si⟩ =
      (sqrtCheck S && dcEq S.A A && dLoBig A && dLoGt A ONE &&
        dLoBig (dAdd S.out ONE) && dcEq (wpArm A S.out) Mv) := rfl

theorem armCheck_u9 (A Mv : DC) (S Si : SqrtData) :
    armCheck ⟨ArmKind.u9, A, Mv, S, Si⟩ =
      (sqrtCheck S && dcEq S.A A && dLoBig A &&
        dcEq (u9Arm A S.out) Mv) := rfl

theorem armCheck_mir (A Mv : DC) (S Si : SqrtData) :
    armCheck ⟨ArmKind.mir, A, Mv, S, Si⟩ =
      (sqrtCheck S && sqrtCheck Si && dcEq S.A A &&
        dcEq Si.A (dInv A) && dLoBig A && dLoGt (dInv A) ONE &&
        dLoBig (dInv A) && dLoBig (dAdd Si.out ONE) &&
        dcEq (mirArm A S.out (tightArm A Si.out (dLoGt (dInv A) ONE)
          (dHiLt (dInv A) (dInt 4)))) Mv) := rfl

/-- Congruence helpers (a bare-variable `rw` pattern is cheap; a compound
`dSqrt A` pattern makes the rewriter unfold `dAdd`/`dLoBig` bodies). -/
theorem dSqrt_congr {X Y : DC} (h : X = Y) : dSqrt X = dSqrt Y := by rw [h]

theorem dLoBig_dAdd_congr {X Y : DC} (h : X = Y) :
    dLoBig (dAdd X ONE) = dLoBig (dAdd Y ONE) := by rw [h]

/-- **Arm soundness**: the check yields the endpoint bracket. -/
theorem armCheck_sound (d : ArmData) (h : armCheck d = true) :
    ∀ r, d.A.mem r → d.Mv.mem (matan r) := by
  obtain ⟨kind, A, Mv, S, Si⟩ := d
  cases kind with
  | d9 =>
    rw [armCheck_d9] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hbig, hMv⟩ := h
    intro r hr
    have h1 := dMatan9_mem hr hbig
    exact (congrArg (fun X : DC => X.mem (matan r)) (dcEq_sound hMv)).mp h1
  | wp =>
    rw [armCheck_wp] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hSq, hSA⟩, hbig⟩, h1⟩, hden⟩, hMv⟩ := h
    have hseq : dSqrt A = S.out := (dSqrt_congr (dcEq_sound hSA)).symm.trans
      (sqrtCheck_sound S hSq)
    have hden' : dLoBig (dAdd (dSqrt A) ONE) = true :=
      (dLoBig_dAdd_congr hseq).trans hden
    intro r hr
    have hx := dMatanWp_mem hr hbig h1 hden'
    have hMv' : dMatanWp A = Mv :=
      (dMatanWp_eq (A := A) (S := S.out) hseq.symm).symm.trans (dcEq_sound hMv)
    exact (congrArg (fun X : DC => X.mem (matan r)) hMv').mp hx
  | u9 =>
    rw [armCheck_u9] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hSq, hSA⟩, hbig⟩, hMv⟩ := h
    have hseq : dSqrt A = S.out := (dSqrt_congr (dcEq_sound hSA)).symm.trans
      (sqrtCheck_sound S hSq)
    intro r hr
    have hx := dMatanU9_mem hr hbig
    have hMv' : dMatanU9 A = Mv :=
      (dMatanU9_eq (A := A) (S := S.out) hseq.symm).symm.trans (dcEq_sound hMv)
    exact (congrArg (fun X : DC => X.mem (matan r)) hMv').mp hx
  | mir =>
    rw [armCheck_mir] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hSq, hSiq⟩, hSA⟩, hSiA⟩, hbig⟩, hR1⟩, hRbig⟩, hden⟩, hMv⟩ := h
    have hseq : dSqrt A = S.out := (dSqrt_congr (dcEq_sound hSA)).symm.trans
      (sqrtCheck_sound S hSq)
    have hsieq : dSqrt (dInv A) = Si.out :=
      (dSqrt_congr (dcEq_sound hSiA)).symm.trans (sqrtCheck_sound Si hSiq)
    have hden' : dLoBig (dAdd (dSqrt (dInv A)) ONE) = true :=
      (dLoBig_dAdd_congr hsieq).trans hden
    intro r hr
    have hInner := dMatanTightW_mem hr hbig hden' hRbig
    have hx := dMatanMir_mem hr hInner hbig
    have htight : dMatanTightW A = tightArm A Si.out (dLoGt (dInv A) ONE)
        (dHiLt (dInv A) (dInt 4)) :=
      (dMatanTightW_eq (A := A) (S := Si.out) hsieq.symm).symm
    have harm : dMatanMir A (dMatanTightW A) =
        mirArm A S.out (tightArm A Si.out (dLoGt (dInv A) ONE)
          (dHiLt (dInv A) (dInt 4))) := by
      rw [dMatanMir_to hseq.symm]
      exact congrArg (fun X => mirArm A S.out X) htight
    have hMv' : dMatanMir A (dMatanTightW A) = Mv := harm.trans (dcEq_sound hMv)
    exact (congrArg (fun X : DC => X.mem (matan r)) hMv').mp hx





/-! ## §5 The `matan` hump jet and its `JetMem` -/

/-- The M9 `matan` jet: value from the endpoint-monotone hull `dMatanMono`,
partial from the monotone derivative hull `dMatanDHull` (copy of the leaf-local
def, now shared). -/
def matanHull (J : DCJet) (MvLo MvHi GHull : DC) : DCJet :=
  ⟨dMatanMono J.value MvLo MvHi, fun i => dMul GHull (J.part i)⟩

theorem matanHull_mem {J : DCJet} {f : (Fin 3 → ℝ) → ℝ} {D : Set (Fin 3 → ℝ)}
    {MvLo MvHi GHull : DC} (hJ : JetMem J f D)
    (hlo1 : dLoGt J.value (dInt (-1)) = true)
    (hMvLo : MvLo.mem (matan ((J.value.lo : ℝ) * (2:ℝ)^(-(J.value.k:ℤ)))))
    (hMvHi : MvHi.mem (matan ((J.value.hi : ℝ) * (2:ℝ)^(-(J.value.k:ℤ)))))
    (hG : ∀ r, J.value.mem r → GHull.mem (deriv matan r)) :
    JetMem (matanHull J MvLo MvHi GHull) (fun x => matan (f x)) D := by
  obtain ⟨h1, h2, h3⟩ := hJ
  have hlo1R : -1 < (J.value.lo : ℝ) * (2:ℝ)^(-(J.value.k:ℤ)) := by
    simpa [dInt] using dLoGt_sound hlo1
  have hmat : ∀ x ∈ D, ContDiffAt ℝ 1 matan (f x) := fun x hx =>
    MatanC1.contDiffAt_matan_gt (lt_of_lt_of_le hlo1R (h2 x hx).1)
  refine ⟨fun x hx => (hmat x hx).comp x (h1 x hx), fun x hx => ?_, fun x hx i => ?_⟩
  · exact dMatanMono_mem (h2 x hx) hlo1R hMvLo hMvHi
  · have hcomp : partial1 i (matan ∘ f) x = deriv matan (f x) * partial1 i f x :=
      partial1_comp (hmat x hx) (h1 x hx) i
    have htarget : partial1 i (fun y => matan (f y)) x
        = deriv matan (f x) * partial1 i f x := by
      have hfun : (fun y => matan (f y)) = matan ∘ f := rfl
      rw [hfun, hcomp]
    rw [htarget]
    exact dMul_mem (hG (f x) (h2 x hx)) (h3 x hx i)

/-! ## §6 A whole `matan` node -/

/-- The hull arm of a `matan` node (`dMatanDHullPos/Neg/Cross`). -/
inductive HullArm where
  | pos
  | neg
  | cross

/-- A `matan` node: the (box) argument bracket, the two endpoint brackets, the
gradient hull literal, the two endpoint arms, and the hull arm. -/
structure MatanData where
  A : DC
  MvLo : DC
  MvHi : DC
  H : DC
  lo : ArmData
  hi : ArmData
  hull : HullArm

/-- The hull-independent part of the node check. -/
def matanCommon (d : MatanData) : Bool :=
  dcEq d.lo.A (ptLo d.A) && dcEq d.hi.A (ptHi d.A) &&
  dcEq d.lo.Mv d.MvLo && dcEq d.hi.Mv d.MvHi &&
  dLoGt d.A (dInt (-1))

/-- The hull-arm check: the gradient literal and the landed `_mem` gates. -/
def hullCheck (d : MatanData) : Bool :=
  match d.hull with
  | .pos =>
    decide (0 < d.A.lo) &&
    dLoBig (ptLo d.A) && dLoBig (dAdd ONE (ptLo d.A)) &&
    dLoBig (dMul (dInt 2) (ptLo d.A)) &&
    dLoBig (ptHi d.A) && dLoBig (dAdd ONE (ptHi d.A)) &&
    dLoBig (dMul (dInt 2) (ptHi d.A)) &&
    dcEq (dMatanDHullPos d.A d.MvLo d.MvHi) d.H
  | .neg =>
    decide (d.A.hi < 0) &&
    dLoBig (dAdd ONE (ptLo d.A)) && dLoBig (dMul (dInt (-2)) (ptLo d.A)) &&
    dLoBig (dAdd ONE (ptHi d.A)) && dLoBig (dMul (dInt (-2)) (ptHi d.A)) &&
    dcEq (dMatanDHullNeg d.A d.MvLo d.MvHi) d.H
  | .cross =>
    decide (d.A.lo < 0) && decide (0 < d.A.hi) &&
    dLoBig (dAdd ONE (ptLo d.A)) && dLoBig (dMul (dInt (-2)) (ptLo d.A)) &&
    dLoBig (ptHi d.A) && dLoBig (dAdd ONE (ptHi d.A)) &&
    dLoBig (dMul (dInt 2) (ptHi d.A)) &&
    dcEq (dMatanDHullCross d.A d.MvLo d.MvHi) d.H

/-- **The `matan` node check**. -/
def matanCheck (d : MatanData) : Bool :=
  matanCommon d && armCheck d.lo && armCheck d.hi && hullCheck d

/-- The common part, unfolded. -/
theorem matanCheck_unfold (d : MatanData) :
    matanCheck d = (matanCommon d && armCheck d.lo && armCheck d.hi && hullCheck d) :=
  rfl

/-- The common part's facts. -/
theorem matanCommon_sound {d : MatanData} (h : matanCommon d = true) :
    d.lo.A = ptLo d.A ∧ d.hi.A = ptHi d.A ∧ d.lo.Mv = d.MvLo ∧
      d.hi.Mv = d.MvHi ∧ dLoGt d.A (dInt (-1)) = true := by
  obtain ⟨A, MvLo, MvHi, H, lo, hi, hull⟩ := d
  have h' : (dcEq lo.A (ptLo A) && dcEq hi.A (ptHi A) && dcEq lo.Mv MvLo &&
      dcEq hi.Mv MvHi && dLoGt A (dInt (-1))) = true := h
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h'
  exact ⟨dcEq_sound h1, dcEq_sound h2, dcEq_sound h3, dcEq_sound h4, h5⟩

theorem hullCheck_pos (A MvLo MvHi H : DC) (lo hi : ArmData) :
    hullCheck ⟨A, MvLo, MvHi, H, lo, hi, .pos⟩ =
      (decide (0 < A.lo) &&
        dLoBig (ptLo A) && dLoBig (dAdd ONE (ptLo A)) &&
        dLoBig (dMul (dInt 2) (ptLo A)) &&
        dLoBig (ptHi A) && dLoBig (dAdd ONE (ptHi A)) &&
        dLoBig (dMul (dInt 2) (ptHi A)) &&
        dcEq (dMatanDHullPos A MvLo MvHi) H) := rfl

theorem hullCheck_neg (A MvLo MvHi H : DC) (lo hi : ArmData) :
    hullCheck ⟨A, MvLo, MvHi, H, lo, hi, .neg⟩ =
      (decide (A.hi < 0) &&
        dLoBig (dAdd ONE (ptLo A)) && dLoBig (dMul (dInt (-2)) (ptLo A)) &&
        dLoBig (dAdd ONE (ptHi A)) && dLoBig (dMul (dInt (-2)) (ptHi A)) &&
        dcEq (dMatanDHullNeg A MvLo MvHi) H) := rfl

theorem hullCheck_cross (A MvLo MvHi H : DC) (lo hi : ArmData) :
    hullCheck ⟨A, MvLo, MvHi, H, lo, hi, .cross⟩ =
      (decide (A.lo < 0) && decide (0 < A.hi) &&
        dLoBig (dAdd ONE (ptLo A)) && dLoBig (dMul (dInt (-2)) (ptLo A)) &&
        dLoBig (ptHi A) && dLoBig (dAdd ONE (ptHi A)) &&
        dLoBig (dMul (dInt 2) (ptHi A)) &&
        dcEq (dMatanDHullCross A MvLo MvHi) H) := rfl

/-- **`matan` node soundness**: the check yields the `matanHull` `JetMem`. -/
theorem matanCheck_sound (d : MatanData) (h : matanCheck d = true)
    {J : DCJet} {f : (Fin 3 → ℝ) → ℝ} {D : Set (Fin 3 → ℝ)}
    (hJ : JetMem J f D) (hA : dcEq J.value d.A = true) :
    JetMem (matanHull J d.MvLo d.MvHi d.H) (fun x => matan (f x)) D := by
  obtain ⟨A, MvLo, MvHi, H, lo, hi, hull⟩ := d
  have hc : matanCheck ⟨A, MvLo, MvHi, H, lo, hi, hull⟩ = true := h
  rw [matanCheck_unfold] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hc, hloChk⟩, hhiChk⟩, hhull⟩ := hc
  obtain ⟨hloA, hhiA, hloMv, hhiMv, hlo1⟩ := matanCommon_sound hc
  have hJeq : J.value = A := dcEq_sound hA
  have hMvLoAny : ∀ r, lo.A.mem r → lo.Mv.mem (matan r) := armCheck_sound lo hloChk
  have hMvHiAny : ∀ r, hi.A.mem r → hi.Mv.mem (matan r) := armCheck_sound hi hhiChk
  have hMvLoPt : MvLo.mem (matan ((A.lo : ℝ) * (2:ℝ)^(-(A.k:ℤ)))) := by
    have hm0 : (ptLo A).mem ((A.lo : ℝ) * (2:ℝ)^(-(A.k:ℤ))) := ptLo_mem A
    have hm1 : lo.A.mem ((A.lo : ℝ) * (2:ℝ)^(-(A.k:ℤ))) :=
      (congrArg (fun X : DC => X.mem ((A.lo : ℝ) * (2:ℝ)^(-(A.k:ℤ)))) hloA).mpr hm0
    have hm2 := hMvLoAny _ hm1
    exact (congrArg (fun X : DC => X.mem (matan ((A.lo : ℝ) * (2:ℝ)^(-(A.k:ℤ))))) hloMv).mp hm2
  have hMvHiPt : MvHi.mem (matan ((A.hi : ℝ) * (2:ℝ)^(-(A.k:ℤ)))) := by
    have hm0 : (ptHi A).mem ((A.hi : ℝ) * (2:ℝ)^(-(A.k:ℤ))) := ptHi_mem A
    have hm1 : hi.A.mem ((A.hi : ℝ) * (2:ℝ)^(-(A.k:ℤ))) :=
      (congrArg (fun X : DC => X.mem ((A.hi : ℝ) * (2:ℝ)^(-(A.k:ℤ)))) hhiA).mpr hm0
    have hm2 := hMvHiAny _ hm1
    exact (congrArg (fun X : DC => X.mem (matan ((A.hi : ℝ) * (2:ℝ)^(-(A.k:ℤ))))) hhiMv).mp hm2
  have hMvLoJ : MvLo.mem (matan ((J.value.lo : ℝ) * (2:ℝ)^(-(J.value.k:ℤ)))) := by
    have e : ((J.value.lo : ℝ) * (2:ℝ)^(-(J.value.k:ℤ)))
        = ((A.lo : ℝ) * (2:ℝ)^(-(A.k:ℤ))) := by rw [hJeq]
    rw [e]; exact hMvLoPt
  have hMvHiJ : MvHi.mem (matan ((J.value.hi : ℝ) * (2:ℝ)^(-(J.value.k:ℤ)))) := by
    have e : ((J.value.hi : ℝ) * (2:ℝ)^(-(J.value.k:ℤ)))
        = ((A.hi : ℝ) * (2:ℝ)^(-(A.k:ℤ))) := by rw [hJeq]
    rw [e]; exact hMvHiPt
  have hlo1J : dLoGt J.value (dInt (-1)) = true :=
    (congrArg (fun X : DC => dLoGt X (dInt (-1))) hJeq).trans hlo1
  have hG : ∀ r, J.value.mem r → H.mem (deriv matan r) := by
    intro r hr
    have hrA : A.mem r := (congrArg (fun X : DC => X.mem r) hJeq).mp hr
    cases hull with
    | pos =>
      rw [hullCheck_pos] at hhull
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhull
      obtain ⟨⟨⟨⟨⟨⟨⟨hlo, hbigLo⟩, hden1Lo⟩, hden2Lo⟩, hbigHi⟩, hden1Hi⟩, hden2Hi⟩, hH⟩ := hhull
      have hge := dMatanDHullPos_mem hrA hlo hMvLoPt hMvHiPt hbigLo hden1Lo hden2Lo
        hbigHi hden1Hi hden2Hi
      exact (congrArg (fun X : DC => X.mem (deriv matan r)) (dcEq_sound hH)).mp hge
    | neg =>
      rw [hullCheck_neg] at hhull
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhull
      obtain ⟨⟨⟨⟨⟨hhi, hden1Lo⟩, hden2Lo⟩, hden1Hi⟩, hden2Hi⟩, hH⟩ := hhull
      have hlo1R : -1 < (A.lo : ℝ) * (2:ℝ)^(-(A.k:ℤ)) := by
        simpa [dInt] using dLoGt_sound hlo1
      have hge := dMatanDHullNeg_mem hrA hhi hlo1R hMvLoPt hMvHiPt hden1Lo hden2Lo
        hden1Hi hden2Hi
      exact (congrArg (fun X : DC => X.mem (deriv matan r)) (dcEq_sound hH)).mp hge
    | cross =>
      rw [hullCheck_cross] at hhull
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhull
      obtain ⟨⟨⟨⟨⟨⟨⟨hlo, hhi⟩, hden1Lo⟩, hden2Lo⟩, hbigHi⟩, hden1Hi⟩, hden2Hi⟩, hH⟩ := hhull
      have hlo1R : -1 < (A.lo : ℝ) * (2:ℝ)^(-(A.k:ℤ)) := by
        simpa [dInt] using dLoGt_sound hlo1
      have hge := dMatanDHullCross_mem hrA hlo hhi hlo1R hMvLoPt hMvHiPt hden1Lo hden2Lo
        hbigHi hden1Hi hden2Hi
      exact (congrArg (fun X : DC => X.mem (deriv matan r)) (dcEq_sound hH)).mp hge
  exact matanHull_mem hJ hlo1J hMvLoJ hMvHiJ hG

/-! ## §7 The `Dlt` corner bracket -/

/-- `2^-200`, the wt1 grid scale. -/
noncomputable def t200 : ℝ := (2 : ℝ) ^ (-(200 : ℤ))

/-- `2^-1200`, the `Dlt` corner-value scale. -/
noncomputable def t1200 : ℝ := (2 : ℝ) ^ (-(1200 : ℤ))

/-- The pure-`Int` `Delta` numerator at the `2^-1200` grid (the
`nb21_dlt_eq` symmetric polynomial: `x4 = m4²·2^-400`, …, the mixed term is
`m4²m5²m6²·2^-1200`). -/
def deltaZ (m4 m5 m6 : ℤ) : ℤ :=
  (-2 * (m4 ^ 4 + m5 ^ 4 + m6 ^ 4)
      + 4 * (m4 ^ 2 * m5 ^ 2 + m4 ^ 2 * m6 ^ 2 + m5 ^ 2 * m6 ^ 2)) * (2 : ℤ) ^ 400
    - m4 ^ 2 * m5 ^ 2 * m6 ^ 2

/-- `Delta` as a polynomial in `t = y/m` (the `nb21_dlt_eq` form, factored). -/
theorem deltaX_poly (t : ℝ) (m4 m5 m6 : ℤ) :
    deltaX (((m4 : ℝ) * t) * ((m4 : ℝ) * t)) 2
           (((m5 : ℝ) * t) * ((m5 : ℝ) * t)) 2
           (((m6 : ℝ) * t) * ((m6 : ℝ) * t)) 2
      = (-2 * ((m4 : ℝ) ^ 4 + (m5 : ℝ) ^ 4 + (m6 : ℝ) ^ 4)
          + 4 * ((m4 : ℝ) ^ 2 * (m5 : ℝ) ^ 2 + (m4 : ℝ) ^ 2 * (m6 : ℝ) ^ 2
            + (m5 : ℝ) ^ 2 * (m6 : ℝ) ^ 2)) * t ^ 4
        - (m4 : ℝ) ^ 2 * (m5 : ℝ) ^ 2 * (m6 : ℝ) ^ 2 * t ^ 6 := by
  rw [Kepler.NliBanks21.nb21_dlt_eq]
  ring

theorem t200_sq : t200 ^ 2 = (2 : ℝ) ^ (-(400 : ℤ)) := by
  unfold t200
  rw [← zpow_natCast ((2 : ℝ) ^ (-(200 : ℤ))) 2, ← zpow_mul]
  norm_num

theorem t200_pow4 : t200 ^ 4 = (2 : ℝ) ^ (-(800 : ℤ)) := by
  unfold t200
  rw [← zpow_natCast ((2 : ℝ) ^ (-(200 : ℤ))) 4, ← zpow_mul]
  norm_num

theorem t200_pow6 : t200 ^ 6 = (2 : ℝ) ^ (-(1200 : ℤ)) := by
  unfold t200
  rw [← zpow_natCast ((2 : ℝ) ^ (-(200 : ℤ))) 6, ← zpow_mul]
  norm_num

theorem t200_pow4_mul : t200 ^ 4 * (2 : ℝ) ^ (1200 : ℤ) = (2 : ℝ) ^ (400 : ℤ) := by
  rw [t200_pow4, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

theorem t200_pow6_mul : t200 ^ 6 * (2 : ℝ) ^ (1200 : ℤ) = 1 := by
  rw [t200_pow6, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

theorem t1200_mul : t1200 * (2 : ℝ) ^ (1200 : ℤ) = 1 := by
  unfold t1200
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

/-- **The grid identity**: `Delta` at the `2^-200` grid equals the integer
`deltaZ` at the `2^-1200` scale. -/
theorem deltaX_grid (m4 m5 m6 : ℤ) :
    deltaX (((m4 : ℝ) * t200) * ((m4 : ℝ) * t200)) 2
           (((m5 : ℝ) * t200) * ((m5 : ℝ) * t200)) 2
           (((m6 : ℝ) * t200) * ((m6 : ℝ) * t200)) 2
      = (deltaZ m4 m5 m6 : ℝ) * t1200 := by
  rw [deltaX_poly]
  have hC : (2 : ℝ) ^ (1200 : ℤ) ≠ 0 := by positivity
  have hPQ : (deltaZ m4 m5 m6 : ℝ)
      = (-2 * ((m4 : ℝ) ^ 4 + (m5 : ℝ) ^ 4 + (m6 : ℝ) ^ 4)
          + 4 * ((m4 : ℝ) ^ 2 * (m5 : ℝ) ^ 2 + (m4 : ℝ) ^ 2 * (m6 : ℝ) ^ 2
            + (m5 : ℝ) ^ 2 * (m6 : ℝ) ^ 2)) * (2 : ℝ) ^ (400 : ℤ)
        - (m4 : ℝ) ^ 2 * (m5 : ℝ) ^ 2 * (m6 : ℝ) ^ 2 := by
    simp only [deltaZ]
    push_cast
    ring
  refine mul_right_cancel₀ hC ?_
  calc ((-2 * ((m4 : ℝ) ^ 4 + (m5 : ℝ) ^ 4 + (m6 : ℝ) ^ 4)
          + 4 * ((m4 : ℝ) ^ 2 * (m5 : ℝ) ^ 2 + (m4 : ℝ) ^ 2 * (m6 : ℝ) ^ 2
            + (m5 : ℝ) ^ 2 * (m6 : ℝ) ^ 2)) * t200 ^ 4
        - (m4 : ℝ) ^ 2 * (m5 : ℝ) ^ 2 * (m6 : ℝ) ^ 2 * t200 ^ 6)
        * (2 : ℝ) ^ (1200 : ℤ)
      = (-2 * ((m4 : ℝ) ^ 4 + (m5 : ℝ) ^ 4 + (m6 : ℝ) ^ 4)
          + 4 * ((m4 : ℝ) ^ 2 * (m5 : ℝ) ^ 2 + (m4 : ℝ) ^ 2 * (m6 : ℝ) ^ 2
            + (m5 : ℝ) ^ 2 * (m6 : ℝ) ^ 2)) * (t200 ^ 4 * (2 : ℝ) ^ (1200 : ℤ))
        - (m4 : ℝ) ^ 2 * (m5 : ℝ) ^ 2 * (m6 : ℝ) ^ 2 * (t200 ^ 6 * (2 : ℝ) ^ (1200 : ℤ)) := by
          ring
    _ = (-2 * ((m4 : ℝ) ^ 4 + (m5 : ℝ) ^ 4 + (m6 : ℝ) ^ 4)
          + 4 * ((m4 : ℝ) ^ 2 * (m5 : ℝ) ^ 2 + (m4 : ℝ) ^ 2 * (m6 : ℝ) ^ 2
            + (m5 : ℝ) ^ 2 * (m6 : ℝ) ^ 2)) * (2 : ℝ) ^ (400 : ℤ)
        - (m4 : ℝ) ^ 2 * (m5 : ℝ) ^ 2 * (m6 : ℝ) ^ 2 := by
          rw [t200_pow4_mul, t200_pow6_mul, mul_one]
    _ = (deltaZ m4 m5 m6 : ℝ) := hPQ.symm
    _ = ((deltaZ m4 m5 m6 : ℝ) * t1200) * (2 : ℝ) ^ (1200 : ℤ) := by
          rw [mul_assoc, t1200_mul, mul_one]


/-- `2.4618 ≤ m·2^-200` from the integer check `24618·2^200 ≤ m·10^4`. -/
theorem thresh4618 {m : ℤ} (h : 24618 * (2 : ℤ) ^ 200 ≤ m * 10000) :
    (2.4618 : ℝ) ≤ (m : ℝ) * t200 := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ 200 := by positivity
  have ht : t200 = ((2 : ℝ) ^ 200)⁻¹ := by
    unfold t200
    rw [zpow_neg]
    rfl
  rw [ht]
  rw [show (2.4618 : ℝ) = (24618 : ℝ) / 10000 by norm_num]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 10000)]
  have e : (m : ℝ) * ((2 : ℝ) ^ 200)⁻¹ * 10000 = ((m : ℝ) * 10000) / (2 : ℝ) ^ 200 := by
    field_simp
  rw [e, le_div_iff₀ h2]
  exact_mod_cast h

/-- `2 ≤ m·2^-200` from the integer check `2^201 ≤ m`. -/
theorem thresh2 {m : ℤ} (h : (2 : ℤ) ^ 201 ≤ m) : (2 : ℝ) ≤ (m : ℝ) * t200 := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ 200 := by positivity
  have ht : t200 = ((2 : ℝ) ^ 200)⁻¹ := by
    unfold t200
    rw [zpow_neg]
    rfl
  rw [ht]
  rw [show (m : ℝ) * ((2 : ℝ) ^ 200)⁻¹ = (m : ℝ) / (2 : ℝ) ^ 200 from
    (div_eq_mul_inv _ _).symm]
  rw [le_div_iff₀ h2]
  have h2p : (2 : ℝ) * (2 : ℝ) ^ 200 = (2 : ℝ) ^ 201 := by
    rw [mul_comm, ← pow_succ]
  rw [h2p]
  exact_mod_cast h

/-- The wt1 box of a `Dlt` corner: three `2^-200` grid intervals. -/
structure DltData where
  V : DC
  lo : Fin 3 → ℤ
  hi : Fin 3 → ℤ

/-- The box set of a `DltData`. -/
def DltData.box (d : DltData) : Set (Fin 3 → ℝ) :=
  {x | (⟨(200 : ℤ), d.lo 0, d.hi 0⟩ : DC).mem (x 0) ∧
       (⟨(200 : ℤ), d.lo 1, d.hi 1⟩ : DC).mem (x 1) ∧
       (⟨(200 : ℤ), d.lo 2, d.hi 2⟩ : DC).mem (x 2)}

/-- **The `Dlt` corner check**: the corner values on the `2^-1200` grid, the
outward bracket at `2^-200`, and the wide-base thresholds. -/
def dltCheck (d : DltData) : Bool :=
  decide (d.V.k = 200) &&
  decide (d.V.lo * (2 : ℤ) ^ 1000 ≤ deltaZ (d.hi 0) (d.hi 1) (d.hi 2)) &&
  decide (deltaZ (d.lo 0) (d.lo 1) (d.lo 2) ≤ d.V.hi * (2 : ℤ) ^ 1000) &&
  decide (24618 * (2 : ℤ) ^ 200 ≤ d.lo 0 * 10000) &&
  decide (24618 * (2 : ℤ) ^ 200 ≤ d.hi 0 * 10000) &&
  decide ((2 : ℤ) ^ 201 ≤ d.lo 1) &&
  decide ((2 : ℤ) ^ 201 ≤ d.hi 1) &&
  decide ((2 : ℤ) ^ 201 ≤ d.lo 2) &&
  decide ((2 : ℤ) ^ 201 ≤ d.hi 2)

/-- **`Dlt` corner soundness**: the check brackets `Delta` on the box. -/
theorem dltCheck_sound (d : DltData) (h : dltCheck d = true) :
    ∀ x ∈ d.box,
      d.V.mem (deltaX (x 0 * x 0) 2 (x 1 * x 1) 2 (x 2 * x 2) 2) := by
  obtain ⟨V, lo, hi⟩ := d
  have h' : (decide (V.k = 200) &&
      decide (V.lo * (2 : ℤ) ^ 1000 ≤ deltaZ (hi 0) (hi 1) (hi 2)) &&
      decide (deltaZ (lo 0) (lo 1) (lo 2) ≤ V.hi * (2 : ℤ) ^ 1000) &&
      decide (24618 * (2 : ℤ) ^ 200 ≤ lo 0 * 10000) &&
      decide (24618 * (2 : ℤ) ^ 200 ≤ hi 0 * 10000) &&
      decide ((2 : ℤ) ^ 201 ≤ lo 1) &&
      decide ((2 : ℤ) ^ 201 ≤ hi 1) &&
      decide ((2 : ℤ) ^ 201 ≤ lo 2) &&
      decide ((2 : ℤ) ^ 201 ≤ hi 2)) = true := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hk, hbrLo⟩, hbrHi⟩, h4lo⟩, h4hi⟩, h5lo⟩, h5hi⟩, h6lo⟩, h6hi⟩ := h'
  intro x hx
  obtain ⟨hx4, hx5, hx6⟩ := hx
  -- endpoints and thresholds
  have h4loR : (2.4618 : ℝ) ≤ (lo 0 : ℝ) * t200 := thresh4618 h4lo
  have h4hiR : (2.4618 : ℝ) ≤ (hi 0 : ℝ) * t200 := thresh4618 h4hi
  have h5loR : (2 : ℝ) ≤ (lo 1 : ℝ) * t200 := thresh2 h5lo
  have h5hiR : (2 : ℝ) ≤ (hi 1 : ℝ) * t200 := thresh2 h5hi
  have h6loR : (2 : ℝ) ≤ (lo 2 : ℝ) * t200 := thresh2 h6lo
  have h6hiR : (2 : ℝ) ≤ (hi 2 : ℝ) * t200 := thresh2 h6hi
  -- box bounds
  have hx4lo : (lo 0 : ℝ) * t200 ≤ x 0 := by
    have := hx4.1; unfold t200 at this; exact this
  have hx4hi : x 0 ≤ (hi 0 : ℝ) * t200 := hx4.2
  have hx5lo : (lo 1 : ℝ) * t200 ≤ x 1 := hx5.1
  have hx5hi : x 1 ≤ (hi 1 : ℝ) * t200 := hx5.2
  have hx6lo : (lo 2 : ℝ) * t200 ≤ x 2 := hx6.1
  have hx6hi : x 2 ≤ (hi 2 : ℝ) * t200 := hx6.2
  have h4x : (2.4618 : ℝ) ≤ x 0 := le_trans h4loR hx4lo
  have h5x : (2 : ℝ) ≤ x 1 := le_trans h5loR hx5lo
  have h6x : (2 : ℝ) ≤ x 2 := le_trans h6loR hx6lo
  -- lower corner (x ≤ xlo componentwise)
  have hlow : deltaX (x 0 * x 0) 2 (x 1 * x 1) 2 (x 2 * x 2) 2
      ≤ deltaX (((lo 0 : ℝ) * t200) * ((lo 0 : ℝ) * t200)) 2
          (((lo 1 : ℝ) * t200) * ((lo 1 : ℝ) * t200)) 2
          (((lo 2 : ℝ) * t200) * ((lo 2 : ℝ) * t200)) 2 := by
    calc deltaX (x 0 * x 0) 2 (x 1 * x 1) 2 (x 2 * x 2) 2
        ≤ deltaX (((lo 0 : ℝ) * t200) * ((lo 0 : ℝ) * t200)) 2 (x 1 * x 1)
            2 (x 2 * x 2) 2 :=
          Kepler.Text.TaylorSecond.DltCornerWide.delta_mono_y4_wide
            (y4 := (lo 0 : ℝ) * t200) (y4' := x 0) h4loR h4x hx4lo h5x h6x
      _ ≤ deltaX (((lo 0 : ℝ) * t200) * ((lo 0 : ℝ) * t200)) 2
            (((lo 1 : ℝ) * t200) * ((lo 1 : ℝ) * t200)) 2 (x 2 * x 2) 2 :=
          M8Kit.delta_mono_y5_wide (y4 := (lo 0 : ℝ) * t200) (y5 := x 1)
            (y5' := (lo 1 : ℝ) * t200) h4loR h5x h5loR hx5lo h6x
      _ ≤ deltaX (((lo 0 : ℝ) * t200) * ((lo 0 : ℝ) * t200)) 2
            (((lo 1 : ℝ) * t200) * ((lo 1 : ℝ) * t200)) 2
            (((lo 2 : ℝ) * t200) * ((lo 2 : ℝ) * t200)) 2 :=
          M8Kit.delta_mono_y6_wide (y4 := (lo 0 : ℝ) * t200) (y6 := x 2)
            (y6' := (lo 2 : ℝ) * t200) h4loR h6x h6loR hx6lo h5loR
  -- upper corner (x ≥ xhi componentwise)
  have hupp : deltaX (((hi 0 : ℝ) * t200) * ((hi 0 : ℝ) * t200)) 2
        (((hi 1 : ℝ) * t200) * ((hi 1 : ℝ) * t200)) 2
        (((hi 2 : ℝ) * t200) * ((hi 2 : ℝ) * t200)) 2
      ≤ deltaX (x 0 * x 0) 2 (x 1 * x 1) 2 (x 2 * x 2) 2 := by
    calc deltaX (((hi 0 : ℝ) * t200) * ((hi 0 : ℝ) * t200)) 2
          (((hi 1 : ℝ) * t200) * ((hi 1 : ℝ) * t200)) 2
          (((hi 2 : ℝ) * t200) * ((hi 2 : ℝ) * t200)) 2
        ≤ deltaX (x 0 * x 0) 2 (((hi 1 : ℝ) * t200) * ((hi 1 : ℝ) * t200)) 2
            (((hi 2 : ℝ) * t200) * ((hi 2 : ℝ) * t200)) 2 :=
          Kepler.Text.TaylorSecond.DltCornerWide.delta_mono_y4_wide
            (y4 := x 0) (y4' := (hi 0 : ℝ) * t200) h4x h4hiR hx4hi h5hiR h6hiR
      _ ≤ deltaX (x 0 * x 0) 2 (x 1 * x 1) 2 (((hi 2 : ℝ) * t200) * ((hi 2 : ℝ) * t200)) 2 :=
          M8Kit.delta_mono_y5_wide (y4 := x 0) (y5 := (hi 1 : ℝ) * t200)
            (y5' := x 1) h4x h5hiR h5x hx5hi h6hiR
      _ ≤ deltaX (x 0 * x 0) 2 (x 1 * x 1) 2 (x 2 * x 2) 2 :=
          M8Kit.delta_mono_y6_wide (y4 := x 0) (y6 := (hi 2 : ℝ) * t200)
            (y6' := x 2) h4x h6hiR h6x hx6hi h5x
  -- corner values
  have eLo := deltaX_grid (lo 0) (lo 1) (lo 2)
  have eHi := deltaX_grid (hi 0) (hi 1) (hi 2)
  -- bracket conversions
  have b1 : (V.lo : ℝ) * (2 : ℝ) ^ (-(200 : ℤ))
      ≤ (deltaZ (hi 0) (hi 1) (hi 2) : ℝ) * t1200 := by
    have hcast : ((V.lo * (2 : ℤ) ^ 1000 : ℤ) : ℝ) ≤ (deltaZ (hi 0) (hi 1) (hi 2) : ℝ) := by
      exact_mod_cast hbrLo
    have ecast : ((V.lo * (2 : ℤ) ^ 1000 : ℤ) : ℝ) = (V.lo : ℝ) * (2 : ℝ) ^ 1000 := by
      rw [Int.cast_mul, Int.cast_pow]
      norm_num
    rw [ecast] at hcast
    have ht : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1200 : ℤ)) := (zpow_pos (by norm_num) _).le
    have hm := mul_le_mul_of_nonneg_right hcast ht
    have e : (2 : ℝ) ^ (1000 : ℤ) * (2 : ℝ) ^ (-(1200 : ℤ)) = (2 : ℝ) ^ (-(200 : ℤ)) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    calc (V.lo : ℝ) * (2 : ℝ) ^ (-(200 : ℤ))
        = ((V.lo : ℝ) * (2 : ℝ) ^ (1000 : ℤ)) * (2 : ℝ) ^ (-(1200 : ℤ)) := by
          rw [← e]; ring
      _ ≤ (deltaZ (hi 0) (hi 1) (hi 2) : ℝ) * (2 : ℝ) ^ (-(1200 : ℤ)) := hm
      _ = (deltaZ (hi 0) (hi 1) (hi 2) : ℝ) * t1200 := by unfold t1200; rfl
  have b2 : (deltaZ (lo 0) (lo 1) (lo 2) : ℝ) * t1200
      ≤ (V.hi : ℝ) * (2 : ℝ) ^ (-(200 : ℤ)) := by
    have hcast : (deltaZ (lo 0) (lo 1) (lo 2) : ℝ) ≤ ((V.hi * (2 : ℤ) ^ 1000 : ℤ) : ℝ) := by
      exact_mod_cast hbrHi
    have ecast : ((V.hi * (2 : ℤ) ^ 1000 : ℤ) : ℝ) = (V.hi : ℝ) * (2 : ℝ) ^ 1000 := by
      rw [Int.cast_mul, Int.cast_pow]
      norm_num
    rw [ecast] at hcast
    have ht : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1200 : ℤ)) := (zpow_pos (by norm_num) _).le
    have hm := mul_le_mul_of_nonneg_right hcast ht
    have e : (2 : ℝ) ^ (1000 : ℤ) * (2 : ℝ) ^ (-(1200 : ℤ)) = (2 : ℝ) ^ (-(200 : ℤ)) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    calc (deltaZ (lo 0) (lo 1) (lo 2) : ℝ) * t1200
        = (deltaZ (lo 0) (lo 1) (lo 2) : ℝ) * (2 : ℝ) ^ (-(1200 : ℤ)) := by unfold t1200; rfl
      _ ≤ ((V.hi : ℝ) * (2 : ℝ) ^ (1000 : ℤ)) * (2 : ℝ) ^ (-(1200 : ℤ)) := hm
      _ = (V.hi : ℝ) * (2 : ℝ) ^ (-(200 : ℤ)) := by
          rw [mul_assoc, e]
  have hvk : V.k = 200 := hk
  change (V.lo : ℝ) * (2 : ℝ) ^ (-(V.k : ℤ)) ≤ deltaX (x 0 * x 0) 2 (x 1 * x 1) 2 (x 2 * x 2) 2 ∧
    deltaX (x 0 * x 0) 2 (x 1 * x 1) 2 (x 2 * x 2) 2 ≤ (V.hi : ℝ) * (2 : ℝ) ^ (-(V.k : ℤ))
  rw [hvk]
  constructor
  · calc (V.lo : ℝ) * (2 : ℝ) ^ (-(200 : ℤ))
        ≤ (deltaZ (hi 0) (hi 1) (hi 2) : ℝ) * t1200 := b1
      _ = deltaX (((hi 0 : ℝ) * t200) * ((hi 0 : ℝ) * t200)) 2
            (((hi 1 : ℝ) * t200) * ((hi 1 : ℝ) * t200)) 2
            (((hi 2 : ℝ) * t200) * ((hi 2 : ℝ) * t200)) 2 := eHi.symm
      _ ≤ deltaX (x 0 * x 0) 2 (x 1 * x 1) 2 (x 2 * x 2) 2 := hupp
  · calc deltaX (x 0 * x 0) 2 (x 1 * x 1) 2 (x 2 * x 2) 2
        ≤ deltaX (((lo 0 : ℝ) * t200) * ((lo 0 : ℝ) * t200)) 2
            (((lo 1 : ℝ) * t200) * ((lo 1 : ℝ) * t200)) 2
            (((lo 2 : ℝ) * t200) * ((lo 2 : ℝ) * t200)) 2 := hlow
      _ = (deltaZ (lo 0) (lo 1) (lo 2) : ℝ) * t1200 := eLo
      _ ≤ (V.hi : ℝ) * (2 : ℝ) ^ (-(200 : ℤ)) := b2





/-! ## §8 The T2 prefix-fold `JetMem` extraction -/

/-- Extract the `JetMem` of a prefix fold whose root function is pinned by
`rfl` (copy of the leaf-local helper, now shared). -/
theorem jetMem_of_run {D : Set (Fin 3 → ℝ)} (B : Fin 3 → DC)
    (hbox : ∀ x ∈ D, ∀ i, (B i).mem (x i)) {N : List (T2Node D)} {r : DCJet}
    {g : (Fin 3 → ℝ) → ℝ} (h : t2RunIs (⟨B, N⟩ : T2Pass D) r = true)
    (hf : rootFun (Fold2 (t2Sem B hbox) N []) = some g) : JetMem r g D := by
  obtain ⟨S, rest, hfold, hSJ, hmem⟩ := t2Run_sound ⟨B, N⟩ hbox r (t2RunIs_sound h)
  have hSf : S.f = g := by
    have h' := hf
    rw [hfold] at h'
    exact Option.some.inj (by simpa only [rootFun] using h')
  simpa [hSf] using hmem


/-! ## §9 Negative (`lkB`) endpoints and the extended `matan` node — additive

The Phase 0 audit (`AUDIT.tsv`, 2026-12-03) of the 221 wt1 boxes found **60
endpoint instances in 8 leaves whose exact rational endpoint is negative**;
the landed `MatanData` (§6) only has positive `ArmData` endpoints.  A negative
endpoint is proved by `MatanNegKit.lkB_matan_neg_pt` (exact-`ℚ` artanh
bracket).  This section adds, without changing any landed definition:

* `lkbNum`/`lkbDen`/`lkbHiNum`/`lkbHiDen` — the exact `ℤ` numerator and
  denominator of `lkB5r q / q` and its upper companion (`q = qn/qd`);
* `NegArmData` / `negArmCheck` / `negArmCheck_sound` — a negative point
  bracket checked by pure integer arithmetic;
* `Endpoint` — the union `pos arm | neg | zero`, with `check` and
  `check_sound : ∀ r, lit.mem r → V.mem (matan r)`;
* `MatanData2` / `matanCheck2` / `matanCheck2_sound` — a `matan` node whose
  two endpoints are `Endpoint`s; the hull dispatch is the landed `hullCheck`.

The audit found **zero** zero-endpoints in the 221 boxes (`zero_pts = 0`); the
`zero` arm (`matan 0 = 1`) is included so the union is total and is exercised
by a probe only.  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

/-- `945·qd^8·(lkB5r (qn/qd) / (qn/qd))`'s numerator minus the `945·qd^8`
term is collected here: `lkB5r q / q = 1 + q²/3 + q⁴/5 + q⁶/7 + q⁸/9`. -/
def lkbNum (qn qd : ℕ) : ℤ :=
  945 * (qd : ℤ) ^ 8 + 315 * (qn : ℤ) ^ 2 * (qd : ℤ) ^ 6 +
    189 * (qn : ℤ) ^ 4 * (qd : ℤ) ^ 4 + 135 * (qn : ℤ) ^ 6 * (qd : ℤ) ^ 2 +
    105 * (qn : ℤ) ^ 8

/-- The common denominator `945·qd^8`. -/
def lkbDen (qd : ℕ) : ℤ := 945 * (qd : ℤ) ^ 8

/-- Numerator of `lkB5r q / q + q^10/(1-q^2)` over `lkbHiDen`. -/
def lkbHiNum (qn qd : ℕ) : ℤ :=
  lkbNum qn qd * ((qd : ℤ) ^ 2 - (qn : ℤ) ^ 2) + 945 * (qn : ℤ) ^ 10

/-- Denominator of the upper companion: `945·qd^8·(qd^2-qn^2)`. -/
def lkbHiDen (qn qd : ℕ) : ℤ :=
  945 * (qd : ℤ) ^ 8 * ((qd : ℤ) ^ 2 - (qn : ℤ) ^ 2)

/-- `lkB5r q / q` as the integer fraction `lkbNum/lkbDen` (`q = qn/qd`). -/
theorem lkb5r_div_eq {qn qd : ℕ} (hqn : (qn : ℚ) ≠ 0) (hqd : (qd : ℚ) ≠ 0) :
    lkB5r ((qn : ℚ) / (qd : ℚ)) / ((qn : ℚ) / (qd : ℚ))
      = (lkbNum qn qd : ℚ) / (lkbDen qd : ℚ) := by
  simp only [lkB5r, lkbNum, lkbDen]
  push_cast
  field_simp
  ring

/-- The upper companion `Vhi` as the integer fraction `lkbHiNum/lkbHiDen`. -/
theorem lkb5r_hi_eq {qn qd : ℕ} (hqn : (qn : ℚ) ≠ 0) (hqd : (qd : ℚ) ≠ 0)
    (hq2 : ((qd : ℚ) ^ 2 - (qn : ℚ) ^ 2) ≠ 0) :
    (lkB5r ((qn : ℚ) / (qd : ℚ)) + (qn : ℚ) / (qd : ℚ) *
        (((qn : ℚ) / (qd : ℚ)) ^ 10 / (1 - ((qn : ℚ) / (qd : ℚ)) ^ 2)))
      / ((qn : ℚ) / (qd : ℚ))
      = (lkbHiNum qn qd : ℚ) / (lkbHiDen qn qd : ℚ) := by
  have h1 : (1 : ℚ) - ((qn : ℚ) / (qd : ℚ)) ^ 2
      = ((qd : ℚ) ^ 2 - (qn : ℚ) ^ 2) / (qd : ℚ) ^ 2 := by
    field_simp
  rw [h1]
  simp only [lkB5r, lkbHiNum, lkbHiDen, lkbNum]
  push_cast
  field_simp
  ring

/-- A negative point endpoint: the point literal `A` (`A.lo = A.hi`), the
rational sqrt brackets `ql = qn/qd`, `qh = rn/rd`, and the declared value
bracket `Mv` (`Mv.k = 200`). -/
structure NegArmData where
  A : DC
  qn : ℕ
  qd : ℕ
  rn : ℕ
  rd : ℕ
  Mv : DC

/-- The point facts: exact point, nonnegative scale, negative sign. -/
def negArmPointOk (d : NegArmData) : Bool :=
  decide (d.A.lo = d.A.hi) && decide (0 ≤ d.A.k) && decide (d.A.lo < 0)

/-- The rational range: `0 < ql ≤ qh < 1` (cross-multiplied). -/
def negArmQOk (d : NegArmData) : Bool :=
  decide (0 < d.qd) && decide (0 < d.rd) && decide (0 < d.qn) &&
    decide (d.qn * d.rd ≤ d.rn * d.qd) && decide (d.rn < d.rd)

/-- The two sqrt brackets `ql² ≤ -t ≤ qh²` (integers, `t = A.lo·2^-A.k`). -/
def negArmSqrtOk (d : NegArmData) : Bool :=
  decide ((d.qn : ℤ) ^ 2 * (2 : ℤ) ^ d.A.k.toNat ≤ (-d.A.lo) * (d.qd : ℤ) ^ 2) &&
  decide ((-d.A.lo) * (d.rd : ℤ) ^ 2 ≤ (d.rn : ℤ) ^ 2 * (2 : ℤ) ^ d.A.k.toNat)

/-- The dyadic literal `Mv` covers `[lkbNum/lkbDen, lkbHiNum/lkbHiDen]` at
`2^-200`. -/
def negArmBrOk (d : NegArmData) : Bool :=
  decide (d.Mv.k = 200) &&
  decide (d.Mv.lo * lkbDen d.qd ≤ lkbNum d.qn d.qd * (2 : ℤ) ^ 200) &&
  decide (lkbHiNum d.rn d.rd * (2 : ℤ) ^ 200 ≤ d.Mv.hi * lkbHiDen d.rn d.rd)

/-- **The negative point check** (all integer arithmetic). -/
def negArmCheck (d : NegArmData) : Bool :=
  negArmPointOk d && negArmQOk d && negArmSqrtOk d && negArmBrOk d

/-- The point literal of a checked negative endpoint is exact. -/
theorem negArmCheck_lo {d : NegArmData} (h : negArmCheck d = true) :
    d.A.lo = d.A.hi := by
  unfold negArmCheck at h
  simp only [Bool.and_eq_true] at h
  have hp : negArmPointOk d = true := h.1.1.1
  unfold negArmPointOk at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact hp.1.1

set_option maxHeartbeats 8000000 in
/-- **Negative point soundness**: the check yields `matan t` in the declared
bracket at the exact rational point `t = A.lo·2^-A.k`. -/
theorem negArmCheck_sound (d : NegArmData) (h : negArmCheck d = true) :
    d.Mv.mem (matan ((d.A.lo : ℝ) * (2 : ℝ) ^ (-(d.A.k : ℤ)))) := by
  unfold negArmCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpt, hqok⟩, hsok⟩, hbok⟩ := h
  unfold negArmPointOk at hpt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpt
  obtain ⟨⟨hdlo, hk⟩, htneg⟩ := hpt
  unfold negArmQOk at hqok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hqok
  obtain ⟨⟨⟨⟨hqd, hrd⟩, hqn⟩, hord⟩, hq1⟩ := hqok
  unfold negArmSqrtOk at hsok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsok
  obtain ⟨hql2, hqh2⟩ := hsok
  unfold negArmBrOk at hbok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbok
  obtain ⟨⟨hMvk, hbr⟩, hbr2⟩ := hbok
  -- rational names
  set ql : ℚ := (d.qn : ℚ) / (d.qd : ℚ) with hql
  set qh : ℚ := (d.rn : ℚ) / (d.rd : ℚ) with hqh
  have hqdQ : (0 : ℚ) < (d.qd : ℚ) := by exact_mod_cast hqd
  have hrdQ : (0 : ℚ) < (d.rd : ℚ) := by exact_mod_cast hrd
  have hqnQ : (0 : ℚ) < (d.qn : ℚ) := by exact_mod_cast hqn
  have hq0 : (0 : ℚ) < ql := by rw [hql]; exact div_pos hqnQ hqdQ
  have horder : ql ≤ qh := by
    rw [hql, hqh, div_le_div_iff₀ hqdQ hrdQ]
    exact_mod_cast hord
  have hq1' : qh < 1 := by
    rw [hqh, div_lt_one hrdQ]
    exact_mod_cast hq1
  have h2k : (0 : ℚ) < (2 : ℚ) ^ d.A.k.toNat := by positivity
  -- t
  set tI : ℚ := (d.A.lo : ℚ) / (2 : ℚ) ^ d.A.k.toNat with htI
  have ht0 : tI < 0 := by
    rw [htI]
    exact div_neg_of_neg_of_pos (by exact_mod_cast htneg) h2k
  -- -t ≤ qh^2  (from the integer bracket)
  have hneg : -tI ≤ qh ^ 2 := by
    have h' : ((-d.A.lo : ℤ) * (d.rd : ℤ) ^ 2 : ℚ)
        ≤ ((d.rn : ℤ) ^ 2 * (2 : ℤ) ^ d.A.k.toNat : ℚ) := by exact_mod_cast hqh2
    push_cast at h'
    rw [htI, hqh]
    rw [← neg_div]
    rw [div_pow]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have htm1 : -1 < tI := by
    have hqh2' : qh ^ 2 < 1 := by nlinarith [hq0, hq1']
    linarith
  -- ql^2 ≤ -t
  have hql2Q : ql ^ 2 ≤ -tI := by
    have h' : ((d.qn : ℤ) ^ 2 * (2 : ℤ) ^ d.A.k.toNat : ℚ)
        ≤ ((-d.A.lo : ℤ) * (d.qd : ℤ) ^ 2 : ℚ) := by exact_mod_cast hql2
    push_cast at h'
    rw [htI, hql, div_pow]
    rw [← neg_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  -- cast the two ℚ brackets to ℝ
  have hql2R : ((ql : ℚ) : ℝ) ^ 2 ≤ -((tI : ℚ) : ℝ) := by
    exact_mod_cast hql2Q
  have hqh2R : -((tI : ℚ) : ℝ) ≤ ((qh : ℚ) : ℝ) ^ 2 := by
    exact_mod_cast hneg
  -- the landed negative point enclosure
  have hV := lkB_matan_neg_pt tI ql qh
    (QInterval.mk (lkB5r ql / ql) ((lkB5r qh + qh * (qh ^ 10 / (1 - qh ^ 2))) / qh))
    htm1 ht0 hq0 horder hq1' hql2R hqh2R rfl
  -- the ℚ→ℤ fraction identities for the two endpoints
  have hVlo : (lkB5r ql / ql : ℚ) = (lkbNum d.qn d.qd : ℚ) / (lkbDen d.qd : ℚ) := by
    rw [hql]
    exact lkb5r_div_eq (ne_of_gt hqnQ) (ne_of_gt hqdQ)
  have hq2 : ((d.rd : ℚ) ^ 2 - (d.rn : ℚ) ^ 2) ≠ 0 := by
    have hlt : (d.rn : ℚ) < (d.rd : ℚ) := by exact_mod_cast hq1
    have hpos : (0 : ℚ) < (d.rn : ℚ) := by
      have h1 : (d.qn : ℚ) * (d.rd : ℚ) ≤ (d.rn : ℚ) * (d.qd : ℚ) := by exact_mod_cast hord
      have h2 : (0 : ℚ) < (d.qn : ℚ) := by exact_mod_cast hqn
      have h3 : (0 : ℚ) < (d.qd : ℚ) := by exact_mod_cast hqd
      have h4 : (0 : ℚ) < (d.rd : ℚ) := by exact_mod_cast hrd
      nlinarith
    nlinarith
  have hVhi : ((lkB5r qh + qh * (qh ^ 10 / (1 - qh ^ 2))) / qh : ℚ)
      = (lkbHiNum d.rn d.rd : ℚ) / (lkbHiDen d.rn d.rd : ℚ) := by
    rw [hqh]
    exact lkb5r_hi_eq (ne_of_gt (by
      have h1 : (d.qn : ℚ) * (d.rd : ℚ) ≤ (d.rn : ℚ) * (d.qd : ℚ) := by exact_mod_cast hord
      have h2 : (0 : ℚ) < (d.qn : ℚ) := by exact_mod_cast hqn
      have h3 : (0 : ℚ) < (d.qd : ℚ) := by exact_mod_cast hqd
      have h4 : (0 : ℚ) < (d.rd : ℚ) := by exact_mod_cast hrd
      nlinarith)) (ne_of_gt hrdQ) hq2
  -- the two dyadic-vs-rational endpoint inequalities
  have hden1 : (0 : ℝ) < (lkbDen d.qd : ℝ) := by
    have : (0 : ℤ) < lkbDen d.qd := by unfold lkbDen; positivity
    exact_mod_cast this
  have hden2 : (0 : ℝ) < (lkbHiDen d.rn d.rd : ℝ) := by
    have hz : (0 : ℤ) < (d.rd : ℤ) ^ 2 - (d.rn : ℤ) ^ 2 := by
      have : (d.rn : ℤ) < d.rd := by exact_mod_cast hq1
      nlinarith
    have : (0 : ℤ) < lkbHiDen d.rn d.rd := by
      unfold lkbHiDen
      exact mul_pos (by positivity) hz
    exact_mod_cast this
  have hP2 : (0 : ℝ) < (2 : ℝ) ^ 200 := by positivity
  have hlo0 : (d.Mv.lo : ℝ) * (2 : ℝ) ^ (-(200 : ℤ))
      ≤ (lkbNum d.qn d.qd : ℝ) / (lkbDen d.qd : ℝ) := by
    have hcast : ((d.Mv.lo : ℝ) * (lkbDen d.qd : ℝ))
        ≤ ((lkbNum d.qn d.qd : ℝ) * (2 : ℝ) ^ 200) := by
      have h' : ((d.Mv.lo * lkbDen d.qd : ℤ) : ℝ)
          ≤ ((lkbNum d.qn d.qd * (2 : ℤ) ^ 200 : ℤ) : ℝ) := by exact_mod_cast hbr
      push_cast at h'
      norm_num at h' ⊢
      linarith
    have h1 : (d.Mv.lo : ℝ) ≤ ((lkbNum d.qn d.qd : ℝ) * (2 : ℝ) ^ 200)
        / (lkbDen d.qd : ℝ) := (le_div_iff₀ hden1).mpr hcast
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos.mpr hP2))
    have h3 : (((lkbNum d.qn d.qd : ℝ) * (2 : ℝ) ^ 200) / (lkbDen d.qd : ℝ))
        * ((2 : ℝ) ^ 200)⁻¹ = (lkbNum d.qn d.qd : ℝ) / (lkbDen d.qd : ℝ) := by
      field_simp
    rw [h3] at h2
    rw [show (2 : ℝ) ^ (-(200 : ℤ)) = ((2 : ℝ) ^ 200)⁻¹ by norm_num [zpow_neg]]
    exact h2
  have hlo : (d.Mv.lo : ℝ) * (2 : ℝ) ^ (-(200 : ℤ)) ≤ ((lkB5r ql / ql : ℚ) : ℝ) := by
    rw [hVlo]
    push_cast
    exact hlo0
  have hhi0 : (lkbHiNum d.rn d.rd : ℝ) / (lkbHiDen d.rn d.rd : ℝ)
      ≤ (d.Mv.hi : ℝ) * (2 : ℝ) ^ (-(200 : ℤ)) := by
    have hcast : ((lkbHiNum d.rn d.rd : ℝ) * (2 : ℝ) ^ 200)
        ≤ ((d.Mv.hi : ℝ) * (lkbHiDen d.rn d.rd : ℝ)) := by
      have h' : ((lkbHiNum d.rn d.rd * (2 : ℤ) ^ 200 : ℤ) : ℝ)
          ≤ ((d.Mv.hi * lkbHiDen d.rn d.rd : ℤ) : ℝ) := by exact_mod_cast hbr2
      push_cast at h'
      norm_num at h' ⊢
      linarith
    have h1 : ((lkbHiNum d.rn d.rd : ℝ) * (2 : ℝ) ^ 200) / (lkbHiDen d.rn d.rd : ℝ)
        ≤ (d.Mv.hi : ℝ) := (div_le_iff₀ hden2).mpr hcast
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos.mpr hP2))
    have h3 : (((lkbHiNum d.rn d.rd : ℝ) * (2 : ℝ) ^ 200) / (lkbHiDen d.rn d.rd : ℝ))
        * ((2 : ℝ) ^ 200)⁻¹ = (lkbHiNum d.rn d.rd : ℝ) / (lkbHiDen d.rn d.rd : ℝ) := by
      field_simp
    rw [h3] at h2
    rw [show (2 : ℝ) ^ (-(200 : ℤ)) = ((2 : ℝ) ^ 200)⁻¹ by norm_num [zpow_neg]]
    exact h2
  have hhi : (((lkB5r qh + qh * (qh ^ 10 / (1 - qh ^ 2))) / qh : ℚ) : ℝ)
      ≤ (d.Mv.hi : ℝ) * (2 : ℝ) ^ (-(200 : ℤ)) := by
    rw [hVhi]
    push_cast
    exact hhi0
  -- transport the point real value
  have hpt : ((tI : ℚ) : ℝ) = (d.A.lo : ℝ) * (2 : ℝ) ^ (-(d.A.k : ℤ)) := by
    rw [htI]
    push_cast
    rw [zpow_neg_natCast hk, div_eq_mul_inv]
  rw [← hpt]
  have hMv : d.Mv = ⟨(200 : ℤ), d.Mv.lo, d.Mv.hi⟩ := by
    have hk := hMvk
    cases h : d.Mv with
    | mk k lo hi =>
      rw [h] at hk
      simp only at hk
      subst hk
      rfl
  rw [hMv]
  exact dc_mem_of_qinterval (k := 200) (lo := d.Mv.lo) (hi := d.Mv.hi) hlo hhi hV

/-- An endpoint of a `matan` node: a positive arm, a negative `lkB` point
bracket, or the zero point (`matan 0 = 1`). -/
inductive Endpoint where
  | pos (d : ArmData)
  | neg (d : NegArmData)
  | zero (A : DC)

namespace Endpoint

/-- The point literal of the endpoint. -/
def lit : Endpoint → DC
  | .pos d => d.A
  | .neg d => d.A
  | .zero A => A

/-- The declared value bracket of the endpoint. -/
def V : Endpoint → DC
  | .pos d => d.Mv
  | .neg d => d.Mv
  | .zero _ => dInt 1

/-- The endpoint check. -/
def check : Endpoint → Bool
  | .pos d => armCheck d
  | .neg d => negArmCheck d
  | .zero A => decide (A.lo = 0) && decide (A.hi = 0)

theorem zero_check {A : DC} (h : check (.zero A) = true) : A.lo = 0 ∧ A.hi = 0 := by
  unfold check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- **Endpoint soundness**: the check gives `matan r` in `V` for every `r` in
the point literal. -/
theorem check_sound (e : Endpoint) (h : check e = true) :
    ∀ r, e.lit.mem r → e.V.mem (matan r) := by
  cases e with
  | pos d =>
    show ∀ r, d.A.mem r → d.Mv.mem (matan r)
    exact armCheck_sound d h
  | neg d =>
    show ∀ r, d.A.mem r → d.Mv.mem (matan r)
    intro r hr
    have hpt := negArmCheck_sound d h
    have hloeq := negArmCheck_lo h
    have hr' : r = (d.A.lo : ℝ) * (2 : ℝ) ^ (-(d.A.k : ℤ)) := by
      have h1 := hr.1
      have h2 := hr.2
      rw [← hloeq] at h2
      exact le_antisymm h2 h1
    rw [hr']
    exact hpt
  | zero A =>
    show ∀ r, A.mem r → (dInt 1).mem (matan r)
    intro r hr
    have h0 := zero_check h
    have hr0 : r = 0 := by
      have h1 := hr.1
      have h2 := hr.2
      rw [h0.1] at h1
      rw [h0.2] at h2
      have h1' : (0 : ℝ) ≤ r := by simpa using h1
      exact le_antisymm (by simpa using h2) h1'
    rw [hr0, lkB_matan_zero]
    simpa using dInt_mem 1

end Endpoint

/-- A `matan` node with general endpoints (positive / negative / zero). -/
structure MatanData2 where
  A : DC
  MvLo : DC
  MvHi : DC
  H : DC
  lo : Endpoint
  hi : Endpoint
  hull : HullArm

/-- A throwaway `SqrtData` for the endpoint-free `MatanData` view. -/
def dummySqrt : SqrtData := ⟨dInt 0, 0, 0, 0, 0, 0⟩

/-- The endpoint-free `MatanData` view of a `MatanData2` (used by the landed
`matanCommon` / `hullCheck`). -/
def mkCommon (A MvLo MvHi H : DC) (lo hi : Endpoint) (hull : HullArm) : MatanData :=
  { A := A
    MvLo := MvLo
    MvHi := MvHi
    H := H
    lo := ⟨ArmKind.d9, Endpoint.lit lo, Endpoint.V lo, dummySqrt, dummySqrt⟩
    hi := ⟨ArmKind.d9, Endpoint.lit hi, Endpoint.V hi, dummySqrt, dummySqrt⟩
    hull := hull }

/-- The endpoint-free `MatanData` view used by `matanCommon` / `hullCheck`. -/
def MatanData2.toCommon (d : MatanData2) : MatanData :=
  mkCommon d.A d.MvLo d.MvHi d.H d.lo d.hi d.hull

/-- The four named pieces of the extended node check. -/
def matanCommon2 (d : MatanData2) : Bool := matanCommon d.toCommon

def matanLoOk (d : MatanData2) : Bool := Endpoint.check d.lo

def matanHiOk (d : MatanData2) : Bool := Endpoint.check d.hi

def matanHullOk (d : MatanData2) : Bool := hullCheck d.toCommon

/-- **The extended `matan` node check**. -/
def matanCheck2 (d : MatanData2) : Bool :=
  matanCommon2 d && matanLoOk d && matanHiOk d && matanHullOk d

set_option maxHeartbeats 8000000 in
/-- **Extended `matan` node soundness**. -/
theorem matanCheck2_sound (d : MatanData2) (h : matanCheck2 d = true)
    {J : DCJet} {f : (Fin 3 → ℝ) → ℝ} {D : Set (Fin 3 → ℝ)}
    (hJ : JetMem J f D) (hA : dcEq J.value d.A = true) :
    JetMem (matanHull J d.MvLo d.MvHi d.H) (fun x => matan (f x)) D := by
  obtain ⟨A, MvLo, MvHi, H, lo, hi, hull⟩ := d
  have hc : matanCheck2 ⟨A, MvLo, MvHi, H, lo, hi, hull⟩ = true := h
  unfold matanCheck2 at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hc, hloChk⟩, hhiChk⟩, hhull⟩ := hc
  unfold matanCommon2 at hc
  unfold matanLoOk at hloChk
  unfold matanHiOk at hhiChk
  unfold matanHullOk at hhull
  have hcomm : matanCommon (mkCommon A MvLo MvHi H lo hi hull) = true := hc
  have hhull' : hullCheck (mkCommon A MvLo MvHi H lo hi hull) = true := hhull
  simp only [MatanData2.toCommon, mkCommon] at hcomm hhull'
  obtain ⟨hloA, hhiA, hloMv, hhiMv, hlo1⟩ := matanCommon_sound hcomm
  have hJeq : J.value = A := dcEq_sound hA
  have hMvLoAny : ∀ r, (Endpoint.lit lo).mem r → (Endpoint.V lo).mem (matan r) :=
    Endpoint.check_sound lo hloChk
  have hMvHiAny : ∀ r, (Endpoint.lit hi).mem r → (Endpoint.V hi).mem (matan r) :=
    Endpoint.check_sound hi hhiChk
  have hMvLoPt : MvLo.mem (matan ((A.lo : ℝ) * (2:ℝ)^(-(A.k:ℤ)))) := by
    have hm0 : (ptLo A).mem ((A.lo : ℝ) * (2:ℝ)^(-(A.k:ℤ))) := ptLo_mem A
    have hm1 : (Endpoint.lit lo).mem ((A.lo : ℝ) * (2:ℝ)^(-(A.k:ℤ))) :=
      (congrArg (fun X : DC => X.mem ((A.lo : ℝ) * (2:ℝ)^(-(A.k:ℤ)))) hloA).mpr hm0
    have hm2 := hMvLoAny _ hm1
    exact (congrArg (fun X : DC => X.mem (matan ((A.lo : ℝ) * (2:ℝ)^(-(A.k:ℤ))))) hloMv).mp hm2
  have hMvHiPt : MvHi.mem (matan ((A.hi : ℝ) * (2:ℝ)^(-(A.k:ℤ)))) := by
    have hm0 : (ptHi A).mem ((A.hi : ℝ) * (2:ℝ)^(-(A.k:ℤ))) := ptHi_mem A
    have hm1 : (Endpoint.lit hi).mem ((A.hi : ℝ) * (2:ℝ)^(-(A.k:ℤ))) :=
      (congrArg (fun X : DC => X.mem ((A.hi : ℝ) * (2:ℝ)^(-(A.k:ℤ)))) hhiA).mpr hm0
    have hm2 := hMvHiAny _ hm1
    exact (congrArg (fun X : DC => X.mem (matan ((A.hi : ℝ) * (2:ℝ)^(-(A.k:ℤ))))) hhiMv).mp hm2
  have hMvLoJ : MvLo.mem (matan ((J.value.lo : ℝ) * (2:ℝ)^(-(J.value.k:ℤ)))) := by
    have e : ((J.value.lo : ℝ) * (2:ℝ)^(-(J.value.k:ℤ)))
        = ((A.lo : ℝ) * (2:ℝ)^(-(A.k:ℤ))) := by rw [hJeq]
    rw [e]; exact hMvLoPt
  have hMvHiJ : MvHi.mem (matan ((J.value.hi : ℝ) * (2:ℝ)^(-(J.value.k:ℤ)))) := by
    have e : ((J.value.hi : ℝ) * (2:ℝ)^(-(J.value.k:ℤ)))
        = ((A.hi : ℝ) * (2:ℝ)^(-(A.k:ℤ))) := by rw [hJeq]
    rw [e]; exact hMvHiPt
  have hlo1J : dLoGt J.value (dInt (-1)) = true :=
    (congrArg (fun X : DC => dLoGt X (dInt (-1))) hJeq).trans hlo1
  have hG : ∀ r, J.value.mem r → H.mem (deriv matan r) := by
    intro r hr
    have hrA : A.mem r := (congrArg (fun X : DC => X.mem r) hJeq).mp hr
    cases hull with
    | pos =>
      rw [hullCheck_pos] at hhull'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhull'
      obtain ⟨⟨⟨⟨⟨⟨⟨hlo, hbigLo⟩, hden1Lo⟩, hden2Lo⟩, hbigHi⟩, hden1Hi⟩, hden2Hi⟩, hH⟩ := hhull'
      have hge := dMatanDHullPos_mem hrA hlo hMvLoPt hMvHiPt hbigLo hden1Lo hden2Lo
        hbigHi hden1Hi hden2Hi
      exact (congrArg (fun X : DC => X.mem (deriv matan r)) (dcEq_sound hH)).mp hge
    | neg =>
      rw [hullCheck_neg] at hhull'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhull'
      obtain ⟨⟨⟨⟨⟨hhi, hden1Lo⟩, hden2Lo⟩, hden1Hi⟩, hden2Hi⟩, hH⟩ := hhull'
      have hlo1R : -1 < (A.lo : ℝ) * (2:ℝ)^(-(A.k:ℤ)) := by
        simpa [dInt] using dLoGt_sound hlo1
      have hge := dMatanDHullNeg_mem hrA hhi hlo1R hMvLoPt hMvHiPt hden1Lo hden2Lo
        hden1Hi hden2Hi
      exact (congrArg (fun X : DC => X.mem (deriv matan r)) (dcEq_sound hH)).mp hge
    | cross =>
      rw [hullCheck_cross] at hhull'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhull'
      obtain ⟨⟨⟨⟨⟨⟨⟨hlo, hhi⟩, hden1Lo⟩, hden2Lo⟩, hbigHi⟩, hden1Hi⟩, hden2Hi⟩, hH⟩ := hhull'
      have hlo1R : -1 < (A.lo : ℝ) * (2:ℝ)^(-(A.k:ℤ)) := by
        simpa [dInt] using dLoGt_sound hlo1
      have hge := dMatanDHullCross_mem hrA hlo hhi hlo1R hMvLoPt hMvHiPt hden1Lo hden2Lo
        hbigHi hden1Hi hden2Hi
      exact (congrArg (fun X : DC => X.mem (deriv matan r)) (dcEq_sound hH)).mp hge
  exact matanHull_mem hJ hlo1J hMvLoJ hMvHiJ hG


end Wt1LitCheck
end Kepler.Text.TaylorCert
