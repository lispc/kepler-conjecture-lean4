/-
Kepler.Text.TaylorSecond.NLI6.AtanN — lane `c549-nlicert-emit-w1` (2026-11-30).

**Tag 10 = `atan`**: the data-level brackets (`atanValue` / `atanFirst` /
`atanSecond`), the decidable side conditions (`dAtanVOK` / `dAtanFOK`), the
`UnaryBox Real.arctan` builders, and the per-op step lemma `stepAtanN`
(`JetEqN` of the composed `hCompN Real.arctan` against `dAtan`).

The value bracket is *canonical* (computed from the child's value box through
the order-19/17 Taylor windows), so a cert node carries only the inflation
bracket.  The Taylor window facts (`atanNLo` / `atanNHi`, their derivatives and
the two monotonicity bounds) are copied from the frozen kit (the pre-wide
1,311-line version, SHA `aed63e5f…`; the in-repo canonical is
`lean/Kepler/Text/TaylorSecond/QitnpeaKit6.lean`, SHA `e0ef47d0…`, which keeps
that excerpt unchanged and appends the wide-arctan additions), so this library
module has no dependency on `scripts/`.  The second-derivative bound avoids the
kit's calculus lemma: `2u/(1+u²) ≤ 2R/(1+R²)` is the algebraic identity
`2(R−u)(1−uR) ≥ 0` on `[0,1]`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.Sem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI roundQI dZero dOne dTwo dPos
  toQ_add toQ_sub toQ_mul toQ_neg toQ_inv toQ_max toQ_min toQ_le toQ_dOne toQ_dTwo
  toQ_dZero toQI_add toQI_mul toQI_sub toQI_roundQI dPos_sound dNeg dNeg_sound outer_roundOutK roundOutK)

open Filter
open scoped Topology

set_option autoImplicit false

/-! ## Taylor windows for `arctan` (copied from the frozen kit) -/

/-- Lower Taylor truncation (order 19): `atanNLo s ≤ arctan s` for `0 ≤ s`. -/
noncomputable def atanNLo (s : ℝ) : ℝ :=
  s - s ^ 3 / 3 + s ^ 5 / 5 - s ^ 7 / 7 + s ^ 9 / 9 - s ^ 11 / 11 + s ^ 13 / 13
    - s ^ 15 / 15 + s ^ 17 / 17 - s ^ 19 / 19

/-- Upper Taylor truncation (order 17): `arctan s ≤ atanNHi s` for `0 ≤ s`. -/
noncomputable def atanNHi (s : ℝ) : ℝ :=
  s - s ^ 3 / 3 + s ^ 5 / 5 - s ^ 7 / 7 + s ^ 9 / 9 - s ^ 11 / 11 + s ^ 13 / 13
    - s ^ 15 / 15 + s ^ 17 / 17

theorem differentiable_atanNLo : Differentiable ℝ atanNLo := by
  unfold atanNLo
  fun_prop

theorem differentiable_atanNHi : Differentiable ℝ atanNHi := by
  unfold atanNHi
  fun_prop

theorem continuous_atanNLo : Continuous atanNLo := differentiable_atanNLo.continuous

theorem continuous_atanNHi : Continuous atanNHi := differentiable_atanNHi.continuous

/-- `f 0 = 0`, `f' ≥ 0` everywhere, `f` continuous/differentiable ⇒ `0 ≤ f s`
for `0 ≤ s`. -/
theorem nonneg_of_deriv_nonneg_Ici' {f : ℝ → ℝ} (hC : Continuous f)
    (hD : Differentiable ℝ f) (h0 : f 0 = 0) (hd : ∀ x : ℝ, 0 ≤ deriv f x)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ f s := by
  have hm : MonotoneOn f (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _) hC.continuousOn hD.differentiableOn
      (fun x _ => hd x)
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  rw [h0] at h
  exact h

/-- `HasDerivAt (fun y => y ^ n / n) (x ^ (n - 1)) x` for `0 < n`. -/
private theorem hasDerivAt_pow_div2 (n : ℕ) (hn : 0 < n) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ n / (n : ℝ)) (x ^ (n - 1)) x := by
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
  have h := (hasDerivAt_pow n x).div_const (n : ℝ)
  have heq : (n : ℝ) * x ^ (n - 1) / (n : ℝ) = x ^ (n - 1) := by
    field_simp
  rwa [heq] at h

/-- Derivative of the order-19 gap `arctan - atanNLo`: `x ^ 20 / (1 + x ^ 2)`. -/
theorem deriv_arctan_sub_atanNLo (x : ℝ) :
    deriv (fun y : ℝ => Real.arctan y - atanNLo y) x = x ^ 20 / (1 + x ^ 2) := by
  have e1 : (fun y : ℝ => Real.arctan y - atanNLo y)
      = fun y => (((((((((Real.arctan y - y + y ^ 3 / 3) - y ^ 5 / 5) + y ^ 7 / 7) - y ^ 9 / 9) + y ^ 11 / 11) - y ^ 13 / 13) + y ^ 15 / 15) - y ^ 17 / 17) + y ^ 19 / 19) := by
    funext y
    simp only [atanNLo]
    ring
  have h := ((((((((((Real.hasDerivAt_arctan x).sub (hasDerivAt_id x)).add
    (hasDerivAt_pow_div2 3 (by norm_num) x)).sub (hasDerivAt_pow_div2 5 (by norm_num) x)).add
    (hasDerivAt_pow_div2 7 (by norm_num) x)).sub (hasDerivAt_pow_div2 9 (by norm_num) x)).add
    (hasDerivAt_pow_div2 11 (by norm_num) x)).sub (hasDerivAt_pow_div2 13 (by norm_num) x)).add
    (hasDerivAt_pow_div2 15 (by norm_num) x)).sub (hasDerivAt_pow_div2 17 (by norm_num) x)).add
    (hasDerivAt_pow_div2 19 (by norm_num) x)
  calc deriv (fun y : ℝ => Real.arctan y - atanNLo y) x
      = deriv (fun y => (((((((((Real.arctan y - y + y ^ 3 / 3) - y ^ 5 / 5) + y ^ 7 / 7) - y ^ 9 / 9) + y ^ 11 / 11) - y ^ 13 / 13) + y ^ 15 / 15) - y ^ 17 / 17) + y ^ 19 / 19)) x := congrArg (fun F : ℝ → ℝ => deriv F x) e1
    _ = (((((((((1 / (1 + x ^ 2) - 1 + x ^ 2) - x ^ 4) + x ^ 6) - x ^ 8) + x ^ 10) - x ^ 12) + x ^ 14) - x ^ 16) + x ^ 18) := h.deriv
    _ = x ^ 20 / (1 + x ^ 2) := by
        have hne : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
        field_simp
        ring

/-- Derivative of the order-17 gap `atanNHi - arctan`: `x ^ 18 / (1 + x ^ 2)`. -/
theorem deriv_atanNHi_sub_arctan (x : ℝ) :
    deriv (fun y : ℝ => atanNHi y - Real.arctan y) x = x ^ 18 / (1 + x ^ 2) := by
  have e1 : (fun y : ℝ => atanNHi y - Real.arctan y)
      = fun y => ((((((((y - y ^ 3 / 3 + y ^ 5 / 5) - y ^ 7 / 7) + y ^ 9 / 9) - y ^ 11 / 11) + y ^ 13 / 13) - y ^ 15 / 15) + y ^ 17 / 17) - Real.arctan y) := by
    funext y
    simp only [atanNHi]
  have h := (((((((((hasDerivAt_id x).sub (hasDerivAt_pow_div2 3 (by norm_num) x)).add
    (hasDerivAt_pow_div2 5 (by norm_num) x)).sub (hasDerivAt_pow_div2 7 (by norm_num) x)).add
    (hasDerivAt_pow_div2 9 (by norm_num) x)).sub (hasDerivAt_pow_div2 11 (by norm_num) x)).add
    (hasDerivAt_pow_div2 13 (by norm_num) x)).sub (hasDerivAt_pow_div2 15 (by norm_num) x)).add
    (hasDerivAt_pow_div2 17 (by norm_num) x)).sub (Real.hasDerivAt_arctan x)
  calc deriv (fun y : ℝ => atanNHi y - Real.arctan y) x
      = deriv (fun y => ((((((((y - y ^ 3 / 3 + y ^ 5 / 5) - y ^ 7 / 7) + y ^ 9 / 9) - y ^ 11 / 11) + y ^ 13 / 13) - y ^ 15 / 15) + y ^ 17 / 17) - Real.arctan y)) x := congrArg (fun F : ℝ → ℝ => deriv F x) e1
    _ = ((((((((1 - x ^ 2 + x ^ 4) - x ^ 6) + x ^ 8) - x ^ 10) + x ^ 12) - x ^ 14) + x ^ 16) - 1 / (1 + x ^ 2)) := h.deriv
    _ = x ^ 18 / (1 + x ^ 2) := by
        have hne : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
        field_simp
        ring

theorem atanNLo_le_arctan_of_nonneg {s : ℝ} (hs : 0 ≤ s) : atanNLo s ≤ Real.arctan s := by
  have key := nonneg_of_deriv_nonneg_Ici'
    (f := fun x => Real.arctan x - atanNLo x)
    (Real.continuous_arctan.sub continuous_atanNLo)
    (Real.differentiable_arctan.sub differentiable_atanNLo)
    (by norm_num [atanNLo])
    (fun x => by rw [deriv_arctan_sub_atanNLo]; positivity)
    hs
  exact sub_nonneg.mp key

theorem arctan_le_atanNHi_of_nonneg {s : ℝ} (hs : 0 ≤ s) : Real.arctan s ≤ atanNHi s := by
  have key := nonneg_of_deriv_nonneg_Ici'
    (f := fun x => atanNHi x - Real.arctan x)
    (continuous_atanNHi.sub Real.continuous_arctan)
    (differentiable_atanNHi.sub Real.differentiable_arctan)
    (by norm_num [atanNHi])
    (fun x => by rw [deriv_atanNHi_sub_arctan]; positivity)
    hs
  exact sub_nonneg.mp key


theorem atanNLo_le_arctan {s : ℝ} (hs : 0 ≤ s) : atanNLo s ≤ Real.arctan s := by
  have key := nonneg_of_deriv_nonneg_Ici'
    (f := fun x => Real.arctan x - atanNLo x)
    (Real.continuous_arctan.sub continuous_atanNLo)
    (Real.differentiable_arctan.sub differentiable_atanNLo)
    (by norm_num [atanNLo])
    (fun x => by rw [deriv_arctan_sub_atanNLo]; positivity)
    hs
  exact sub_nonneg.mp key

theorem arctan_le_atanNHi {s : ℝ} (hs : 0 ≤ s) : Real.arctan s ≤ atanNHi s := by
  have key := nonneg_of_deriv_nonneg_Ici'
    (f := fun x => atanNHi x - Real.arctan x)
    (continuous_atanNHi.sub Real.continuous_arctan)
    (differentiable_atanNHi.sub Real.differentiable_arctan)
    (by norm_num [atanNHi])
    (fun x => by rw [deriv_atanNHi_sub_arctan]; positivity)
    hs
  exact sub_nonneg.mp key

/-- Monotone-endpoint form of the lower window. -/
theorem atanNLo_le_arctan_of_le {a t : ℝ} (ha0 : 0 ≤ a) (hat : a ≤ t) :
    atanNLo a ≤ Real.arctan t :=
  le_trans (atanNLo_le_arctan ha0) (Real.arctan_mono hat)

/-- Monotone-endpoint form of the upper window. -/
theorem arctan_le_atanNHi_of_le {t b : ℝ} (hb0 : 0 ≤ b) (htb : t ≤ b) :
    Real.arctan t ≤ atanNHi b :=
  le_trans (Real.arctan_mono htb) (arctan_le_atanNHi hb0)

/-! ## Exact rational (`QR`) forms -/

/-- Rational form of `atanNLo` (order 19). -/
def atanNLoQ' (q : ℚ) : ℚ :=
  q - q ^ 3 / 3 + q ^ 5 / 5 - q ^ 7 / 7 + q ^ 9 / 9 - q ^ 11 / 11 + q ^ 13 / 13
    - q ^ 15 / 15 + q ^ 17 / 17 - q ^ 19 / 19

/-- Rational form of `atanNHi` (order 17). -/
def atanNHiQ' (q : ℚ) : ℚ :=
  q - q ^ 3 / 3 + q ^ 5 / 5 - q ^ 7 / 7 + q ^ 9 / 9 - q ^ 11 / 11 + q ^ 13 / 13
    - q ^ 15 / 15 + q ^ 17 / 17

theorem atanNLoQ'_cast (q : ℚ) : ((atanNLoQ' q : ℚ) : ℝ) = atanNLo (q : ℝ) := by
  unfold atanNLoQ' atanNLo
  push_cast
  ring

theorem atanNHiQ'_cast (q : ℚ) : ((atanNHiQ' q : ℚ) : ℝ) = atanNHi (q : ℝ) := by
  unfold atanNHiQ' atanNHi
  push_cast
  ring

/-- `1/3` as a `QR`. -/
def qrThird : QR := ⟨1, 2⟩
/-- `1/5` as a `QR`. -/
def qrFifth : QR := ⟨1, 4⟩
/-- `1/7` as a `QR`. -/
def qrSeventh : QR := ⟨1, 6⟩
/-- `1/9` as a `QR`. -/
def qrNinth : QR := ⟨1, 8⟩
/-- `1/11` as a `QR`. -/
def qrEleventh : QR := ⟨1, 10⟩
/-- `1/13` as a `QR`. -/
def qrThirteenth : QR := ⟨1, 12⟩
/-- `1/15` as a `QR`. -/
def qrFifteenth : QR := ⟨1, 14⟩
/-- `1/17` as a `QR`. -/
def qrSeventeenth : QR := ⟨1, 16⟩
/-- `1/19` as a `QR`. -/
def qrNineteenth : QR := ⟨1, 18⟩

/-- The order-19 lower Taylor truncation in exact `QR` arithmetic. -/
def atanNLoQR (q : QR) : QR :=
  let u := QR.mul q q
  let u2 := QR.mul u u
  let u3 := QR.mul u2 u
  let u4 := QR.mul u2 u2
  let u5 := QR.mul u4 u
  let u6 := QR.mul u4 u2
  let u7 := QR.mul u6 u
  let u8 := QR.mul u4 u4
  let u9 := QR.mul u8 u
  let p := QR.sub dOne (QR.mul u qrThird)
  let p := QR.add p (QR.mul u2 qrFifth)
  let p := QR.sub p (QR.mul u3 qrSeventh)
  let p := QR.add p (QR.mul u4 qrNinth)
  let p := QR.sub p (QR.mul u5 qrEleventh)
  let p := QR.add p (QR.mul u6 qrThirteenth)
  let p := QR.sub p (QR.mul u7 qrFifteenth)
  let p := QR.add p (QR.mul u8 qrSeventeenth)
  let p := QR.sub p (QR.mul u9 qrNineteenth)
  QR.mul q p

/-- The order-17 upper Taylor truncation in exact `QR` arithmetic. -/
def atanNHiQR (q : QR) : QR :=
  let u := QR.mul q q
  let u2 := QR.mul u u
  let u3 := QR.mul u2 u
  let u4 := QR.mul u2 u2
  let u5 := QR.mul u4 u
  let u6 := QR.mul u4 u2
  let u7 := QR.mul u6 u
  let u8 := QR.mul u4 u4
  let p := QR.sub dOne (QR.mul u qrThird)
  let p := QR.add p (QR.mul u2 qrFifth)
  let p := QR.sub p (QR.mul u3 qrSeventh)
  let p := QR.add p (QR.mul u4 qrNinth)
  let p := QR.sub p (QR.mul u5 qrEleventh)
  let p := QR.add p (QR.mul u6 qrThirteenth)
  let p := QR.sub p (QR.mul u7 qrFifteenth)
  let p := QR.add p (QR.mul u8 qrSeventeenth)
  QR.mul q p

theorem toQ_qrThird : qrThird.toQ = 1 / 3 := by norm_num [qrThird, QR.toQ]
theorem toQ_qrFifth : qrFifth.toQ = 1 / 5 := by norm_num [qrFifth, QR.toQ]
theorem toQ_qrSeventh : qrSeventh.toQ = 1 / 7 := by norm_num [qrSeventh, QR.toQ]
theorem toQ_qrNinth : qrNinth.toQ = 1 / 9 := by norm_num [qrNinth, QR.toQ]
theorem toQ_qrEleventh : qrEleventh.toQ = 1 / 11 := by norm_num [qrEleventh, QR.toQ]
theorem toQ_qrThirteenth : qrThirteenth.toQ = 1 / 13 := by norm_num [qrThirteenth, QR.toQ]
theorem toQ_qrFifteenth : qrFifteenth.toQ = 1 / 15 := by norm_num [qrFifteenth, QR.toQ]
theorem toQ_qrSeventeenth : qrSeventeenth.toQ = 1 / 17 := by norm_num [qrSeventeenth, QR.toQ]
theorem toQ_qrNineteenth : qrNineteenth.toQ = 1 / 19 := by norm_num [qrNineteenth, QR.toQ]

theorem toQ_atanNLoQR (q : QR) : (atanNLoQR q).toQ = atanNLoQ' q.toQ := by
  simp only [atanNLoQR, atanNLoQ', toQ_add, toQ_sub, toQ_mul, toQ_qrThird, toQ_qrFifth,
    toQ_qrSeventh, toQ_qrNinth, toQ_qrEleventh, toQ_qrThirteenth, toQ_qrFifteenth,
    toQ_qrSeventeenth, toQ_qrNineteenth, toQ_dOne]
  ring

theorem toQ_atanNHiQR (q : QR) : (atanNHiQR q).toQ = atanNHiQ' q.toQ := by
  simp only [atanNHiQR, atanNHiQ', toQ_add, toQ_sub, toQ_mul, toQ_qrThird, toQ_qrFifth,
    toQ_qrSeventh, toQ_qrNinth, toQ_qrEleventh, toQ_qrThirteenth, toQ_qrFifteenth,
    toQ_qrSeventeenth, toQ_dOne]
  ring

/-! ## The data brackets -/

/-- The canonical `arctan` value bracket on `[I.lo, I.hi]` (order 19/17,
odd-extended: the negative branch uses `arctan t = -arctan (-t)`). -/
def atanValue (I : QI) : QI :=
  if I.lo.le dZero = true
  then ⟨QR.neg (atanNHiQR (QR.neg I.lo)), QR.neg (atanNLoQR (QR.neg I.hi))⟩
  else ⟨atanNLoQR I.lo, atanNHiQR I.hi⟩

/-- `R = max |lo| |hi|`. -/
def atanR (V : QI) : QR :=
  QR.max (QR.max V.lo (QR.neg V.lo)) (QR.max V.hi (QR.neg V.hi))

/-- `R²` as a `QR` (equals `max lo² hi²`). -/
def atanSqMax (V : QI) : QR := QR.mul (atanR V) (atanR V)

/-- `min (lo²) (hi²)`, or `0` when the interval straddles `0` (then `min t² = 0`). -/
def atanSqMin (V : QI) : QR :=
  if (V.lo.le dZero && QR.le dZero V.hi) = true then dZero
  else QR.min (QR.mul V.lo V.lo) (QR.mul V.hi V.hi)

theorem toQ_atanSqMax (V : QI) :
    (atanSqMax V).toQ = (atanR V).toQ * (atanR V).toQ := by
  simp only [atanSqMax, toQ_mul]

theorem toQ_atanSqMin (V : QI) :
    (atanSqMin V).toQ
      = (if V.lo.toQ ≤ 0 ∧ 0 ≤ V.hi.toQ then 0
         else min (V.lo.toQ * V.lo.toQ) (V.hi.toQ * V.hi.toQ)) := by
  unfold atanSqMin
  by_cases h : (V.lo.le dZero && QR.le dZero V.hi) = true
  · have hl : V.lo.toQ ≤ 0 := by
      have h1 := (toQ_le V.lo dZero).mp (Bool.and_eq_true_iff.mp h).1
      rwa [toQ_dZero] at h1
    have hr : (0:ℚ) ≤ V.hi.toQ := by
      have h1 := (toQ_le dZero V.hi).mp (Bool.and_eq_true_iff.mp h).2
      rwa [toQ_dZero] at h1
    rw [if_pos h, if_pos ⟨hl, hr⟩, toQ_dZero]
  · have h' : ¬ (V.lo.toQ ≤ 0 ∧ 0 ≤ V.hi.toQ) := by
      intro hh
      apply h
      rw [Bool.and_eq_true_iff]
      exact ⟨(toQ_le _ _).mpr (by rw [toQ_dZero]; exact hh.1),
             (toQ_le _ _).mpr (by rw [toQ_dZero]; exact hh.2)⟩
    rw [if_neg h, if_neg h', toQ_min, toQ_mul, toQ_mul]

theorem toQ_atanR (V : QI) :
    (atanR V).toQ
      = max (max V.lo.toQ (-V.lo.toQ)) (max V.hi.toQ (-V.hi.toQ)) := by
  simp only [atanR, toQ_max, toQ_neg]

/-- `(1 + t²)⁻¹` enclosure over `[V.lo, V.hi]` (unrounded). -/
def atanFirstRaw (V : QI) : QI :=
  ⟨(QR.add dOne (atanSqMax V)).inv, (QR.add dOne (atanSqMin V)).inv⟩

/-- `-2t/(1+t²)²` enclosure over `[V.lo, V.hi]` (unrounded). -/
def atanSecondRaw (V : QI) : QI :=
  let R := atanR V
  let b := QR.mul (QR.mul dTwo R)
    ((QR.mul (QR.add dOne (QR.mul R R)) (QR.add dOne (atanSqMin V))).inv)
  ⟨QR.neg b, b⟩

/-- The rounded first-derivative bracket. -/
def atanFirst (V : QI) : QI := roundQI (atanFirstRaw V)

/-- The rounded second-derivative bracket. -/
def atanSecond (V : QI) : QI := roundQI (atanSecondRaw V)

theorem toQI_atanFirstRaw (V : QI) :
    (atanFirstRaw V).toQI
      = ⟨(1 + (atanR V).toQ * (atanR V).toQ)⁻¹, (1 + (atanSqMin V).toQ)⁻¹⟩ := by
  simp only [atanFirstRaw, QI.toQI, toQ_inv, toQ_add, toQ_atanSqMax, toQ_dOne]

theorem toQI_atanSecondRaw (V : QI) :
    (atanSecondRaw V).toQI
      = ⟨-(2 * (atanR V).toQ
            / ((1 + (atanR V).toQ * (atanR V).toQ) * (1 + (atanSqMin V).toQ))),
          2 * (atanR V).toQ
            / ((1 + (atanR V).toQ * (atanR V).toQ) * (1 + (atanSqMin V).toQ))⟩ := by
  simp only [atanSecondRaw, QI.toQI, toQ_neg, toQ_mul, toQ_add, toQ_inv, toQ_dOne,
    toQ_dTwo, toQ_atanSqMin]
  field_simp
  try ring

/-! ## Decidable side conditions -/

/-- The `atan` inflation/derivative test: positive box, ordered, `|t| ≤ 1`. -/
def dAtanFOK (V : QI) : Bool :=
  V.lo.le V.hi && (atanR V).le dOne

/-- The `atan` child-value test: the child's value box is positive and `|t| ≤ 1`. -/
def dAtanVOK {n : Nat} (X : Jet n) : Bool :=
  (dPos X.v.lo || dNeg X.v.hi) && (atanR X.v).le dOne

/-- The `atan` node test on the child: value-side test plus the derivative test
on the child's own inflation box `dVB w A` (which is what the Hessian consumes). -/
def dAtanOK {n : Nat} (w : Fin n → QR) (A : Jet n) : Bool :=
  dAtanVOK A && dAtanFOK (dVB w A)

theorem dAtanOK_v {n : Nat} {w : Fin n → QR} {X : Jet n} (h : dAtanOK w X = true) :
    dAtanVOK X = true := (Bool.and_eq_true_iff.mp h).1

theorem dAtanOK_f {n : Nat} {w : Fin n → QR} {X : Jet n} (h : dAtanOK w X = true) :
    dAtanFOK (dVB w X) = true := (Bool.and_eq_true_iff.mp h).2

theorem dAtanVOK_sign {n : Nat} {X : Jet n} (h : dAtanVOK X = true) :
    (dPos X.v.lo || dNeg X.v.hi) = true := (Bool.and_eq_true_iff.mp h).1

theorem dAtanVOK_R {n : Nat} {X : Jet n} (h : dAtanVOK X = true) :
    (atanR X.v).toQ ≤ 1 := by
  have h2 := (toQ_le _ _).mp (Bool.and_eq_true_iff.mp h).2
  rwa [toQ_dOne] at h2

theorem dAtanFOK_R {V : QI} (h : dAtanFOK V = true) : (atanR V).toQ ≤ 1 := by
  have h2 := (toQ_le _ _).mp (Bool.and_eq_true_iff.mp h).2
  rwa [toQ_dOne] at h2

/-! ## Membership facts for the three brackets -/

/-- `|t| ≤ max |a| |b|` on `[a, b]` (kit `abs_le_max_abs_abs'`). -/
theorem abs_le_max_abs_abs' {a t b : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    |t| ≤ max |a| |b| := by
  by_cases h0 : 0 ≤ t
  · rw [abs_of_nonneg h0]
    exact le_max_of_le_right (le_trans hb (le_abs_self b))
  · rw [abs_of_nonpos (le_of_not_ge h0)]
    exact le_max_of_le_left (le_trans (neg_le_neg ha) (le_of_eq
      (abs_of_nonpos (le_trans ha (le_of_not_ge h0))).symm))

/-- `|a| = max a (-a)` for real `a`. -/
theorem abs_eq_max_neg (a : ℝ) : |a| = max a (-a) := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h, max_eq_left (by linarith)]
  · rw [abs_of_nonpos h, max_eq_right (by linarith)]

/-- `|t| ≤ R` on `V`. -/
theorem abs_le_atanR {V : QI} {t : ℝ} (ht : V.toQI.mem t) :
    |t| ≤ ((atanR V).toQ : ℝ) := by
  have ht' : ((V.lo.toQ : ℚ) : ℝ) ≤ t ∧ t ≤ ((V.hi.toQ : ℚ) : ℝ) := ht
  have h := abs_le_max_abs_abs' ht'.1 ht'.2
  have h2 : max |(V.lo.toQ : ℝ)| |(V.hi.toQ : ℝ)| = ((atanR V).toQ : ℝ) := by
    rw [abs_eq_max_neg, abs_eq_max_neg, toQ_atanR]
    push_cast
    rfl
  rwa [h2] at h

/-- `t² ≤ R²` on `V`. -/
theorem sq_le_atanSqMax {V : QI} {t : ℝ} (ht : V.toQI.mem t) :
    t ^ 2 ≤ ((atanSqMax V).toQ : ℝ) := by
  have h := abs_le_atanR (V := V) ht
  have hR0 : (0:ℝ) ≤ (atanR V).toQ := le_trans (abs_nonneg t) h
  rw [toQ_atanSqMax]
  push_cast
  have h1 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  rw [h1]
  have h2 : |t| * |t| ≤ (atanR V).toQ * (atanR V).toQ :=
    mul_self_le_mul_self (abs_nonneg t) h
  calc |t| ^ 2 = |t| * |t| := by ring
    _ ≤ (atanR V).toQ * (atanR V).toQ := h2

/-- `min' ≤ t²` on `V`, where `min'` is `0` for a straddling interval. -/
theorem atanSqMin_le_sq {V : QI} {t : ℝ} (ht : V.toQI.mem t) :
    ((atanSqMin V).toQ : ℝ) ≤ t ^ 2 := by
  have ht' : ((V.lo.toQ : ℚ) : ℝ) ≤ t ∧ t ≤ ((V.hi.toQ : ℚ) : ℝ) := ht
  unfold atanSqMin
  by_cases hst : (V.lo.le dZero && QR.le dZero V.hi) = true
  · rw [if_pos hst, toQ_dZero]
    simpa only [Rat.cast_zero] using sq_nonneg t
  · rw [if_neg hst]
    rw [toQ_min, toQ_mul, toQ_mul, Rat.cast_min]
    push_cast
    by_cases hpos : V.lo.le dZero = true
    · -- lo ≤ 0, and no straddle ⇒ hi < 0
      have hl0 : V.lo.toQ ≤ 0 := by
        have h1 := (toQ_le V.lo dZero).mp hpos
        rwa [toQ_dZero] at h1
      have hh0 : V.hi.toQ < 0 := by
        rcases le_total 0 V.hi.toQ with hh | hh
        · exfalso
          apply hst
          rw [Bool.and_eq_true_iff]
          exact ⟨hpos, (toQ_le _ _).mpr (by rw [toQ_dZero]; exact hh)⟩
        · rcases lt_or_eq_of_le hh with hlt | heq
          · exact hlt
          · exfalso
            apply hst
            rw [Bool.and_eq_true_iff]
            exact ⟨hpos, (toQ_le _ _).mpr (by rw [toQ_dZero, heq])⟩
      · -- t ≤ hi < 0 ⇒ t² ≥ hi² ≥ min
        have ht2 : (V.hi.toQ : ℝ) ^ 2 ≤ t ^ 2 := by
          have h1 : t ≤ (V.hi.toQ : ℝ) := ht'.2
          have h2 : (V.hi.toQ : ℝ) < 0 := by exact_mod_cast hh0
          nlinarith [ht'.2, h2]
        have hmin : min ((V.lo.toQ : ℝ) * (V.lo.toQ : ℝ))
            ((V.hi.toQ : ℝ) * (V.hi.toQ : ℝ)) ≤ (V.hi.toQ : ℝ) ^ 2 := by
          calc min ((V.lo.toQ : ℝ) * (V.lo.toQ : ℝ)) ((V.hi.toQ : ℝ) * (V.hi.toQ : ℝ))
              ≤ (V.hi.toQ : ℝ) * (V.hi.toQ : ℝ) := min_le_right _ _
            _ = (V.hi.toQ : ℝ) ^ 2 := by ring
        linarith
    · -- lo > 0 ⇒ t ≥ lo ⇒ t² ≥ lo² ≥ min
      have hl0 : (0:ℝ) < (V.lo.toQ : ℝ) := by
        have h1 : ¬ (V.lo.toQ ≤ 0) := by
          intro hle
          exact hpos ((toQ_le _ _).mpr (by rw [toQ_dZero]; exact hle))
        exact_mod_cast (lt_of_not_ge h1)
      have ht2 : (V.lo.toQ : ℝ) ^ 2 ≤ t ^ 2 := by
        nlinarith [ht'.1, hl0]
      have hmin : min ((V.lo.toQ : ℝ) * (V.lo.toQ : ℝ))
          ((V.hi.toQ : ℝ) * (V.hi.toQ : ℝ)) ≤ (V.lo.toQ : ℝ) ^ 2 := by
        calc min ((V.lo.toQ : ℝ) * (V.lo.toQ : ℝ)) ((V.hi.toQ : ℝ) * (V.hi.toQ : ℝ))
            ≤ (V.lo.toQ : ℝ) * (V.lo.toQ : ℝ) := min_le_left _ _
          _ = (V.lo.toQ : ℝ) ^ 2 := by ring
      linarith

/-- A wide universal `arctan` bracket (the `uB` value field is unused). -/
def piWide : QI := ⟨⟨-2, 0⟩, ⟨2, 0⟩⟩

theorem arctan_mem_piWide (t : ℝ) : piWide.toQI.mem (Real.arctan t) := by
  have h1 := Real.neg_pi_div_two_lt_arctan t
  have h2 := Real.arctan_lt_pi_div_two t
  have h4 : Real.pi < 4 := by
    have := Real.pi_lt_d20
    linarith
  constructor
  · have h : ((⟨⟨-2, 0⟩, ⟨2, 0⟩⟩ : QI).toQI.lo : ℝ) = -2 := by
      norm_num [QI.toQI, QR.toQ]
    rw [show piWide.toQI.lo = (⟨⟨-2, 0⟩, ⟨2, 0⟩⟩ : QI).toQI.lo from rfl, h]
    linarith
  · have h : ((⟨⟨-2, 0⟩, ⟨2, 0⟩⟩ : QI).toQI.hi : ℝ) = 2 := by
      norm_num [QI.toQI, QR.toQ]
    rw [show piWide.toQI.hi = (⟨⟨-2, 0⟩, ⟨2, 0⟩⟩ : QI).toQI.hi from rfl, h]
    linarith

/-- `atanValue` is a valid enclosure on intervals that do not straddle `0`. -/
theorem atanValue_mem {I : QI} (hI : (dPos I.lo || dNeg I.hi) = true) :
    ∀ t, I.toQI.mem t → (atanValue I).toQI.mem (Real.arctan t) := by
  intro t ht
  simp only [QInterval.mem, QI.toQI] at ht ⊢
  by_cases hsign : I.lo.le dZero = true
  · -- negative branch: `I.hi < 0`
    have hl0 : I.lo.toQ ≤ 0 := by
      have h1 := (toQ_le I.lo dZero).mp hsign
      rwa [toQ_dZero] at h1
    have hneg : dNeg I.hi = true := by
      rcases Bool.or_eq_true_iff.mp hI with hp | hn
      · exfalso
        have h1 := dPos_sound hp
        linarith
      · exact hn
    have hh : I.hi.toQ < 0 := dNeg_sound hneg
    have hhR : (I.hi.toQ : ℝ) < 0 := by exact_mod_cast hh
    have hA : (0:ℝ) ≤ -(I.hi.toQ : ℝ) := by linarith
    have hB : (0:ℝ) ≤ -(I.lo.toQ : ℝ) := by linarith
    have hle1 : -(I.hi.toQ : ℝ) ≤ -t := by linarith [ht.2]
    have hle2 : -t ≤ -(I.lo.toQ : ℝ) := by linarith [ht.1]
    have hhi : Real.arctan (-t) ≤ atanNHi (-(I.lo.toQ : ℝ)) :=
      arctan_le_atanNHi_of_le hB hle2
    have hlo : atanNLo (-(I.hi.toQ : ℝ)) ≤ Real.arctan (-t) :=
      atanNLo_le_arctan_of_le hA hle1
    have harc : Real.arctan t = -Real.arctan (-t) := by
      rw [Real.arctan_neg, neg_neg]
    constructor
    · have he : ((atanValue I).lo.toQ : ℚ) = -(atanNHiQ' (-(I.lo.toQ))) := by
        simp only [atanValue, if_pos hsign]
        rw [toQ_neg, toQ_atanNHiQR, toQ_neg]
      rw [he]
      push_cast
      rw [atanNHiQ'_cast]
      push_cast
      rw [harc]
      linarith
    · have he : ((atanValue I).hi.toQ : ℚ) = -(atanNLoQ' (-(I.hi.toQ))) := by
        simp only [atanValue, if_pos hsign]
        rw [toQ_neg, toQ_atanNLoQR, toQ_neg]
      rw [he]
      push_cast
      rw [atanNLoQ'_cast]
      push_cast
      rw [harc]
      linarith
  · -- positive branch
    have hpos : dPos I.lo = true := by
      rcases Bool.or_eq_true_iff.mp hI with hp | hn
      · exact hp
      · exfalso
        have h1 : I.hi.toQ < 0 := dNeg_sound hn
        have h2 : 0 < I.lo.toQ := by
          have hle : ¬ (I.lo.toQ ≤ 0) := by
            intro hle
            exact hsign ((toQ_le _ _).mpr (by rw [toQ_dZero]; exact hle))
          exact lt_of_not_ge hle
        have h1R : (I.hi.toQ : ℝ) < 0 := by exact_mod_cast h1
        have h2R : (0:ℝ) < (I.lo.toQ : ℝ) := by exact_mod_cast h2
        linarith [ht.1, ht.2]
    have hIpos : (0 : ℚ) < I.lo.toQ := dPos_sound hpos
    have hI0 : (0 : ℝ) < (I.lo.toQ : ℝ) := by exact_mod_cast hIpos
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hI0 ht.1
    have hIh : (0 : ℝ) ≤ (I.hi.toQ : ℝ) := le_trans (le_of_lt ht0) ht.2
    have h1 : atanNLo (I.lo.toQ : ℝ) ≤ Real.arctan t :=
      atanNLo_le_arctan_of_le (le_of_lt hI0) ht.1
    have h2 : Real.arctan t ≤ atanNHi (I.hi.toQ : ℝ) :=
      arctan_le_atanNHi_of_le hIh ht.2
    constructor
    · have he : ((atanValue I).lo.toQ : ℚ) = atanNLoQ' I.lo.toQ := by
        simp only [atanValue, if_neg hsign]
        rw [toQ_atanNLoQR]
      rw [he]
      push_cast
      rw [atanNLoQ'_cast]
      push_cast
      exact h1
    · have he : ((atanValue I).hi.toQ : ℚ) = atanNHiQ' I.hi.toQ := by
        simp only [atanValue, if_neg hsign]
        rw [toQ_atanNHiQR]
      rw [he]
      push_cast
      rw [atanNHiQ'_cast]
      push_cast
      exact h2

theorem atanFirst_mem {V : QI} {t : ℝ} (ht : V.toQI.mem t) :
    (atanFirst V).toQI.mem ((1 + t ^ 2)⁻¹) := by
  rw [atanFirst, toQI_roundQI]
  refine QInterval.mem_of_outer (outer_roundOutK _) ?_
  rw [toQI_atanFirstRaw]
  simp only [QInterval.mem]
  have hmax := sq_le_atanSqMax (V := V) ht
  rw [toQ_atanSqMax] at hmax
  push_cast at hmax
  have hmin := atanSqMin_le_sq (V := V) ht
  have hR0 : (0:ℝ) ≤ (atanR V).toQ := le_trans (abs_nonneg t) (abs_le_atanR (V := V) ht)
  constructor
  · push_cast
    have h3 : (1 : ℝ) + t ^ 2 ≤ 1 + (atanR V).toQ * (atanR V).toQ := by linarith
    exact inv_anti₀ (by positivity : (0:ℝ) < 1 + t ^ 2) h3
  · push_cast
    have hsm0 : (0:ℝ) ≤ ((atanSqMin V).toQ : ℝ) := by
      unfold atanSqMin
      by_cases hst : (V.lo.le dZero && QR.le dZero V.hi) = true
      · rw [if_pos hst, toQ_dZero]
        norm_num
      · rw [if_neg hst, toQ_min]
        rw [toQ_mul, toQ_mul, Rat.cast_min]
        push_cast
        exact le_min (mul_self_nonneg _) (mul_self_nonneg _)
    have h4 : (0 : ℝ) < 1 + ((atanSqMin V).toQ : ℝ) := by linarith
    have h3 : (1 : ℝ) + ((atanSqMin V).toQ : ℝ) ≤ 1 + t ^ 2 := by linarith
    exact inv_anti₀ h4 h3

theorem atanSecond_mem {V : QI} (hR : (atanR V).toQ ≤ 1) {t : ℝ}
    (ht : V.toQI.mem t) :
    (atanSecond V).toQI.mem (-2 * t / (1 + t ^ 2) ^ 2) := by
  have habsR := abs_le_atanR (V := V) ht
  have hmax := sq_le_atanSqMax (V := V) ht
  rw [toQ_atanSqMax] at hmax
  push_cast at hmax
  have hmin := atanSqMin_le_sq (V := V) ht
  have hR0 : (0:ℝ) ≤ (atanR V).toQ := le_trans (abs_nonneg t) habsR
  have hR1 : ((atanR V).toQ : ℝ) ≤ 1 := by exact_mod_cast hR
  have htabs1 : |t| ≤ 1 := le_trans habsR hR1
  have hkey : 2 * |t| / (1 + t ^ 2) ≤ 2 * (atanR V).toQ / (1 + (atanR V).toQ ^ 2) := by
    have h1 : (0:ℝ) < 1 + t ^ 2 := by positivity
    have h2 : (0:ℝ) < 1 + (atanR V).toQ ^ 2 := by positivity
    rw [div_le_div_iff₀ h1 h2]
    rw [← sq_abs t]
    have halg : 2 * (atanR V).toQ * (1 + |t| ^ 2) - 2 * |t| * (1 + (atanR V).toQ ^ 2)
        = 2 * ((atanR V).toQ - |t|) * (1 - |t| * (atanR V).toQ) := by ring
    have hprod : (0:ℝ) ≤ ((atanR V).toQ - |t|) * (1 - |t| * (atanR V).toQ) := by
      have hmul : |t| * (atanR V).toQ ≤ 1 := by nlinarith [abs_nonneg t, hR0]
      exact mul_nonneg (by linarith) (by linarith)
    nlinarith [halg, hprod]
  have hsm0 : (0:ℝ) ≤ ((atanSqMin V).toQ : ℝ) := by
    unfold atanSqMin
    by_cases hst : (V.lo.le dZero && QR.le dZero V.hi) = true
    · rw [if_pos hst, toQ_dZero]
      norm_num
    · rw [if_neg hst, toQ_min]
      rw [toQ_mul, toQ_mul, Rat.cast_min]
      push_cast
      exact le_min (mul_self_nonneg _) (mul_self_nonneg _)
  have hmin0 : (0 : ℝ) < 1 + ((atanSqMin V).toQ : ℝ) := by linarith
  have h2t : 1 / (1 + t ^ 2) ≤ 1 / (1 + ((atanSqMin V).toQ : ℝ)) := by
    exact one_div_le_one_div_of_le hmin0 (by linarith)
  have hmain : |(-2 * t / (1 + t ^ 2) ^ 2 : ℝ)|
      ≤ 2 * (atanR V).toQ
        / ((1 + (atanR V).toQ * (atanR V).toQ)
          * (1 + ((atanSqMin V).toQ : ℝ))) := by
    have hfac : |(-2 * t / (1 + t ^ 2) ^ 2 : ℝ)|
        = (2 * |t| / (1 + t ^ 2)) * (1 / (1 + t ^ 2)) := by
      rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
        abs_of_nonneg (pow_nonneg (by positivity : (0:ℝ) ≤ 1 + t ^ 2) 2)]
      have hne1 : (1:ℝ) + t ^ 2 ≠ 0 := by positivity
      field_simp
      try ring
    calc |(-2 * t / (1 + t ^ 2) ^ 2 : ℝ)|
        = (2 * |t| / (1 + t ^ 2)) * (1 / (1 + t ^ 2)) := hfac
      _ ≤ (2 * (atanR V).toQ / (1 + (atanR V).toQ ^ 2))
            * (1 / (1 + ((atanSqMin V).toQ : ℝ))) :=
          mul_le_mul hkey h2t (by positivity) (by positivity)
      _ = 2 * (atanR V).toQ
            / ((1 + (atanR V).toQ * (atanR V).toQ)
              * (1 + ((atanSqMin V).toQ : ℝ))) := by
          rw [div_mul_div_comm, mul_one]
          congr 1
          ring
  rw [atanSecond, toQI_roundQI]
  refine QInterval.mem_of_outer (outer_roundOutK _) ?_
  rw [toQI_atanSecondRaw]
  simp only [QInterval.mem]
  constructor
  · have h := (abs_le.mp hmain).1
    push_cast at h ⊢
    exact h
  · have h := le_trans (le_abs_self (-2 * t / (1 + t ^ 2) ^ 2 : ℝ)) hmain
    push_cast at h ⊢
    exact h


/-! ## Accessor unfoldings (same shape as `Steps.lean`) -/

theorem eLN_at_of_le {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f} {i j : Fin n} (h : j ≤ i) :
    eLN J i j = J.e i j h := dif_pos h

theorem eLN_at_of_not_le {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f} {i j : Fin n} (h : ¬ j ≤ i) :
    eLN J i j = J.e j i (le_of_lt (lt_of_not_ge h)) := dif_neg h

theorem Jet.eL_at_of_le {n : Nat} {X : Jet n} {i j : Fin n} (h : j ≤ i) :
    X.eL i j = X.e i j := dif_pos h

theorem Jet.eL_at_of_not_le {n : Nat} {X : Jet n} {i j : Fin n} (h : ¬ j ≤ i) :
    X.eL i j = X.e j i := dif_neg h

/-! ## The unary box and the per-op step -/

/-- The `arctan` C² box on `V`, with the canonical brackets. -/
noncomputable def atanBoxOf (V : QI) (hV : (dPos V.lo || dNeg V.hi) = true) (hR : (atanR V).toQ ≤ 1) :
    UnaryBox Real.arctan V.toQI where
  firstFun := fun t => (1 + t ^ 2)⁻¹
  secondFun := fun t => -2 * t / (1 + t ^ 2) ^ 2
  value := (atanValue V).toQI
  first := (atanFirst V).toQI
  second := (atanSecond V).toQI
  smooth := fun _ _ => Real.contDiff_arctan.contDiffAt
  first_eq := fun t _ => by
    simpa [one_div] using (Real.hasDerivAt_arctan t).deriv
  second_eq := fun t _ => by
    have e1 : deriv Real.arctan =ᶠ[𝓝 t] (fun s : ℝ => 1 / (1 + s ^ 2)) := by
      filter_upwards with s
      exact congrFun Real.deriv_arctan s
    rw [e1.deriv_eq]
    have e2 : (fun s : ℝ => 1 / (1 + s ^ 2)) = fun s : ℝ => (1 + s ^ 2)⁻¹ :=
      funext fun s => one_div (1 + s ^ 2)
    rw [e2]
    have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (0 + 2 * t) t := by
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        have h3 := hasDerivAt_pow 2 t
        rwa [show (2:ℕ) * t ^ (2 - 1) = 2 * t by norm_num] at h3
      exact ((hasDerivAt_const t (1:ℝ)).add h2)
    have h := h1.inv (by positivity : (1:ℝ) + t ^ 2 ≠ 0)
    have h0 : HasDerivAt (fun s : ℝ => (1 + s ^ 2)⁻¹) (-(0 + 2 * t) / (1 + t ^ 2) ^ 2) t := by
      have efg : (fun s : ℝ => (1 + s ^ 2)⁻¹) = fun s : ℝ => ((fun s : ℝ => 1 + s ^ 2) s)⁻¹ := rfl
      rw [← efg]
      exact h
    rw [h0.deriv]
    ring
  value_mem := atanValue_mem hV
  first_mem := fun t ht => atanFirst_mem ht
  second_mem := fun t ht => atanSecond_mem hR ht
/-- `uC`: the value-side box on the child's value interval (semantic type,
transparent fields: `value`/`first`/`second` are the data brackets). -/
noncomputable def atanBoxOfC {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ}
    {wQ : Fin n → ℚ} {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f} {X : Jet n}
    (h : JetEqN J X) (hk : dAtanVOK X = true) : UnaryBox Real.arctan J.v where
  firstFun := fun t => (1 + t ^ 2)⁻¹
  secondFun := fun t => -2 * t / (1 + t ^ 2) ^ 2
  value := (atanValue X.v).toQI
  first := (atanFirst X.v).toQI
  second := (atanSecond X.v).toQI
  smooth := fun _ _ => Real.contDiff_arctan.contDiffAt
  first_eq := fun t _ => by
    simpa [one_div] using (Real.hasDerivAt_arctan t).deriv
  second_eq := fun t _ => by
    have e1 : deriv Real.arctan =ᶠ[𝓝 t] (fun s : ℝ => 1 / (1 + s ^ 2)) := by
      filter_upwards with s
      exact congrFun Real.deriv_arctan s
    rw [e1.deriv_eq]
    have e2 : (fun s : ℝ => 1 / (1 + s ^ 2)) = fun s : ℝ => (1 + s ^ 2)⁻¹ :=
      funext fun s => one_div (1 + s ^ 2)
    rw [e2]
    have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (0 + 2 * t) t := by
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        have h3 := hasDerivAt_pow 2 t
        rwa [show (2:ℕ) * t ^ (2 - 1) = 2 * t by norm_num] at h3
      exact ((hasDerivAt_const t (1:ℝ)).add h2)
    have h := h1.inv (by positivity : (1:ℝ) + t ^ 2 ≠ 0)
    have h0 : HasDerivAt (fun s : ℝ => (1 + s ^ 2)⁻¹) (-(0 + 2 * t) / (1 + t ^ 2) ^ 2) t := by
      have efg : (fun s : ℝ => (1 + s ^ 2)⁻¹) = fun s : ℝ => ((fun s : ℝ => 1 + s ^ 2) s)⁻¹ := rfl
      rw [← efg]
      exact h
    rw [h0.deriv]
    ring
  value_mem := fun t ht => by
    rw [h.v] at ht
    exact atanValue_mem (dAtanVOK_sign hk) t ht
  first_mem := fun t ht => by
    rw [h.v] at ht
    exact atanFirst_mem ht
  second_mem := fun t ht => by
    rw [h.v] at ht
    exact atanSecond_mem (dAtanVOK_R hk) ht

/-- `uB`: the inflation-side box on the child's own inflation interval `V`
(its `value` field is unused by `hCompN`; the derivative fields are the
brackets computed from `V`). -/
noncomputable def atanBoxOfB {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ}
    {wQ : Fin n → ℚ} {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f}
    {V : QI} (hV : VBqN J = V.toQI) (hk : dAtanFOK V = true) :
    UnaryBox Real.arctan (VBqN J) where
  firstFun := fun t => (1 + t ^ 2)⁻¹
  secondFun := fun t => -2 * t / (1 + t ^ 2) ^ 2
  value := piWide.toQI
  first := (atanFirst V).toQI
  second := (atanSecond V).toQI
  smooth := fun _ _ => Real.contDiff_arctan.contDiffAt
  first_eq := fun t _ => by
    simpa [one_div] using (Real.hasDerivAt_arctan t).deriv
  second_eq := fun t _ => by
    have e1 : deriv Real.arctan =ᶠ[𝓝 t] (fun s : ℝ => 1 / (1 + s ^ 2)) := by
      filter_upwards with s
      exact congrFun Real.deriv_arctan s
    rw [e1.deriv_eq]
    have e2 : (fun s : ℝ => 1 / (1 + s ^ 2)) = fun s : ℝ => (1 + s ^ 2)⁻¹ :=
      funext fun s => one_div (1 + s ^ 2)
    rw [e2]
    have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (0 + 2 * t) t := by
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        have h3 := hasDerivAt_pow 2 t
        rwa [show (2:ℕ) * t ^ (2 - 1) = 2 * t by norm_num] at h3
      exact ((hasDerivAt_const t (1:ℝ)).add h2)
    have h := h1.inv (by positivity : (1:ℝ) + t ^ 2 ≠ 0)
    have h0 : HasDerivAt (fun s : ℝ => (1 + s ^ 2)⁻¹) (-(0 + 2 * t) / (1 + t ^ 2) ^ 2) t := by
      have efg : (fun s : ℝ => (1 + s ^ 2)⁻¹) = fun s : ℝ => ((fun s : ℝ => 1 + s ^ 2) s)⁻¹ := rfl
      rw [← efg]
      exact h
    rw [h0.deriv]
    ring
  value_mem := fun t _ => arctan_mem_piWide t
  first_mem := fun t ht => by
    rw [hV] at ht
    exact atanFirst_mem ht
  second_mem := fun t ht => by
    rw [hV] at ht
    exact atanSecond_mem (dAtanFOK_R hk) ht

def dAtan {n : Nat} (w : Fin n → QR) (A : Jet n) : Jet n :=
  let PA : Fin n → QI := fun i => dPB w A i
  let V2 := dVB w A
  let UF := atanFirst V2
  let US := atanSecond V2
  { v := roundQI (atanValue A.v)
    g := fun i => roundQI ((atanFirst A.v).mul (A.g i))
    e := fun i j => roundQI (((US.mul (PA j)).mul (PA i)).add (UF.mul (A.e i j))) }

/-- **`stepAtanN`**: `dAtan` is the grid value of the composed `hCompN Real.arctan`
(the `Fin n` form of the kit's `u85` step). -/
theorem stepAtanN {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {fa : (Fin n → ℝ) → ℝ} {Ja : HOL2JetN D c wQ fa} {Xa : Jet n} (ha : JetEqN Ja Xa)
    {w : Fin n → QR} (hW : ∀ i, (w i).toQ = wQ i)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    (hOK : dAtanOK w Xa = true) :
    JetEqN (gridJetN (hCompN Real.arctan Ja (atanBoxOfC ha (dAtanOK_v hOK))
        (atanBoxOfB (V := dVB w Xa) (VBq_eqN ha hW) (dAtanOK_f hOK)) hconv hw))
      (dAtan w Xa) where
  v := by
    show roundOutK ((atanValue Xa.v).toQI) = (roundQI (atanValue Xa.v)).toQI
    rw [toQI_roundQI]
  g := fun i => by
    show roundOutK (((atanFirst Xa.v).toQI).mul (Ja.g i))
      = (roundQI ((atanFirst Xa.v).mul (Xa.g i))).toQI
    rw [toQI_roundQI, toQI_mul, ← ha.g i]
  e := fun i j => by
    have key : ∀ (p q : Fin n) (hpq : q ≤ p),
        (gridJetN (hCompN Real.arctan Ja (atanBoxOfC ha (dAtanOK_v hOK))
          (atanBoxOfB (V := dVB w Xa) (VBq_eqN ha hW) (dAtanOK_f hOK)) hconv hw)).e p q hpq
          = ((dAtan w Xa).e p q).toQI := by
      intro p q hpq
      have hae : Ja.e p q hpq = (Xa.e p q).toQI := by
        rw [← eLN_at_of_le hpq, ← Jet.eL_at_of_le hpq]; exact ha.e p q
      show roundOutK (QInterval.add
          (QInterval.mul (QInterval.mul ((atanSecond (dVB w Xa)).toQI) (PBqN Ja q))
            (PBqN Ja p))
          (QInterval.mul ((atanFirst (dVB w Xa)).toQI) (Ja.e p q hpq)))
        = (roundQI (QI.add
            (QI.mul (QI.mul (atanSecond (dVB w Xa)) (dPB w Xa q)) (dPB w Xa p))
            (QI.mul (atanFirst (dVB w Xa)) (Xa.e p q)))).toQI
      simp only [toQI_roundQI, toQI_add, toQI_mul,
        PBq_eqN ha hW q, PBq_eqN ha hW p, hae]
    by_cases h : j ≤ i
    · rw [eLN_at_of_le h, Jet.eL_at_of_le h]
      exact key i j h
    · rw [eLN_at_of_not_le h, Jet.eL_at_of_not_le h]
      exact key j i (le_of_lt (lt_of_not_ge h))

#print axioms atanValue_mem
#print axioms atanFirst_mem
#print axioms atanSecond_mem
#print axioms stepAtanN


/-! ## Wide arctan nodes (range reduction; lane `atann-wide-w1` 2026-11-30)

The narrow nodes above need `|t| ≤ 1`: the Taylor value windows are alternating
bounds only on `[0, 1]`, and the tight second-derivative bound
`2u/(1+u^2) ≤ 2R/(1+R^2)` holds only there.  The wide nodes below lift the
restriction with the exact identity `arctan t = pi / 2 − arctan(t⁻¹)` for
`0 < t` (`Real.arctan_inv_of_pos`) and its odd extension for `t < 0`:

  * value channel — the 4-branch pointwise envelope `atanPtLoQR` / `atanPtHiQR`
    (mirror of the frozen kit's `atnPtLo` / `atnPtHi`): branches 2 and 3 stay
    on the Taylor windows for `|q| ≤ 1`, branches 1 and 4 reduce `|q| > 1` to
    `|1/q| < 1`; the rational half-pi endpoints `qHalfPiLoR` / `qHalfPiHiR`
    (20 digits, from `Real.pi_gt_d20` / `Real.pi_lt_d20`) are the kit's
    `qHalfPiLo` / `qHalfPiHi`, whose `half_pi_mem` is re-proved here so this
    library module keeps no dependency on `scripts/`;
  * first channel — unchanged (`atanFirst` is interval-universal);
  * second channel — `atanWideBQR` (mirror of the kit's `atnWideB`): on
    `R ≤ 1` the tight `2R/((1+R^2)(1+r2))` capped by the universal `13/20`;
    on `R > 1` the two universally sound bounds `1/(1+r2)` (factor
    `2|t|/(1+t^2) ≤ 1`) and `13/20` (true supremum `3√3/8 ≈ 0.6495`, square
    cap `4u/(1+u)^4 ≤ 27/64`).

Both wide brackets are sound on EVERY interval, so the wide checker node is
unconditional: `Sound.evalStep` tag `11` computes `dAtanWide` with no side
condition (the narrow tag `10` and its `dAtanOK` gate are untouched).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
Pure addition: no existing declaration is touched.
-/

/-! ### Rational half-pi and cap constants -/

/-- The universal second-derivative cap `13/20` as a `QR`. -/
def dCap : QR := ⟨13, 19⟩

theorem toQ_dCap : dCap.toQ = 13 / 20 := by norm_num [dCap, QR.toQ]

/-- Rational half-pi lower endpoint (`π/2 ≥ (314159265358979323846/10^20)/2`). -/
def qHalfPiLoR : QR := ⟨314159265358979323846, 2 * 10 ^ 20 - 1⟩

/-- Rational half-pi upper endpoint (`π/2 ≤ (314159265358979323847/10^20)/2`). -/
def qHalfPiHiR : QR := ⟨314159265358979323847, 2 * 10 ^ 20 - 1⟩

theorem toQ_qHalfPiLoR :
    qHalfPiLoR.toQ = (314159265358979323846 : ℚ) / (2 * 10 ^ 20) := by
  norm_num [qHalfPiLoR, QR.toQ]

theorem toQ_qHalfPiHiR :
    qHalfPiHiR.toQ = (314159265358979323847 : ℚ) / (2 * 10 ^ 20) := by
  norm_num [qHalfPiHiR, QR.toQ]

/-- The kit's `half_pi_mem`, re-proved locally from `Real.pi_gt_d20` and
`Real.pi_lt_d20`. -/
theorem halfPi_memR :
    ((qHalfPiLoR.toQ : ℚ) : ℝ) ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ ((qHalfPiHiR.toQ : ℚ) : ℝ) := by
  have hpi1 : ((314159265358979323846 : ℚ) / (10 : ℚ) ^ 20 : ℝ) ≤ Real.pi := by
    have h := Real.pi_gt_d20
    norm_num at h ⊢
    exact le_of_lt h
  have hpi2 : Real.pi ≤ ((314159265358979323847 : ℚ) / (10 : ℚ) ^ 20 : ℝ) := by
    have h := Real.pi_lt_d20
    norm_num at h ⊢
    exact le_of_lt h
  have hpi3 : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
  constructor
  · have hc : ((qHalfPiLoR.toQ : ℚ) : ℝ)
        = ((314159265358979323846 : ℚ) / (10 : ℚ) ^ 20 : ℝ) / 2 := by
      rw [toQ_qHalfPiLoR]
      push_cast
      ring
    rw [hc]
    linarith
  · have hc : ((qHalfPiHiR.toQ : ℚ) : ℝ)
        = ((314159265358979323847 : ℚ) / (10 : ℚ) ^ 20 : ℝ) / 2 := by
      rw [toQ_qHalfPiHiR]
      push_cast
      ring
    rw [hc]
    linarith

/-! ### Odd extension and negative-half windows -/

/-- `atanNLo` is odd. -/
theorem atanNLo_neg (s : ℝ) : atanNLo (-s) = -atanNLo s := by
  unfold atanNLo
  push_cast
  ring

/-- `atanNHi` is odd. -/
theorem atanNHi_neg (s : ℝ) : atanNHi (-s) = -atanNHi s := by
  unfold atanNHi
  push_cast
  ring

/-- Odd-extension form of the order-17 upper window on the negative half. -/
theorem atanNHi_le_arctan_of_nonpos {s : ℝ} (hs : s ≤ 0) : atanNHi s ≤ Real.arctan s := by
  have hle : (0:ℝ) ≤ -s := by linarith
  have h := arctan_le_atanNHi_of_nonneg hle
  rw [atanNHi_neg, Real.arctan_neg] at h
  linarith

/-- Odd-extension form of the order-19 lower window on the negative half. -/
theorem arctan_le_atanNLo_of_nonpos {s : ℝ} (hs : s ≤ 0) : Real.arctan s ≤ atanNLo s := by
  have hle : (0:ℝ) ≤ -s := by linarith
  have h := atanNLo_le_arctan_of_nonneg hle
  rw [atanNLo_neg, Real.arctan_neg] at h
  linarith

/-! ### Cast helpers and the strict `QR.le` failure direction -/

/-- `QR.le` failure means strict inequality at the rational values. -/
theorem toQ_le_false {a b : QR} (h : a.le b = false) : b.toQ < a.toQ := by
  have h' : ¬ (a.le b = true) := by simp [h]
  have hc : ¬ (a.toQ ≤ b.toQ) := fun hd => h' ((toQ_le a b).mpr hd)
  linarith

theorem cast_atanNHiQR (r : QR) :
    ((atanNHiQR r).toQ : ℝ) = atanNHi ((r.toQ : ℚ) : ℝ) := by
  rw [toQ_atanNHiQR, atanNHiQ'_cast]

theorem cast_atanNLoQR (r : QR) :
    ((atanNLoQR r).toQ : ℝ) = atanNLo ((r.toQ : ℚ) : ℝ) := by
  rw [toQ_atanNLoQR, atanNLoQ'_cast]

theorem cast_invQR (r : QR) :
    ((QR.inv r).toQ : ℝ) = ((r.toQ : ℚ) : ℝ)⁻¹ := by
  rw [toQ_inv, Rat.cast_inv]

theorem cast_negQR (r : QR) :
    ((QR.neg r).toQ : ℝ) = -((r.toQ : ℚ) : ℝ) := by
  rw [toQ_neg]
  push_cast
  rfl

theorem cast_subQR (a b : QR) :
    ((QR.sub a b).toQ : ℝ) = ((a.toQ : ℚ) : ℝ) - ((b.toQ : ℚ) : ℝ) := by
  rw [toQ_sub]
  push_cast
  rfl

/-! ### The 4-branch pointwise envelopes -/

/-- Pointwise range-reduced lower `arctan` enclosure in exact `QR` arithmetic
(mirror of the kit's `atnPtLo`). -/
def atanPtLoQR (q : QR) : QR :=
  if dOne.le q = true then QR.sub qHalfPiLoR (atanNHiQR (QR.inv q))
  else if dZero.le q = true then atanNLoQR q
  else if (QR.neg dOne).le q = true then atanNHiQR q
  else QR.sub (atanNLoQR (QR.inv (QR.neg q))) qHalfPiHiR

/-- Pointwise range-reduced upper `arctan` enclosure in exact `QR` arithmetic
(mirror of the kit's `atnPtHi`). -/
def atanPtHiQR (q : QR) : QR :=
  if dOne.le q = true then QR.sub qHalfPiHiR (atanNLoQR (QR.inv q))
  else if dZero.le q = true then atanNHiQR q
  else if (QR.neg dOne).le q = true then atanNLoQR q
  else QR.sub (atanNHiQR (QR.inv (QR.neg q))) qHalfPiLoR

/-- Soundness of the pointwise lower envelope (all of the rational line). -/
theorem atanPtLoQR_le_arctan (q : QR) :
    ((atanPtLoQR q).toQ : ℝ) ≤ Real.arctan ((q.toQ : ℚ) : ℝ) := by
  by_cases h1 : dOne.le q = true
  · -- branch 1: `1 ≤ q`, half-pi reduction at the reciprocal point
    have hq1 : (1 : ℚ) ≤ q.toQ := by
      have hk := (toQ_le dOne q).mp h1
      rwa [toQ_dOne] at hk
    have hq1r : (1:ℝ) ≤ ((q.toQ : ℚ) : ℝ) := by exact_mod_cast hq1
    have hpos : (0:ℝ) < ((q.toQ : ℚ) : ℝ) := lt_of_lt_of_le zero_lt_one hq1r
    have hred : Real.arctan (((q.toQ : ℚ) : ℝ)⁻¹)
        = Real.pi / 2 - Real.arctan ((q.toQ : ℚ) : ℝ) := Real.arctan_inv_of_pos hpos
    have hwin : Real.arctan (((q.toQ : ℚ) : ℝ)⁻¹)
        ≤ ((atanNHiQR (QR.inv q)).toQ : ℝ) := by
      rw [cast_atanNHiQR, cast_invQR]
      exact arctan_le_atanNHi_of_nonneg (inv_nonneg.mpr (le_of_lt hpos))
    obtain ⟨hpiL, hpiR⟩ := halfPi_memR
    simp only [atanPtLoQR, if_pos h1, cast_subQR]
    calc ((qHalfPiLoR.toQ : ℝ)) - ((atanNHiQR (QR.inv q)).toQ : ℝ)
        ≤ Real.pi / 2 - Real.arctan (((q.toQ : ℚ) : ℝ)⁻¹) := by linarith
      _ = Real.arctan ((q.toQ : ℚ) : ℝ) := by rw [hred]; ring
  · by_cases h2 : dZero.le q = true
    · -- branch 2: `0 ≤ q < 1`, order-19 lower window
      have hq0 : (0:ℚ) ≤ q.toQ := by
        have hk := (toQ_le dZero q).mp h2
        rwa [toQ_dZero] at hk
      have hq0r : (0:ℝ) ≤ ((q.toQ : ℚ) : ℝ) := by exact_mod_cast hq0
      simp only [atanPtLoQR, if_neg h1, if_pos h2, cast_atanNLoQR]
      exact atanNLo_le_arctan_of_nonneg hq0r
    · by_cases h3 : (QR.neg dOne).le q = true
      · -- branch 3: `−1 ≤ q < 0`, odd-extended order-17 upper window
        have h2f : dZero.le q = false := by simpa using h2
        have hqneg : q.toQ < 0 := by
          have hk := toQ_le_false h2f
          rwa [toQ_dZero] at hk
        have hqnegr : ((q.toQ : ℚ) : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt hqneg)
        simp only [atanPtLoQR, if_neg h1, if_neg h2, if_pos h3, cast_atanNHiQR]
        exact atanNHi_le_arctan_of_nonpos hqnegr
      · -- branch 4: `q < −1`, order-19 lower window at `−1/q` shifted by half-pi
        have h2f : dZero.le q = false := by simpa using h2
        have hqneg : q.toQ < 0 := by
          have hk := toQ_le_false h2f
          rwa [toQ_dZero] at hk
        have h3f : (QR.neg dOne).le q = false := by simpa using h3
        have hqm1 : q.toQ < -1 := by
          have hk := toQ_le_false h3f
          rwa [toQ_neg, toQ_dOne] at hk
        have hqm1r : ((q.toQ : ℚ) : ℝ) < -1 := by exact_mod_cast hqm1
        have hsneg : (0:ℝ) < -((q.toQ : ℚ) : ℝ) := by linarith
        have hwpos : (0:ℝ) ≤ (-((q.toQ : ℚ) : ℝ))⁻¹ := inv_nonneg.mpr (le_of_lt hsneg)
        have hwin : atanNLo ((-((q.toQ : ℚ) : ℝ))⁻¹)
            ≤ Real.arctan ((-((q.toQ : ℚ) : ℝ))⁻¹) := atanNLo_le_arctan hwpos
        have hred : Real.arctan ((-((q.toQ : ℚ) : ℝ))⁻¹)
            = Real.pi / 2 - Real.arctan (-((q.toQ : ℚ) : ℝ)) := Real.arctan_inv_of_pos hsneg
        have hnegarc : Real.arctan ((q.toQ : ℚ) : ℝ)
            = -Real.arctan (-((q.toQ : ℚ) : ℝ)) := by rw [Real.arctan_neg, neg_neg]
        obtain ⟨hpiL, hpiR⟩ := halfPi_memR
        have hcast : ((atanNLoQR (QR.inv (QR.neg q))).toQ : ℝ)
            = atanNLo ((-((q.toQ : ℚ) : ℝ))⁻¹) := by
          rw [cast_atanNLoQR, cast_invQR, cast_negQR]
        simp only [atanPtLoQR, if_neg h1, if_neg h2, if_neg h3, cast_subQR]
        rw [hcast]
        calc atanNLo ((-((q.toQ : ℚ) : ℝ))⁻¹) - ((qHalfPiHiR.toQ : ℝ))
            ≤ Real.arctan ((-((q.toQ : ℚ) : ℝ))⁻¹) - Real.pi / 2 := by linarith
          _ = Real.arctan ((q.toQ : ℚ) : ℝ) := by rw [hred, hnegarc]; ring

/-- Soundness of the pointwise upper envelope (all of the rational line). -/
theorem arctan_le_atanPtHiQR (q : QR) :
    Real.arctan ((q.toQ : ℚ) : ℝ) ≤ ((atanPtHiQR q).toQ : ℝ) := by
  by_cases h1 : dOne.le q = true
  · -- branch 1: `1 ≤ q`, half-pi reduction at the reciprocal point
    have hq1 : (1 : ℚ) ≤ q.toQ := by
      have hk := (toQ_le dOne q).mp h1
      rwa [toQ_dOne] at hk
    have hq1r : (1:ℝ) ≤ ((q.toQ : ℚ) : ℝ) := by exact_mod_cast hq1
    have hpos : (0:ℝ) < ((q.toQ : ℚ) : ℝ) := lt_of_lt_of_le zero_lt_one hq1r
    have hred : Real.arctan (((q.toQ : ℚ) : ℝ)⁻¹)
        = Real.pi / 2 - Real.arctan ((q.toQ : ℚ) : ℝ) := Real.arctan_inv_of_pos hpos
    have hwin : atanNLo (((q.toQ : ℚ) : ℝ)⁻¹)
        ≤ Real.arctan (((q.toQ : ℚ) : ℝ)⁻¹) :=
      atanNLo_le_arctan_of_nonneg (inv_nonneg.mpr (le_of_lt hpos))
    obtain ⟨hpiL, hpiR⟩ := halfPi_memR
    have hcast : ((atanNLoQR (QR.inv q)).toQ : ℝ)
        = atanNLo (((q.toQ : ℚ) : ℝ)⁻¹) := by
      rw [cast_atanNLoQR, cast_invQR]
    have hred2 : Real.arctan ((q.toQ : ℚ) : ℝ)
        = Real.pi / 2 - Real.arctan (((q.toQ : ℚ) : ℝ)⁻¹) := by rw [hred]; ring
    simp only [atanPtHiQR, if_pos h1, cast_subQR]
    calc Real.arctan ((q.toQ : ℚ) : ℝ)
        = Real.pi / 2 - Real.arctan (((q.toQ : ℚ) : ℝ)⁻¹) := hred2
      _ ≤ ((qHalfPiHiR.toQ : ℝ)) - atanNLo (((q.toQ : ℚ) : ℝ)⁻¹) := by linarith
      _ = ((qHalfPiHiR.toQ : ℝ)) - ((atanNLoQR (QR.inv q)).toQ : ℝ) := by
        rw [hcast.symm]
  · by_cases h2 : dZero.le q = true
    · -- branch 2: `0 ≤ q < 1`, order-17 upper window
      have hq0 : (0:ℚ) ≤ q.toQ := by
        have hk := (toQ_le dZero q).mp h2
        rwa [toQ_dZero] at hk
      have hq0r : (0:ℝ) ≤ ((q.toQ : ℚ) : ℝ) := by exact_mod_cast hq0
      simp only [atanPtHiQR, if_neg h1, if_pos h2, cast_atanNHiQR]
      exact arctan_le_atanNHi_of_nonneg hq0r
    · by_cases h3 : (QR.neg dOne).le q = true
      · -- branch 3: `−1 ≤ q < 0`, odd-extended order-19 lower window
        have h2f : dZero.le q = false := by simpa using h2
        have hqneg : q.toQ < 0 := by
          have hk := toQ_le_false h2f
          rwa [toQ_dZero] at hk
        have hqnegr : ((q.toQ : ℚ) : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt hqneg)
        simp only [atanPtHiQR, if_neg h1, if_neg h2, if_pos h3, cast_atanNLoQR]
        exact arctan_le_atanNLo_of_nonpos hqnegr
      · -- branch 4: `q < −1`, order-17 upper window at `−1/q` shifted by half-pi
        have h2f : dZero.le q = false := by simpa using h2
        have hqneg : q.toQ < 0 := by
          have hk := toQ_le_false h2f
          rwa [toQ_dZero] at hk
        have h3f : (QR.neg dOne).le q = false := by simpa using h3
        have hqm1 : q.toQ < -1 := by
          have hk := toQ_le_false h3f
          rwa [toQ_neg, toQ_dOne] at hk
        have hqm1r : ((q.toQ : ℚ) : ℝ) < -1 := by exact_mod_cast hqm1
        have hsneg : (0:ℝ) < -((q.toQ : ℚ) : ℝ) := by linarith
        have hwpos : (0:ℝ) ≤ (-((q.toQ : ℚ) : ℝ))⁻¹ := inv_nonneg.mpr (le_of_lt hsneg)
        have hwin : Real.arctan ((-((q.toQ : ℚ) : ℝ))⁻¹)
            ≤ atanNHi ((-((q.toQ : ℚ) : ℝ))⁻¹) := arctan_le_atanNHi_of_nonneg hwpos
        have hred : Real.arctan ((-((q.toQ : ℚ) : ℝ))⁻¹)
            = Real.pi / 2 - Real.arctan (-((q.toQ : ℚ) : ℝ)) := Real.arctan_inv_of_pos hsneg
        have hnegarc : Real.arctan ((q.toQ : ℚ) : ℝ)
            = -Real.arctan (-((q.toQ : ℚ) : ℝ)) := by rw [Real.arctan_neg, neg_neg]
        obtain ⟨hpiL, hpiR⟩ := halfPi_memR
        have hcast : ((atanNHiQR (QR.inv (QR.neg q))).toQ : ℝ)
            = atanNHi ((-((q.toQ : ℚ) : ℝ))⁻¹) := by
          rw [cast_atanNHiQR, cast_invQR, cast_negQR]
        simp only [atanPtHiQR, if_neg h1, if_neg h2, if_neg h3, cast_subQR]
        rw [hcast]
        calc Real.arctan ((q.toQ : ℚ) : ℝ)
            = -Real.arctan (-((q.toQ : ℚ) : ℝ)) := hnegarc
          _ = Real.arctan ((-((q.toQ : ℚ) : ℝ))⁻¹) - Real.pi / 2 := by rw [hred]; ring
          _ ≤ atanNHi ((-((q.toQ : ℚ) : ℝ))⁻¹) - ((qHalfPiLoR.toQ : ℝ)) := by linarith

/-! ### The wide value bracket -/

/-- The wide `arctan` value bracket on `[I.lo, I.hi]` (pointwise envelopes at
the endpoints; sound on every interval, tight in the exact-rational sense). -/
def atanValueWide (I : QI) : QI := ⟨atanPtLoQR I.lo, atanPtHiQR I.hi⟩

/-- `atanValueWide` is a valid `arctan` enclosure on every interval (no sign
and no `|t| ≤ 1` restriction; monotonicity of `Real.arctan` does the rest). -/
theorem atanValueWide_mem {I : QI} {t : ℝ} (ht : I.toQI.mem t) :
    (atanValueWide I).toQI.mem (Real.arctan t) := by
  simp only [QInterval.mem, QI.toQI, atanValueWide] at ht ⊢
  constructor
  · calc ((atanPtLoQR I.lo).toQ : ℝ) ≤ Real.arctan ((I.lo.toQ : ℚ) : ℝ) :=
      atanPtLoQR_le_arctan I.lo
    _ ≤ Real.arctan t := Real.arctan_mono ht.1
  · calc Real.arctan t ≤ Real.arctan ((I.hi.toQ : ℚ) : ℝ) := Real.arctan_mono ht.2
    _ ≤ ((atanPtHiQR I.hi).toQ : ℝ) := arctan_le_atanPtHiQR I.hi

/-! ### The wide second channel -/

/-- Pointwise square cap `s₂(t)² ≤ 27/64` (in `u = t²` it reads
`256u ≤ 27(1+u)^4`, i.e. `(3u−1)²(3u²+14u+27) ≥ 0`). -/
theorem atan_second_sq_le20 (t : ℝ) :
    (-2 * t / (1 + t ^ 2) ^ 2 : ℝ) ^ 2 ≤ (27 / 64 : ℝ) := by
  have hpos1 : (0:ℝ) < 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have key : (0:ℝ) ≤ 27 * (1 + t ^ 2) ^ 4 - 256 * t ^ 2 := by
    have e : 27 * (1 + t ^ 2) ^ 4 - 256 * t ^ 2
        = (3 * t ^ 2 - 1) ^ 2 * (3 * t ^ 4 + 14 * t ^ 2 + 27) := by ring
    rw [e]
    exact mul_nonneg (sq_nonneg _) (by positivity)
  have h4 := pow_pos hpos1 4
  have hx : (-2 * t / (1 + t ^ 2) ^ 2 : ℝ) ^ 2 = 4 * t ^ 2 / (1 + t ^ 2) ^ 4 := by
    field_simp
    ring
  rw [hx]
  exact (div_le_iff₀ h4).mpr (by linarith)

/-- Universal cap `|s₂ t| ≤ 13/20` (true supremum `3√3/8 ≈ 0.6495`). -/
theorem atan_second_abs_le_rat20 (t : ℝ) :
    |(-2 * t / (1 + t ^ 2) ^ 2 : ℝ)| ≤ (13 / 20 : ℝ) :=
  abs_le.mpr (abs_le_of_sq_le_sq'
    (le_trans (atan_second_sq_le20 t) (by norm_num : (27 / 64 : ℝ) ≤ (13 / 20 : ℝ) ^ 2))
    (by norm_num))

/-- Universal bound `|s₂ t| ≤ 1/(1+r2)` when `r2 ≤ t²` (the factor
`2|t|/(1+t²) ≤ 1` needs no `|t| ≤ 1` restriction). -/
theorem atan_second_abs_le_inv20 {t r2 : ℝ} (hr2 : r2 ≤ t ^ 2) (hr20 : 0 ≤ r2) :
    |(-2 * t / (1 + t ^ 2) ^ 2 : ℝ)| ≤ 1 / (1 + r2) := by
  have hpos1 : (0:ℝ) < 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hposr : (0:ℝ) < 1 + r2 := by nlinarith
  have hsplit : |(-2 * t / (1 + t ^ 2) ^ 2 : ℝ)|
      = (2 * |t| / (1 + t ^ 2)) * (1 / (1 + t ^ 2)) := by
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
      abs_of_nonneg (pow_nonneg hpos1.le 2)]
    have hne1 : (1:ℝ) + t ^ 2 ≠ 0 := by positivity
    field_simp
  have hf1 : (2 * |t| / (1 + t ^ 2 : ℝ)) ≤ 1 := by
    rw [div_le_iff₀ hpos1, ← sq_abs t]
    nlinarith [sq_nonneg (|t| - 1)]
  have hf2 : (1:ℝ) / (1 + t ^ 2) ≤ 1 / (1 + r2) := by
    rw [one_div, one_div]
    exact inv_anti₀ hposr (add_le_add (le_refl 1) hr2)
  calc |(-2 * t / (1 + t ^ 2) ^ 2 : ℝ)|
      = (2 * |t| / (1 + t ^ 2)) * (1 / (1 + t ^ 2)) := hsplit
    _ ≤ (1:ℝ) * (1 / (1 + t ^ 2)) := mul_le_mul_of_nonneg_right hf1 (by positivity)
    _ ≤ (1:ℝ) * (1 / (1 + r2)) := mul_le_mul_of_nonneg_left hf2 (by norm_num)
    _ = 1 / (1 + r2) := by ring

/-- Tight second-derivative bound on an `R ≤ 1` interval (the core of
`atanSecond_mem`, extracted so the wide node can reuse it verbatim). -/
theorem atan_second_abs_le_tight {V : QI} {t : ℝ} (hR1 : (atanR V).toQ ≤ 1)
    (ht : V.toQI.mem t) :
    |(-2 * t / (1 + t ^ 2) ^ 2 : ℝ)|
      ≤ 2 * (atanR V).toQ
        / ((1 + (atanR V).toQ * (atanR V).toQ) * (1 + (atanSqMin V).toQ)) := by
  have habsR := abs_le_atanR (V := V) ht
  have hmax := sq_le_atanSqMax (V := V) ht
  rw [toQ_atanSqMax] at hmax
  push_cast at hmax
  have hmin := atanSqMin_le_sq (V := V) ht
  have hR0 : (0:ℝ) ≤ (atanR V).toQ := le_trans (abs_nonneg t) habsR
  have hR1r : ((atanR V).toQ : ℝ) ≤ 1 := by exact_mod_cast hR1
  have hkey : 2 * |t| / (1 + t ^ 2) ≤ 2 * (atanR V).toQ / (1 + (atanR V).toQ ^ 2) := by
    have hp1 : (0:ℝ) < 1 + t ^ 2 := by positivity
    have hp2 : (0:ℝ) < 1 + (atanR V).toQ ^ 2 := by positivity
    rw [div_le_div_iff₀ hp1 hp2, ← sq_abs t]
    have halg : 2 * (atanR V).toQ * (1 + |t| ^ 2) - 2 * |t| * (1 + (atanR V).toQ ^ 2)
        = 2 * ((atanR V).toQ - |t|) * (1 - |t| * (atanR V).toQ) := by ring
    have hprod : (0:ℝ) ≤ ((atanR V).toQ - |t|) * (1 - |t| * (atanR V).toQ) := by
      have hmul : |t| * (atanR V).toQ ≤ 1 := by nlinarith [abs_nonneg t, hR0]
      exact mul_nonneg (by linarith) (by linarith)
    nlinarith [halg, hprod]
  have hsm0 : (0:ℝ) ≤ ((atanSqMin V).toQ : ℝ) := by
    unfold atanSqMin
    by_cases hst : (V.lo.le dZero && QR.le dZero V.hi) = true
    · rw [if_pos hst, toQ_dZero]
      norm_num
    · rw [if_neg hst, toQ_min, toQ_mul, toQ_mul, Rat.cast_min]
      push_cast
      exact le_min (mul_self_nonneg _) (mul_self_nonneg _)
  have hmin0 : (0 : ℝ) < 1 + ((atanSqMin V).toQ : ℝ) := by linarith
  have h2t : 1 / (1 + t ^ 2) ≤ 1 / (1 + ((atanSqMin V).toQ : ℝ)) :=
    one_div_le_one_div_of_le hmin0 (by linarith)
  have hfac : |(-2 * t / (1 + t ^ 2) ^ 2 : ℝ)|
      = (2 * |t| / (1 + t ^ 2)) * (1 / (1 + t ^ 2)) := by
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
      abs_of_nonneg (pow_nonneg (by positivity : (0:ℝ) ≤ 1 + t ^ 2) 2)]
    have hne1 : (1:ℝ) + t ^ 2 ≠ 0 := by positivity
    field_simp
    try ring
  calc |(-2 * t / (1 + t ^ 2) ^ 2 : ℝ)|
      = (2 * |t| / (1 + t ^ 2)) * (1 / (1 + t ^ 2)) := hfac
    _ ≤ (2 * (atanR V).toQ / (1 + (atanR V).toQ ^ 2))
          * (1 / (1 + ((atanSqMin V).toQ : ℝ))) :=
        mul_le_mul hkey h2t (by positivity) (by positivity)
    _ = 2 * (atanR V).toQ
          / ((1 + (atanR V).toQ * (atanR V).toQ)
            * (1 + ((atanSqMin V).toQ : ℝ))) := by
        rw [div_mul_div_comm, mul_one]
        congr 1
        ring

/-- The wide second-channel bound (mirror of the kit's `atnWideB`): on
`R ≤ 1` the tight `2R/((1+R²)(1+r2))` capped by `13/20`; on `R > 1` the
universal `min (1/(1+r2)) (13/20)`.  Here `R = atanR V` and
`r2 = atanSqMin V` are computed from the interval itself. -/
def atanWideBQR (V : QI) : QR :=
  if (atanR V).le dOne = true
  then QR.min (QR.mul (QR.mul dTwo (atanR V))
      (QR.inv (QR.mul (QR.add dOne (QR.mul (atanR V) (atanR V)))
        (QR.add dOne (atanSqMin V))))) dCap
  else QR.min (QR.inv (QR.add dOne (atanSqMin V))) dCap

theorem toQ_atanWideBQR_of_le {V : QI} (hR1 : (atanR V).le dOne = true) :
    (atanWideBQR V).toQ
      = min (2 * (atanR V).toQ
            / ((1 + (atanR V).toQ * (atanR V).toQ) * (1 + (atanSqMin V).toQ)))
            (13 / 20) := by
  simp only [atanWideBQR, if_pos hR1, toQ_min, toQ_mul, toQ_mul, toQ_inv, toQ_add, toQ_mul,
    toQ_dTwo, toQ_dOne, toQ_atanSqMin, toQ_dCap]
  ring

theorem toQ_atanWideBQR_of_gt {V : QI} (hR1 : (atanR V).le dOne = false) :
    (atanWideBQR V).toQ = min ((1 + (atanSqMin V).toQ)⁻¹) (13 / 20) := by
  have hc : ¬ ((atanR V).le dOne = true) := by
    rw [hR1]
    decide
  unfold atanWideBQR
  rw [if_neg hc, toQ_min, toQ_inv, toQ_add, toQ_dOne, toQ_atanSqMin, toQ_dCap]

/-- The unrounded wide second-derivative bracket. -/
def atanSecondWideRaw (V : QI) : QI := ⟨QR.neg (atanWideBQR V), atanWideBQR V⟩

/-- The rounded wide second-derivative bracket. -/
def atanSecondWide (V : QI) : QI := roundQI (atanSecondWideRaw V)

theorem toQI_atanSecondWideRaw (V : QI) :
    (atanSecondWideRaw V).toQI
      = ⟨-((atanWideBQR V).toQ : ℚ), (atanWideBQR V).toQ⟩ := by
  simp only [atanSecondWideRaw, QI.toQI, toQ_neg]

/-- The wide second bracket is a valid `s₂ = −2t/(1+t²)²` enclosure on every
interval (no `|t| ≤ 1` restriction). -/
theorem atanSecondWide_mem {V : QI} {t : ℝ} (ht : V.toQI.mem t) :
    (atanSecondWide V).toQI.mem (-2 * t / (1 + t ^ 2) ^ 2) := by
  rw [atanSecondWide, toQI_roundQI]
  refine QInterval.mem_of_outer (outer_roundOutK _) ?_
  rw [toQI_atanSecondWideRaw]
  simp only [QInterval.mem]
  have hb2 := atan_second_abs_le_rat20 t
  by_cases hR1 : (atanR V).le dOne = true
  · have hR1q : (atanR V).toQ ≤ 1 := by
      have hk := (toQ_le _ _).mp hR1
      rwa [toQ_dOne] at hk
    have hb1 := atan_second_abs_le_tight hR1q ht
    have habs : |(-2 * t / (1 + t ^ 2) ^ 2 : ℝ)| ≤ (((atanWideBQR V).toQ : ℚ) : ℝ) := by
      rw [toQ_atanWideBQR_of_le hR1]
      push_cast
      exact le_min hb1 hb2
    rw [abs_le] at habs
    push_cast
    exact habs
  · have hR1f : (atanR V).le dOne = false := by simpa using hR1
    have hr2 := atanSqMin_le_sq (V := V) ht
    have hr20 : (0:ℝ) ≤ ((atanSqMin V).toQ : ℝ) := by
      unfold atanSqMin
      by_cases hst : (V.lo.le dZero && QR.le dZero V.hi) = true
      · rw [if_pos hst, toQ_dZero]
        norm_num
      · rw [if_neg hst, toQ_min, toQ_mul, toQ_mul, Rat.cast_min]
        push_cast
        exact le_min (mul_self_nonneg _) (mul_self_nonneg _)
    have hb1 := atan_second_abs_le_inv20 hr2 hr20
    have hb1' : |(-2 * t / (1 + t ^ 2) ^ 2 : ℝ)| ≤ (1 + ((atanSqMin V).toQ : ℝ))⁻¹ := by
      rw [one_div] at hb1
      exact hb1
    have habs : |(-2 * t / (1 + t ^ 2) ^ 2 : ℝ)| ≤ (((atanWideBQR V).toQ : ℚ) : ℝ) := by
      rw [toQ_atanWideBQR_of_gt hR1f]
      push_cast
      exact le_min hb1' hb2
    rw [abs_le] at habs
    push_cast
    exact habs

/-! ### The wide unary boxes and the tag-11 node -/

/-- `uC` wide: the value-side box on the child's value interval — the wide
counterpart of `atanBoxOfC` with NO side condition (range-reduced value
bracket, interval-universal first and second brackets). -/
noncomputable def atanBoxWideOfC {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ}
    {wQ : Fin n → ℚ} {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f} {X : Jet n}
    (h : JetEqN J X) : UnaryBox Real.arctan J.v where
  firstFun := fun t => (1 + t ^ 2)⁻¹
  secondFun := fun t => -2 * t / (1 + t ^ 2) ^ 2
  value := (atanValueWide X.v).toQI
  first := (atanFirst X.v).toQI
  second := (atanSecondWide X.v).toQI
  smooth := fun _ _ => Real.contDiff_arctan.contDiffAt
  first_eq := fun t _ => by
    simpa [one_div] using (Real.hasDerivAt_arctan t).deriv
  second_eq := fun t _ => by
    have e1 : deriv Real.arctan =ᶠ[𝓝 t] (fun s : ℝ => 1 / (1 + s ^ 2)) := by
      filter_upwards with s
      exact congrFun Real.deriv_arctan s
    rw [e1.deriv_eq]
    have e2 : (fun s : ℝ => 1 / (1 + s ^ 2)) = fun s : ℝ => (1 + s ^ 2)⁻¹ :=
      funext fun s => one_div (1 + s ^ 2)
    rw [e2]
    have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (0 + 2 * t) t := by
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        have h3 := hasDerivAt_pow 2 t
        rwa [show (2:ℕ) * t ^ (2 - 1) = 2 * t by norm_num] at h3
      exact ((hasDerivAt_const t (1:ℝ)).add h2)
    have h := h1.inv (by positivity : (1:ℝ) + t ^ 2 ≠ 0)
    have h0 : HasDerivAt (fun s : ℝ => (1 + s ^ 2)⁻¹) (-(0 + 2 * t) / (1 + t ^ 2) ^ 2) t := by
      have efg : (fun s : ℝ => (1 + s ^ 2)⁻¹) = fun s : ℝ => ((fun s : ℝ => 1 + s ^ 2) s)⁻¹ := rfl
      rw [← efg]
      exact h
    rw [h0.deriv]
    ring
  value_mem := fun t ht => by
    rw [h.v] at ht
    exact atanValueWide_mem ht
  first_mem := fun t ht => by
    rw [h.v] at ht
    exact atanFirst_mem ht
  second_mem := fun t ht => by
    rw [h.v] at ht
    exact atanSecondWide_mem ht

/-- `uB` wide: the inflation-side box on the child's inflation interval `V` —
the wide counterpart of `atanBoxOfB` with NO side condition (the `value`
field is unused by `hCompN`). -/
noncomputable def atanBoxWideOfB {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ}
    {wQ : Fin n → ℚ} {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f}
    {V : QI} (hV : VBqN J = V.toQI) :
    UnaryBox Real.arctan (VBqN J) where
  firstFun := fun t => (1 + t ^ 2)⁻¹
  secondFun := fun t => -2 * t / (1 + t ^ 2) ^ 2
  value := piWide.toQI
  first := (atanFirst V).toQI
  second := (atanSecondWide V).toQI
  smooth := fun _ _ => Real.contDiff_arctan.contDiffAt
  first_eq := fun t _ => by
    simpa [one_div] using (Real.hasDerivAt_arctan t).deriv
  second_eq := fun t _ => by
    have e1 : deriv Real.arctan =ᶠ[𝓝 t] (fun s : ℝ => 1 / (1 + s ^ 2)) := by
      filter_upwards with s
      exact congrFun Real.deriv_arctan s
    rw [e1.deriv_eq]
    have e2 : (fun s : ℝ => 1 / (1 + s ^ 2)) = fun s : ℝ => (1 + s ^ 2)⁻¹ :=
      funext fun s => one_div (1 + s ^ 2)
    rw [e2]
    have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (0 + 2 * t) t := by
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        have h3 := hasDerivAt_pow 2 t
        rwa [show (2:ℕ) * t ^ (2 - 1) = 2 * t by norm_num] at h3
      exact ((hasDerivAt_const t (1:ℝ)).add h2)
    have h := h1.inv (by positivity : (1:ℝ) + t ^ 2 ≠ 0)
    have h0 : HasDerivAt (fun s : ℝ => (1 + s ^ 2)⁻¹) (-(0 + 2 * t) / (1 + t ^ 2) ^ 2) t := by
      have efg : (fun s : ℝ => (1 + s ^ 2)⁻¹) = fun s : ℝ => ((fun s : ℝ => 1 + s ^ 2) s)⁻¹ := rfl
      rw [← efg]
      exact h
    rw [h0.deriv]
    ring
  value_mem := fun t _ => arctan_mem_piWide t
  first_mem := fun t ht => by
    rw [hV] at ht
    exact atanFirst_mem ht
  second_mem := fun t ht => by
    rw [hV] at ht
    exact atanSecondWide_mem ht

/-- The wide `atan` data step (tag `11`): value from `atanValueWide`, first
channel unchanged, second channel from `atanSecondWide` — all side-condition
free, so unlike `dAtanOK` there is no `dAtanWideOK` gate. -/
def dAtanWide {n : Nat} (w : Fin n → QR) (A : Jet n) : Jet n :=
  let PA : Fin n → QI := fun i => dPB w A i
  let V2 := dVB w A
  let UF := atanFirst V2
  let US := atanSecondWide V2
  { v := roundQI (atanValueWide A.v)
    g := fun i => roundQI ((atanFirst A.v).mul (A.g i))
    e := fun i j => roundQI (((US.mul (PA j)).mul (PA i)).add (UF.mul (A.e i j))) }

/-- **`stepAtanNWide`**: `dAtanWide` is the grid value of the composed
`hCompN Real.arctan` through the wide boxes (the tag-11 counterpart of
`stepAtanN`; no side condition). -/
theorem stepAtanNWide {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {fa : (Fin n → ℝ) → ℝ} {Ja : HOL2JetN D c wQ fa} {Xa : Jet n} (ha : JetEqN Ja Xa)
    {w : Fin n → QR} (hW : ∀ i, (w i).toQ = wQ i)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ)) :
    JetEqN (gridJetN (hCompN Real.arctan Ja (atanBoxWideOfC ha)
        (atanBoxWideOfB (V := dVB w Xa) (VBq_eqN ha hW)) hconv hw))
      (dAtanWide w Xa) where
  v := by
    show roundOutK ((atanValueWide Xa.v).toQI) = (roundQI (atanValueWide Xa.v)).toQI
    rw [toQI_roundQI]
  g := fun i => by
    show roundOutK (((atanFirst Xa.v).toQI).mul (Ja.g i))
      = (roundQI ((atanFirst Xa.v).mul (Xa.g i))).toQI
    rw [toQI_roundQI, toQI_mul, ← ha.g i]
  e := fun i j => by
    have key : ∀ (p q : Fin n) (hpq : q ≤ p),
        (gridJetN (hCompN Real.arctan Ja (atanBoxWideOfC ha)
          (atanBoxWideOfB (V := dVB w Xa) (VBq_eqN ha hW)) hconv hw)).e p q hpq
          = ((dAtanWide w Xa).e p q).toQI := by
      intro p q hpq
      have hae : Ja.e p q hpq = (Xa.e p q).toQI := by
        rw [← eLN_at_of_le hpq, ← Jet.eL_at_of_le hpq]; exact ha.e p q
      show roundOutK (QInterval.add
          (QInterval.mul (QInterval.mul ((atanSecondWide (dVB w Xa)).toQI) (PBqN Ja q))
            (PBqN Ja p))
          (QInterval.mul ((atanFirst (dVB w Xa)).toQI) (Ja.e p q hpq)))
        = (roundQI (QI.add
            (QI.mul (QI.mul (atanSecondWide (dVB w Xa)) (dPB w Xa q)) (dPB w Xa p))
            (QI.mul (atanFirst (dVB w Xa)) (Xa.e p q)))).toQI
      simp only [toQI_roundQI, toQI_add, toQI_mul,
        PBq_eqN ha hW q, PBq_eqN ha hW p, hae]
    by_cases h : j ≤ i
    · rw [eLN_at_of_le h, Jet.eL_at_of_le h]
      exact key i j h
    · rw [eLN_at_of_not_le h, Jet.eL_at_of_not_le h]
      exact key j i (le_of_lt (lt_of_not_ge h))

/-! ## Tag-12 `atan`: tighter value window on `|s| ∈ [4/5, 1]`

Lane `t11-5546-atan-bracket-w1` (2026-12-07).

The order-19/17 Taylor value windows (`atanNLo`/`atanNHi`) have the gap
`atanNLo s - atanNHi s ≈ s^18/18` on `[0,1]`; at `s = 0.9197` this is
`0.0107`, wider than the true margin `0.0076` of the T11 Box-B debt
`5546286427`.  On `s ∈ [4/5, 1]` the exact identity

  `atan s = π/4 + atan ((s-1)/(1+s))`   (`s > -1`)

moves the argument to `u = (s-1)/(1+s) ∈ [-1/9, 0]`, where the very same
windows have gap ≤ `4.2e-20`; the `π/4` bracket contributes `2.5e-21`.

The new pointwise envelopes `atanPtLoQRT`/`atanPtHiQRT` (and their positive
halves) plug that branch into the tag-12 value channel.  Every existing
declaration is untouched: `atanValue`, `atanValueWide`, `dAtan`, `dAtanWide`
and all order-19/17 lemmas keep their definitions and statements.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/

/-- `4/5` as a `QR`. -/
def dFourFifths : QR := ⟨4, 4⟩

theorem toQ_dFourFifths : dFourFifths.toQ = 4 / 5 := by
  norm_num [dFourFifths, QR.toQ]

/-- Rational lower endpoint of `π/4` (from `Real.pi_gt_d20`). -/
def qPi4LoR : QR := ⟨314159265358979323846, 4 * 10 ^ 20 - 1⟩

/-- Rational upper endpoint of `π/4` (from `Real.pi_lt_d20`). -/
def qPi4HiR : QR := ⟨314159265358979323847, 4 * 10 ^ 20 - 1⟩

theorem toQ_qPi4LoR :
    qPi4LoR.toQ = (314159265358979323846 : ℚ) / (4 * 10 ^ 20) := by
  norm_num [qPi4LoR, QR.toQ]

theorem toQ_qPi4HiR :
    qPi4HiR.toQ = (314159265358979323847 : ℚ) / (4 * 10 ^ 20) := by
  norm_num [qPi4HiR, QR.toQ]

theorem quarterPi_memR :
    ((qPi4LoR.toQ : ℚ) : ℝ) ≤ Real.pi / 4 ∧
      Real.pi / 4 ≤ ((qPi4HiR.toQ : ℚ) : ℝ) := by
  have hpi1 : ((314159265358979323846 : ℚ) / (10 : ℚ) ^ 20 : ℝ) ≤ Real.pi := by
    have h := Real.pi_gt_d20
    norm_num at h ⊢
    exact le_of_lt h
  have hpi2 : Real.pi ≤ ((314159265358979323847 : ℚ) / (10 : ℚ) ^ 20 : ℝ) := by
    have h := Real.pi_lt_d20
    norm_num at h ⊢
    exact le_of_lt h
  constructor
  · have hc : ((qPi4LoR.toQ : ℚ) : ℝ)
        = ((314159265358979323846 : ℚ) / (10 : ℚ) ^ 20 : ℝ) / 4 := by
      rw [toQ_qPi4LoR]
      push_cast
      ring
    rw [hc]
    linarith
  · have hc : ((qPi4HiR.toQ : ℚ) : ℝ)
        = ((314159265358979323847 : ℚ) / (10 : ℚ) ^ 20 : ℝ) / 4 := by
      rw [toQ_qPi4HiR]
      push_cast
      ring
    rw [hc]
    linarith

/-- `u = (q-1)/(1+q)` in exact `QR` arithmetic (the `π/4`-shift argument). -/
def atanSubArg (q : QR) : QR :=
  QR.mul (QR.sub q dOne) (QR.inv (QR.add dOne q))

theorem cast_atanSubArg (q : QR) :
    ((atanSubArg q).toQ : ℝ)
      = (((q.toQ : ℚ) : ℝ) - 1) / (((q.toQ : ℚ) : ℝ) + 1) := by
  simp only [atanSubArg, toQ_mul, toQ_sub, toQ_inv, toQ_add, toQ_dOne]
  push_cast
  rw [div_eq_mul_inv]
  ring

/-- Tight positive lower envelope: `π/4 + atanNHi ((q-1)/(1+q))` on `[4/5, 1]`,
delegating to the old pointwise envelope elsewhere. -/
def atanPosLoQRT (q : QR) : QR :=
  if (dFourFifths.le q && q.le dOne) = true
  then QR.add qPi4LoR (atanNHiQR (atanSubArg q))
  else atanPtLoQR q

/-- Tight positive upper envelope: `π/4 + atanNLo ((q-1)/(1+q))` on `[4/5, 1]`,
delegating to the old pointwise envelope elsewhere. -/
def atanPosHiQRT (q : QR) : QR :=
  if (dFourFifths.le q && q.le dOne) = true
  then QR.add qPi4HiR (atanNLoQR (atanSubArg q))
  else atanPtHiQR q

theorem atanPosLoQRT_le (q : QR) (hq0 : (0 : ℝ) ≤ ((q.toQ : ℚ) : ℝ)) :
    ((atanPosLoQRT q).toQ : ℝ) ≤ Real.arctan ((q.toQ : ℚ) : ℝ) := by
  by_cases hband : (dFourFifths.le q && q.le dOne) = true
  · have h45 : (4 : ℚ) / 5 ≤ q.toQ := by
      have h1 := (toQ_le dFourFifths q).mp (Bool.and_eq_true_iff.mp hband).1
      rwa [toQ_dFourFifths] at h1
    have hq1 : q.toQ ≤ 1 := by
      have h2 := (toQ_le q dOne).mp (Bool.and_eq_true_iff.mp hband).2
      rwa [toQ_dOne] at h2
    have h45r : (4 : ℝ) / 5 ≤ ((q.toQ : ℚ) : ℝ) := by
      have h : (((4 : ℚ) / 5 : ℚ) : ℝ) ≤ ((q.toQ : ℚ) : ℝ) := by exact_mod_cast h45
      norm_num at h ⊢
      exact h
    have hq1r : ((q.toQ : ℚ) : ℝ) ≤ 1 := by
      have h : ((q.toQ : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := by exact_mod_cast hq1
      norm_num at h ⊢
      exact h
    have hden : (0 : ℝ) < ((q.toQ : ℚ) : ℝ) + 1 := by linarith
    have hu0 : (((atanSubArg q).toQ : ℚ) : ℝ) ≤ 0 := by
      rw [cast_atanSubArg]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden)
    have hu1 : (((atanSubArg q).toQ : ℚ) : ℝ) < 1 := by linarith
    have hadd := Real.arctan_add (x := (1 : ℝ))
      (y := (((atanSubArg q).toQ : ℚ) : ℝ)) (by nlinarith)
    have harg : (1 + (((atanSubArg q).toQ : ℚ) : ℝ))
          / (1 - 1 * (((atanSubArg q).toQ : ℚ) : ℝ)) = ((q.toQ : ℚ) : ℝ) := by
      rw [cast_atanSubArg]
      field_simp
      ring
    rw [Real.arctan_one, harg] at hadd
    rw [atanPosLoQRT, if_pos hband, toQ_add]
    have hcast : ((atanNHiQR (atanSubArg q)).toQ : ℝ)
        = atanNHi (((atanSubArg q).toQ : ℚ) : ℝ) := cast_atanNHiQR _
    have hwin : atanNHi (((atanSubArg q).toQ : ℚ) : ℝ)
        ≤ Real.arctan (((atanSubArg q).toQ : ℚ) : ℝ) :=
      atanNHi_le_arctan_of_nonpos hu0
    have hpi := quarterPi_memR.1
    push_cast
    linarith
  · rw [atanPosLoQRT, if_neg hband]
    exact atanPtLoQR_le_arctan q

theorem arctan_le_atanPosHiQRT (q : QR) (hq0 : (0 : ℝ) ≤ ((q.toQ : ℚ) : ℝ)) :
    Real.arctan ((q.toQ : ℚ) : ℝ) ≤ ((atanPosHiQRT q).toQ : ℝ) := by
  by_cases hband : (dFourFifths.le q && q.le dOne) = true
  · have h45 : (4 : ℚ) / 5 ≤ q.toQ := by
      have h1 := (toQ_le dFourFifths q).mp (Bool.and_eq_true_iff.mp hband).1
      rwa [toQ_dFourFifths] at h1
    have hq1 : q.toQ ≤ 1 := by
      have h2 := (toQ_le q dOne).mp (Bool.and_eq_true_iff.mp hband).2
      rwa [toQ_dOne] at h2
    have h45r : (4 : ℝ) / 5 ≤ ((q.toQ : ℚ) : ℝ) := by
      have h : (((4 : ℚ) / 5 : ℚ) : ℝ) ≤ ((q.toQ : ℚ) : ℝ) := by exact_mod_cast h45
      norm_num at h ⊢
      exact h
    have hq1r : ((q.toQ : ℚ) : ℝ) ≤ 1 := by
      have h : ((q.toQ : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := by exact_mod_cast hq1
      norm_num at h ⊢
      exact h
    have hden : (0 : ℝ) < ((q.toQ : ℚ) : ℝ) + 1 := by linarith
    have hu0 : (((atanSubArg q).toQ : ℚ) : ℝ) ≤ 0 := by
      rw [cast_atanSubArg]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden)
    have hu1 : (((atanSubArg q).toQ : ℚ) : ℝ) < 1 := by linarith
    have hadd := Real.arctan_add (x := (1 : ℝ))
      (y := (((atanSubArg q).toQ : ℚ) : ℝ)) (by nlinarith)
    have harg : (1 + (((atanSubArg q).toQ : ℚ) : ℝ))
          / (1 - 1 * (((atanSubArg q).toQ : ℚ) : ℝ)) = ((q.toQ : ℚ) : ℝ) := by
      rw [cast_atanSubArg]
      field_simp
      ring
    rw [Real.arctan_one, harg] at hadd
    rw [atanPosHiQRT, if_pos hband, toQ_add]
    have hcast : ((atanNLoQR (atanSubArg q)).toQ : ℝ)
        = atanNLo (((atanSubArg q).toQ : ℚ) : ℝ) := cast_atanNLoQR _
    have hwin : Real.arctan (((atanSubArg q).toQ : ℚ) : ℝ)
        ≤ atanNLo (((atanSubArg q).toQ : ℚ) : ℝ) :=
      arctan_le_atanNLo_of_nonpos hu0
    have hpi := quarterPi_memR.2
    push_cast
    linarith
  · rw [atanPosHiQRT, if_neg hband]
    exact arctan_le_atanPtHiQR q

/-- Pointwise lower `arctan` enclosure with the `π/4` shift on `|q| ∈ [4/5, 1]`
(odd extension for negative `q`). -/
def atanPtLoQRT (q : QR) : QR :=
  if dZero.le q = true then atanPosLoQRT q
  else QR.neg (atanPosHiQRT (QR.neg q))

/-- Pointwise upper `arctan` enclosure with the `π/4` shift on `|q| ∈ [4/5, 1]`
(odd extension for negative `q`). -/
def atanPtHiQRT (q : QR) : QR :=
  if dZero.le q = true then atanPosHiQRT q
  else QR.neg (atanPosLoQRT (QR.neg q))

theorem atanPtLoQRT_le_arctan (q : QR) :
    ((atanPtLoQRT q).toQ : ℝ) ≤ Real.arctan ((q.toQ : ℚ) : ℝ) := by
  by_cases h0 : dZero.le q = true
  · have hq0 : (0 : ℚ) ≤ q.toQ := by
      have h := (toQ_le dZero q).mp h0
      rwa [toQ_dZero] at h
    have hq0r : (0 : ℝ) ≤ ((q.toQ : ℚ) : ℝ) := by exact_mod_cast hq0
    rw [atanPtLoQRT, if_pos h0]
    exact atanPosLoQRT_le q hq0r
  · have h0f : dZero.le q = false := by simpa using h0
    have hqneg : q.toQ < 0 := by
      have h := toQ_le_false h0f
      rwa [toQ_dZero] at h
    have hqnegr : ((q.toQ : ℚ) : ℝ) < 0 := by exact_mod_cast hqneg
    have hr0 : (0 : ℝ) ≤ (((QR.neg q).toQ : ℚ) : ℝ) := by
      rw [cast_negQR]
      linarith
    have hhi := arctan_le_atanPosHiQRT (QR.neg q) hr0
    rw [atanPtLoQRT, if_neg h0]
    have hcastn : ((QR.neg (atanPosHiQRT (QR.neg q))).toQ : ℝ)
        = - (((atanPosHiQRT (QR.neg q)).toQ : ℚ) : ℝ) := cast_negQR _
    rw [hcastn]
    have hqcast : (((QR.neg q).toQ : ℚ) : ℝ) = - ((q.toQ : ℚ) : ℝ) := cast_negQR q
    have harc : Real.arctan ((q.toQ : ℚ) : ℝ)
        = - Real.arctan (((QR.neg q).toQ : ℚ) : ℝ) := by
      rw [hqcast, Real.arctan_neg]
      ring
    rw [harc]
    linarith

theorem arctan_le_atanPtHiQRT (q : QR) :
    Real.arctan ((q.toQ : ℚ) : ℝ) ≤ ((atanPtHiQRT q).toQ : ℝ) := by
  by_cases h0 : dZero.le q = true
  · have hq0 : (0 : ℚ) ≤ q.toQ := by
      have h := (toQ_le dZero q).mp h0
      rwa [toQ_dZero] at h
    have hq0r : (0 : ℝ) ≤ ((q.toQ : ℚ) : ℝ) := by exact_mod_cast hq0
    rw [atanPtHiQRT, if_pos h0]
    exact arctan_le_atanPosHiQRT q hq0r
  · have h0f : dZero.le q = false := by simpa using h0
    have hqneg : q.toQ < 0 := by
      have h := toQ_le_false h0f
      rwa [toQ_dZero] at h
    have hqnegr : ((q.toQ : ℚ) : ℝ) < 0 := by exact_mod_cast hqneg
    have hr0 : (0 : ℝ) ≤ (((QR.neg q).toQ : ℚ) : ℝ) := by
      rw [cast_negQR]
      linarith
    have hlo := atanPosLoQRT_le (QR.neg q) hr0
    rw [atanPtHiQRT, if_neg h0]
    have hcastn : ((QR.neg (atanPosLoQRT (QR.neg q))).toQ : ℝ)
        = - (((atanPosLoQRT (QR.neg q)).toQ : ℚ) : ℝ) := cast_negQR _
    rw [hcastn]
    have hqcast : (((QR.neg q).toQ : ℚ) : ℝ) = - ((q.toQ : ℚ) : ℝ) := cast_negQR q
    have harc : Real.arctan ((q.toQ : ℚ) : ℝ)
        = - Real.arctan (((QR.neg q).toQ : ℚ) : ℝ) := by
      rw [hqcast, Real.arctan_neg]
      ring
    rw [harc]
    linarith

/-- The tag-12 value bracket: pointwise tight envelopes at the endpoints. -/
def atanValueT (I : QI) : QI := ⟨atanPtLoQRT I.lo, atanPtHiQRT I.hi⟩

/-- `atanValueT` is a valid `arctan` enclosure on every interval. -/
theorem atanValueT_mem {I : QI} {t : ℝ} (ht : I.toQI.mem t) :
    (atanValueT I).toQI.mem (Real.arctan t) := by
  simp only [QInterval.mem, QI.toQI, atanValueT] at ht ⊢
  constructor
  · calc ((atanPtLoQRT I.lo).toQ : ℝ)
        ≤ Real.arctan ((I.lo.toQ : ℚ) : ℝ) := atanPtLoQRT_le_arctan I.lo
    _ ≤ Real.arctan t := Real.arctan_mono ht.1
  · calc Real.arctan t ≤ Real.arctan ((I.hi.toQ : ℚ) : ℝ) := Real.arctan_mono ht.2
    _ ≤ ((atanPtHiQRT I.hi).toQ : ℝ) := arctan_le_atanPtHiQRT I.hi

/-- `uC` tag 12: the value-side box on the child's value interval, with the
tight value bracket and the wide first/second channels. -/
noncomputable def atanBoxTOfC {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ}
    {wQ : Fin n → ℚ} {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f} {X : Jet n}
    (h : JetEqN J X) : UnaryBox Real.arctan J.v where
  firstFun := fun t => (1 + t ^ 2)⁻¹
  secondFun := fun t => -2 * t / (1 + t ^ 2) ^ 2
  value := (atanValueT X.v).toQI
  first := (atanFirst X.v).toQI
  second := (atanSecondWide X.v).toQI
  smooth := fun _ _ => Real.contDiff_arctan.contDiffAt
  first_eq := fun t _ => by
    simpa [one_div] using (Real.hasDerivAt_arctan t).deriv
  second_eq := fun t _ => by
    have e1 : deriv Real.arctan =ᶠ[𝓝 t] (fun s : ℝ => 1 / (1 + s ^ 2)) := by
      filter_upwards with s
      exact congrFun Real.deriv_arctan s
    rw [e1.deriv_eq]
    have e2 : (fun s : ℝ => 1 / (1 + s ^ 2)) = fun s : ℝ => (1 + s ^ 2)⁻¹ :=
      funext fun s => one_div (1 + s ^ 2)
    rw [e2]
    have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (0 + 2 * t) t := by
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        have h3 := hasDerivAt_pow 2 t
        rwa [show (2:ℕ) * t ^ (2 - 1) = 2 * t by norm_num] at h3
      exact ((hasDerivAt_const t (1:ℝ)).add h2)
    have h := h1.inv (by positivity : (1:ℝ) + t ^ 2 ≠ 0)
    have h0 : HasDerivAt (fun s : ℝ => (1 + s ^ 2)⁻¹) (-(0 + 2 * t) / (1 + t ^ 2) ^ 2) t := by
      have efg : (fun s : ℝ => (1 + s ^ 2)⁻¹) = fun s : ℝ => ((fun s : ℝ => 1 + s ^ 2) s)⁻¹ := rfl
      rw [← efg]
      exact h
    rw [h0.deriv]
    ring
  value_mem := fun t ht => by
    rw [h.v] at ht
    exact atanValueT_mem ht
  first_mem := fun t ht => by
    rw [h.v] at ht
    exact atanFirst_mem ht
  second_mem := fun t ht => by
    rw [h.v] at ht
    exact atanSecondWide_mem ht

/-- `uB` tag 12: the inflation-side box on the child's inflation interval. -/
noncomputable def atanBoxTOfB {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ}
    {wQ : Fin n → ℚ} {f : (Fin n → ℝ) → ℝ} {J : HOL2JetN D c wQ f}
    {V : QI} (hV : VBqN J = V.toQI) :
    UnaryBox Real.arctan (VBqN J) where
  firstFun := fun t => (1 + t ^ 2)⁻¹
  secondFun := fun t => -2 * t / (1 + t ^ 2) ^ 2
  value := piWide.toQI
  first := (atanFirst V).toQI
  second := (atanSecondWide V).toQI
  smooth := fun _ _ => Real.contDiff_arctan.contDiffAt
  first_eq := fun t _ => by
    simpa [one_div] using (Real.hasDerivAt_arctan t).deriv
  second_eq := fun t _ => by
    have e1 : deriv Real.arctan =ᶠ[𝓝 t] (fun s : ℝ => 1 / (1 + s ^ 2)) := by
      filter_upwards with s
      exact congrFun Real.deriv_arctan s
    rw [e1.deriv_eq]
    have e2 : (fun s : ℝ => 1 / (1 + s ^ 2)) = fun s : ℝ => (1 + s ^ 2)⁻¹ :=
      funext fun s => one_div (1 + s ^ 2)
    rw [e2]
    have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (0 + 2 * t) t := by
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        have h3 := hasDerivAt_pow 2 t
        rwa [show (2:ℕ) * t ^ (2 - 1) = 2 * t by norm_num] at h3
      exact ((hasDerivAt_const t (1:ℝ)).add h2)
    have h := h1.inv (by positivity : (1:ℝ) + t ^ 2 ≠ 0)
    have h0 : HasDerivAt (fun s : ℝ => (1 + s ^ 2)⁻¹) (-(0 + 2 * t) / (1 + t ^ 2) ^ 2) t := by
      have efg : (fun s : ℝ => (1 + s ^ 2)⁻¹) = fun s : ℝ => ((fun s : ℝ => 1 + s ^ 2) s)⁻¹ := rfl
      rw [← efg]
      exact h
    rw [h0.deriv]
    ring
  value_mem := fun t _ => arctan_mem_piWide t
  first_mem := fun t ht => by
    rw [hV] at ht
    exact atanFirst_mem ht
  second_mem := fun t ht => by
    rw [hV] at ht
    exact atanSecondWide_mem ht

/-- The tag-12 `atan` data step: tight value channel, wide first/second
channels (no side condition, like `dAtanWide`). -/
def dAtanT {n : Nat} (w : Fin n → QR) (A : Jet n) : Jet n :=
  let PA : Fin n → QI := fun i => dPB w A i
  let V2 := dVB w A
  let UF := atanFirst V2
  let US := atanSecondWide V2
  { v := roundQI (atanValueT A.v)
    g := fun i => roundQI ((atanFirst A.v).mul (A.g i))
    e := fun i j => roundQI (((US.mul (PA j)).mul (PA i)).add (UF.mul (A.e i j))) }

/-- **`stepAtanNT`**: `dAtanT` is the grid value of the composed `hCompN Real.arctan`
through the tag-12 boxes. -/
theorem stepAtanNT {n : Nat} {D : Set (Fin n → ℝ)} {c : Fin n → ℝ} {wQ : Fin n → ℚ}
    {fa : (Fin n → ℝ) → ℝ} {Ja : HOL2JetN D c wQ fa} {Xa : Jet n} (ha : JetEqN Ja Xa)
    {w : Fin n → QR} (hW : ∀ i, (w i).toQ = wQ i)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ)) :
    JetEqN (gridJetN (hCompN Real.arctan Ja (atanBoxTOfC ha)
        (atanBoxTOfB (V := dVB w Xa) (VBq_eqN ha hW)) hconv hw))
      (dAtanT w Xa) where
  v := by
    show roundOutK ((atanValueT Xa.v).toQI) = (roundQI (atanValueT Xa.v)).toQI
    rw [toQI_roundQI]
  g := fun i => by
    show roundOutK (((atanFirst Xa.v).toQI).mul (Ja.g i))
      = (roundQI ((atanFirst Xa.v).mul (Xa.g i))).toQI
    rw [toQI_roundQI, toQI_mul, ← ha.g i]
  e := fun i j => by
    have key : ∀ (p q : Fin n) (hpq : q ≤ p),
        (gridJetN (hCompN Real.arctan Ja (atanBoxTOfC ha)
          (atanBoxTOfB (V := dVB w Xa) (VBq_eqN ha hW)) hconv hw)).e p q hpq
          = ((dAtanT w Xa).e p q).toQI := by
      intro p q hpq
      have hae : Ja.e p q hpq = (Xa.e p q).toQI := by
        rw [← eLN_at_of_le hpq, ← Jet.eL_at_of_le hpq]; exact ha.e p q
      show roundOutK (QInterval.add
          (QInterval.mul (QInterval.mul ((atanSecondWide (dVB w Xa)).toQI) (PBqN Ja q))
            (PBqN Ja p))
          (QInterval.mul ((atanFirst (dVB w Xa)).toQI) (Ja.e p q hpq)))
        = (roundQI (QI.add
            (QI.mul (QI.mul (atanSecondWide (dVB w Xa)) (dPB w Xa q)) (dPB w Xa p))
            (QI.mul (atanFirst (dVB w Xa)) (Xa.e p q)))).toQI
      simp only [toQI_roundQI, toQI_add, toQI_mul,
        PBq_eqN ha hW q, PBq_eqN ha hW p, hae]
    by_cases h : j ≤ i
    · rw [eLN_at_of_le h, Jet.eL_at_of_le h]
      exact key i j h
    · rw [eLN_at_of_not_le h, Jet.eL_at_of_not_le h]
      exact key j i (le_of_lt (lt_of_not_ge h))

#print axioms quarterPi_memR
#print axioms atanPtLoQRT_le_arctan
#print axioms arctan_le_atanPtHiQRT
#print axioms atanValueT_mem
#print axioms stepAtanNT

#print axioms halfPi_memR
#print axioms atanPtLoQR_le_arctan
#print axioms arctan_le_atanPtHiQR
#print axioms atanValueWide_mem
#print axioms atan_second_abs_le_rat20
#print axioms atan_second_abs_le_inv20
#print axioms atanSecondWide_mem
#print axioms stepAtanNWide

end NLI6
end Kepler.Text.TaylorSecond