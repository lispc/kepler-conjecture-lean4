/-
Kepler.Text.TaylorCert.PackedAtanValueW — lane `t11-prulex-tag-coverage-w1`
(2026-12-07).  Part 1: packed half-pi brackets, rounded dyadic reciprocals,
branch-4 endpoint values, and the wide-negative value bracket
`pAtanValuePW` with its containment lemma `covers_pAtanValuePW` (no
`(-1,1)` restriction; scope: boxes with negative upper endpoint, the
corpus-wide invariant of every wide tag-11 site in Box B Batch A and 5546).

Every existing declaration is untouched.  Trust: no `axiom` / `sorry` /
`admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.PackedAtanNative
import Kepler.Text.TaylorCert.PackedToNLI6Atan
import Kepler.Text.TaylorCert.PackedRuleXWide

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI roundQI toQ_le toQ_lt toQ_neg toQ_add toQ_sub toQ_mul toQ_inv
   toQ_dOne toQ_dZero dZero dOne)
open Kepler.Text.TaylorSecond.NLI6

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## Packed half-pi brackets -/

/-- Half-pi lower bracket on the packed grid. -/
def pHalfPiLoP : PInt := ⟨124451306656115542615156257110⟩

/-- Half-pi upper bracket on the packed grid. -/
def pHalfPiHiP : PInt := ⟨124451306656115542615552397924⟩

theorem toQ_pHalfPiLoP : pHalfPiLoP.toQ ≤ qHalfPiLoR.toQ := by
  show ((124451306656115542615156257110 : Int) : ℚ) / pS ≤ qHalfPiLoR.toQ
  rw [toQ_qHalfPiLoR]
  norm_num [pS]

theorem toQ_pHalfPiHiP : qHalfPiHiR.toQ ≤ pHalfPiHiP.toQ := by
  show qHalfPiHiR.toQ ≤ ((124451306656115542615552397924 : Int) : ℚ) / pS
  rw [toQ_qHalfPiHiR]
  norm_num [pS]

/-- The exact rational identity `pi/2 upper = 2 * (pi/4 upper)`. -/
theorem qHalfPiHiR_eq_two_pi4hi :
    qHalfPiHiR.toQ = 2 * qPi4HiR.toQ := by
  rw [toQ_qHalfPiHiR, toQ_qPi4HiR]
  norm_num

/-- `atanNLoQ'(1) ≤ pi/4 upper bracket` (pure numeric anchor). -/
theorem atanNLoQ'_one_le_pi4hi : atanNLoQ' 1 ≤ qPi4HiR.toQ := by
  norm_num [atanNLoQ', qPi4HiR, QR.toQ]

/-! ## Rounded dyadic reciprocals of negative packed rationals -/

/-- Rounded-down dyadic approximation of `-1/q` (for `q.n < 0`). -/
def pRecipNegLo (q : PInt) : PInt := ⟨(pS * pS / (-q.n).natAbs : ℕ)⟩

/-- Rounded-up dyadic approximation of `-1/q` (for `q.n < 0`). -/
def pRecipNegHi (q : PInt) : PInt :=
  ⟨((pS * pS + (-q.n).natAbs - 1) / (-q.n).natAbs : ℕ)⟩

theorem pRecipNegLo_bounds {q : PInt} (hn : q.n < 0) :
    (0 : ℚ) ≤ (pRecipNegLo q).toQ ∧ (pRecipNegLo q).toQ ≤ -1 / q.toQ := by
  have hd : (0 : Int) < -q.n := by linarith
  have hmn0 : (0 : ℕ) < (-q.n).natAbs := Int.natAbs_pos.mpr (by linarith)
  have hp : (0 : ℚ) < (pS : ℚ) := pS_pos
  have hp0 : (pS : ℚ) ≠ 0 := ne_of_gt hp
  have hcast : (((-q.n).natAbs : ℕ) : Int) = -q.n := Int.natAbs_of_nonneg (le_of_lt hd)
  have hQ : q.toQ = -((((-q.n).natAbs : ℕ) : Int) : ℚ) / ((pS : ℕ) : ℚ) := by
    show ((q.n : Int) : ℚ) / ((pS : ℕ) : ℚ)
      = -((((-q.n).natAbs : ℕ) : Int) : ℚ) / ((pS : ℕ) : ℚ)
    rw [hcast]
    norm_num
  have hK0 : (0 : ℚ) ≤ (pRecipNegLo q).toQ := by
    rw [pRecipNegLo, PInt.toQ]
    exact div_nonneg (by positivity) (le_of_lt hp)
  have hle : (pRecipNegLo q).toQ ≤ -1 / q.toQ := by
    have hq2 : q.toQ = -((((-q.n).natAbs : ℕ) : ℚ) / ((pS : ℕ) : ℚ)) := by
      rw [hQ, neg_div, Int.cast_natCast]
    have hflat : -1 / q.toQ = ((pS : ℕ) : ℚ) / (((-q.n).natAbs : ℕ) : ℚ) := by
      rw [hq2, neg_div_neg_eq, one_div_div]
    have hnq : (0 : ℚ) < (((-q.n).natAbs : ℕ) : ℚ) := by exact_mod_cast hmn0
    have hkey : ((pS * pS / (-q.n).natAbs) * (-q.n).natAbs : ℕ) ≤ pS * pS :=
      Nat.div_mul_le_self _ _
    have htoQ : (pRecipNegLo q).toQ
        = (((((pS * pS / (-q.n).natAbs : ℕ)) : Int) : ℚ)) / ((pS : ℕ) : ℚ) := rfl
    rw [hflat, htoQ]
    rw [le_div_iff₀ hnq, div_mul_eq_mul_div, div_le_iff₀ hp]
    have hL : (((pS * pS : ℕ)) : ℚ) = (pS : ℚ) * (pS : ℚ) := by push_cast; ring
    have hR : ((((pS * pS / (-q.n).natAbs) * (-q.n).natAbs : ℕ)) : ℚ)
        = (((((pS * pS / (-q.n).natAbs : ℕ)) : Int) : ℚ)) * (((-q.n).natAbs : ℕ) : ℚ) := by
      rw [Int.cast_natCast]
      push_cast
      ring
    rw [← hR, ← hL]
    exact_mod_cast hkey
  exact ⟨hK0, hle⟩

theorem pRecipNegHi_bounds {q : PInt} (hn : q.n < 0)
    (hqn : q.n ≤ -(pS : Int) - 1) :
    -1 / q.toQ ≤ (pRecipNegHi q).toQ ∧ (pRecipNegHi q).toQ ≤ 1 := by
  have hd : (0 : Int) < -q.n := by linarith
  have hmn0 : (0 : ℕ) < (-q.n).natAbs := Int.natAbs_pos.mpr (by linarith)
  have hmn1 : (pS : ℕ) + 1 ≤ (-q.n).natAbs := by
    have hcast : (((-q.n).natAbs : ℕ) : Int) = -q.n := Int.natAbs_of_nonneg (le_of_lt hd)
    have h2 : ((pS : ℕ) : Int) + 1 ≤ (((-q.n).natAbs : ℕ) : Int) := by rw [hcast]; linarith
    exact_mod_cast h2
  have hp : (0 : ℚ) < (pS : ℚ) := pS_pos
  have hp0 : (pS : ℚ) ≠ 0 := ne_of_gt hp
  have hmn0q : ((-q.n).natAbs : ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast hmn0)
  have hcast : (((-q.n).natAbs : ℕ) : Int) = -q.n := Int.natAbs_of_nonneg (le_of_lt hd)
  have hQ : q.toQ = -((((-q.n).natAbs : ℕ) : Int) : ℚ) / ((pS : ℕ) : ℚ) := by
    show ((q.n : Int) : ℚ) / ((pS : ℕ) : ℚ)
      = -((((-q.n).natAbs : ℕ) : Int) : ℚ) / ((pS : ℕ) : ℚ)
    rw [hcast]
    norm_num
  have hlow : -1 / q.toQ ≤ (pRecipNegHi q).toQ := by
    have hq2 : q.toQ = -((((-q.n).natAbs : ℕ) : ℚ) / ((pS : ℕ) : ℚ)) := by
      rw [hQ, neg_div, Int.cast_natCast]
    have hflat : -1 / q.toQ = ((pS : ℕ) : ℚ) / (((-q.n).natAbs : ℕ) : ℚ) := by
      rw [hq2, neg_div_neg_eq, one_div_div]
    have hnq : (0 : ℚ) < (((-q.n).natAbs : ℕ) : ℚ) := by exact_mod_cast hmn0
    have hkey : pS * pS ≤ ((pS * pS + (-q.n).natAbs - 1) / (-q.n).natAbs) * (-q.n).natAbs := by
      have hmod : (pS * pS + (-q.n).natAbs - 1) % (-q.n).natAbs < (-q.n).natAbs :=
        Nat.mod_lt _ hmn0
      have hdecomp : (-q.n).natAbs * ((pS * pS + (-q.n).natAbs - 1) / (-q.n).natAbs)
          + (pS * pS + (-q.n).natAbs - 1) % (-q.n).natAbs = pS * pS + (-q.n).natAbs - 1 :=
        Nat.div_add_mod _ _
      rw [Nat.mul_comm] at hdecomp
      omega
    have htoQ : (pRecipNegHi q).toQ
        = ((((((pS * pS + (-q.n).natAbs - 1) / (-q.n).natAbs : ℕ)) : Int) : ℚ)) / ((pS : ℕ) : ℚ) := rfl
    rw [hflat, htoQ]
    rw [le_div_iff₀ hp, div_mul_eq_mul_div, div_le_iff₀ hnq]
    have hL : (((pS * pS : ℕ)) : ℚ) = (pS : ℚ) * (pS : ℚ) := by push_cast; ring
    have hR : ((((pS * pS + (-q.n).natAbs - 1) / (-q.n).natAbs) * (-q.n).natAbs : ℕ) : ℚ)
        = ((((((pS * pS + (-q.n).natAbs - 1) / (-q.n).natAbs : ℕ)) : Int) : ℚ))
          * (((-q.n).natAbs : ℕ) : ℚ) := by
      rw [Int.cast_natCast]
      push_cast
      ring
    rw [← hL, ← hR]
    exact_mod_cast hkey
  have hK1 : (pRecipNegHi q).toQ ≤ 1 := by
    rw [pRecipNegHi, PInt.toQ, div_le_one hp]
    have hnd : (pS * pS + (-q.n).natAbs - 1) / (-q.n).natAbs ≤ pS := by
      rw [Nat.div_le_iff_le_mul_add_pred hmn0]
      norm_num [pS] at hmn1 ⊢
      omega
    show (((pS * pS + (-q.n).natAbs - 1) / (-q.n).natAbs : ℕ) : ℚ) ≤ ((pS : ℕ) : ℚ)
    exact_mod_cast hnd
  exact ⟨hlow, hK1⟩

/-! ## Exact branch reductions below `-1` -/

theorem atanPtLoQR_of_below {q : QR} (h : q.toQ < -1) :
    atanPtLoQR q = QR.sub (atanNLoQR (QR.inv (QR.neg q))) qHalfPiHiR := by
  unfold atanPtLoQR
  by_cases h1 : dOne.le q = true
  · exfalso
    have hk := (toQ_le dOne q).mp h1
    rw [toQ_dOne] at hk
    linarith
  · by_cases h2 : dZero.le q = true
    · exfalso
      have hk := (toQ_le dZero q).mp h2
      rw [toQ_dZero] at hk
      linarith
    · by_cases h3 : (QR.neg dOne).le q = true
      · exfalso
        have hk := (toQ_le (QR.neg dOne) q).mp h3
        rw [toQ_neg, toQ_dOne] at hk
        linarith
      · rw [if_neg h1, if_neg h2, if_neg h3]

theorem atanPtHiQR_of_below {q : QR} (h : q.toQ < -1) :
    atanPtHiQR q = QR.sub (atanNHiQR (QR.inv (QR.neg q))) qHalfPiLoR := by
  unfold atanPtHiQR
  by_cases h1 : dOne.le q = true
  · exfalso
    have hk := (toQ_le dOne q).mp h1
    rw [toQ_dOne] at hk
    linarith
  · by_cases h2 : dZero.le q = true
    · exfalso
      have hk := (toQ_le dZero q).mp h2
      rw [toQ_dZero] at hk
      linarith
    · by_cases h3 : (QR.neg dOne).le q = true
      · exfalso
        have hk := (toQ_le (QR.neg dOne) q).mp h3
        rw [toQ_neg, toQ_dOne] at hk
        linarith
      · rw [if_neg h1, if_neg h2, if_neg h3]

theorem atanPtLoQR_of_boundary {q : QR} (h : q.toQ = -1) :
    atanPtLoQR q = atanNHiQR q := by
  unfold atanPtLoQR
  by_cases h1 : dOne.le q = true
  · exfalso
    have hk := (toQ_le dOne q).mp h1
    rw [toQ_dOne, h] at hk
    linarith
  · by_cases h2 : dZero.le q = true
    · exfalso
      have hk := (toQ_le dZero q).mp h2
      rw [toQ_dZero, h] at hk
      linarith
    · have h3 : (QR.neg dOne).le q = true := by
        rw [toQ_le, toQ_neg, toQ_dOne, h]
      rw [if_neg h1, if_neg h2, if_pos h3]

theorem atanPtHiQR_of_boundary {q : QR} (h : q.toQ = -1) :
    atanPtHiQR q = atanNLoQR q := by
  unfold atanPtHiQR
  by_cases h1 : dOne.le q = true
  · exfalso
    have hk := (toQ_le dOne q).mp h1
    rw [toQ_dOne, h] at hk
    linarith
  · by_cases h2 : dZero.le q = true
    · exfalso
      have hk := (toQ_le dZero q).mp h2
      rw [toQ_dZero, h] at hk
      linarith
    · have h3 : (QR.neg dOne).le q = true := by
        rw [toQ_le, toQ_neg, toQ_dOne, h]
      rw [if_neg h1, if_neg h2, if_pos h3]

/-- The branch-3 reduction of the lower envelope on `[-1, 0)`. -/
theorem atanPtLoQR_of_negband {q : QR} (h0 : -1 ≤ q.toQ) (h1 : q.toQ < 0) :
    atanPtLoQR q = atanNHiQR q := by
  unfold atanPtLoQR
  by_cases h2 : dZero.le q = true
  · exfalso
    have hk := (toQ_le dZero q).mp h2
    rw [toQ_dZero] at hk
    linarith
  · have h4 : (QR.neg dOne).le q = true := by
      rw [toQ_le, toQ_neg, toQ_dOne]
      exact h0
    rw [if_neg (by
      by_cases hh : dOne.le q = true
      · have hk := (toQ_le dOne q).mp hh
        rw [toQ_dOne] at hk
        linarith
      · exact hh), if_neg h2, if_pos h4]

/-- The branch-3 reduction of the upper envelope on `[-1, 0)`. -/
theorem atanPtHiQR_of_negband {q : QR} (h0 : -1 ≤ q.toQ) (h1 : q.toQ < 0) :
    atanPtHiQR q = atanNLoQR q := by
  unfold atanPtHiQR
  by_cases h2 : dZero.le q = true
  · exfalso
    have hk := (toQ_le dZero q).mp h2
    rw [toQ_dZero] at hk
    linarith
  · have h4 : (QR.neg dOne).le q = true := by
      rw [toQ_le, toQ_neg, toQ_dOne]
      exact h0
    rw [if_neg (by
      by_cases hh : dOne.le q = true
      · have hk := (toQ_le dOne q).mp hh
        rw [toQ_dOne] at hk
        linarith
      · exact hh), if_neg h2, if_pos h4]

/-! ## Packed branch-4 endpoint values -/

/-- Packed branch-4 lower endpoint (window polynomial at the rounded-down
reciprocal, shifted by the half-pi upper bracket). -/
def pAtanLoB4 (q : PInt) : PInt := PInt.sub (pAtanLoPoly (pRecipNegLo q)) pHalfPiHiP

/-- Packed branch-4 upper endpoint (upper window polynomial at the
rounded-up reciprocal, shifted by the half-pi lower bracket). -/
def pAtanHiB4 (q : PInt) : PInt := PInt.sub (pAtanHiPoly (pRecipNegHi q)) pHalfPiLoP

/-- The reciprocal identity in `QR` terms:
`(QR.inv (QR.neg q.toQR)).toQ = -1 / q.toQ`. -/
theorem toQ_inv_negQR (q : PInt) :
    (QR.inv (QR.neg q.toQR)).toQ = -1 / q.toQ := by
  rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_inv,
    Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg, PInt.toQR_toQ]
  push_cast
  ring

/-- The branch-4 packed lower endpoint is below the exact pointwise lower
envelope (valid on `q.toQ ≤ -1`). -/
theorem pAtanLoB4_le {q : PInt} (hqm1 : q.toQ < -1) :
    (pAtanLoB4 q).toQ ≤ (atanPtLoQR q.toQR).toQ := by
  unfold pAtanLoB4
  have hn : q.n < 0 := by
    have h1 : (q.n : ℚ) / (pS : ℚ) < -1 := hqm1
    rw [div_lt_iff₀ pS_pos] at h1
    have h2 : ((q.n : ℤ) : ℚ) < 0 := by linarith [pS_pos]
    exact_mod_cast h2
  have hqneg : (q.toQ : ℚ) < 0 := by linarith
  obtain ⟨hr0, hr1⟩ := pRecipNegLo_bounds hn
  have hrecip := toQ_inv_negQR (q := q)
  have hpi := toQ_pHalfPiHiP
  have hpoly := pAtanLoPoly_le (pRecipNegLo q) hr0
  have hqq : (pRecipNegLo q).toQ ≤ (QR.inv (QR.neg q.toQR)).toQ := by
    rw [hrecip]; exact hr1
  have h1r : (QR.inv (QR.neg q.toQR)).toQ ≤ 1 := by
    rw [hrecip, div_le_iff_of_neg hqneg]
    linarith
  have hmono := atanNLoQ'_mono01 hr0 hqq h1r
  rw [atanPtLoQR_of_below (q := q.toQR)
      (show (q.toQR : QR).toQ < -1 from by rw [PInt.toQR_toQ]; exact hqm1),
    toQ_sub, PInt.toQ_sub, toQ_atanNLoQR]
  linarith [hpoly, hmono, hpi]

/-- The branch-4 packed upper endpoint is above the exact pointwise upper
envelope (valid on `q.toQ < -1`). -/
theorem pAtanHiB4_ge {q : PInt} (hqm1 : q.toQ < -1) :
    (atanPtHiQR q.toQR).toQ ≤ (pAtanHiB4 q).toQ := by
  unfold pAtanHiB4
  have hn : q.n < 0 := by
    have h1 : (q.n : ℚ) / (pS : ℚ) < -1 := hqm1
    rw [div_lt_iff₀ pS_pos] at h1
    have h2 : ((q.n : ℤ) : ℚ) < 0 := by linarith [pS_pos]
    exact_mod_cast h2
  have hqn : q.n ≤ -(pS : Int) - 1 := by
    have h1 : (q.n : ℚ) / (pS : ℚ) < -1 := hqm1
    rw [div_lt_iff₀ pS_pos] at h1
    have h2 : ((q.n + (pS : ℤ) : ℤ) : ℚ) < 0 := by
      push_cast
      linarith
    have h3 : q.n + (pS : ℤ) < 0 := by exact_mod_cast h2
    linarith
  have hqneg : (q.toQ : ℚ) < 0 := by linarith
  have hpos : (0 : ℚ) < -1 / q.toQ := by
    rw [div_pos_iff]
    exact Or.inr ⟨by norm_num, hqneg⟩
  obtain ⟨hr0, hr1⟩ := pRecipNegHi_bounds hn hqn
  have hrecip := toQ_inv_negQR (q := q)
  have hqq : (QR.inv (QR.neg q.toQR)).toQ ≤ (pRecipNegHi q).toQ := by
    rw [hrecip]; exact hr0
  have h0' : -1 ≤ (QR.inv (QR.neg q.toQR)).toQ := by
    rw [hrecip]; linarith
  have hmono := atanNHiQ'_mono h0' hqq hr1
  rw [atanPtHiQR_of_below (q := q.toQR)
      (show (q.toQR : QR).toQ < -1 from by rw [PInt.toQR_toQ]; exact hqm1),
    toQ_sub, PInt.toQ_sub, toQ_atanNHiQR]
  have hr0' : (0 : ℚ) ≤ (pRecipNegHi q).toQ := le_trans (le_of_lt hpos) hr0
  have hpoly := pAtanHiPoly_ge (pRecipNegHi q) hr0'
  have hpi := toQ_pHalfPiLoP
  linarith [hmono, hpoly, hpi]

/-! ## The wide-negative value bracket -/

/-- PInt `lo > -1` test as a `toQ` fact. -/
theorem pInt_lt_pNegOne {lo : PInt} (h : PInt.lt pNegOne lo = true) : -1 < lo.toQ := by
  have h1 := (PInt.toQ_lt pNegOne lo).mp h
  rwa [pNegOne_toQ] at h1

/-- PInt `hi < -1` test as a `toQ` fact. -/
theorem pInt_lt_pNegOne' {hi : PInt} (h : PInt.lt hi pNegOne = true) : hi.toQ < -1 := by
  have h1 := (PInt.toQ_lt hi pNegOne).mp h
  rwa [pNegOne_toQ] at h1

/-- PInt `hi < 0` test as a `toQ` fact. -/
theorem pInt_lt_pZero {hi : PInt} (h : PInt.lt hi pZero = true) : hi.toQ < 0 := by
  have h1 := (PInt.toQ_lt hi pZero).mp h
  rwa [pZero_toQ] at h1

/-- PInt `lo ≥ 0` fails, as a `toQ` fact (negation form for `if_neg`). -/
theorem pInt_le_pZero_not {lo : PInt} (h : lo.toQ < 0) :
    ¬ (PInt.le pZero lo = true) := by
  by_cases hh : PInt.le pZero lo = true
  · exfalso
    have h1 := (PInt.toQ_le pZero lo).mp hh
    rw [pZero_toQ] at h1
    linarith
  · exact hh

/-- Packed value bracket for a negative box (upper endpoint below zero).
`lo > -1`: the landed `pAtanValueP` verbatim; `lo ≤ -1`: the branch-4
lower endpoint is spliced in, and the upper endpoint is the branch-4
upper when also `hi < -1`, else the landed branch-C upper (window oddness). -/
def pAtanValuePW (V : PQI) : PQI :=
  if PInt.lt V.lo pNegOne = true then
    (if PInt.lt V.hi pNegOne = true then ⟨pAtanLoB4 V.lo, pAtanHiB4 V.hi⟩
     else ⟨pAtanLoB4 V.lo, (pAtanValueP V).hi⟩)
  else pAtanValueP V

/-- **Containment of the wide-negative value bracket** against the kit's
`atanValueWide` on the same box (no `(-1,1)` restriction; scope `hi < 0`). -/
theorem covers_pAtanValuePW {V : PQI} (hV : wfI V) (hneg : PInt.lt V.hi pZero = true) :
    covers (pAtanValuePW V).toQI (atanValueWide V.toQI) = true := by
  have hhi0 : V.hi.toQ < 0 := pInt_lt_pZero hneg
  have hhi0b : ¬ (PInt.le pZero V.hi = true) := pInt_le_pZero_not hhi0
  by_cases hlt : PInt.lt V.lo pNegOne = true
  · -- `lo < -1`: branch-4 lower endpoint
    have hlo1 : V.lo.toQ < -1 := pInt_lt_pNegOne' hlt
    have hlo0 : ¬ (PInt.le pZero V.lo = true) := pInt_le_pZero_not
      (lt_trans hlo1 (by norm_num))
    have hbranchC : pAtanValueP V
        = ⟨(pAtanHiPoly V.lo.neg).neg, (pAtanLoPoly V.hi.neg).neg⟩ := by
      rw [pAtanValueP, if_neg hlo0, if_neg hhi0b]
    rw [pAtanValuePW, if_pos hlt]
    by_cases hhib : PInt.lt V.hi pNegOne = true
    · -- `hi < -1`: full branch-4 pair
      rw [if_pos hhib, atanValueWide, covers, Bool.and_eq_true]
      refine ⟨?_, ?_⟩ <;> rw [toQ_le]
      · rw [PQI.toQI_lo]
        have hqi : V.toQI.lo = V.lo.toQR := rfl
        rw [hqi]
        exact pAtanLoB4_le hlo1
      · rw [PQI.toQI_hi]
        have hqhi : V.toQI.hi = V.hi.toQR := rfl
        rw [hqhi]
        exact pAtanHiB4_ge (pInt_lt_pNegOne' hhib)
    · -- `-1 ≤ hi < 0`: branch-4 lower + branch-C upper
      rw [if_neg hhib, atanValueWide, covers, Bool.and_eq_true]
      have hge : -1 ≤ V.hi.toQ := by
        by_contra hc
        exact hhib ((PInt.toQ_lt V.hi pNegOne).mpr (by rw [pNegOne_toQ]; linarith))
      rw [hbranchC]
      refine ⟨?_, ?_⟩
      · rw [toQ_le, PQI.toQI_lo]
        have hqi : V.toQI.lo = V.lo.toQR := rfl
        rw [hqi]
        exact pAtanLoB4_le hlo1
      · rw [toQ_le, PQI.toQI_hi, PInt.toQ_neg]
        have hnn : (0 : ℚ) ≤ -(V.hi.toQ) := by linarith
        have hnn' : (0 : ℚ) ≤ (V.hi.neg).toQ := by rw [PInt.toQ_neg]; exact hnn
        have hpoly := pAtanLoPoly_le V.hi.neg hnn'
        have hqhn : (V.hi.neg).toQ = -(V.hi.toQ) := PInt.toQ_neg V.hi
        rw [hqhn] at hpoly
        have hqhi : V.toQI.hi = V.hi.toQR := rfl
        have hEqb : (V.hi.toQR : QR).toQ = V.hi.toQ := PInt.toQR_toQ V.hi
        have hexact : (atanPtHiQR V.toQI.hi).toQ = atanNLoQ' (V.hi.toQ) := by
          rw [hqhi]
          by_cases hEq : (V.hi.toQR : QR).toQ = -1
          · rw [atanPtHiQR_of_boundary hEq, toQ_atanNLoQR, hEqb]
          · rw [atanPtHiQR_of_negband
                (show -1 ≤ (V.hi.toQR : QR).toQ from by rw [hEqb]; exact hge)
                (show (V.hi.toQR : QR).toQ < 0 from by rw [hEqb]; exact hhi0),
              toQ_atanNLoQR, hEqb]
        rw [hexact]
        have hodd : atanNLoQ' (-(V.hi.toQ)) = -atanNLoQ' (V.hi.toQ) := atanNLoQ'_neg _
        have h1 : (pAtanLoPoly V.hi.neg).toQ ≤ -atanNLoQ' (V.hi.toQ) :=
          le_trans hpoly (le_of_eq hodd)
        linarith
  · -- `-1 ≤ lo`: landed branch-C value
    rw [pAtanValuePW, if_neg hlt]
    by_cases hEqlo : V.lo.toQ = -1
    · -- boundary `lo = -1`: branch-C both endpoints
      have hlo0 : ¬ (PInt.le pZero V.lo = true) := pInt_le_pZero_not (by linarith)
      have hbranchC' : pAtanValueP V
          = ⟨(pAtanHiPoly V.lo.neg).neg, (pAtanLoPoly V.hi.neg).neg⟩ := by
        rw [pAtanValueP, if_neg hlo0, if_neg hhi0b]
      rw [hbranchC']
      rw [atanValueWide, covers, Bool.and_eq_true]
      have hge : -1 ≤ V.hi.toQ := by
        have h' : V.lo.toQ ≤ V.hi.toQ := hV
        linarith
      refine ⟨?_, ?_⟩
      · rw [toQ_le, PQI.toQI_lo, PInt.toQ_neg]
        have hn1 : (0 : ℚ) ≤ (V.lo.neg).toQ := by
          rw [PInt.toQ_neg]; linarith
        have hpoly := pAtanHiPoly_ge V.lo.neg hn1
        have hq1 : (V.lo.neg).toQ = 1 := by
          rw [PInt.toQ_neg]; linarith
        rw [hq1] at hpoly
        have hqi : V.toQI.lo = V.lo.toQR := rfl
        have hqlo : (V.lo.toQR : QR).toQ = -1 := by rw [PInt.toQR_toQ]; exact hEqlo
        rw [hqi, atanPtLoQR_of_boundary hqlo, toQ_atanNHiQR, PInt.toQR_toQ, hEqlo,
          atanNHiQ'_neg]
        linarith [hpoly]
      · rw [toQ_le, PQI.toQI_hi, PInt.toQ_neg]
        have hnn : (0 : ℚ) ≤ -(V.hi.toQ) := by linarith
        have hnn' : (0 : ℚ) ≤ (V.hi.neg).toQ := by rw [PInt.toQ_neg]; exact hnn
        have hpoly := pAtanLoPoly_le V.hi.neg hnn'
        have hqhn : (V.hi.neg).toQ = -(V.hi.toQ) := PInt.toQ_neg V.hi
        rw [hqhn] at hpoly
        have hqhi : V.toQI.hi = V.hi.toQR := rfl
        have hEqb : (V.hi.toQR : QR).toQ = V.hi.toQ := PInt.toQR_toQ V.hi
        have hexact : (atanPtHiQR V.toQI.hi).toQ = atanNLoQ' (V.hi.toQ) := by
          rw [hqhi]
          by_cases hEq : (V.hi.toQR : QR).toQ = -1
          · rw [atanPtHiQR_of_boundary hEq, toQ_atanNLoQR, hEqb]
          · rw [atanPtHiQR_of_negband
                (show -1 ≤ (V.hi.toQR : QR).toQ from by rw [hEqb]; exact hge)
                (show (V.hi.toQR : QR).toQ < 0 from by rw [hEqb]; exact hhi0),
              toQ_atanNLoQR, hEqb]
        rw [hexact]
        have hodd : atanNLoQ' (-(V.hi.toQ)) = -atanNLoQ' (V.hi.toQ) := atanNLoQ'_neg _
        have h1 : (pAtanLoPoly V.hi.neg).toQ ≤ -atanNLoQ' (V.hi.toQ) :=
          le_trans hpoly (le_of_eq hodd)
        linarith
    · -- `-1 < lo`: the landed `pAtanValueP` already covers
      have hgt : -1 < V.lo.toQ := by
        have hle : -1 ≤ V.lo.toQ := by
          by_contra hc
          exact hlt ((PInt.toQ_lt V.lo pNegOne).mpr (by rw [pNegOne_toQ]; linarith))
        rcases lt_or_eq_of_le hle with h | h
        · exact h
        · exact absurd h.symm hEqlo
      have hOK : pAtanValOK V = true := by
        rw [pAtanValOK, Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · exact (PInt.toQ_lt pNegOne V.lo).mpr (by rw [pNegOne_toQ]; exact hgt)
        · exact (PInt.toQ_lt V.hi pOne).mpr (by rw [pOne_toQ]; linarith)
      exact covers_pAtanValueP hV hOK

/-- The wide-negative bracket is a valid interval on a valid box
(containment + envelope validity). -/
theorem wfI_pAtanValuePW {V : PQI} (hV : wfI V) (hneg : PInt.lt V.hi pZero = true) :
    wfI (pAtanValuePW V) := by
  have hcov := covers_pAtanValuePW hV hneg
  have h1 : (pAtanValuePW V).toQI.lo.toQ ≤ (atanValueWide V.toQI).lo.toQ :=
    covers_lo_le hcov
  have h2 : (atanValueWide V.toQI).hi.toQ ≤ (pAtanValuePW V).toQI.hi.toQ :=
    covers_hi_le hcov
  have henv := validQI_atanValueWide V.toQI (wfI_toQI hV)
  rw [PQI.toQI_lo] at h1
  rw [PQI.toQI_hi] at h2
  exact le_trans (le_trans h1 henv) h2

#print axioms toQ_pHalfPiLoP
#print axioms toQ_pHalfPiHiP
#print axioms pRecipNegLo_bounds
#print axioms pRecipNegHi_bounds
#print axioms pAtanLoB4_le
#print axioms pAtanHiB4_ge
#print axioms covers_pAtanValuePW
#print axioms wfI_pAtanValuePW

end Packed
end Kepler.Text.TaylorCert
