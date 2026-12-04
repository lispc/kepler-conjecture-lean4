/-
Kepler.Text.TaylorCert.PackedAtanTightNative — lane `ox-bprime-residual-w1`
(2026-12-05).

**A tight packed mirror of the kit's wide `atan` second channel.**

`PackedAtanNative.pAtanNativeJet` uses the constant cap `[-13/20, 13/20]` for
the second channel, because the kit's `atanSecondWide` always lies inside it.
That cap is sound but far too wide on the `c01` leaf: the fused lane measured a
slack deficit of `7.07e-5` (`-6.22e-5` vs the exact kit's `+8.55e-6`), and the
whole deficit was attributed to the constant cap (the kit's `atanWideBQR` is
much smaller than `13/20` on the small-`|t|` nodes).

This module mirrors `atanWideBQR` **in packed arithmetic** and proves it is an
upper bound, using only the two monotonicity facts the lane sketched:

* `R_p = pR Vp` is the packed `max |lo| |hi|` (`atanR` is monotone under
  containment, `atanR_mono`), so `R_e ≤ R_p`;
* `r2_p = pSqMinLo Vp` is a packed lower bound of `atanSqMin` (the near
  endpoint's floored square when the packed box is sign-definite, `0` when it
  straddles — `atanSqMin` is monotone under containment), so `r2_p ≤ r2_e`.

The bound has the kit's own branch on the **packed** `R_p ≤ 1`:

    B_p = if R_p ≤ 1 then min ( 2 R_p / ((1 + R_p²)(1 + r2_p)) ) (13/20)
                      else min ( 1 / (1 + r2_p) ) (13/20)

* if `R_p ≤ 1` then the kit is in its `le` branch (`R_e ≤ R_p`) and its tight
  term is monotone in `(R, r2)` on `[0,1] × [0,∞)`;
* if `R_p > 1` the kit may be in either branch, but in both cases its bound is
  at most `min (1/(1+r2_e), cap) ≤ min (1/(1+r2_p), cap)` (the kit's tight
  term is always below `1/(1+r2)` because `2R ≤ 1+R²`).

`pAtanNativeJetT` is `pAtanNativeJet` with the second channel
`pCapTight Vp = [-B_p, B_p]` (`Vp = pVB wp A`); `coversJet_pAtanNativeJetT` is
the landed dominance proof with `covers_pCapSym_atanSecondWide` replaced by
`covers_pCapTight_atanSecondWide`.  The value and gradient channels are the
landed ones, so the jet still dominates `NLI6.dAtanWide`.

Cost: `pR`/`pSqMinLo` are a few `PInt` comparisons and one `Int` product each;
the quotient is one `Int` multiply and one `Int.ediv` on 96/192-bit numbers.
No rational composition, no `QR` multiplication.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no landed statement or
definition is modified.
-/
import Kepler.Text.TaylorCert.PackedAtanNative
import Kepler.Text.TaylorCert.PackedRuleXWide

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Int
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI roundQI toQ_le toQ_lt toQ_add toQ_sub toQ_neg toQ_mul toQ_min toQ_max
   toQ_dZero toQ_dOne dZero dOne dTwo)
open Kepler.Text.TaylorSecond.NLI6
  (Jet Jet.eL dAtanWide atanR atanValue atanFirst atanFirstRaw atanSqMin
   toQ_atanR toQ_atanSqMin atanWideBQR atanSecondWide atanSecondWideRaw
   toQ_atanWideBQR_of_le toQ_atanWideBQR_of_gt dVB dPB dCap toQ_dCap)
open Kepler.Text.TaylorCert.S1Trace (coversJet covers_refl)

set_option autoImplicit false

/-! ## Grid products and quotients -/

/-- Downward-rounded point product on the `2^-S` grid. -/
def pMulLo (a b : PInt) : PInt := ⟨pFloor (a.n * b.n)⟩

/-- `pMulLo a b ≤ a * b`. -/
theorem toQ_pMulLo (a b : PInt) : (pMulLo a b).toQ ≤ a.toQ * b.toQ := by
  have h1 : ((pFloor (a.n * b.n) : Int) : ℚ) ≤ ((a.n * b.n : Int) : ℚ) / (pS : ℚ) :=
    pFloor_le _
  have h2 : ((pFloor (a.n * b.n) : Int) : ℚ) / (pS : ℚ)
      ≤ (((a.n * b.n : Int) : ℚ) / (pS : ℚ)) / (pS : ℚ) :=
    div_le_div_of_nonneg_right h1 (le_of_lt pS_pos)
  calc (pMulLo a b).toQ = ((pFloor (a.n * b.n) : Int) : ℚ) / (pS : ℚ) := rfl
    _ ≤ (((a.n * b.n : Int) : ℚ) / (pS : ℚ)) / (pS : ℚ) := h2
    _ = a.toQ * b.toQ := by
        simp only [PInt.toQ]
        push_cast
        field_simp

/-- A floored square is nonnegative. -/
theorem pMulLo_self_nonneg (a : PInt) : 0 ≤ (pMulLo a a).toQ := by
  have hm : (0 : Int) ≤ a.n * a.n := mul_self_nonneg a.n
  have hf : (0 : Int) ≤ pFloor (a.n * a.n) := by
    have h := pFloor_mono hm
    have h0 : pFloor (0 : Int) = 0 := by simp only [pFloor]; exact Int.zero_ediv _
    rwa [h0] at h
  simp only [pMulLo, PInt.toQ]
  exact div_nonneg (by exact_mod_cast hf) (le_of_lt pS_pos)

/-- From a nonnegative value to a nonnegative numerator. -/
theorem pInt_n_nonneg {x : PInt} (h : 0 ≤ x.toQ) : 0 ≤ x.n := by
  rw [PInt.toQ] at h
  by_contra hc
  push Not at hc
  exact (not_lt_of_ge h) (div_neg_of_neg_of_pos (by exact_mod_cast hc) pS_pos)

/-- Upward-rounded quotient `a / b` on the `2^-S` grid (`b > 0`).
`ceil(a·2^S / b)` over `Int`; one multiply and one `Int.ediv`. -/
def pQuotUp (a b : PInt) : PInt := ⟨-Int.ediv (-(a.n * (pS : Int))) b.n⟩

/-- `a / b ≤ pQuotUp a b` for `b > 0`. -/
theorem le_toQ_pQuotUp {a b : PInt} (hb : 0 < b.n) :
    a.toQ / b.toQ ≤ (pQuotUp a b).toQ := by
  have hbq : (0 : ℚ) < (b.n : ℚ) := by exact_mod_cast hb
  have h1 : (Int.ediv (-(a.n * (pS : Int))) b.n) * b.n ≤ -(a.n * (pS : Int)) :=
    Int.ediv_mul_le _ (ne_of_gt hb)
  have h2 : (a.n * (pS : Int) : Int) ≤
      -(Int.ediv (-(a.n * (pS : Int))) b.n) * b.n := by linarith
  have h2q : (a.n : ℚ) * (pS : ℚ) ≤ ((pQuotUp a b).n : ℚ) * (b.n : ℚ) := by
    have hcast : ((a.n * (pS : Int) : Int) : ℚ) ≤
        ((-(Int.ediv (-(a.n * (pS : Int))) b.n) * b.n : Int) : ℚ) := by
      exact_mod_cast h2
    push_cast at hcast ⊢
    exact hcast
  have hae : a.toQ / b.toQ = (a.n : ℚ) / (b.n : ℚ) := by
    simp only [PInt.toQ]
    field_simp [ne_of_gt hbq, ne_of_gt pS_pos]
  rw [hae, PInt.toQ, div_le_div_iff₀ hbq pS_pos]
  exact h2q

/-! ## Packed `atanR` / `atanSqMin` -/

/-- Packed `max |lo| |hi|` (exact on the grid, no rounding). -/
def pR (V : PQI) : PInt := (V.lo.max V.lo.neg).max (V.hi.max V.hi.neg)

/-- `pR` in `toQ` form. -/
theorem toQ_pR (V : PQI) :
    (pR V).toQ = max (max V.lo.toQ (-V.lo.toQ)) (max V.hi.toQ (-V.hi.toQ)) := by
  simp only [pR, PInt.toQ_max, PInt.toQ_neg]

/-- `pR` dominates `atanR` of any covered interval. -/
theorem le_pR {Vp : PQI} {V : QI} (h : covers Vp.toQI V = true)
    (hV : V.lo.toQ ≤ V.hi.toQ) :
    (atanR V).toQ ≤ (pR Vp).toQ := by
  have h1 : (atanR V).toQ ≤ (atanR Vp.toQI).toQ := atanR_mono h hV
  have h2 : (atanR Vp.toQI).toQ
      = max (max Vp.lo.toQ (-Vp.lo.toQ)) (max Vp.hi.toQ (-Vp.hi.toQ)) := by
    rw [toQ_atanR]
    simp only [PQI.toQI_lo, PQI.toQI_hi]
  rw [h2] at h1
  rwa [toQ_pR]

/-- Packed lower bound of `atanSqMin`: `0` when the packed box straddles `0`
(always sound, `atanSqMin ≥ 0`), otherwise the floored square of the packed
endpoint nearest `0`. -/
def pSqMinLo (V : PQI) : PInt :=
  if V.lo.le pZero && pZero.le V.hi then pZero
  else if pZero.le V.lo then pMulLo V.lo V.lo
  else pMulLo V.hi V.hi

theorem pSqMinLo_nonneg (V : PQI) : 0 ≤ (pSqMinLo V).toQ := by
  unfold pSqMinLo
  by_cases hst : (V.lo.le pZero && pZero.le V.hi) = true
  · rw [if_pos hst]; rw [pZero_toQ]
  · rw [if_neg hst]
    by_cases hlo : pZero.le V.lo = true
    · rw [if_pos hlo]; exact pMulLo_self_nonneg V.lo
    · rw [if_neg hlo]; exact pMulLo_self_nonneg V.hi

/-- `pSqMinLo` is below `atanSqMin` of the packed image. -/
theorem le_pSqMinLo_self {V : PQI} (hV : wfI V) :
    (pSqMinLo V).toQ ≤ (atanSqMin V.toQI).toQ := by
  have hVq : V.lo.toQ ≤ V.hi.toQ := hV
  unfold pSqMinLo
  by_cases hst : (V.lo.le pZero && pZero.le V.hi) = true
  · rw [if_pos hst, pZero_toQ]
    exact atanSqMin_nonneg V.toQI
  · rw [if_neg hst]
    by_cases hlo : pZero.le V.lo = true
    · -- packed `0 ≤ lo`: exact box is nonnegative
      rw [if_pos hlo]
      have hlo0 : 0 ≤ V.lo.toQ := by
        have h := (PInt.toQ_le pZero V.lo).mp hlo
        rwa [pZero_toQ] at h
      by_cases hzero : V.lo.toQ = 0
      · -- `lo = 0`: both sides are `0`
        have hp : pMulLo V.lo V.lo = pZero := by
          have hle : V.lo = pZero := PInt.toQ_inj (by rw [hzero, pZero_toQ])
          rw [hle]
          decide
        rw [hp, pZero_toQ]
        exact atanSqMin_nonneg V.toQI
      · have hlt : 0 < V.lo.toQ := lt_of_le_of_ne hlo0 (Ne.symm hzero)
        have hstE : ¬ ((V.toQI).lo.toQ ≤ 0 ∧ 0 ≤ (V.toQI).hi.toQ) := by
          intro hc
          rw [PQI.toQI_lo] at hc
          linarith [hc.1]
        rw [toQ_atanSqMin, if_neg hstE, PQI.toQI_lo, PQI.toQI_hi]
        have hsq : V.lo.toQ * V.lo.toQ ≤ V.hi.toQ * V.hi.toQ := by nlinarith
        rw [min_eq_left hsq]
        exact toQ_pMulLo V.lo V.lo
    · -- packed `hi < 0`: exact box is nonpositive
      rw [if_neg hlo]
      have hlo_lt : V.lo.toQ < 0 := by
        by_contra hc
        push Not at hc
        exact hlo ((PInt.toQ_le pZero V.lo).mpr (by rw [pZero_toQ]; exact hc))
      have hlole : V.lo.le pZero = true :=
        (PInt.toQ_le V.lo pZero).mpr (by rw [pZero_toQ]; linarith)
      have hq : ¬ (pZero.le V.hi = true) := by
        intro hh
        exact hst (by rw [Bool.and_eq_true]; exact ⟨hlole, hh⟩)
      have hhi0 : V.hi.toQ < 0 := by
        by_contra hc
        push Not at hc
        exact hq ((PInt.toQ_le pZero V.hi).mpr (by rw [pZero_toQ]; exact hc))
      have hstE : ¬ ((V.toQI).lo.toQ ≤ 0 ∧ 0 ≤ (V.toQI).hi.toQ) := by
        intro hc
        rw [PQI.toQI_hi] at hc
        linarith [hc.2]
      rw [toQ_atanSqMin, if_neg hstE, PQI.toQI_lo, PQI.toQI_hi]
      have hsq : V.hi.toQ * V.hi.toQ ≤ V.lo.toQ * V.lo.toQ := by nlinarith
      rw [min_eq_right hsq]
      exact toQ_pMulLo V.hi V.hi

/-- `pSqMinLo` is below the kit's `atanSqMin` on any covered interval. -/
theorem le_pSqMinLo {Vp : PQI} {V : QI} (h : covers Vp.toQI V = true)
    (hVp : wfI Vp) (hV : V.lo.toQ ≤ V.hi.toQ) :
    (pSqMinLo Vp).toQ ≤ (atanSqMin V).toQ :=
  le_trans (le_pSqMinLo_self hVp) (atanSqMin_mono h (wfI_toQI hVp) hV)

/-! ## The branchy packed wide bound -/

/-- **Packed mirror of `atanWideBQR`**: the same branch on the packed
`R_p ≤ 1`, `min(tight, cap)` in the `le` branch, `min(inv, cap)` in the `gt`
branch, both upward rounded on the grid. -/
def pWideB (R r2 : PInt) : PInt :=
  if R.le pOne then
    PInt.min (pQuotUp (R.add R) (pMulLo (pOne.add (pMulLo R R)) (pOne.add r2))) pCap2
  else
    PInt.min (pQuotUp pOne (pOne.add r2)) pCap2

/-- Denominator of the tight term: a positive numerator for
`(1+R²)(1+r2)` on the grid. -/
theorem pWideB_den_pos {R r2 : PInt} (hR0 : 0 ≤ R.toQ) (hr20 : 0 ≤ r2.toQ) :
    0 < (pMulLo (pOne.add (pMulLo R R)) (pOne.add r2)).n := by
  have hRn : 0 ≤ R.n := pInt_n_nonneg hR0
  have hr2n : 0 ≤ r2.n := pInt_n_nonneg hr20
  have hsq : 0 ≤ (pMulLo R R).n := by
    have hm : (0 : Int) ≤ R.n * R.n := mul_self_nonneg R.n
    have h := pFloor_mono hm
    have h0 : pFloor (0 : Int) = 0 := by simp only [pFloor]; exact Int.zero_ediv _
    rw [h0] at h
    exact h
  have ha : (pS : Int) ≤ (pOne.add (pMulLo R R)).n := by
    simp only [PInt.add, pOne]
    omega
  have hb : (pS : Int) ≤ (pOne.add r2).n := by
    simp only [PInt.add, pOne]
    omega
  have hmul : (pS : Int) * (pS : Int) ≤
      (pOne.add (pMulLo R R)).n * (pOne.add r2).n :=
    Int.mul_le_mul ha hb (by norm_num [pS]) (le_trans (by norm_num [pS]) ha)
  have hfloor : (pS : Int) ≤ pFloor ((pOne.add (pMulLo R R)).n * (pOne.add r2).n) := by
    have h := pFloor_mono hmul
    have hpp : pFloor ((pS : Int) * (pS : Int)) = (pS : Int) := by
      norm_num [pFloor, pS]
    rwa [hpp] at h
  exact lt_of_lt_of_le (by exact_mod_cast pS_pos) hfloor

/-- The tight term dominates `2R/((1+R²)(1+r2))`. -/
theorem le_pWideB_tight {R r2 : PInt} (hR0 : 0 ≤ R.toQ) (hr20 : 0 ≤ r2.toQ) :
    2 * R.toQ / ((1 + R.toQ * R.toQ) * (1 + r2.toQ))
      ≤ (pQuotUp (R.add R) (pMulLo (pOne.add (pMulLo R R)) (pOne.add r2))).toQ := by
  have hdenpos := pWideB_den_pos hR0 hr20
  have hquot := le_toQ_pQuotUp (a := R.add R)
    (b := pMulLo (pOne.add (pMulLo R R)) (pOne.add r2)) hdenpos
  have hnum : (R.add R).toQ = 2 * R.toQ := by rw [PInt.toQ_add]; ring
  have hsq0 : 0 ≤ (pMulLo R R).toQ := pMulLo_self_nonneg R
  have hsqle : (pMulLo R R).toQ ≤ R.toQ * R.toQ := toQ_pMulLo R R
  have hA0 : 0 ≤ (pOne.add (pMulLo R R)).toQ := by
    rw [PInt.toQ_add, pOne_toQ]; linarith
  have hA : (pOne.add (pMulLo R R)).toQ ≤ 1 + R.toQ * R.toQ := by
    rw [PInt.toQ_add, pOne_toQ]; linarith [hsqle]
  have hB : (pOne.add r2).toQ = 1 + r2.toQ := by
    rw [PInt.toQ_add, pOne_toQ]
  have hB0 : 0 ≤ 1 + r2.toQ := by linarith
  have hden : (pMulLo (pOne.add (pMulLo R R)) (pOne.add r2)).toQ
      ≤ (1 + R.toQ * R.toQ) * (1 + r2.toQ) := by
    refine le_trans (toQ_pMulLo _ _) ?_
    rw [hB]
    exact mul_le_mul hA (le_refl _) hB0 (le_trans hA0 hA)
  have hden1a : (0 : ℚ) < 1 + R.toQ * R.toQ := by nlinarith [sq_nonneg R.toQ]
  have hden1b : (0 : ℚ) < 1 + r2.toQ := by linarith
  have hden1 : (0 : ℚ) < (1 + R.toQ * R.toQ) * (1 + r2.toQ) :=
    mul_pos hden1a hden1b
  have hdenpos' : 0 < (pMulLo (pOne.add (pMulLo R R)) (pOne.add r2)).toQ := by
    rw [PInt.toQ]
    exact div_pos (by exact_mod_cast hdenpos) pS_pos
  have hnum0 : 0 ≤ 2 * R.toQ := by linarith
  have hmain : 2 * R.toQ / ((1 + R.toQ * R.toQ) * (1 + r2.toQ))
      ≤ 2 * R.toQ / (pMulLo (pOne.add (pMulLo R R)) (pOne.add r2)).toQ := by
    refine (div_le_div_iff₀ hden1 hdenpos').mpr ?_
    exact mul_le_mul_of_nonneg_left hden hnum0
  calc 2 * R.toQ / ((1 + R.toQ * R.toQ) * (1 + r2.toQ))
      ≤ 2 * R.toQ / (pMulLo (pOne.add (pMulLo R R)) (pOne.add r2)).toQ := hmain
    _ = (R.add R).toQ / (pMulLo (pOne.add (pMulLo R R)) (pOne.add r2)).toQ := by
        rw [hnum]
    _ ≤ (pQuotUp (R.add R) (pMulLo (pOne.add (pMulLo R R)) (pOne.add r2))).toQ := hquot

/-- The inv term dominates `1/(1+r2)`. -/
theorem le_pWideB_inv {r2 : PInt} (hr20 : 0 ≤ r2.toQ) :
    (1 + r2.toQ)⁻¹ ≤ (pQuotUp pOne (pOne.add r2)).toQ := by
  have hr2n : 0 ≤ r2.n := pInt_n_nonneg hr20
  have hpS : (0 : Int) < (pS : Int) := by exact_mod_cast pS_pos
  have hb : 0 < (pOne.add r2).n := by
    simp only [PInt.add, pOne]
    omega
  have h := le_toQ_pQuotUp (a := pOne) (b := pOne.add r2) hb
  rw [show pOne.toQ = 1 from pOne_toQ,
    show (pOne.add r2).toQ = 1 + r2.toQ from by rw [PInt.toQ_add, pOne_toQ],
    one_div] at h
  exact h

/-- `atanWideBQR` is below the constant cap. -/
theorem atanWideBQR_le_cap (V : QI) : (atanWideBQR V).toQ ≤ dCap.toQ := by
  unfold atanWideBQR
  split <;> (rw [toQ_min]; exact min_le_right _ _)

/-- `13/20` on the grid. -/
theorem thirteen_le_pCap2 : (13 / 20 : ℚ) ≤ (pCap2).toQ := by
  have h := dCap_le_pCap2
  rwa [toQ_dCap] at h

/-! ## `ℚ`-level monotonicity of the tight bound -/

/-- `x ↦ 2x/(1+x²)` is monotone on `[0,1]`. -/
theorem two_mul_div_sq_mono {x y : ℚ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    2 * x / (1 + x * x) ≤ 2 * y / (1 + y * y) := by
  have hx1 : x ≤ 1 := le_trans hxy hy1
  have hd1 : (0 : ℚ) < 1 + x * x := by nlinarith [sq_nonneg x]
  have hd2 : (0 : ℚ) < 1 + y * y := by nlinarith [sq_nonneg y]
  rw [div_le_div_iff₀ hd1 hd2]
  have hkey : (x - y) * (1 - x * y) ≤ 0 := by
    have h1 : x - y ≤ 0 := by linarith
    have h2 : 0 ≤ 1 - x * y := by nlinarith [mul_nonneg hx0 (le_trans hx0 hxy)]
    exact mul_nonpos_of_nonpos_of_nonneg h1 h2
  nlinarith [hkey]

/-- `2x/(1+x²) ≤ 1` for `x ≥ 0`. -/
theorem two_mul_div_sq_le_one {x : ℚ} (hx0 : 0 ≤ x) : 2 * x / (1 + x * x) ≤ 1 := by
  have hd : (0 : ℚ) < 1 + x * x := by nlinarith [sq_nonneg x]
  rw [div_le_one hd]
  nlinarith [sq_nonneg (1 - x)]

/-- `(1+r2x)⁻¹ ≤ (1+r2y)⁻¹` for `0 ≤ r2y ≤ r2x`. -/
theorem inv_one_add_mono {r2x r2y : ℚ} (hr : r2y ≤ r2x) (h0 : 0 ≤ r2y) :
    (1 + r2x)⁻¹ ≤ (1 + r2y)⁻¹ := by
  have h := one_div_le_one_div_of_le (a := 1 + r2y) (b := 1 + r2x)
    (by linarith) (by linarith)
  simpa only [one_div] using h

/-- The kit's tight term is below `1/(1+r2)`. -/
theorem tight_le_inv {Re r2e : ℚ} (hRe0 : 0 ≤ Re) (hr2e0 : 0 ≤ r2e) :
    2 * Re / ((1 + Re * Re) * (1 + r2e)) ≤ (1 + r2e)⁻¹ := by
  have e : 2 * Re / ((1 + Re * Re) * (1 + r2e))
      = (2 * Re / (1 + Re * Re)) * (1 + r2e)⁻¹ := by
    rw [← div_div, div_eq_mul_inv]
  have hinv : 0 ≤ (1 + r2e)⁻¹ := inv_nonneg.mpr (by linarith)
  rw [e]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (two_mul_div_sq_le_one hRe0) hinv

/-- The two-argument tight bound is monotone in `R` (on `[0,1]`) and antitone
in `r2`. -/
theorem tight_mono {x y r2x r2y : ℚ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1)
    (hr : r2y ≤ r2x) (hr2y0 : 0 ≤ r2y) :
    2 * x / ((1 + x * x) * (1 + r2x))
      ≤ 2 * y / ((1 + y * y) * (1 + r2y)) := by
  have hA := two_mul_div_sq_mono hx0 hxy hy1
  have hc0 : 0 ≤ (1 + r2x)⁻¹ := inv_nonneg.mpr (by linarith)
  have hb0 : 0 ≤ 2 * y / (1 + y * y) :=
    div_nonneg (by linarith) (by nlinarith [sq_nonneg y])
  have hle : (1 + r2x)⁻¹ ≤ (1 + r2y)⁻¹ := inv_one_add_mono hr hr2y0
  have e1 : 2 * x / ((1 + x * x) * (1 + r2x))
      = (2 * x / (1 + x * x)) * (1 + r2x)⁻¹ := by
    rw [← div_div, div_eq_mul_inv]
  have e2 : 2 * y / ((1 + y * y) * (1 + r2y))
      = (2 * y / (1 + y * y)) * (1 + r2y)⁻¹ := by
    rw [← div_div, div_eq_mul_inv]
  rw [e1, e2]
  exact mul_le_mul hA hle hc0 hb0

/-! ## The domination of `atanWideBQR` -/

/-- **The packed wide bound dominates the kit's `atanWideBQR`.** -/
theorem le_pWideB {Vp : PQI} {V : QI} (h : covers Vp.toQI V = true)
    (hVp : wfI Vp) (hV : V.lo.toQ ≤ V.hi.toQ) :
    (atanWideBQR V).toQ ≤ (pWideB (pR Vp) (pSqMinLo Vp)).toQ := by
  have hReRp : (atanR V).toQ ≤ (pR Vp).toQ := le_pR h hV
  have hr2 : (pSqMinLo Vp).toQ ≤ (atanSqMin V).toQ := le_pSqMinLo h hVp hV
  have hRe0 : 0 ≤ (atanR V).toQ := atanR_nonneg V
  have hr2e0 : 0 ≤ (atanSqMin V).toQ := atanSqMin_nonneg V
  have hr2p0 : 0 ≤ (pSqMinLo Vp).toQ := pSqMinLo_nonneg Vp
  have hRp0 : 0 ≤ (pR Vp).toQ := le_trans hRe0 hReRp
  have hkit_le : ((atanR V).toQ ≤ 1) → (atanR V).le dOne = true := fun hle =>
    (toQ_le (atanR V) dOne).mpr (by rw [toQ_dOne]; exact hle)
  have hkit_gt : ¬ ((atanR V).toQ ≤ 1) → (atanR V).le dOne = false := by
    intro hle
    cases hb : (atanR V).le dOne with
    | false => rfl
    | true =>
      have hle' : (atanR V).toQ ≤ 1 := by
        have h := (toQ_le (atanR V) dOne).mp hb
        rwa [toQ_dOne] at h
      exact absurd hle' hle
  have hcap : (atanWideBQR V).toQ ≤ (pCap2).toQ :=
    le_trans (atanWideBQR_le_cap V) dCap_le_pCap2
  by_cases hRp : (pR Vp).toQ ≤ 1
  · -- packed `le` regime: the kit is in its `le` branch
    have hRe1 : (atanR V).toQ ≤ 1 := le_trans hReRp hRp
    have hbool : (pR Vp).le pOne = true :=
      (PInt.toQ_le (pR Vp) pOne).mpr (by rw [pOne_toQ]; exact hRp)
    unfold pWideB
    rw [if_pos hbool, PInt.toQ_min]
    rw [toQ_atanWideBQR_of_le (hkit_le hRe1)]
    refine le_min ?_ ?_
    · refine le_trans (min_le_left _ _) ?_
      exact le_trans (tight_mono hRe0 hReRp hRp hr2 hr2p0) (le_pWideB_tight hRp0 hr2p0)
    · exact le_trans (min_le_right _ _) thirteen_le_pCap2
  · -- packed `gt` regime: both kit branches are below the inv term
    have hnot : ¬ ((pR Vp).le pOne = true) := by
      intro hh
      have hh' : (pR Vp).toQ ≤ 1 := by
        have h := (PInt.toQ_le (pR Vp) pOne).mp hh
        rwa [pOne_toQ] at h
      exact hRp hh'
    unfold pWideB
    rw [if_neg hnot, PInt.toQ_min]
    refine le_min ?_ ?_
    · by_cases hRe1 : (atanR V).toQ ≤ 1
      · rw [toQ_atanWideBQR_of_le (hkit_le hRe1)]
        refine le_trans (min_le_left _ _) ?_
        exact le_trans (le_trans (tight_le_inv hRe0 hr2e0)
          (inv_one_add_mono hr2 hr2p0)) (le_pWideB_inv hr2p0)
      · rw [toQ_atanWideBQR_of_gt (hkit_gt hRe1)]
        refine le_trans (min_le_left _ _) ?_
        exact le_trans (inv_one_add_mono hr2 hr2p0) (le_pWideB_inv hr2p0)
    · exact le_trans (atanWideBQR_le_cap V) dCap_le_pCap2

/-! ## The tight second-channel bracket and the jet -/

/-- The tight packed symmetric second-channel bracket `[-B, B]`. -/
def pCapTight (V : PQI) : PQI :=
  let B := pWideB (pR V) (pSqMinLo V)
  ⟨B.neg, B⟩

/-- **The tight bracket contains the kit's wide second channel.** -/
theorem covers_pCapTight_atanSecondWide {Vp : PQI} {V : QI}
    (h : covers Vp.toQI V = true) (hVp : wfI Vp) (hV : V.lo.toQ ≤ V.hi.toQ) :
    covers (pCapTight Vp).toQI (atanSecondWide V) = true := by
  have hB := le_pWideB h hVp hV
  apply covers_roundQI_p
  rw [covers, Bool.and_eq_true]
  constructor
  · rw [toQ_le]
    show (pCapTight Vp).toQI.lo.toQ ≤ (atanSecondWideRaw V).lo.toQ
    rw [PQI.toQI_lo]
    show (pWideB (pR Vp) (pSqMinLo Vp)).neg.toQ ≤ (atanSecondWideRaw V).lo.toQ
    rw [show (atanSecondWideRaw V).lo = (atanWideBQR V).neg from rfl, toQ_neg,
      PInt.toQ_neg]
    linarith
  · rw [toQ_le]
    show (atanSecondWideRaw V).hi.toQ ≤ (pCapTight Vp).toQI.hi.toQ
    rw [PQI.toQI_hi]
    show (atanSecondWideRaw V).hi.toQ ≤ (pWideB (pR Vp) (pSqMinLo Vp)).toQ
    rw [show (atanSecondWideRaw V).hi = atanWideBQR V from rfl]
    exact hB

/-- **The packed native `atan` jet with the tight second channel**: the landed
value/gradient channels, the tight second bracket. -/
def pAtanNativeJetT {n : Nat} (w : Fin n → PInt) (A : PJet n) : PJet n :=
  let VB := pVB w A
  let PA : Fin n → PQI := fun i => pPB w A i
  let UFv : PQI := packQI (atanFirstRaw A.v.toQI)
  let UFb : PQI := packQI (atanFirstRaw VB.toQI)
  let CT : PQI := pCapTight VB
  { v := pAtanValueP A.v
    g := fun i => UFv.mul (A.g i)
    e := fun i j => (((CT.mul (PA j)).mul (PA i)).add (UFb.mul (A.e i j))) }

set_option maxHeartbeats 2000000 in
/-- **The tight native `atan` jet dominates the kit's wide `atan` step.** -/
theorem coversJet_pAtanNativeJetT {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt)
    (A : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ) (hA : wfP A)
    (hOK : pAtanValOK A.v = true) :
    coversJet (pAtanNativeJetT wp A).toJet (NLI6.dAtanWide w A.toJet) = true := by
  have hAval : wfJet A.toJet := wfJet_toJet A hA
  have hVBcov : covers (pVB wp A).toQI (NLI6.dVB w A.toJet) = true :=
    covers_pVB_dom w wp A hW hw hA
  have hVBval : (NLI6.dVB w A.toJet).lo.toQ ≤ (NLI6.dVB w A.toJet).hi.toQ :=
    dVB_valid w A.toJet hw hAval
  have hVBp : wfI (pVB wp A) := wfI_of_toQI (wfI_of_covers hVBcov hVBval)
  unfold coversJet PJet.toJet pAtanNativeJetT NLI6.dAtanWide
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact covers_roundQI_p (covers_pAtanValueP hA.1 hOK)
  · exact List.all_eq_true.mpr fun i _ =>
      covers_roundQI_p (PQI.covers_mul
        (covers_atanFirst (covers_refl _) hA.1
          (wfI_toQI hA.1)) (covers_refl _)
        (validQI_atanFirst _) (wfI_toQI (hA.2.1 i)))
  · exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]
        have h1 : covers (((pCapTight (pVB wp A)).mul (pPB wp A j)).mul (pPB wp A i)).toQI
            ((((atanSecondWide (NLI6.dVB w A.toJet)).mul (NLI6.dPB w A.toJet j)).mul
              (NLI6.dPB w A.toJet i))) = true :=
          PQI.covers_mul
            (PQI.covers_mul
              (covers_pCapTight_atanSecondWide hVBcov hVBp hVBval)
              (covers_pPB_dom w wp A hW hw hA j)
              (validQI_atanSecondWide _) (dPB_valid w A.toJet hw hAval j))
            (covers_pPB_dom w wp A hW hw hA i)
            (validQI_mul _ _) (dPB_valid w A.toJet hw hAval i)
        have h2 : covers (((packQI (atanFirstRaw (pVB wp A).toQI)).mul (A.e i j))).toQI
            ((atanFirst (NLI6.dVB w A.toJet)).mul (A.toJet.e i j)) = true :=
          PQI.covers_mul (covers_atanFirst hVBcov hVBp hVBval) (covers_refl _)
            (validQI_atanFirst _) (wfI_toQI (hA.2.2 i j))
        exact covers_roundQI_p (PQI.covers_add h1 h2)
      · rw [if_neg hij]

/-- **Output validity of the tight native `atan` jet** (symbolic, no runtime
`pjWfB`): the value channel contains `atanValueWide` (valid on any nonempty
box), the gradient/Hessian channels are `mul`/`add` of intervals. -/
theorem wfP_pAtanNativeJetT {n : Nat} (w : Fin n → PInt) (A : PJet n)
    (hA : wfP A) (hOK : pAtanValOK A.v = true) :
    wfP (pAtanNativeJetT w A) := by
  have hV : wfI (pAtanValueP A.v) :=
    wfI_of_toQI (wfI_of_covers (covers_pAtanValueP hA.1 hOK)
      (validQI_atanValueWide A.v.toQI (wfI_toQI hA.1)))
  exact ⟨hV, fun i => wfI_mul _ _, fun i j => wfI_add (wfI_mul _ _) (wfI_mul _ _)⟩

#print axioms toQ_pMulLo
#print axioms le_toQ_pQuotUp
#print axioms le_pR
#print axioms le_pSqMinLo
#print axioms le_pWideB_tight
#print axioms le_pWideB
#print axioms covers_pCapTight_atanSecondWide
#print axioms coversJet_pAtanNativeJetT
#print axioms wfP_pAtanNativeJetT

end Packed
end Kepler.Text.TaylorCert
