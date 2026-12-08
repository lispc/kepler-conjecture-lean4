/-
Kepler.Text.TaylorCert.PackedAtanValueX — lane `t11-prulex-k2-chain-w1`
(2026-12-07).  **The endpoint-wise wide `atan` value channel** (port
PORT-B11-general) and the **tag-12 tight value channel** (port PORT-T12).

`pAtanLoPt` / `pAtanHiPt` mirror the kit's pointwise envelopes
`atanPtLoQR` / `atanPtHiQR` branch-for-branch on the packed endpoint: the
`|q| ≥ 1` reciprocal branches use the new rounded positive reciprocals
`pRecipPosLo` / `pRecipPosHi` and the half-pi brackets of
`PackedAtanValueW`; the `|q| ≤ 1` branches are the landed window
polynomials; the branch tests are the SAME `QR` comparisons on `q.toQR`,
so the packed and exact envelopes select the same branch by construction.
`pAtanValuePX V = ⟨pAtanLoPt V.lo, pAtanHiPt V.hi⟩` therefore contains
`atanValueWide V.toQI` on EVERY valid box — no `(-1,1)` guard and both
signs (the old lane's `pAtanValuePW` was negative-only, and the corpus
contains positive-wide tag-11 sites; see PROGRESS checkpoint 0).

The tag-12 layer mirrors `atanValueT` in the same endpoint-wise way.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no landed
statement or definition is modified.
-/
import Kepler.Text.TaylorCert.PackedAtanValueW

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI roundQI toQ_le toQ_lt toQ_neg toQ_add toQ_sub toQ_mul toQ_inv
   toQ_dOne toQ_dZero dZero dOne)
open Kepler.Text.TaylorSecond.NLI6

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## Basic helpers -/

theorem pNeg_neg (a : PInt) : a.neg.neg = a := by
  cases a with
  | mk n => simp [PInt.neg]

theorem pS_pos_nat : (0 : ℕ) < pS := by
  norm_num [pS]

theorem pS_pos_int : (0 : ℤ) < (pS : ℤ) := by exact_mod_cast pS_pos_nat

/-! ## Rounded positive reciprocals -/

/-- Rounded-down dyadic approximation of `1/q` (for `q.n > 0`). -/
def pRecipPosLo (q : PInt) : PInt := ⟨(pS * pS / q.n.natAbs : ℕ)⟩

/-- Rounded-up dyadic approximation of `1/q` (for `q.n > 0`). -/
def pRecipPosHi (q : PInt) : PInt :=
  ⟨((pS * pS + q.n.natAbs - 1) / q.n.natAbs : ℕ)⟩

theorem pRecipPosLo_bounds {q : PInt} (hn : 0 < q.n) :
    (0 : ℚ) ≤ (pRecipPosLo q).toQ ∧ (pRecipPosLo q).toQ ≤ 1 / q.toQ := by
  have hmn0 : (0 : ℕ) < q.n.natAbs := Int.natAbs_pos.mpr (by omega)
  have hp : (0 : ℚ) < (pS : ℚ) := pS_pos
  have hcast : ((q.n.natAbs : ℕ) : Int) = q.n := Int.natAbs_of_nonneg (le_of_lt hn)
  have hQ : q.toQ = (((q.n.natAbs : ℕ) : Int) : ℚ) / ((pS : ℕ) : ℚ) := by
    show ((q.n : Int) : ℚ) / ((pS : ℕ) : ℚ)
      = (((q.n.natAbs : ℕ) : Int) : ℚ) / ((pS : ℕ) : ℚ)
    rw [hcast]
  have hK0 : (0 : ℚ) ≤ (pRecipPosLo q).toQ := by
    rw [pRecipPosLo, PInt.toQ]
    exact div_nonneg (by positivity) (le_of_lt hp)
  have hle : (pRecipPosLo q).toQ ≤ 1 / q.toQ := by
    have hq2 : q.toQ = ((((q.n.natAbs : ℕ) : ℚ) / ((pS : ℕ) : ℚ))) := by
      rw [hQ, Int.cast_natCast]
    have hflat : 1 / q.toQ = ((pS : ℕ) : ℚ) / (((q.n.natAbs : ℕ) : ℚ)) := by
      rw [hq2, one_div_div]
    have hnq : (0 : ℚ) < (((q.n.natAbs : ℕ)) : ℚ) := by exact_mod_cast hmn0
    have hkey : ((pS * pS / q.n.natAbs) * q.n.natAbs : ℕ) ≤ pS * pS :=
      Nat.div_mul_le_self _ _
    have htoQ : (pRecipPosLo q).toQ
        = (((((pS * pS / q.n.natAbs : ℕ)) : Int) : ℚ)) / ((pS : ℕ) : ℚ) := rfl
    rw [hflat, htoQ]
    rw [le_div_iff₀ hnq, div_mul_eq_mul_div, div_le_iff₀ hp]
    have hL : (((pS * pS : ℕ)) : ℚ) = (pS : ℚ) * (pS : ℚ) := by push_cast; ring
    have hR : ((((pS * pS / q.n.natAbs) * q.n.natAbs : ℕ)) : ℚ)
        = (((((pS * pS / q.n.natAbs : ℕ)) : Int) : ℚ)) * (((q.n.natAbs : ℕ) : ℚ)) := by
      rw [Int.cast_natCast]
      push_cast
      ring
    rw [← hR, ← hL]
    exact_mod_cast hkey
  exact ⟨hK0, hle⟩

theorem pRecipPosHi_bounds {q : PInt} (hn : 0 < q.n) (hqn : (pS : Int) ≤ q.n) :
    1 / q.toQ ≤ (pRecipPosHi q).toQ ∧ (pRecipPosHi q).toQ ≤ 1 := by
  have hmn0 : (0 : ℕ) < q.n.natAbs := Int.natAbs_pos.mpr (by omega)
  have hmn1 : (pS : ℕ) ≤ q.n.natAbs := by
    have hcast : ((q.n.natAbs : ℕ) : Int) = q.n := Int.natAbs_of_nonneg (le_of_lt hn)
    have h2 : ((pS : ℕ) : Int) ≤ (((q.n.natAbs : ℕ)) : Int) := by rw [hcast]; exact hqn
    exact_mod_cast h2
  have hp : (0 : ℚ) < (pS : ℚ) := pS_pos
  have hp0 : (pS : ℚ) ≠ 0 := ne_of_gt hp
  have hmn0q : ((q.n.natAbs : ℕ) : ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast hmn0)
  have hcast : ((q.n.natAbs : ℕ) : Int) = q.n := Int.natAbs_of_nonneg (le_of_lt hn)
  have hQ : q.toQ = (((q.n.natAbs : ℕ) : Int) : ℚ) / ((pS : ℕ) : ℚ) := by
    show ((q.n : Int) : ℚ) / ((pS : ℕ) : ℚ)
      = (((q.n.natAbs : ℕ) : Int) : ℚ) / ((pS : ℕ) : ℚ)
    rw [hcast]
  have hlow : 1 / q.toQ ≤ (pRecipPosHi q).toQ := by
    have hq2 : q.toQ = ((((q.n.natAbs : ℕ) : ℚ) / ((pS : ℕ) : ℚ))) := by
      rw [hQ, Int.cast_natCast]
    have hflat : 1 / q.toQ = ((pS : ℕ) : ℚ) / (((q.n.natAbs : ℕ) : ℚ)) := by
      rw [hq2, one_div_div]
    have hnq : (0 : ℚ) < (((q.n.natAbs : ℕ)) : ℚ) := by exact_mod_cast hmn0
    have hkey : pS * pS ≤ ((pS * pS + q.n.natAbs - 1) / q.n.natAbs) * q.n.natAbs := by
      have hmod : (pS * pS + q.n.natAbs - 1) % q.n.natAbs < q.n.natAbs :=
        Nat.mod_lt _ hmn0
      have hdecomp : q.n.natAbs * ((pS * pS + q.n.natAbs - 1) / q.n.natAbs)
          + (pS * pS + q.n.natAbs - 1) % q.n.natAbs = pS * pS + q.n.natAbs - 1 :=
        Nat.div_add_mod _ _
      rw [Nat.mul_comm] at hdecomp
      omega
    have htoQ : (pRecipPosHi q).toQ
        = ((((((pS * pS + q.n.natAbs - 1) / q.n.natAbs : ℕ)) : Int) : ℚ)) / ((pS : ℕ) : ℚ) := rfl
    rw [hflat, htoQ]
    rw [le_div_iff₀ hp, div_mul_eq_mul_div, div_le_iff₀ hnq]
    have hL : (((pS * pS : ℕ)) : ℚ) = (pS : ℚ) * (pS : ℚ) := by push_cast; ring
    have hR : ((((pS * pS + q.n.natAbs - 1) / q.n.natAbs) * q.n.natAbs : ℕ) : ℚ)
        = ((((((pS * pS + q.n.natAbs - 1) / q.n.natAbs : ℕ)) : Int) : ℚ))
          * (((q.n.natAbs : ℕ) : ℚ)) := by
      rw [Int.cast_natCast]
      push_cast
      ring
    rw [← hL, ← hR]
    exact_mod_cast hkey
  have hK1 : (pRecipPosHi q).toQ ≤ 1 := by
    rw [pRecipPosHi, PInt.toQ, div_le_one hp]
    have hnd : (pS * pS + q.n.natAbs - 1) / q.n.natAbs ≤ pS := by
      rw [Nat.div_le_iff_le_mul_add_pred hmn0]
      have h1 : pS * pS ≤ pS * q.n.natAbs := Nat.mul_le_mul_left pS hmn1
      norm_num [pS] at h1 ⊢
      omega
    show (((pS * pS + q.n.natAbs - 1) / q.n.natAbs : ℕ) : ℚ) ≤ ((pS : ℕ) : ℚ)
    exact_mod_cast hnd
  exact ⟨hlow, hK1⟩

/-! ## Endpoint-wise packed envelopes (wide `atan`, tag 11) -/

/-- Packed mirror of `atanPtLoQR q` on every packed endpoint (branch tests are
the same `QR` comparisons on `q.toQR`). -/
def pAtanLoPt (q : PInt) : PInt :=
  if dOne.le q.toQR = true then PInt.sub pHalfPiLoP (pAtanHiPoly (pRecipPosHi q))
  else if dZero.le q.toQR = true then pAtanLoPoly q
  else if (QR.neg dOne).le q.toQR = true then (pAtanHiPoly q.neg).neg
  else pAtanLoB4 q

/-- Packed mirror of `atanPtHiQR q` on every packed endpoint. -/
def pAtanHiPt (q : PInt) : PInt :=
  if dOne.le q.toQR = true then PInt.sub pHalfPiHiP (pAtanLoPoly (pRecipPosLo q))
  else if dZero.le q.toQR = true then pAtanHiPoly q
  else if (QR.neg dOne).le q.toQR = true then (pAtanLoPoly q.neg).neg
  else pAtanHiB4 q

theorem pAtanLoPt_le (q : PInt) :
    (pAtanLoPt q).toQ ≤ (atanPtLoQR q.toQR).toQ := by
  by_cases h1 : dOne.le q.toQR = true
  · -- q ≥ 1: half-pi − window at the rounded-up reciprocal
    have hq1 : (1 : ℚ) ≤ q.toQ := by
      have h := (toQ_le dOne q.toQR).mp h1
      rwa [toQ_dOne, PInt.toQR_toQ] at h
    have hqn : (pS : Int) ≤ q.n := by
      have h := hq1
      rw [PInt.toQ, le_div_iff₀ (pS_pos : (0 : ℚ) < (pS : ℚ))] at h
      have h2 : ((pS : ℕ) : ℚ) ≤ (q.n : ℚ) := by simpa using h
      exact_mod_cast h2
    have hn : 0 < q.n := lt_of_lt_of_le pS_pos_int hqn
    rw [pAtanLoPt, if_pos h1]
    rw [atanPtLoQR, if_pos h1]
    rw [PInt.toQ_sub, Kepler.Text.TaylorSecond.Wt0Jet.toQ_sub, toQ_atanNHiQR,
      Kepler.Text.TaylorSecond.Wt0Jet.toQ_inv, PInt.toQR_toQ]
    obtain ⟨hr1, hr2⟩ := pRecipPosHi_bounds hn hqn
    have hr1' : ((q.toQ)⁻¹) ≤ (pRecipPosHi q).toQ := by
      rw [← one_div]; exact hr1
    have hinv0 : (0 : ℚ) ≤ (q.toQ)⁻¹ :=
      le_of_lt (inv_pos.mpr (by linarith))
    have hr0 : (0 : ℚ) ≤ (pRecipPosHi q).toQ := le_trans hinv0 hr1'
    have hmono := atanNHiQ'_mono (by linarith) hr1' hr2
    have hpoly := pAtanHiPoly_ge (pRecipPosHi q) hr0
    have hpi := toQ_pHalfPiLoP
    linarith
  · by_cases h2 : dZero.le q.toQR = true
    · -- 0 ≤ q < 1: window at q
      have hq0 : (0 : ℚ) ≤ q.toQ := by
        have h := (toQ_le dZero q.toQR).mp h2
        rwa [toQ_dZero, PInt.toQR_toQ] at h
      rw [pAtanLoPt, if_neg h1, if_pos h2]
      rw [atanPtLoQR, if_neg h1, if_pos h2]
      rw [toQ_atanNLoQR, PInt.toQR_toQ]
      exact pAtanLoPoly_le q hq0
    · by_cases h3 : (QR.neg dOne).le q.toQR = true
      · -- -1 ≤ q < 0: odd window
        have hq0 : q.toQ ≤ 0 := by
          by_contra hc
          push_neg at hc
          exact h2 ((toQ_le dZero q.toQR).mpr (by
            rw [toQ_dZero, PInt.toQR_toQ]; exact le_of_lt hc))
        rw [pAtanLoPt, if_neg h1, if_neg h2, if_pos h3]
        rw [atanPtLoQR, if_neg h1, if_neg h2, if_pos h3]
        rw [toQ_atanNHiQR, PInt.toQR_toQ]
        exact neg_pAtanHiPoly_le hq0
      · -- q < -1: branch-4 reciprocal
        have h3f : (QR.neg dOne).le q.toQR = false := by simpa using h3
        have hqm1 : q.toQ < -1 := by
          have h := toQ_le_false h3f
          rwa [toQ_neg, toQ_dOne, PInt.toQR_toQ] at h
        rw [pAtanLoPt, if_neg h1, if_neg h2, if_neg h3]
        exact pAtanLoB4_le hqm1

theorem pAtanHiPt_ge (q : PInt) :
    (atanPtHiQR q.toQR).toQ ≤ (pAtanHiPt q).toQ := by
  by_cases h1 : dOne.le q.toQR = true
  · -- q ≥ 1: half-pi − window at the rounded-down reciprocal
    have hq1 : (1 : ℚ) ≤ q.toQ := by
      have h := (toQ_le dOne q.toQR).mp h1
      rwa [toQ_dOne, PInt.toQR_toQ] at h
    have hqn : (pS : Int) ≤ q.n := by
      have h := hq1
      rw [PInt.toQ, le_div_iff₀ (pS_pos : (0 : ℚ) < (pS : ℚ))] at h
      have h2 : ((pS : ℕ) : ℚ) ≤ (q.n : ℚ) := by simpa using h
      exact_mod_cast h2
    have hn : 0 < q.n := lt_of_lt_of_le pS_pos_int hqn
    rw [pAtanHiPt, if_pos h1]
    rw [atanPtHiQR, if_pos h1]
    rw [PInt.toQ_sub, Kepler.Text.TaylorSecond.Wt0Jet.toQ_sub, toQ_atanNLoQR,
      Kepler.Text.TaylorSecond.Wt0Jet.toQ_inv, PInt.toQR_toQ]
    obtain ⟨hr0, hr1⟩ := pRecipPosLo_bounds hn
    have hr1' : (pRecipPosLo q).toQ ≤ (q.toQ)⁻¹ := by
      simpa only [one_div] using hr1
    have hr2 : (q.toQ)⁻¹ ≤ 1 := by
      rw [← one_div, div_le_one (by linarith : (0 : ℚ) < q.toQ)]
      exact hq1
    have hmono := atanNLoQ'_mono01 hr0 hr1' hr2
    have hpoly := pAtanLoPoly_le (pRecipPosLo q) hr0
    have hpi := toQ_pHalfPiHiP
    linarith
  · by_cases h2 : dZero.le q.toQR = true
    · have hq0 : (0 : ℚ) ≤ q.toQ := by
        have h := (toQ_le dZero q.toQR).mp h2
        rwa [toQ_dZero, PInt.toQR_toQ] at h
      rw [pAtanHiPt, if_neg h1, if_pos h2]
      rw [atanPtHiQR, if_neg h1, if_pos h2]
      rw [toQ_atanNHiQR, PInt.toQR_toQ]
      exact pAtanHiPoly_ge q hq0
    · by_cases h3 : (QR.neg dOne).le q.toQR = true
      · have hq0 : q.toQ ≤ 0 := by
          by_contra hc
          push_neg at hc
          exact h2 ((toQ_le dZero q.toQR).mpr (by
            rw [toQ_dZero, PInt.toQR_toQ]; exact le_of_lt hc))
        rw [pAtanHiPt, if_neg h1, if_neg h2, if_pos h3]
        rw [atanPtHiQR, if_neg h1, if_neg h2, if_pos h3]
        rw [toQ_atanNLoQR, PInt.toQR_toQ]
        exact neg_pAtanLoPoly_le hq0
      · have h3f : (QR.neg dOne).le q.toQR = false := by simpa using h3
        have hqm1 : q.toQ < -1 := by
          have h := toQ_le_false h3f
          rwa [toQ_neg, toQ_dOne, PInt.toQR_toQ] at h
        rw [pAtanHiPt, if_neg h1, if_neg h2, if_neg h3]
        exact pAtanHiB4_ge hqm1

/-- The endpoint-wise wide packed `atan` value bracket. -/
def pAtanValuePX (V : PQI) : PQI := ⟨pAtanLoPt V.lo, pAtanHiPt V.hi⟩

/-- **Containment of the endpoint-wise wide value bracket** against the kit's
`atanValueWide` on every valid box (no guard, both signs). -/
theorem covers_pAtanValuePX {V : PQI} (hV : wfI V) :
    covers (pAtanValuePX V).toQI (atanValueWide V.toQI) = true := by
  unfold covers atanValueWide pAtanValuePX
  rw [Bool.and_eq_true]
  constructor
  · rw [toQ_le, PQI.toQI_lo]
    exact pAtanLoPt_le V.lo
  · rw [toQ_le, PQI.toQI_hi]
    exact pAtanHiPt_ge V.hi

/-- The wide bracket is a valid interval on a valid box. -/
theorem wfI_pAtanValuePX {V : PQI} (hV : wfI V) : wfI (pAtanValuePX V) := by
  have hcov := covers_pAtanValuePX hV
  have h1 : (pAtanValuePX V).toQI.lo.toQ ≤ (atanValueWide V.toQI).lo.toQ :=
    covers_lo_le hcov
  have h2 : (atanValueWide V.toQI).hi.toQ ≤ (pAtanValuePX V).toQI.hi.toQ :=
    covers_hi_le hcov
  have henv := validQI_atanValueWide V.toQI (wfI_toQI hV)
  rw [PQI.toQI_lo] at h1
  rw [PQI.toQI_hi] at h2
  exact le_trans (le_trans h1 henv) h2


/-! ## Generic dyadic floor / ceil -/

def pDyadicFloor (num den : ℕ) : PInt := ⟨(num * pS / den : ℕ)⟩

def pDyadicCeil (num den : ℕ) : PInt := ⟨((num * pS + den - 1) / den : ℕ)⟩

theorem pDyadicFloor_le {num den : ℕ} (hd : 0 < den) :
    (pDyadicFloor num den).toQ ≤ (num : ℚ) / (den : ℚ) := by
  have hp : (0 : ℚ) < (pS : ℚ) := pS_pos
  have hq : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hd
  have hkey : (num * pS / den : ℕ) * den ≤ num * pS := Nat.div_mul_le_self _ _
  rw [pDyadicFloor, PInt.toQ, div_le_iff₀ hp, div_mul_eq_mul_div, le_div_iff₀ hq]
  rw [Int.cast_natCast]
  push_cast
  exact_mod_cast hkey

theorem pDyadicCeil_ge {num den : ℕ} (hd : 0 < den) :
    (num : ℚ) / (den : ℚ) ≤ (pDyadicCeil num den).toQ := by
  have hp : (0 : ℚ) < (pS : ℚ) := pS_pos
  have hq : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hd
  have hkey : num * pS ≤ ((num * pS + den - 1) / den) * den := by
    have hmod : (num * pS + den - 1) % den < den := Nat.mod_lt _ hd
    have hdecomp : den * ((num * pS + den - 1) / den) + (num * pS + den - 1) % den
        = num * pS + den - 1 := Nat.div_add_mod _ _
    rw [Nat.mul_comm] at hdecomp
    omega
  rw [pDyadicCeil, PInt.toQ, le_div_iff₀ hp, div_mul_eq_mul_div, div_le_iff₀ hq]
  rw [Int.cast_natCast]
  push_cast
  exact_mod_cast hkey

theorem pDyadicFloor_nonneg (num den : ℕ) : (0 : ℚ) ≤ (pDyadicFloor num den).toQ := by
  rw [pDyadicFloor, PInt.toQ]
  exact div_nonneg (by positivity) (le_of_lt pS_pos)

theorem pDyadicCeil_nonneg (num den : ℕ) : (0 : ℚ) ≤ (pDyadicCeil num den).toQ := by
  rw [pDyadicCeil, PInt.toQ]
  exact div_nonneg (by positivity) (le_of_lt pS_pos)

theorem pDyadicCeil_le_one {num den : ℕ} (hd : 0 < den) (h : num ≤ den) :
    (pDyadicCeil num den).toQ ≤ 1 := by
  have hp : (0 : ℚ) < (pS : ℚ) := pS_pos
  have h1 : ((num * pS + den - 1) / den : ℕ) ≤ pS := by
    rw [Nat.div_le_iff_le_mul_add_pred hd]
    have h2 : num * pS ≤ den * pS := Nat.mul_le_mul_right pS h
    norm_num [pS] at h2 ⊢
    omega
  rw [pDyadicCeil, PInt.toQ, div_le_one hp]
  show (((num * pS + den - 1) / den : ℕ) : ℚ) ≤ ((pS : ℕ) : ℚ)
  exact_mod_cast h1

/-! ## Pi/4 brackets -/

def pPi4LoP : PInt := pDyadicFloor 314159265358979323846 (4 * 10 ^ 20)

def pPi4HiP : PInt := pDyadicCeil 314159265358979323847 (4 * 10 ^ 20)

theorem toQ_pPi4LoP : pPi4LoP.toQ ≤ qPi4LoR.toQ := by
  rw [pPi4LoP, toQ_qPi4LoR]
  have h := pDyadicFloor_le (num := 314159265358979323846) (den := 4 * 10 ^ 20) (by norm_num)
  norm_num at h ⊢
  exact h

theorem toQ_pPi4HiP : qPi4HiR.toQ ≤ pPi4HiP.toQ := by
  rw [pPi4HiP, toQ_qPi4HiR]
  have h := pDyadicCeil_ge (num := 314159265358979323847) (den := 4 * 10 ^ 20) (by norm_num)
  norm_num at h ⊢
  exact h

/-! ## The sub-argument enclosure `(1-|q|)/(1+|q|)` -/

/-- Dyadic enclosure of `u = (s-1)/(1+s)` for `s = -e`, i.e. of
`-(1-|e|)/(1+|e|)` (sign-agnostic formula). -/
def pAtanSubArgEnc (e : PInt) : PQI :=
  let n := e.neg.n.natAbs
  ⟨(pDyadicCeil (pS - n) (n + pS)).neg, (pDyadicFloor (pS - n) (n + pS)).neg⟩

/-- Dyadic enclosure of `v = (1-|q|)/(1+|q|)` (nonnegative). -/
def pAtanSubArgV (q : PInt) : PQI := (pAtanSubArgEnc q).neg

theorem pAtanSubArgV_lo_eq (q : PInt) :
    (pAtanSubArgV q).lo = pDyadicFloor (pS - q.n.natAbs) (q.n.natAbs + pS) := by
  simp [pAtanSubArgV, pAtanSubArgEnc, PQI.neg, PInt.neg, pNeg_neg]

theorem pAtanSubArgV_hi_eq (q : PInt) :
    (pAtanSubArgV q).hi = pDyadicCeil (pS - q.n.natAbs) (q.n.natAbs + pS) := by
  simp [pAtanSubArgV, pAtanSubArgEnc, PQI.neg, PInt.neg, pNeg_neg]

theorem pAtanSubArgV_bounds (q : PInt) :
    (pAtanSubArgV q).lo.toQ
      ≤ ((pS - q.n.natAbs : ℕ) : ℚ) / (((q.n.natAbs + pS : ℕ)) : ℚ) ∧
      ((pS - q.n.natAbs : ℕ) : ℚ) / (((q.n.natAbs + pS : ℕ)) : ℚ)
        ≤ (pAtanSubArgV q).hi.toQ := by
  have hden : (0 : ℕ) < q.n.natAbs + pS := by
    have := pS_pos_nat; omega
  constructor
  · rw [pAtanSubArgV_lo_eq]
    exact pDyadicFloor_le hden
  · rw [pAtanSubArgV_hi_eq]
    exact pDyadicCeil_ge hden

theorem pAtanSubArgV_lo_nonneg (q : PInt) : (0 : ℚ) ≤ (pAtanSubArgV q).lo.toQ := by
  rw [pAtanSubArgV_lo_eq]
  exact pDyadicFloor_nonneg _ _

theorem pAtanSubArgV_hi_nonneg (q : PInt) : (0 : ℚ) ≤ (pAtanSubArgV q).hi.toQ := by
  rw [pAtanSubArgV_hi_eq]
  exact pDyadicCeil_nonneg _ _

theorem pAtanSubArgV_hi_le_one (q : PInt) : (pAtanSubArgV q).hi.toQ ≤ 1 := by
  rw [pAtanSubArgV_hi_eq]
  refine pDyadicCeil_le_one (by have := pS_pos_nat; omega) ?_
  omega

/-- `(1 - m/pS)/(1 + m/pS) = (pS - m)/(pS + m)` on the grid. -/
theorem grid_shift_pos {m : ℕ} (hm : m ≤ pS) :
    (1 - (m : ℚ) / (pS : ℚ)) / (1 + (m : ℚ) / (pS : ℚ))
      = ((pS - m : ℕ) : ℚ) / ((m + pS : ℕ) : ℚ) := by
  rw [Nat.cast_sub hm, Nat.cast_add]
  have hp : (pS : ℚ) ≠ 0 := ne_of_gt pS_pos
  have hp1 : (1 : ℚ) + (m : ℚ) / (pS : ℚ) ≠ 0 := by positivity
  have hp2 : (pS : ℚ) + (m : ℚ) ≠ 0 := by positivity
  field_simp
  ring

/-! ## Endpoint-wise packed envelopes (tag-12 value channel) -/

/-- Packed mirror of `atanPtLoQRT q` (endpoint-wise: band `|q| ∈ [4/5,1]`
uses the pi/4 shift at the dyadic enclosure of `(1-|q|)/(1+|q|)`; off-band
delegates to the wide endpoint `pAtanLoPt`). -/
def pAtanLoPtT (q : PInt) : PInt :=
  if dZero.le q.toQR = true then
    (if (dFourFifths.le q.toQR && q.toQR.le dOne) = true then
       PInt.sub pPi4LoP (pAtanHiPoly (pAtanSubArgV q).hi)
     else pAtanLoPt q)
  else
    (if (dFourFifths.le (QR.neg q.toQR) && (QR.neg q.toQR).le dOne) = true then
       PInt.sub (pAtanLoPoly (pAtanSubArgV q).lo) pPi4HiP
     else pAtanLoPt q)

/-- Packed mirror of `atanPtHiQRT q`. -/
def pAtanHiPtT (q : PInt) : PInt :=
  if dZero.le q.toQR = true then
    (if (dFourFifths.le q.toQR && q.toQR.le dOne) = true then
       PInt.sub pPi4HiP (pAtanLoPoly (pAtanSubArgV q).lo)
     else pAtanHiPt q)
  else
    (if (dFourFifths.le (QR.neg q.toQR) && (QR.neg q.toQR).le dOne) = true then
       PInt.sub (pAtanHiPoly (pAtanSubArgV q).hi) pPi4LoP
     else pAtanHiPt q)

/-- Negative-branch toQ equality: `-atanPtHiQR (-q) = atanPtLoQR q` off the
positive band of `-q` (used by the tag-12 off-band negative case). -/
theorem neg_atanPtHiQR_neg_toQ {q : QR} (hq : q.toQ < 0)
    (hb : (dFourFifths.le (QR.neg q) && (QR.neg q).le dOne) = false) :
    (QR.neg (atanPtHiQR (QR.neg q))).toQ = (atanPtLoQR q).toQ := by
  by_cases hs1 : dOne.le (QR.neg q) = true
  · have hle : q.toQ ≤ -1 := by
      have h := (toQ_le dOne (QR.neg q)).mp hs1
      rw [toQ_dOne, Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg] at h
      linarith
    have hq1 : q.toQ < -1 := by
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso
        have hbtrue : (dFourFifths.le (QR.neg q) && (QR.neg q).le dOne) = true := by
          rw [Bool.and_eq_true_iff]
          constructor
          · rw [toQ_le, toQ_dFourFifths, Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg, h]
            norm_num
          · rw [toQ_le, toQ_dOne, Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg, h]
            norm_num
        rw [hbtrue] at hb
        cases hb
    have hnot1 : ¬ (dOne.le q = true) := by
      intro hc
      have h := (toQ_le dOne q).mp hc
      rw [toQ_dOne] at h
      linarith
    have hnot2 : ¬ (dZero.le q = true) := by
      intro hc
      have h := (toQ_le dZero q).mp hc
      rw [toQ_dZero] at h
      linarith
    have hnot3 : ¬ ((QR.neg dOne).le q = true) := by
      intro hc
      have h := (toQ_le (QR.neg dOne) q).mp hc
      rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg, toQ_dOne] at h
      linarith
    rw [atanPtHiQR, if_pos hs1, atanPtLoQR, if_neg hnot1, if_neg hnot2, if_neg hnot3]
    rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg,
      Kepler.Text.TaylorSecond.Wt0Jet.toQ_sub, Kepler.Text.TaylorSecond.Wt0Jet.toQ_sub]
    ring
  · have h2 : dZero.le (QR.neg q) = true := by
      rw [toQ_le, toQ_dZero]
      rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]; linarith
    have hnot1 : ¬ (dOne.le q = true) := by
      intro hc
      have h := (toQ_le dOne q).mp hc
      rw [toQ_dOne] at h
      linarith
    have hnot2 : ¬ (dZero.le q = true) := by
      intro hc
      have h := (toQ_le dZero q).mp hc
      rw [toQ_dZero] at h
      linarith
    have h3 : (QR.neg dOne).le q = true := by
      have hgt : (-1 : ℚ) < q.toQ := by
        by_contra hc
        push_neg at hc
        exact hs1 ((toQ_le dOne (QR.neg q)).mpr (by
          rw [toQ_dOne, Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]; linarith))
      rw [toQ_le, Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg, toQ_dOne]
      linarith
    rw [atanPtHiQR, if_neg hs1, if_pos h2, atanPtLoQR, if_neg hnot1, if_neg hnot2,
      if_pos h3]
    rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg, toQ_atanNHiQR,
      Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg, atanNHiQ'_neg, toQ_atanNHiQR]
    ring

/-- Negative-branch toQ equality: `-atanPtLoQR (-q) = atanPtHiQR q` off the
positive band of `-q`. -/
theorem neg_atanPtLoQR_neg_toQ {q : QR} (hq : q.toQ < 0)
    (hb : (dFourFifths.le (QR.neg q) && (QR.neg q).le dOne) = false) :
    (QR.neg (atanPtLoQR (QR.neg q))).toQ = (atanPtHiQR q).toQ := by
  by_cases hs1 : dOne.le (QR.neg q) = true
  · have hle : q.toQ ≤ -1 := by
      have h := (toQ_le dOne (QR.neg q)).mp hs1
      rw [toQ_dOne, Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg] at h
      linarith
    have hq1 : q.toQ < -1 := by
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso
        have hbtrue : (dFourFifths.le (QR.neg q) && (QR.neg q).le dOne) = true := by
          rw [Bool.and_eq_true_iff]
          constructor
          · rw [toQ_le, toQ_dFourFifths, Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg, h]
            norm_num
          · rw [toQ_le, toQ_dOne, Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg, h]
            norm_num
        rw [hbtrue] at hb
        cases hb
    have hnot1 : ¬ (dOne.le q = true) := by
      intro hc
      have h := (toQ_le dOne q).mp hc
      rw [toQ_dOne] at h
      linarith
    have hnot2 : ¬ (dZero.le q = true) := by
      intro hc
      have h := (toQ_le dZero q).mp hc
      rw [toQ_dZero] at h
      linarith
    have hnot3 : ¬ ((QR.neg dOne).le q = true) := by
      intro hc
      have h := (toQ_le (QR.neg dOne) q).mp hc
      rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg, toQ_dOne] at h
      linarith
    rw [atanPtLoQR, if_pos hs1, atanPtHiQR, if_neg hnot1, if_neg hnot2, if_neg hnot3]
    rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg,
      Kepler.Text.TaylorSecond.Wt0Jet.toQ_sub, Kepler.Text.TaylorSecond.Wt0Jet.toQ_sub]
    ring
  · have h2 : dZero.le (QR.neg q) = true := by
      rw [toQ_le, toQ_dZero]
      rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]; linarith
    have hnot1 : ¬ (dOne.le q = true) := by
      intro hc
      have h := (toQ_le dOne q).mp hc
      rw [toQ_dOne] at h
      linarith
    have hnot2 : ¬ (dZero.le q = true) := by
      intro hc
      have h := (toQ_le dZero q).mp hc
      rw [toQ_dZero] at h
      linarith
    have h3 : (QR.neg dOne).le q = true := by
      have hgt : (-1 : ℚ) < q.toQ := by
        by_contra hc
        push_neg at hc
        exact hs1 ((toQ_le dOne (QR.neg q)).mpr (by
          rw [toQ_dOne, Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg]; linarith))
      rw [toQ_le, Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg, toQ_dOne]
      linarith
    rw [atanPtLoQR, if_neg hs1, if_pos h2, atanPtHiQR, if_neg hnot1, if_neg hnot2,
      if_pos h3]
    rw [Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg, toQ_atanNLoQR,
      Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg, atanNLoQ'_neg, toQ_atanNLoQR]
    ring

/-! ## Sign helpers -/

theorem pInt_toQ_nonneg_n {s : PInt} (h : (0 : ℚ) ≤ s.toQ) : (0 : Int) ≤ s.n := by
  rw [PInt.toQ] at h
  have hp : (0 : ℚ) < (pS : ℚ) := pS_pos
  by_contra hc
  have hneg : s.n < 0 := by omega
  have h1 : (s.n : ℚ) < 0 := by exact_mod_cast hneg
  have h2 : (s.n : ℚ) / (pS : ℚ) < 0 := div_neg_of_neg_of_pos h1 hp
  linarith

/-! ## The tag-12 value channel -/

theorem atanSubArg_toQ (q : QR) : (atanSubArg q).toQ = (q.toQ - 1) / (q.toQ + 1) := by
  simp only [atanSubArg, Kepler.Text.TaylorSecond.Wt0Jet.toQ_mul,
    Kepler.Text.TaylorSecond.Wt0Jet.toQ_sub, Kepler.Text.TaylorSecond.Wt0Jet.toQ_inv,
    Kepler.Text.TaylorSecond.Wt0Jet.toQ_add, Kepler.Text.TaylorSecond.Wt0Jet.toQ_dOne]
  rw [div_eq_mul_inv]
  ring

/-- Band facts from the positive-branch QR test. -/
theorem band_pos_facts {q : PInt}
    (hb : (dFourFifths.le q.toQR && q.toQR.le dOne) = true) :
    (4 : ℚ) / 5 ≤ q.toQ ∧ q.toQ ≤ 1 := by
  constructor
  · have h := (toQ_le dFourFifths q.toQR).mp (Bool.and_eq_true_iff.mp hb).1
    rwa [toQ_dFourFifths, PInt.toQR_toQ] at h
  · have h := (toQ_le q.toQR dOne).mp (Bool.and_eq_true_iff.mp hb).2
    rwa [toQ_dOne, PInt.toQR_toQ] at h

/-- Band facts from the negative-branch QR test (on `-q`). -/
theorem band_neg_facts {q : QR}
    (hb : (dFourFifths.le (QR.neg q) && (QR.neg q).le dOne) = true) :
    (4 : ℚ) / 5 ≤ -(q.toQ) ∧ -(q.toQ) ≤ 1 := by
  constructor
  · have h := (toQ_le dFourFifths (QR.neg q)).mp (Bool.and_eq_true_iff.mp hb).1
    rwa [toQ_dFourFifths, Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg] at h
  · have h := (toQ_le (QR.neg q) dOne).mp (Bool.and_eq_true_iff.mp hb).2
    rwa [toQ_dOne, Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg] at h

/-- Grid cast: for `q ≥ 0`, `q.toQ = m/pS` with `m = q.n.natAbs`. -/
theorem toQ_eq_natAbs_div_pos {q : PInt} (h : (0 : ℤ) ≤ q.n) :
    q.toQ = ((q.n.natAbs : ℕ) : ℚ) / (pS : ℚ) := by
  have hnat : ((q.n.natAbs : ℕ) : ℚ) = (q.n : ℚ) := by
    have h1 : (((q.n.natAbs : ℕ) : ℤ) : ℚ) = (q.n : ℚ) :=
      congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg h)
    rwa [Int.cast_natCast] at h1
  rw [PInt.toQ, hnat]

/-- Grid cast: for `q ≤ 0`, `q.toQ = -(m/pS)` with `m = q.n.natAbs`. -/
theorem toQ_eq_neg_natAbs_div_nonpos {q : PInt} (h : q.n ≤ 0) :
    q.toQ = -(((q.n.natAbs : ℕ) : ℚ) / (pS : ℚ)) := by
  have hnat : ((q.n.natAbs : ℕ) : ℚ) = -(q.n : ℚ) := by
    have h1 : (((q.n.natAbs : ℕ) : ℤ) : ℚ) = (-q.n : ℤ) :=
      congrArg (fun z : ℤ => (z : ℚ)) (Int.ofNat_natAbs_of_nonpos h)
    rw [Int.cast_natCast] at h1
    push_cast at h1
    exact h1
  rw [PInt.toQ, hnat]
  ring

theorem pAtanLoPtT_le (q : PInt) :
    (pAtanLoPtT q).toQ ≤ (atanPtLoQRT q.toQR).toQ := by
  by_cases h0 : dZero.le q.toQR = true
  · have hq0 : (0 : ℚ) ≤ q.toQ := by
      have h := (toQ_le dZero q.toQR).mp h0
      rwa [toQ_dZero, PInt.toQR_toQ] at h
    have hn0 : (0 : ℤ) ≤ q.n := pInt_toQ_nonneg_n hq0
    by_cases hb : (dFourFifths.le q.toQR && q.toQR.le dOne) = true
    · -- band, q ≥ 0
      obtain ⟨h45, hq1⟩ := band_pos_facts hb
      have hmle : q.n.natAbs ≤ pS := by
        have hq1' : ((q.n : ℤ) : ℚ) ≤ ((pS : ℕ) : ℚ) := by
          have h := hq1
          rw [PInt.toQ, div_le_one pS_pos] at h
          exact h
        have hnat : ((q.n.natAbs : ℕ) : ℤ) = q.n := Int.natAbs_of_nonneg hn0
        have h2 : ((q.n.natAbs : ℕ) : ℤ) ≤ (pS : ℤ) := by rw [hnat]; exact_mod_cast hq1'
        exact_mod_cast h2
      set m : ℕ := q.n.natAbs with hm
      have hqcast : q.toQ = (m : ℚ) / (pS : ℚ) := toQ_eq_natAbs_div_pos hn0
      have hveq : (1 - q.toQ) / (1 + q.toQ)
          = ((pS - m : ℕ) : ℚ) / ((m + pS : ℕ) : ℚ) := by
        rw [hqcast]; exact grid_shift_pos hmle
      have hv0 : (0 : ℚ) ≤ (1 - q.toQ) / (1 + q.toQ) := by
        apply div_nonneg <;> linarith
      have hvle : (1 - q.toQ) / (1 + q.toQ) ≤ 1 := by
        rw [div_le_one (by linarith : (0 : ℚ) < 1 + q.toQ)]
        linarith
      obtain ⟨_, hvhi⟩ := pAtanSubArgV_bounds q
      have hvhi' : (1 - q.toQ) / (1 + q.toQ) ≤ (pAtanSubArgV q).hi.toQ := by
        rw [hveq]; exact hvhi
      have hmono := atanNHiQ'_mono (by linarith) hvhi' (pAtanSubArgV_hi_le_one q)
      have hpoly := pAtanHiPoly_ge (pAtanSubArgV q).hi (pAtanSubArgV_hi_nonneg q)
      rw [pAtanLoPtT, if_pos h0, if_pos hb]
      rw [atanPtLoQRT, if_pos h0, atanPosLoQRT, if_pos hb]
      rw [PInt.toQ_sub, Kepler.Text.TaylorSecond.Wt0Jet.toQ_add, toQ_atanNHiQR,
        atanSubArg_toQ, PInt.toQR_toQ]
      have hu : (q.toQ - 1) / (q.toQ + 1) = -((1 - q.toQ) / (1 + q.toQ)) := by ring
      rw [hu, atanNHiQ'_neg]
      have hpi := toQ_pPi4LoP
      linarith
    · -- off band, q ≥ 0
      rw [pAtanLoPtT, if_pos h0, if_neg hb]
      rw [atanPtLoQRT, if_pos h0, atanPosLoQRT, if_neg hb]
      exact pAtanLoPt_le q
  · have hqneg : q.toQ < 0 := by
      have h := toQ_le_false (by simpa using h0)
      rwa [toQ_dZero, PInt.toQR_toQ] at h
    have hnneg : q.n ≤ 0 := by
      have h : (q.n : ℚ) < 0 := by
        have h' := hqneg
        rw [PInt.toQ, div_lt_iff₀ pS_pos] at h'
        simpa using h'
      exact_mod_cast (le_of_lt h)
    by_cases hb : (dFourFifths.le (QR.neg q.toQR) && (QR.neg q.toQR).le dOne) = true
    · -- band, q < 0
      obtain ⟨h45, hs1⟩ := band_neg_facts hb
      have hmle : q.n.natAbs ≤ pS := by
        have hs1' : ((-(q.n) : ℤ) : ℚ) ≤ ((pS : ℕ) : ℚ) := by
          have h := hs1
          rw [PInt.toQR_toQ] at h
          have h4 : (-1 : ℚ) ≤ q.toQ := by linarith
          rw [PInt.toQ, le_div_iff₀ pS_pos] at h4
          have h2 : ((-(q.n) : ℤ) : ℚ) ≤ ((pS : ℕ) : ℚ) := by push_cast; linarith
          exact_mod_cast h2
        have hnat : ((q.n.natAbs : ℕ) : ℤ) = -q.n := Int.ofNat_natAbs_of_nonpos hnneg
        have h2 : ((q.n.natAbs : ℕ) : ℤ) ≤ (pS : ℤ) := by rw [hnat]; exact_mod_cast hs1'
        exact_mod_cast h2
      set m : ℕ := q.n.natAbs with hm
      have hqcast : q.toQ = -((m : ℚ) / (pS : ℚ)) := toQ_eq_neg_natAbs_div_nonpos hnneg
      have hvred : (1 + q.toQ) / (1 - q.toQ)
          = (1 - (m : ℚ) / (pS : ℚ)) / (1 + (m : ℚ) / (pS : ℚ)) := by
        rw [hqcast]; ring
      have hveq : (1 + q.toQ) / (1 - q.toQ)
          = ((pS - m : ℕ) : ℚ) / ((m + pS : ℕ) : ℚ) := by
        rw [hvred]; exact grid_shift_pos hmle
      have hvle : (1 + q.toQ) / (1 - q.toQ) ≤ 1 := by
        rw [div_le_one (by linarith : (0 : ℚ) < 1 - q.toQ)]
        linarith
      obtain ⟨hvlo, _⟩ := pAtanSubArgV_bounds q
      have hvlo' : (pAtanSubArgV q).lo.toQ ≤ (1 + q.toQ) / (1 - q.toQ) := by
        rw [hveq]; exact hvlo
      have hmono := atanNLoQ'_mono01 (pAtanSubArgV_lo_nonneg q) hvlo' hvle
      have hpoly := pAtanLoPoly_le (pAtanSubArgV q).lo (pAtanSubArgV_lo_nonneg q)
      rw [pAtanLoPtT, if_neg h0, if_pos hb]
      rw [atanPtLoQRT, if_neg h0, atanPosHiQRT, if_pos hb]
      rw [PInt.toQ_sub, Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg,
        Kepler.Text.TaylorSecond.Wt0Jet.toQ_add, toQ_atanNLoQR, atanSubArg_toQ,
        Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg, PInt.toQR_toQ]
      have hu : (-(q.toQ) - 1) / (-(q.toQ) + 1) = -((1 + q.toQ) / (1 - q.toQ)) := by ring
      rw [hu, atanNLoQ'_neg]
      have hpi := toQ_pPi4HiP
      linarith
    · -- off band, q < 0
      rw [pAtanLoPtT, if_neg h0, if_neg hb]
      rw [atanPtLoQRT, if_neg h0, atanPosHiQRT, if_neg hb,
        neg_atanPtHiQR_neg_toQ (q := q.toQR) (by rwa [PInt.toQR_toQ])
          (by simpa using hb)]
      exact pAtanLoPt_le q

theorem pAtanHiPtT_ge (q : PInt) :
    (atanPtHiQRT q.toQR).toQ ≤ (pAtanHiPtT q).toQ := by
  by_cases h0 : dZero.le q.toQR = true
  · have hq0 : (0 : ℚ) ≤ q.toQ := by
      have h := (toQ_le dZero q.toQR).mp h0
      rwa [toQ_dZero, PInt.toQR_toQ] at h
    have hn0 : (0 : ℤ) ≤ q.n := pInt_toQ_nonneg_n hq0
    by_cases hb : (dFourFifths.le q.toQR && q.toQR.le dOne) = true
    · -- band, q ≥ 0
      obtain ⟨h45, hq1⟩ := band_pos_facts hb
      have hmle : q.n.natAbs ≤ pS := by
        have hq1' : ((q.n : ℤ) : ℚ) ≤ ((pS : ℕ) : ℚ) := by
          have h := hq1
          rw [PInt.toQ, div_le_one pS_pos] at h
          exact h
        have hnat : ((q.n.natAbs : ℕ) : ℤ) = q.n := Int.natAbs_of_nonneg hn0
        have h2 : ((q.n.natAbs : ℕ) : ℤ) ≤ (pS : ℤ) := by rw [hnat]; exact_mod_cast hq1'
        exact_mod_cast h2
      set m : ℕ := q.n.natAbs with hm
      have hqcast : q.toQ = (m : ℚ) / (pS : ℚ) := toQ_eq_natAbs_div_pos hn0
      have hveq : (1 - q.toQ) / (1 + q.toQ)
          = ((pS - m : ℕ) : ℚ) / ((m + pS : ℕ) : ℚ) := by
        rw [hqcast]; exact grid_shift_pos hmle
      have hvle : (1 - q.toQ) / (1 + q.toQ) ≤ 1 := by
        rw [div_le_one (by linarith : (0 : ℚ) < 1 + q.toQ)]
        linarith
      obtain ⟨hvlo, _⟩ := pAtanSubArgV_bounds q
      have hvlo' : (pAtanSubArgV q).lo.toQ ≤ (1 - q.toQ) / (1 + q.toQ) := by
        rw [hveq]; exact hvlo
      have hmono := atanNLoQ'_mono01 (pAtanSubArgV_lo_nonneg q) hvlo' hvle
      have hpoly := pAtanLoPoly_le (pAtanSubArgV q).lo (pAtanSubArgV_lo_nonneg q)
      rw [pAtanHiPtT, if_pos h0, if_pos hb]
      rw [atanPtHiQRT, if_pos h0, atanPosHiQRT, if_pos hb]
      rw [PInt.toQ_sub, Kepler.Text.TaylorSecond.Wt0Jet.toQ_add, toQ_atanNLoQR,
        atanSubArg_toQ, PInt.toQR_toQ]
      have hu : (q.toQ - 1) / (q.toQ + 1) = -((1 - q.toQ) / (1 + q.toQ)) := by ring
      rw [hu, atanNLoQ'_neg]
      have hpi := toQ_pPi4HiP
      linarith
    · -- off band, q ≥ 0
      rw [pAtanHiPtT, if_pos h0, if_neg hb]
      rw [atanPtHiQRT, if_pos h0, atanPosHiQRT, if_neg hb]
      exact pAtanHiPt_ge q
  · have hqneg : q.toQ < 0 := by
      have h := toQ_le_false (by simpa using h0)
      rwa [toQ_dZero, PInt.toQR_toQ] at h
    have hnneg : q.n ≤ 0 := by
      have h : (q.n : ℚ) < 0 := by
        have h' := hqneg
        rw [PInt.toQ, div_lt_iff₀ pS_pos] at h'
        simpa using h'
      exact_mod_cast (le_of_lt h)
    by_cases hb : (dFourFifths.le (QR.neg q.toQR) && (QR.neg q.toQR).le dOne) = true
    · -- band, q < 0
      obtain ⟨h45, hs1⟩ := band_neg_facts hb
      have hmle : q.n.natAbs ≤ pS := by
        have hs1' : ((-(q.n) : ℤ) : ℚ) ≤ ((pS : ℕ) : ℚ) := by
          have h := hs1
          rw [PInt.toQR_toQ] at h
          have h4 : (-1 : ℚ) ≤ q.toQ := by linarith
          rw [PInt.toQ, le_div_iff₀ pS_pos] at h4
          have h2 : ((-(q.n) : ℤ) : ℚ) ≤ ((pS : ℕ) : ℚ) := by push_cast; linarith
          exact_mod_cast h2
        have hnat : ((q.n.natAbs : ℕ) : ℤ) = -q.n := Int.ofNat_natAbs_of_nonpos hnneg
        have h2 : ((q.n.natAbs : ℕ) : ℤ) ≤ (pS : ℤ) := by rw [hnat]; exact_mod_cast hs1'
        exact_mod_cast h2
      set m : ℕ := q.n.natAbs with hm
      have hqcast : q.toQ = -((m : ℚ) / (pS : ℚ)) := toQ_eq_neg_natAbs_div_nonpos hnneg
      have hvred : (1 + q.toQ) / (1 - q.toQ)
          = (1 - (m : ℚ) / (pS : ℚ)) / (1 + (m : ℚ) / (pS : ℚ)) := by
        rw [hqcast]; ring
      have hveq : (1 + q.toQ) / (1 - q.toQ)
          = ((pS - m : ℕ) : ℚ) / ((m + pS : ℕ) : ℚ) := by
        rw [hvred]; exact grid_shift_pos hmle
      have hvle : (1 + q.toQ) / (1 - q.toQ) ≤ 1 := by
        rw [div_le_one (by linarith : (0 : ℚ) < 1 - q.toQ)]
        linarith
      have hv0 : (0 : ℚ) ≤ (1 + q.toQ) / (1 - q.toQ) := by
        rw [hveq]
        exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      obtain ⟨_, hvhi⟩ := pAtanSubArgV_bounds q
      have hvhi' : (1 + q.toQ) / (1 - q.toQ) ≤ (pAtanSubArgV q).hi.toQ := by
        rw [hveq]; exact hvhi
      have hmono := atanNHiQ'_mono (by linarith) hvhi' (pAtanSubArgV_hi_le_one q)
      have hpoly := pAtanHiPoly_ge (pAtanSubArgV q).hi (pAtanSubArgV_hi_nonneg q)
      rw [pAtanHiPtT, if_neg h0, if_pos hb]
      rw [atanPtHiQRT, if_neg h0, atanPosLoQRT, if_pos hb]
      rw [PInt.toQ_sub, Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg,
        Kepler.Text.TaylorSecond.Wt0Jet.toQ_add, toQ_atanNHiQR, atanSubArg_toQ,
        Kepler.Text.TaylorSecond.Wt0Jet.toQ_neg, PInt.toQR_toQ]
      have hu : (-(q.toQ) - 1) / (-(q.toQ) + 1) = -((1 + q.toQ) / (1 - q.toQ)) := by ring
      rw [hu, atanNHiQ'_neg]
      have hpi := toQ_pPi4LoP
      linarith
    · -- off band, q < 0
      rw [pAtanHiPtT, if_neg h0, if_neg hb]
      rw [atanPtHiQRT, if_neg h0, atanPosLoQRT, if_neg hb,
        neg_atanPtLoQR_neg_toQ (q := q.toQR) (by rwa [PInt.toQR_toQ])
          (by simpa using hb)]
      exact pAtanHiPt_ge q

/-- The tag-12 packed value bracket (endpoint-wise band/off-band dispatch). -/
def pAtanValuePT (V : PQI) : PQI := ⟨pAtanLoPtT V.lo, pAtanHiPtT V.hi⟩

theorem validQI_atanValueT (I : QI) (hI : I.lo.toQ ≤ I.hi.toQ) :
    (atanValueT I).lo.toQ ≤ (atanValueT I).hi.toQ := by
  have hmem : I.toQI.mem ((I.lo.toQ : ℚ) : ℝ) := by
    refine ⟨le_refl _, ?_⟩
    exact_mod_cast hI
  have h := atanValueT_mem hmem
  have hle : (((atanValueT I).lo.toQ : ℚ) : ℝ)
      ≤ (((atanValueT I).hi.toQ : ℚ) : ℝ) :=
    le_trans h.1 h.2
  exact_mod_cast hle

/-- **Containment of the tag-12 value bracket** against the kit's `atanValueT`
on every valid box (no guard). -/
theorem covers_pAtanValuePT {V : PQI} (hV : wfI V) :
    covers (pAtanValuePT V).toQI (atanValueT V.toQI) = true := by
  unfold covers atanValueT pAtanValuePT
  rw [Bool.and_eq_true]
  constructor
  · rw [toQ_le, PQI.toQI_lo]
    exact pAtanLoPtT_le V.lo
  · rw [toQ_le, PQI.toQI_hi]
    exact pAtanHiPtT_ge V.hi

theorem wfI_pAtanValuePT {V : PQI} (hV : wfI V) : wfI (pAtanValuePT V) := by
  have hcov := covers_pAtanValuePT hV
  have h1 : (pAtanValuePT V).toQI.lo.toQ ≤ (atanValueT V.toQI).lo.toQ :=
    covers_lo_le hcov
  have h2 : (atanValueT V.toQI).hi.toQ ≤ (pAtanValuePT V).toQI.hi.toQ :=
    covers_hi_le hcov
  have henv := validQI_atanValueT V.toQI (wfI_toQI hV)
  rw [PQI.toQI_lo] at h1
  rw [PQI.toQI_hi] at h2
  exact le_trans (le_trans h1 henv) h2

#print axioms pAtanLoPtT_le
#print axioms pAtanHiPtT_ge
#print axioms covers_pAtanValuePT
#print axioms wfI_pAtanValuePT
#print axioms pRecipPosLo_bounds
#print axioms pRecipPosHi_bounds
#print axioms pAtanLoPt_le
#print axioms pAtanHiPt_ge
#print axioms covers_pAtanValuePX
#print axioms wfI_pAtanValuePX

end Packed
end Kepler.Text.TaylorCert
