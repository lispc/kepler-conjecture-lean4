/-
Kepler.Text.TaylorCert.PackedAtanTight — lane `tag11-halfatn-packed-w1` (2026-12-03).

**A genuinely packed `atan` value channel for tag `11`, and its domination
against the landed wide rule `dAtanWide`.**

The landed packed `atan` (`PackedJetX.pAtanJet`) keeps the *constant* value
bracket `[-1, 1]` — sound, but a value loss of ~1 per node against the g4 bank
threshold, which is why the hybrid terminal delegates tag `10` to the exact
`evalStep` and the tag-11 chain delegates to the exact `dAtanWide`.

This module supplies the missing tight value channel, with no new tag, no
`sqrt`/`inv` change, and no DAG rewrite:

* on a **sign-definite, small** packed child value bracket (`|t| ≤ 1/2`, the
  only side condition; the g4 leaf arguments are `≈ −0.23…−0.40`), the value
  channel is the Taylor bracket

      f(t) = t − t³/3 + t⁵/5 − t⁷/7  ≤  atan t  ≤  t − t³/3 + t⁵/5 = g(t)

  evaluated in *packed* dyadic arithmetic with directed rounding
  (`pMulDn`/`pMulUp`, `pDivDn`/`pDivUp` by 3/5/7).  Both windows lie below /
  above the landed order-19 / order-17 windows on `[0, 1/2]`
  (`atanWinLo_le` / `le_atanWinHi`), so the bracket contains
  `atanValueWide V.toQI` on the nose — no monotonicity or interval-inclusion
  argument is needed (the exact checker reads the packed image itself).

* the gradient / Hessian channels stay the landed constant `[0,1]` / `[-1,1]`
  brackets (they already dominate `dAtanWide`'s channels unconditionally, since
  `atanFirst` lands in `[0,1]` and `|atanSecondWide| ≤ 13/20`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no landed statement or
definition is modified.
-/
import Kepler.Text.TaylorCert.PackedJetX

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Int
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI roundQI toQ_le toQ_add toQ_sub toQ_neg toQ_mul toQ_min toQ_max
   dZero dOne dTwo dHalf ediv_eq_floor
   toQ_dZero toQ_dOne toQ_dHalf toQ_dTwo dPos dNeg)
open Kepler.Text.TaylorSecond.NLI6
  (Jet Jet.eL dAtanWide atanR atanValueWide atanPtLoQR atanPtHiQR
   atanNLoQR atanNHiQR atanNLoQ' atanNHiQ'
   toQ_atanNLoQR toQ_atanNHiQR toQ_atanR
   atanFirst atanSecondWide atanSecondWideRaw atanWideBQR dCap
   toQ_atanWideBQR_of_le toQ_atanWideBQR_of_gt atanSecondWide_mem toQ_dCap
   dVB dPB dZeroJet)
open Kepler.Text.TaylorCert.S1Trace (coversJet covers_refl)

set_option autoImplicit false

/-! ## Directed-rounding point products and divisions -/

/-- Downward-rounded point product on the `2^-S` grid. -/
def pMulDn (a b : PInt) : PInt := (PQI.mul ⟨a, a⟩ ⟨b, b⟩).lo

/-- `pMulDn a b ≤ a * b`. -/
theorem toQ_pMulDn (a b : PInt) : (pMulDn a b).toQ ≤ a.toQ * b.toQ := by
  have h := PQI.mul_lo_le (I := (⟨a, a⟩ : PQI)) (J := ⟨b, b⟩)
  simp only [PQI.toQI_lo, min4, inf_idem] at h
  exact h

/-- Upward-rounded point product on the `2^-S` grid. -/
def pMulUp (a b : PInt) : PInt := (PQI.mul ⟨a, a⟩ ⟨b, b⟩).hi

/-- `a * b ≤ pMulUp a b`. -/
theorem le_toQ_pMulUp (a b : PInt) : a.toQ * b.toQ ≤ (pMulUp a b).toQ := by
  have h := PQI.le_mul_hi (I := (⟨a, a⟩ : PQI)) (J := ⟨b, b⟩)
  simp only [PQI.toQI_hi, max4, sup_idem] at h
  exact h

/-- `0 ≤ x.toQ` from a nonnegative numerator. -/
theorem nonneg_n_of_toQ {x : PInt} (h : 0 ≤ x.toQ) : 0 ≤ x.n := by
  rw [PInt.toQ] at h
  by_contra hc
  push_neg at hc
  have hlt : (x.n : ℚ) / (pS : ℚ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hc) pS_pos
  linarith

/-- A downward point product of nonnegative numerators is nonnegative. -/
theorem nonneg_pMulDn {a b : PInt} (ha : 0 ≤ a.n) (hb : 0 ≤ b.n) :
    0 ≤ (pMulDn a b).toQ := by
  have hm : 0 ≤ min (min (a.n * b.n) (a.n * b.n)) (min (a.n * b.n) (a.n * b.n)) := by
    simp only [inf_idem]
    exact mul_nonneg ha hb
  have hfl : 0 ≤ pFloor (min (min (a.n * b.n) (a.n * b.n))
      (min (a.n * b.n) (a.n * b.n))) := by
    have h := pFloor_mono (a := 0) (b := min (min (a.n * b.n) (a.n * b.n))
      (min (a.n * b.n) (a.n * b.n))) hm
    have h0 : pFloor (0 : Int) = 0 := by simp only [pFloor]; exact Int.zero_ediv _
    rwa [h0] at h
  have hq : (0 : ℚ) ≤ ((pFloor (min (min (a.n * b.n) (a.n * b.n))
      (min (a.n * b.n) (a.n * b.n))) : Int) : ℚ) := by exact_mod_cast hfl
  show 0 ≤ (pMulDn a b).toQ
  simp only [pMulDn, PQI.mul, PInt.toQ, PInt.toQR, QR.toQ, pD_cast]
  exact div_nonneg hq (le_of_lt pS_pos)

/-- An upward point product of nonnegative numerators is nonnegative. -/
theorem nonneg_pMulUp {a b : PInt} (ha : 0 ≤ a.n) (hb : 0 ≤ b.n) :
    0 ≤ (pMulUp a b).toQ := by
  have hm : 0 ≤ max (max (a.n * b.n) (a.n * b.n)) (max (a.n * b.n) (a.n * b.n)) := by
    simp only [sup_idem]
    exact mul_nonneg ha hb
  have hfl : 0 ≤ pCeil (max (max (a.n * b.n) (a.n * b.n))
      (max (a.n * b.n) (a.n * b.n))) := by
    have h := pCeil_mono (a := 0) (b := max (max (a.n * b.n) (a.n * b.n))
      (max (a.n * b.n) (a.n * b.n))) hm
    have h0 : pCeil (0 : Int) = 0 := by decide
    rwa [h0] at h
  have hq : (0 : ℚ) ≤ ((pCeil (max (max (a.n * b.n) (a.n * b.n))
      (max (a.n * b.n) (a.n * b.n))) : Int) : ℚ) := by exact_mod_cast hfl
  show 0 ≤ (pMulUp a b).toQ
  simp only [pMulUp, PQI.mul, PInt.toQ, PInt.toQR, QR.toQ, pD_cast]
  exact div_nonneg hq (le_of_lt pS_pos)

/-- Nonnegativity from `toQ` nonnegativity (downward product). -/
theorem nonneg_pMulDn' {a b : PInt} (ha : 0 ≤ a.toQ) (hb : 0 ≤ b.toQ) :
    0 ≤ (pMulDn a b).toQ :=
  nonneg_pMulDn (nonneg_n_of_toQ ha) (nonneg_n_of_toQ hb)

/-- Nonnegativity from `toQ` nonnegativity (upward product). -/
theorem nonneg_pMulUp' {a b : PInt} (ha : 0 ≤ a.toQ) (hb : 0 ≤ b.toQ) :
    0 ≤ (pMulUp a b).toQ :=
  nonneg_pMulUp (nonneg_n_of_toQ ha) (nonneg_n_of_toQ hb)

/-- Downward-rounded division by a positive integer. -/
def pDivDn (k : Nat) (a : PInt) : PInt := ⟨Int.ediv a.n (k : Int)⟩

/-- `pDivDn k a ≤ a / k`. -/
theorem toQ_pDivDn {k : Nat} (hk : 0 < k) (a : PInt) :
    (pDivDn k a).toQ ≤ a.toQ / (k : ℚ) := by
  have hk' : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hmul : (Int.ediv a.n (k : Int)) * (k : Int) ≤ a.n :=
    Int.ediv_mul_le a.n (ne_of_gt hk')
  have hq : (((Int.ediv a.n (k : Int) : Int)) : ℚ) * (k : ℚ) ≤ (a.n : ℚ) := by
    exact_mod_cast hmul
  have key : (((Int.ediv a.n (k : Int) : Int)) : ℚ) ≤ (a.n : ℚ) / (k : ℚ) := by
    rw [le_div_iff₀ (by exact_mod_cast hk)]
    exact hq
  calc (pDivDn k a).toQ
      = (((Int.ediv a.n (k : Int) : Int)) : ℚ) / (pS : ℚ) := rfl
    _ ≤ ((a.n : ℚ) / (k : ℚ)) / (pS : ℚ) :=
        div_le_div_of_nonneg_right key (le_of_lt pS_pos)
    _ = a.toQ / (k : ℚ) := by simp only [PInt.toQ]; ring

/-- Upward-rounded division by a positive integer. -/
def pDivUp (k : Nat) (a : PInt) : PInt := ⟨-Int.ediv (-a.n) (k : Int)⟩

/-- `a / k ≤ pDivUp k a`. -/
theorem le_toQ_pDivUp {k : Nat} (hk : 0 < k) (a : PInt) :
    a.toQ / (k : ℚ) ≤ (pDivUp k a).toQ := by
  have hk' : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hmul : (Int.ediv (-a.n) (k : Int)) * (k : Int) ≤ -a.n :=
    Int.ediv_mul_le (-a.n) (ne_of_gt hk')
  have hq : (((Int.ediv (-a.n) (k : Int) : Int)) : ℚ) * (k : ℚ) ≤ -(a.n : ℚ) := by
    exact_mod_cast hmul
  have key : (a.n : ℚ) / (k : ℚ) ≤ -(((Int.ediv (-a.n) (k : Int) : Int)) : ℚ) := by
    rw [div_le_iff₀ (by exact_mod_cast hk)]
    linarith
  calc a.toQ / (k : ℚ) = ((a.n : ℚ) / (k : ℚ)) / (pS : ℚ) := by
        simp only [PInt.toQ]; ring
    _ ≤ (-(((Int.ediv (-a.n) (k : Int) : Int)) : ℚ)) / (pS : ℚ) :=
        div_le_div_of_nonneg_right key (le_of_lt pS_pos)
    _ = (pDivUp k a).toQ := by
        simp only [pDivUp, PInt.toQ]; push_cast; ring

/-! ## The Taylor windows of the packed `atan` -/

/-- `x²` rounded up. -/
def pSqUp (x : PInt) : PInt := pMulUp x x
/-- `x²` rounded down. -/
def pSqDn (x : PInt) : PInt := pMulDn x x
/-- `x³` rounded up. -/
def pCuUp (x : PInt) : PInt := pMulUp (pSqUp x) x
/-- `x³` rounded down. -/
def pCuDn (x : PInt) : PInt := pMulDn (pSqDn x) x
/-- `x⁵` rounded up. -/
def pFiUp (x : PInt) : PInt := pMulUp (pCuUp x) (pSqUp x)
/-- `x⁵` rounded down. -/
def pFiDn (x : PInt) : PInt := pMulDn (pCuDn x) (pSqDn x)
/-- `x⁷` rounded up. -/
def pSeUp (x : PInt) : PInt := pMulUp (pFiUp x) (pSqUp x)

/-- The packed lower `atan` window `x − x³/3 + x⁵/5 − x⁷/7` (outward down). -/
def pAtanWinLo (x : PInt) : PInt :=
  ((x.sub (pDivUp 3 (pCuUp x))).add (pDivDn 5 (pFiDn x))).sub (pDivUp 7 (pSeUp x))

/-- The packed upper `atan` window `x − x³/3 + x⁵/5` (outward up). -/
def pAtanWinHi (x : PInt) : PInt :=
  (x.sub (pDivDn 3 (pCuDn x))).add (pDivUp 5 (pFiUp x))

/-- Monomial bounds (all on `0 ≤ x`). -/
theorem toQ_mono_bounds {x : PInt} (hx : 0 ≤ x.toQ) :
    (pSqDn x).toQ ≤ x.toQ ^ 2 ∧ x.toQ ^ 2 ≤ (pSqUp x).toQ ∧
    (pCuDn x).toQ ≤ x.toQ ^ 3 ∧ x.toQ ^ 3 ≤ (pCuUp x).toQ ∧
    (pFiDn x).toQ ≤ x.toQ ^ 5 ∧ x.toQ ^ 5 ≤ (pFiUp x).toQ ∧
    x.toQ ^ 7 ≤ (pSeUp x).toQ := by
  have h2d : (pSqDn x).toQ ≤ x.toQ ^ 2 := by
    have h := toQ_pMulDn x x
    rw [pow_two]; exact h
  have h2u : x.toQ ^ 2 ≤ (pSqUp x).toQ := by
    have h := le_toQ_pMulUp x x
    rw [pow_two]; exact h
  have h3d : (pCuDn x).toQ ≤ x.toQ ^ 3 := by
    have h := toQ_pMulDn (pSqDn x) x
    have h' : (pSqDn x).toQ * x.toQ ≤ x.toQ ^ 2 * x.toQ :=
      mul_le_mul_of_nonneg_right h2d hx
    calc (pCuDn x).toQ ≤ (pSqDn x).toQ * x.toQ := h
      _ ≤ x.toQ ^ 2 * x.toQ := h'
      _ = x.toQ ^ 3 := by ring
  have h3u : x.toQ ^ 3 ≤ (pCuUp x).toQ := by
    have h := le_toQ_pMulUp (pSqUp x) x
    have h' : x.toQ ^ 2 * x.toQ ≤ (pSqUp x).toQ * x.toQ :=
      mul_le_mul_of_nonneg_right h2u hx
    calc x.toQ ^ 3 = x.toQ ^ 2 * x.toQ := by ring
      _ ≤ (pSqUp x).toQ * x.toQ := h'
      _ ≤ (pCuUp x).toQ := h
  have h2u0 : 0 ≤ (pSqUp x).toQ := nonneg_pMulUp' hx hx
  have h2d0 : 0 ≤ (pSqDn x).toQ := nonneg_pMulDn' hx hx
  have h3u0 : 0 ≤ (pCuUp x).toQ := nonneg_pMulUp' h2u0 hx
  have h5d : (pFiDn x).toQ ≤ x.toQ ^ 5 := by
    have h := toQ_pMulDn (pCuDn x) (pSqDn x)
    have h' : (pCuDn x).toQ * (pSqDn x).toQ ≤ x.toQ ^ 3 * x.toQ ^ 2 :=
      mul_le_mul h3d h2d h2d0 (pow_nonneg hx 3)
    calc (pFiDn x).toQ ≤ (pCuDn x).toQ * (pSqDn x).toQ := h
      _ ≤ x.toQ ^ 3 * x.toQ ^ 2 := h'
      _ = x.toQ ^ 5 := by ring
  have h5u : x.toQ ^ 5 ≤ (pFiUp x).toQ := by
    have h := le_toQ_pMulUp (pCuUp x) (pSqUp x)
    have h' : x.toQ ^ 3 * x.toQ ^ 2 ≤ (pCuUp x).toQ * (pSqUp x).toQ :=
      mul_le_mul h3u h2u (pow_nonneg hx 2) h3u0
    calc x.toQ ^ 5 = x.toQ ^ 3 * x.toQ ^ 2 := by ring
      _ ≤ (pCuUp x).toQ * (pSqUp x).toQ := h'
      _ ≤ (pFiUp x).toQ := h
  have h7u : x.toQ ^ 7 ≤ (pSeUp x).toQ := by
    have h := le_toQ_pMulUp (pFiUp x) (pSqUp x)
    have h5u0 : 0 ≤ (pFiUp x).toQ := nonneg_pMulUp' h3u0 h2u0
    have h' : x.toQ ^ 5 * x.toQ ^ 2 ≤ (pFiUp x).toQ * (pSqUp x).toQ :=
      mul_le_mul h5u h2u (pow_nonneg hx 2) h5u0
    calc x.toQ ^ 7 = x.toQ ^ 5 * x.toQ ^ 2 := by ring
      _ ≤ (pFiUp x).toQ * (pSqUp x).toQ := h'
      _ ≤ (pSeUp x).toQ := h
  exact ⟨h2d, h2u, h3d, h3u, h5d, h5u, h7u⟩

/-! ### The two window-comparison lemmas (`ℚ` level) -/

/-- Alternating-tail positivity: `x − x³/3 + x⁵/5 − x⁷/7 ≤ atanNLoQ' x` on
`[0, 1/2]`. -/
theorem atanWinLoQ (q : ℚ) (h0 : 0 ≤ q) (hq : q ≤ 1 / 2) :
    q - q ^ 3 / 3 + q ^ 5 / 5 - q ^ 7 / 7 ≤ atanNLoQ' q := by
  have hq2 : q ^ 2 ≤ 1 / 4 := by nlinarith [mul_self_le_mul_self h0 hq]
  have h1 : 0 ≤ 1 / 9 - q ^ 2 / 11 := by nlinarith
  have h2 : 0 ≤ 1 / 13 - q ^ 2 / 15 := by nlinarith
  have h3 : 0 ≤ 1 / 17 - q ^ 2 / 19 := by nlinarith
  have hB : 0 ≤ 1 / 9 - q ^ 2 / 11 + q ^ 4 / 13 - q ^ 6 / 15 + q ^ 8 / 17 - q ^ 10 / 19 := by
    have e : 1 / 9 - q ^ 2 / 11 + q ^ 4 / 13 - q ^ 6 / 15 + q ^ 8 / 17 - q ^ 10 / 19
        = (1 / 9 - q ^ 2 / 11) + q ^ 4 * (1 / 13 - q ^ 2 / 15)
          + q ^ 8 * (1 / 17 - q ^ 2 / 19) := by ring
    rw [e]
    have h4 : 0 ≤ q ^ 4 := by positivity
    have h5 : 0 ≤ q ^ 8 := by positivity
    nlinarith [mul_nonneg h4 h2, mul_nonneg h5 h3]
  have e2 : atanNLoQ' q - (q - q ^ 3 / 3 + q ^ 5 / 5 - q ^ 7 / 7)
      = q ^ 9 * (1 / 9 - q ^ 2 / 11 + q ^ 4 / 13 - q ^ 6 / 15 + q ^ 8 / 17 - q ^ 10 / 19) := by
    unfold atanNLoQ'
    ring
  have h9 : 0 ≤ q ^ 9 := by positivity
  nlinarith [mul_nonneg h9 hB]

/-- Alternating-tail negativity: `atanNHiQ' x ≤ x − x³/3 + x⁵/5` on `[0, 1/2]`. -/
theorem atanWinHiQ (q : ℚ) (h0 : 0 ≤ q) (hq : q ≤ 1 / 2) :
    atanNHiQ' q ≤ q - q ^ 3 / 3 + q ^ 5 / 5 := by
  have hq2 : q ^ 2 ≤ 1 / 4 := by nlinarith [mul_self_le_mul_self h0 hq]
  have h1 : 0 ≤ 1 / 7 - q ^ 2 / 9 := by nlinarith
  have h2 : 0 ≤ 1 / 11 - q ^ 2 / 13 := by nlinarith
  have h3 : 0 ≤ 1 / 15 - q ^ 2 / 17 := by nlinarith
  have hB : 0 ≤ 1 / 7 - q ^ 2 / 9 + q ^ 4 / 11 - q ^ 6 / 13 + q ^ 8 / 15 - q ^ 10 / 17 := by
    have e : 1 / 7 - q ^ 2 / 9 + q ^ 4 / 11 - q ^ 6 / 13 + q ^ 8 / 15 - q ^ 10 / 17
        = (1 / 7 - q ^ 2 / 9) + q ^ 4 * (1 / 11 - q ^ 2 / 13)
          + q ^ 8 * (1 / 15 - q ^ 2 / 17) := by ring
    rw [e]
    have h4 : 0 ≤ q ^ 4 := by positivity
    have h5 : 0 ≤ q ^ 8 := by positivity
    nlinarith [mul_nonneg h4 h2, mul_nonneg h5 h3]
  have e2 : q - q ^ 3 / 3 + q ^ 5 / 5 - atanNHiQ' q
      = q ^ 7 * (1 / 7 - q ^ 2 / 9 + q ^ 4 / 11 - q ^ 6 / 13 + q ^ 8 / 15 - q ^ 10 / 17) := by
    unfold atanNHiQ'
    ring
  have h7 : 0 ≤ q ^ 7 := by positivity
  nlinarith [mul_nonneg h7 hB]

/-- The packed lower window is below the order-19 window on `[0, 1/2]`. -/
theorem atanWinLo_le {x : PInt} (h0 : 0 ≤ x.toQ) (hx : x.toQ ≤ 1 / 2) :
    (pAtanWinLo x).toQ ≤ atanNLoQ' x.toQ := by
  obtain ⟨-, -, -, h3u, h5d, -, h7u⟩ := toQ_mono_bounds h0
  have h3 := le_toQ_pDivUp (k := 3) (by norm_num) (pCuUp x)
  have h5 := toQ_pDivDn (k := 5) (by norm_num) (pFiDn x)
  have h7 := le_toQ_pDivUp (k := 7) (by norm_num) (pSeUp x)
  have hsub : (pAtanWinLo x).toQ
      ≤ x.toQ - x.toQ ^ 3 / 3 + x.toQ ^ 5 / 5 - x.toQ ^ 7 / 7 := by
    simp only [pAtanWinLo, PInt.toQ_sub, PInt.toQ_add]
    linarith
  exact hsub.trans (atanWinLoQ x.toQ h0 hx)

/-- The packed upper window is above the order-17 window on `[0, 1/2]`. -/
theorem le_atanWinHi {x : PInt} (h0 : 0 ≤ x.toQ) (hx : x.toQ ≤ 1 / 2) :
    atanNHiQ' x.toQ ≤ (pAtanWinHi x).toQ := by
  obtain ⟨-, -, h3d, -, -, h5u, -⟩ := toQ_mono_bounds h0
  have h3 := toQ_pDivDn (k := 3) (by norm_num) (pCuDn x)
  have h5 := le_toQ_pDivUp (k := 5) (by norm_num) (pFiUp x)
  have hsub : x.toQ - x.toQ ^ 3 / 3 + x.toQ ^ 5 / 5 ≤ (pAtanWinHi x).toQ := by
    simp only [pAtanWinHi, PInt.toQ_sub, PInt.toQ_add]
    linarith
  exact (atanWinHiQ x.toQ h0 hx).trans hsub

/-! ## `atanR` endpoint bounds -/

theorem atanR_ge_lo (V : QI) : V.lo.toQ ≤ (atanR V).toQ := by
  rw [toQ_atanR]
  exact le_trans (le_max_left _ _) (le_max_left _ _)

theorem atanR_ge_neg_lo (V : QI) : -V.lo.toQ ≤ (atanR V).toQ := by
  rw [toQ_atanR]
  exact le_trans (le_max_right _ _) (le_max_left _ _)

theorem atanR_ge_hi (V : QI) : V.hi.toQ ≤ (atanR V).toQ := by
  rw [toQ_atanR]
  exact le_trans (le_max_left _ _) (le_max_right _ _)

theorem atanR_ge_neg_hi (V : QI) : -V.hi.toQ ≤ (atanR V).toQ := by
  rw [toQ_atanR]
  exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- `atanR` is nonnegative. -/
theorem atanR_nonneg (V : QI) : 0 ≤ (atanR V).toQ := by
  by_cases h : 0 ≤ V.lo.toQ
  · exact le_trans h (atanR_ge_lo V)
  · push_neg at h
    exact le_trans (by linarith) (atanR_ge_neg_lo V)

/-! ## The tight value bracket -/

/-- The tight packed `atan` value bracket: the Taylor window on the positive
side, its odd extension on the negative side. -/
def pAtanValueTight (V : PQI) : PQI :=
  if V.lo.pos then
    ⟨pAtanWinLo V.lo, pAtanWinHi V.hi⟩
  else
    ⟨(pAtanWinHi V.lo.neg).neg, (pAtanWinLo V.hi.neg).neg⟩

/-- The tight-value side condition: sign-definite and `|t| ≤ 1/2`. -/
def pAtanTightOK {n : Nat} (A : PJet n) : Bool :=
  (A.v.lo.pos || A.v.hi.negb) && (atanR A.v.toQI).le dHalf

theorem pAtanTightOK_sign {n : Nat} {A : PJet n} (h : pAtanTightOK A = true) :
    (A.v.lo.pos || A.v.hi.negb) = true := (Bool.and_eq_true_iff.mp h).1

theorem pAtanTightOK_half {n : Nat} {A : PJet n} (h : pAtanTightOK A = true) :
    (atanR A.v.toQI).toQ ≤ 1 / 2 := by
  have h2 := (Bool.and_eq_true_iff.mp h).2
  have h := (toQ_le _ _).mp h2
  rwa [toQ_dHalf] at h

theorem pAtanValueTight_lo_toQ {V : PQI} (hpos : V.lo.pos = true) :
    (pAtanValueTight V).lo.toQ = (pAtanWinLo V.lo).toQ := by
  simp only [pAtanValueTight, hpos, if_true]

theorem pAtanValueTight_hi_toQ {V : PQI} (hpos : V.lo.pos = true) :
    (pAtanValueTight V).hi.toQ = (pAtanWinHi V.hi).toQ := by
  simp only [pAtanValueTight, hpos, if_true]

theorem pAtanValueTight_lo_toQ_neg {V : PQI} (hpos : V.lo.pos = false) :
    (pAtanValueTight V).lo.toQ = -(pAtanWinHi V.lo.neg).toQ := by
  simp only [pAtanValueTight, hpos]
  rw [if_neg (by simp)]
  exact PInt.toQ_neg _

theorem pAtanValueTight_hi_toQ_neg {V : PQI} (hpos : V.lo.pos = false) :
    (pAtanValueTight V).hi.toQ = -(pAtanWinLo V.hi.neg).toQ := by
  simp only [pAtanValueTight, hpos]
  rw [if_neg (by simp)]
  exact PInt.toQ_neg _

set_option maxHeartbeats 1000000 in
/-- **The tight value channel contains `atanValueWide`** on a sign-definite
small bracket (`|t| ≤ 1/2`). -/
theorem covers_pAtanValueTight {V : PQI}
    (hsign : (V.lo.pos || V.hi.negb) = true) (hIv : V.lo.toQ ≤ V.hi.toQ)
    (hsmall : (atanR V.toQI).toQ ≤ 1 / 2) :
    covers (pAtanValueTight V).toQI (atanValueWide V.toQI) = true := by
  have hRlo := atanR_ge_lo V.toQI
  have hRlo' := atanR_ge_neg_lo V.toQI
  have hRhi := atanR_ge_hi V.toQI
  have hRhi' := atanR_ge_neg_hi V.toQI
  rw [PQI.toQI_lo] at hRlo hRlo'
  rw [PQI.toQI_hi] at hRhi hRhi'
  rw [covers, Bool.and_eq_true]
  rcases Bool.or_eq_true_iff.mp hsign with hpos | hneg
  · -- positive branch
    have hlo : 0 < V.lo.toQ := (PInt.toQ_pos V.lo).mp hpos
    have hhi : 0 < V.hi.toQ := lt_of_lt_of_le hlo hIv
    have hphi : V.hi.toQ ≤ 1 / 2 := le_trans hRhi hsmall
    have hplo : V.lo.toQ ≤ 1 / 2 := le_trans hRlo hsmall
    have hq1 : (dOne.le V.toQI.lo) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      have h := (toQ_le dOne V.toQI.lo).mp hc
      rw [toQ_dOne, PQI.toQI_lo] at h
      linarith
    have hq2 : (dZero.le V.toQI.lo) = true := by
      rw [toQ_le, toQ_dZero, PQI.toQI_lo]
      exact le_of_lt hlo
    have hq3 : (dOne.le V.toQI.hi) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      have h := (toQ_le dOne V.toQI.hi).mp hc
      rw [toQ_dOne, PQI.toQI_hi] at h
      linarith
    have hq4 : (dZero.le V.toQI.hi) = true := by
      rw [toQ_le, toQ_dZero, PQI.toQI_hi]
      exact le_of_lt hhi
    have hvl : atanValueWide V.toQI
        = ⟨atanNLoQR V.toQI.lo, atanNHiQR V.toQI.hi⟩ := by
      unfold atanValueWide atanPtLoQR atanPtHiQR
      rw [if_neg (by simp [hq1]), if_pos hq2,
        if_neg (by simp [hq3]), if_pos hq4]
    rw [hvl]
    constructor
    · rw [toQ_le, PQI.toQI_lo, pAtanValueTight_lo_toQ hpos, toQ_atanNLoQR, PQI.toQI_lo]
      exact atanWinLo_le (le_of_lt hlo) hplo
    · rw [toQ_le, PQI.toQI_hi, pAtanValueTight_hi_toQ hpos, toQ_atanNHiQR, PQI.toQI_hi]
      exact le_atanWinHi (le_of_lt hhi) hphi
  · -- negative branch
    have hhi : V.hi.toQ < 0 := (PInt.toQ_negb V.hi).mp hneg
    have hlo : V.lo.toQ < 0 := lt_of_le_of_lt hIv hhi
    have hposf : V.lo.pos = false := by
      rw [Bool.eq_false_iff]
      intro hc
      exact absurd ((PInt.toQ_pos V.lo).mp hc) (not_lt.mpr (le_of_lt hlo))
    have hm1 : -V.lo.toQ ≤ 1 / 2 := le_trans hRlo' hsmall
    have hm2 : -V.hi.toQ ≤ 1 / 2 := le_trans hRhi' hsmall
    have hq1 : (dOne.le V.toQI.lo) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      have h := (toQ_le dOne V.toQI.lo).mp hc
      rw [toQ_dOne, PQI.toQI_lo] at h
      linarith
    have hq2 : (dZero.le V.toQI.lo) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      have h := (toQ_le dZero V.toQI.lo).mp hc
      rw [toQ_dZero, PQI.toQI_lo] at h
      linarith
    have hq3 : ((QR.neg dOne).le V.toQI.lo) = true := by
      rw [toQ_le, toQ_neg, toQ_dOne, PQI.toQI_lo]
      linarith
    have hq4 : (dOne.le V.toQI.hi) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      have h := (toQ_le dOne V.toQI.hi).mp hc
      rw [toQ_dOne, PQI.toQI_hi] at h
      linarith
    have hq5 : (dZero.le V.toQI.hi) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      have h := (toQ_le dZero V.toQI.hi).mp hc
      rw [toQ_dZero, PQI.toQI_hi] at h
      linarith
    have hq6 : ((QR.neg dOne).le V.toQI.hi) = true := by
      rw [toQ_le, toQ_neg, toQ_dOne, PQI.toQI_hi]
      linarith
    have hvl : atanValueWide V.toQI
        = ⟨atanNHiQR V.toQI.lo, atanNLoQR V.toQI.hi⟩ := by
      unfold atanValueWide atanPtLoQR atanPtHiQR
      rw [if_neg (by simp [hq1]), if_neg (by simp [hq2]),
        if_pos hq3, if_neg (by simp [hq4]), if_neg (by simp [hq5]),
        if_pos hq6]
    -- oddness of the two windows at the packed endpoints
    have hoddLo : (atanNHiQR V.toQI.lo).toQ = -atanNHiQ' ((V.lo.neg).toQ) := by
      rw [toQ_atanNHiQR]
      have e : V.toQI.lo.toQ = -(V.lo.neg).toQ := by
        rw [PInt.toQ_neg, PQI.toQI_lo]; ring
      rw [e]
      unfold atanNHiQ'; ring
    have hoddHi : (atanNLoQR V.toQI.hi).toQ = -atanNLoQ' ((V.hi.neg).toQ) := by
      rw [toQ_atanNLoQR]
      have e : V.toQI.hi.toQ = -(V.hi.neg).toQ := by
        rw [PInt.toQ_neg, PQI.toQI_hi]; ring
      rw [e]
      unfold atanNLoQ'; ring
    rw [hvl]
    constructor
    · rw [toQ_le, PQI.toQI_lo, pAtanValueTight_lo_toQ_neg hposf, hoddLo]
      have h := le_atanWinHi (x := V.lo.neg) (by rw [PInt.toQ_neg]; linarith)
        (by rw [PInt.toQ_neg]; linarith)
      linarith
    · rw [toQ_le, PQI.toQI_hi, pAtanValueTight_hi_toQ_neg hposf, hoddHi]
      have h := atanWinLo_le (x := V.hi.neg) (by rw [PInt.toQ_neg]; linarith)
        (by rw [PInt.toQ_neg]; linarith)
      linarith

set_option maxHeartbeats 1000000 in
/-- Validity of the tight value bracket (under the guard). -/
theorem wfI_pAtanValueTight {V : PQI} (hsign : (V.lo.pos || V.hi.negb) = true)
    (hIv : V.lo.toQ ≤ V.hi.toQ) (hsmall : (atanR V.toQI).toQ ≤ 1 / 2) :
    wfI (pAtanValueTight V) := by
  have hI : (V.toQI).lo.toQ ≤ (V.toQI).hi.toQ := by
    rwa [PQI.toQI_lo, PQI.toQI_hi]
  have h1 := Kepler.Text.TaylorSecond.NLI6.atanPtLoQR_le_arctan V.toQI.lo
  have h2 := Kepler.Text.TaylorSecond.NLI6.arctan_le_atanPtHiQR V.toQI.hi
  have hmono : Real.arctan (((V.toQI).lo.toQ : ℚ) : ℝ) ≤ Real.arctan (((V.toQI).hi.toQ : ℚ) : ℝ) :=
    Real.arctan_mono (by exact_mod_cast hI)
  have hv : ((atanValueWide V.toQI).lo.toQ : ℝ) ≤ ((atanValueWide V.toQI).hi.toQ : ℝ) :=
    le_trans h1 (le_trans hmono h2)
  have h := wfI_of_covers (covers_pAtanValueTight hsign hIv hsmall) (Rat.cast_le.mp hv)
  rwa [PQI.toQI_lo, PQI.toQI_hi] at h

/-! ## The tight packed `atan` jet -/

/-- The tight packed `atan` jet: tight value channel, landed constant
gradient/Hessian channels. -/
def pAtanTightJet {n : Nat} (w : Fin n → PInt) (A : PJet n) : PJet n :=
  let PA : Fin n → PQI := fun i => pPB w A i
  { v := pAtanValueTight A.v
    g := fun i => pUnit.mul (A.g i)
    e := fun i j => ((pPM1.mul (PA j)).mul (PA i)).add (pUnit.mul (A.e i j)) }

theorem wfP_pAtanTightJet {n : Nat} (w : Fin n → PInt) (A : PJet n)
    (hA : wfP A) (hsign : (A.v.lo.pos || A.v.hi.negb) = true)
    (hsmall : (atanR A.v.toQI).toQ ≤ 1 / 2) :
    wfP (pAtanTightJet w A) :=
  ⟨wfI_pAtanValueTight hsign hA.1 hsmall, fun i => wfI_mul _ _,
    fun i j => wfI_add (wfI_mul _ _) (wfI_mul _ _)⟩

/-- Validity of the wide second-derivative bracket. -/
theorem validQI_atanSecondWide {V : QI} (hV : V.lo.toQ ≤ V.hi.toQ) :
    (atanSecondWide V).lo.toQ ≤ (atanSecondWide V).hi.toQ := by
  have hmem : V.toQI.mem ((V.lo.toQ : ℚ) : ℝ) := by
    refine ⟨le_refl _, ?_⟩
    exact_mod_cast hV
  have hcont := atanSecondWide_mem hmem
  have hle : (((atanSecondWide V).lo.toQ : ℚ) : ℝ) ≤ (((atanSecondWide V).hi.toQ : ℚ) : ℝ) :=
    le_trans hcont.1 hcont.2
  exact_mod_cast hle

/-- `pPM1` contains `atanSecondWide` unconditionally (`|·| ≤ 13/20`). -/
theorem covers_pPM1_atanSecondWide (V : QI) :
    covers pPM1.toQI (atanSecondWide V) = true := by
  have hB13 : (atanWideBQR V).toQ ≤ 13 / 20 := by
    by_cases h : (atanR V).le dOne = true
    · rw [toQ_atanWideBQR_of_le h]; exact min_le_right _ _
    · rw [toQ_atanWideBQR_of_gt (by simpa using h)]; exact min_le_right _ _
  have hlo : -(atanWideBQR V).toQ ≥ -1 := by linarith
  have hhi : (atanWideBQR V).toQ ≤ 1 := by linarith
  refine covers_roundQI_p ?_
  rw [pPM1_covers_iff]
  constructor
  · show -1 ≤ (atanSecondWideRaw V).lo.toQ
    rw [show (atanSecondWideRaw V).lo = (atanWideBQR V).neg from rfl, toQ_neg]
    linarith
  · show (atanSecondWideRaw V).hi.toQ ≤ 1
    exact hhi

set_option maxHeartbeats 1000000 in
/-- **`pAtanTightJet` dominates the landed wide `atan`** (tag `11`). -/
theorem coversJet_pAtanTightJet {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt)
    (A : PJet n) (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ)
    (hA : wfP A) (hsign : (A.v.lo.pos || A.v.hi.negb) = true)
    (hsmall : (atanR A.v.toQI).toQ ≤ 1 / 2) :
    coversJet (pAtanTightJet wp A).toJet (NLI6.dAtanWide w A.toJet) = true := by
  have hAval : wfJet A.toJet := wfJet_toJet A hA
  have hV2 : (NLI6.dVB w A.toJet).lo.toQ ≤ (NLI6.dVB w A.toJet).hi.toQ :=
    dVB_valid w A.toJet hw hAval
  have hIv : A.v.lo.toQ ≤ A.v.hi.toQ := hA.1
  unfold coversJet PJet.toJet pAtanTightJet NLI6.dAtanWide
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- value: tight bracket contains `roundQI (atanValueWide A.toJet.v)`
    exact covers_roundQI_p (covers_pAtanValueTight hsign hIv hsmall)
  · -- gradient: constant `[0,1]` times the packed partial
    exact List.all_eq_true.mpr fun i _ =>
      covers_roundQI_p (PQI.covers_mul (covers_pUnit_atanFirst _) (covers_refl _)
        (validQI_atanFirst _) (wfI_toQI (hA.2.1 i)))
  · -- Hessian: constant `[-1,1]`/`[0,1]` brackets
    exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => by
      by_cases hij : j ≤ i
      · rw [if_pos hij]
        have h1 : covers (((pPM1.mul (pPB wp A j)).mul (pPB wp A i))).toQI
            ((((atanSecondWide (NLI6.dVB w A.toJet)).mul (NLI6.dPB w A.toJet j)).mul
              (NLI6.dPB w A.toJet i))) = true :=
          PQI.covers_mul
            (PQI.covers_mul (covers_pPM1_atanSecondWide (NLI6.dVB w A.toJet))
              (covers_pPB_dom w wp A hW hw hA j)
              (validQI_atanSecondWide hV2) (dPB_valid w A.toJet hw hAval j))
            (covers_pPB_dom w wp A hW hw hA i)
            (validQI_mul _ _) (dPB_valid w A.toJet hw hAval i)
        have h2 : covers ((pUnit.mul (A.e i j)).toQI)
            ((atanFirst (NLI6.dVB w A.toJet)).mul (A.toJet.e i j)) = true :=
          PQI.covers_mul (covers_pUnit_atanFirst _) (covers_refl _)
            (validQI_atanFirst _) (wfI_toQI (hA.2.2 i j))
        exact covers_roundQI_p (PQI.covers_add h1 h2)
      · rw [if_neg hij]

#print axioms toQ_pMulDn
#print axioms toQ_pDivDn
#print axioms atanWinLo_le
#print axioms le_atanWinHi
#print axioms covers_pAtanValueTight
#print axioms wfI_pAtanValueTight
#print axioms covers_pPM1_atanSecondWide
#print axioms coversJet_pAtanTightJet

end Packed
end Kepler.Text.TaylorCert
