/-
Kepler.Text.TaylorCert.PackedAtanNative — lane `ox-packed-atan-fusion-w1`
(2026-12-04).

**A packed *value* certificate for `atan` (the tag-11 wide semantics in
packed arithmetic).**

The landed tag-11 path (`pRuleWith` → `evalStep` → `NLI6.dAtanWide`) evaluates
the exact `QR` brackets `atanValueWide` / `atanFirst` / `atanSecondWide`: the
order-19/17 Taylor windows compose exact rational denominators, which is the
measured 96% of the Ox leaf cost (13 nodes).  This module mirrors the *same*
brackets in packed `2^-96` arithmetic:

* `atanValueWide`'s four-branch pointwise envelope (`atanPtLoQR`/`atanPtHiQR`)
  is recomputed as `pAtanValueP`: the Taylor windows are the Horner
  polynomial `Q(u) = Σ (-1)^j u^j/(2j+1)` evaluated with outward-rounded
  packed interval arithmetic (`atanPolyP`), the `|q| > 1` branches use the
  packed reciprocal (`pInv` on the point interval) and the rational half-π
  brackets;
* `atanFirst` is `pAtanFirstP`: `[(1+R²)⁻¹, (1+r2)⁻¹]` from the packed value
  box's `max |·|` / `min ·²` (monotone in the box, hence monotone under
  containment);
* `atanSecondWide` always lies in `[-13/20, 13/20]` (the kit caps it), so the
  second channel is the per-leaf constant `pCap`.

Every channel is proved to *dominate* the kit's exact output
(`coversJet_pAtanNativeJet`), so the packed rule never evaluates a Taylor
polynomial on exact rationals.  No guard is added: the wide `atan` is total.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.PackedExt
import Kepler.Text.TaylorCert.PackedRuleX
import Kepler.Text.TaylorSecond.NLI6.AtanN
import Mathlib.Algebra.BigOperators.Fin

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Int
open Kepler.Text.TaylorSecond.Wt0Jet
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.HOL2 (roundB roundB_pos)
open Kepler.Text.TaylorCert.S1Trace (coversJet covers_refl)

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- `1/(2k+1)`. -/
def atanCoefQ (k : Nat) : ℚ := 1 / (2 * k + 1)

/-- `Q(k,m)(u) = Σ_{j<m} (-1)^j u^j/(2j+1)` over `ℚ`. -/
def atanPolyQ (k : Nat) : Nat → ℚ → ℚ
  | 0, _ => 0
  | (m + 1), u => atanCoefQ k + (-u) * atanPolyQ (k + 1) m u


/-! ## The Horner polynomial of the odd Taylor windows

`atanNLoQ' s = s · Q₁₀(s²)` and `atanNHiQ' s = s · Q₉(s²)` with
`Q_m(u) = Σ_{j<m} (-1)^j u^j / (2j+1)`.  The Horner step is
`Q(k, m+1)(u) = 1/(2k+1) + (-u)·Q(k+1, m)(u)`. -/

/-- Coefficient `1/(2k+1)` as an exact `QI` point interval. -/
def atanCoefQI (k : Nat) : QI := QI.const ⟨(1 : Int), 2 * k⟩

/-- The exact `QI` Horner evaluation of `Q(k,m)`. -/
def atanPolyQI (k : Nat) : Nat → QI → QI
  | 0, _ => QI.const dZero
  | (m + 1), U => (atanCoefQI k).add ((U.neg).mul (atanPolyQI (k + 1) m U))

/-- Coefficient `1/(2k+1)` on the packed grid. -/
def atanCoefP (k : Nat) : PQI := packQI (atanCoefQI k)

/-- The packed Horner evaluation of `Q(k,m)` (outward-rounded). -/
def atanPolyP (k : Nat) : Nat → PQI → PQI
  | 0, _ => ⟨⟨0⟩, ⟨0⟩⟩
  | (m + 1), U => (atanCoefP k).add ((U.neg).mul (atanPolyP (k + 1) m U))

theorem covers_atanCoefP (k : Nat) : covers (atanCoefP k).toQI (atanCoefQI k) = true :=
  covers_packQI _

theorem toQI_atanCoefQI (k : Nat) :
    (atanCoefQI k).toQI = QInterval.const (atanCoefQ k) := by
  rw [atanCoefQI, toQI_const]
  congr 1
  simp only [QR.toQ, atanCoefQ]
  push_cast
  ring

theorem validQI_atanPolyQI (k : Nat) : ∀ (m : Nat) (V : QI),
    (atanPolyQI k m V).lo.toQ ≤ (atanPolyQI k m V).hi.toQ
  | 0, _ => le_refl _
  | (m + 1), V => validQI_add (validQI_const _) (validQI_mul _ _)

/-- **Packed polynomial dominance** at the `QI` level. -/
theorem covers_atanPolyP (k : Nat) : ∀ (m : Nat) (U : PQI) (V : QI),
    covers U.toQI V = true → V.lo.toQ ≤ V.hi.toQ →
      covers (atanPolyP k m U).toQI (atanPolyQI k m V) = true
  | 0, U, V, _, _ => by
      show covers (⟨⟨(0 : Int)⟩, ⟨(0 : Int)⟩⟩ : PQI).toQI (QI.const dZero) = true
      simp only [covers, Bool.and_eq_true, toQ_le, QI.const, PQI.toQI, PInt.toQR, QR.toQ,
        dZero, PInt.toQ, pD_cast, toQ_dZero]
      norm_num
  | (m + 1), U, V, h, hV => by
      have hneg : covers (U.neg).toQI V.neg = true := PQI.covers_neg h
      have hpoly : covers (atanPolyP (k + 1) m U).toQI (atanPolyQI (k + 1) m V) = true :=
        covers_atanPolyP (k + 1) m U V h hV
      exact PQI.covers_add (covers_atanCoefP k)
        (PQI.covers_mul hneg hpoly (validQI_neg hV)
          (validQI_atanPolyQI (k + 1) m V))

/-! ## The `ℚ`-level polynomial and its `QI` image at a point -/

theorem QInterval.const_add' (a b : ℚ) :
    QInterval.add (QInterval.const a) (QInterval.const b) = QInterval.const (a + b) := rfl

theorem QInterval.const_neg' (a : ℚ) :
    QInterval.neg (QInterval.const a) = QInterval.const (-a) := rfl

theorem QInterval.const_mul' (a b : ℚ) :
    QInterval.mul (QInterval.const a) (QInterval.const b) = QInterval.const (a * b) := by
  simp only [QInterval.mul, QInterval.const, min_self, max_self]

/-- The exact `QI` polynomial at a point interval is the point interval of the
`ℚ` polynomial. -/
theorem toQI_atanPolyQI_const (k : Nat) : ∀ (m : Nat) (s : QR),
    (atanPolyQI k m (QI.const s)).toQI = QInterval.const (atanPolyQ k m s.toQ)
  | 0, s => by
      show QInterval.const (QR.toQ dZero) = QInterval.const (atanPolyQ k 0 (QR.toQ s))
      rw [toQ_dZero]
      rfl
  | (m + 1), s => by
      have ih := toQI_atanPolyQI_const (k + 1) m s
      rw [atanPolyQI, toQI_add, toQI_mul, toQI_neg, toQI_atanCoefQI, toQI_const, ih]
      simp only [atanPolyQ, QInterval.const_add', QInterval.const_mul', QInterval.const_neg']

theorem atanPolyQ_succ (k m : Nat) (u : ℚ) :
    atanPolyQ k (m + 1) u = atanCoefQ k + (-u) * atanPolyQ (k + 1) m u := rfl

theorem atanPolyQ_zero (k : Nat) (u : ℚ) : atanPolyQ k 0 u = 0 := rfl

/-- Closed form of the Horner polynomial. -/
theorem atanPolyQ_closed :
    ∀ (k m : Nat) (u : ℚ),
      atanPolyQ k m u
        = (Finset.range m).sum (fun j => (-1 : ℚ) ^ j * u ^ j * atanCoefQ (k + j)) := by
  intro k m
  induction m generalizing k with
  | zero => intro u; rw [atanPolyQ_zero]; simp
  | succ m ih =>
      intro u
      rw [atanPolyQ_succ, ih (k + 1) u, Finset.sum_range_succ', Finset.mul_sum]
      have h0 : (-1 : ℚ) ^ 0 * u ^ 0 * atanCoefQ (k + 0) = atanCoefQ k := by norm_num
      rw [h0, add_comm (atanCoefQ k), add_left_inj]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [show k + (j + 1) = k + 1 + j from by omega, pow_succ]
      ring

/-- The order-19 window is `s · Q₁₀(s²)`. -/
theorem atanNLoQ'_eq_poly (s : ℚ) : atanNLoQ' s = s * atanPolyQ 0 10 (s * s) := by
  rw [atanPolyQ_closed]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, atanCoefQ, Nat.reduceAdd,
    zero_add, mul_zero, add_zero, pow_zero, pow_one]
  unfold atanNLoQ'
  norm_num
  field_simp
  ring

/-- The order-17 window is `s · Q₉(s²)`. -/
theorem atanNHiQ'_eq_poly (s : ℚ) : atanNHiQ' s = s * atanPolyQ 0 9 (s * s) := by
  rw [atanPolyQ_closed]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, atanCoefQ, Nat.reduceAdd,
    zero_add, mul_zero, add_zero, pow_zero, pow_one]
  unfold atanNHiQ'
  norm_num
  field_simp
  ring

/-! ## The packed Taylor windows at a grid point -/

/-- `1` on the packed grid. -/
def pOne : PInt := ⟨(pS : Int)⟩

/-- `-1` on the packed grid. -/
def pNegOne : PInt := ⟨-(pS : Int)⟩

theorem pOne_toQ : pOne.toQ = 1 := by
  show ((pS : Int) : ℚ) / (pS : ℚ) = 1
  push_cast
  exact div_self (ne_of_gt pS_pos)

theorem pNegOne_toQ : pNegOne.toQ = -1 := by
  show ((-(pS : Int)) : ℚ) / (pS : ℚ) = -1
  push_cast
  rw [neg_div, div_self (ne_of_gt pS_pos)]

theorem QR.min_self (a : QR) : QR.min a a = a := by
  simp [QR.min, QR.le]

theorem QR.max_self (a : QR) : QR.max a a = a := by
  simp [QR.max, QR.le]

theorem QI_const_mul (a b : QR) :
    (QI.const a).mul (QI.const b) = QI.const (QR.mul a b) := by
  simp only [QI.mul, QI.const, QR.min_self, QR.max_self]

/-- Point-interval products: the packed product of two point intervals covers
the point interval of the exact product. -/
theorem covers_mul_point (a b : PInt) :
    covers (((⟨a, a⟩ : PQI).mul ⟨b, b⟩)).toQI
      (QI.const (QR.mul a.toQR b.toQR)) = true := by
  have h : covers (((⟨a, a⟩ : PQI).mul ⟨b, b⟩)).toQI
      ((QI.const a.toQR).mul (QI.const b.toQR)) = true :=
    PQI.covers_mul (covers_refl _) (covers_refl _) (validQI_const _) (validQI_const _)
  rwa [QI_const_mul] at h

theorem covers_neg_QI {A B : QI} (h : covers A B = true) : covers A.neg B.neg = true := by
  rw [covers, Bool.and_eq_true] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [toQ_le] at h1 h2 ⊢
    show (A.hi.neg).toQ ≤ (B.hi.neg).toQ
    rw [toQ_neg, toQ_neg]
    linarith
  · rw [toQ_le] at h1 h2 ⊢
    show (B.lo.neg).toQ ≤ (A.lo.neg).toQ
    rw [toQ_neg, toQ_neg]
    linarith

theorem covers_add_QI {A A' B B' : QI} (hA : covers A A' = true) (hB : covers B B' = true) :
    covers (A.add B) (A'.add B') = true := by
  rw [covers, Bool.and_eq_true] at hA hB ⊢
  obtain ⟨h1, h2⟩ := hA
  obtain ⟨h3, h4⟩ := hB
  refine ⟨?_, ?_⟩
  · rw [toQ_le] at h1 h2 h3 h4 ⊢
    rw [show (A.add B).lo = A.lo.add B.lo from rfl, show (A'.add B').lo = A'.lo.add B'.lo from rfl,
      toQ_add, toQ_add]
    linarith
  · rw [toQ_le] at h1 h2 h3 h4 ⊢
    rw [show (A.add B).hi = A.hi.add B.hi from rfl, show (A'.add B').hi = A'.hi.add B'.hi from rfl,
      toQ_add, toQ_add]
    linarith

theorem wfI_atanPolyP (k : Nat) : ∀ (m : Nat) (U : PQI), wfI (atanPolyP k m U)
  | 0, _ => by
      show ((⟨(0 : Int)⟩ : PInt)).toQ ≤ ((⟨(0 : Int)⟩ : PInt)).toQ
      exact le_refl _
  | (m + 1), U => by
      show wfI ((atanCoefP k).add ((U.neg).mul (atanPolyP (k + 1) m U)))
      exact wfI_add (wfI_packQI (validQI_const _)) (wfI_mul _ _)

/-- The exact `QI` polynomial is monotone in the interval (containment). -/
theorem covers_atanPolyQI_mono (k : Nat) : ∀ (m : Nat) {W V : QI},
    covers W V = true → W.lo.toQ ≤ W.hi.toQ → V.lo.toQ ≤ V.hi.toQ →
      covers (atanPolyQI k m W) (atanPolyQI k m V) = true
  | 0, W, V, _, _, _ => covers_refl _
  | (m + 1), W, V, h, hW, hV => by
      show covers ((atanCoefQI k).add ((W.neg).mul (atanPolyQI (k + 1) m W)))
        ((atanCoefQI k).add ((V.neg).mul (atanPolyQI (k + 1) m V))) = true
      exact covers_add_QI (covers_refl _)
        (covers_mul_QI (covers_neg_QI h)
          (covers_atanPolyQI_mono (k + 1) m h hW hV)
          (validQI_neg hV) (validQI_atanPolyQI (k + 1) m V))

theorem covers_lo_le {P : PQI} {I : QI} (h : covers P.toQI I = true) :
    P.toQI.lo.toQ ≤ I.lo.toQ := by
  rw [covers, Bool.and_eq_true] at h
  exact (toQ_le _ _).mp h.1

theorem covers_hi_le {P : PQI} {I : QI} (h : covers P.toQI I = true) :
    I.hi.toQ ≤ P.toQI.hi.toQ := by
  rw [covers, Bool.and_eq_true] at h
  exact (toQ_le _ _).mp h.2

/-- **Packed lower bound of the order-19 window at a nonnegative grid point.** -/
def pAtanLoPoly (s : PInt) : PInt :=
  let S : PQI := ⟨s, s⟩
  (S.mul (atanPolyP 0 10 (S.mul S))).lo

/-- **Packed upper bound of the order-17 window at a nonnegative grid point.** -/
def pAtanHiPoly (s : PInt) : PInt :=
  let S : PQI := ⟨s, s⟩
  (S.mul (atanPolyP 0 9 (S.mul S))).hi

theorem toQ_mul_QR (a b : QR) : (QR.mul a b).toQ = a.toQ * b.toQ := toQ_mul a b

/-- The lower channel of a point-interval product against a valid interval. -/
theorem pMulPoint_lo_le (s : PInt) (hs : 0 ≤ s.toQ) (P : PQI)
    (hPval : P.lo.toQ ≤ P.hi.toQ) {q : ℚ} (hP : P.lo.toQ ≤ q) :
    ((⟨s, s⟩ : PQI).mul P).lo.toQ ≤ s.toQ * q := by
  have h1 := PQI.mul_lo_le (⟨s, s⟩ : PQI) P
  rw [PQI.toQI_lo] at h1
  refine h1.trans ?_
  have hmin : min4 (s.toQ * P.lo.toQ) (s.toQ * P.hi.toQ) (s.toQ * P.lo.toQ) (s.toQ * P.hi.toQ)
      = s.toQ * P.lo.toQ := by
    simp only [min4, min_eq_left (mul_le_mul_of_nonneg_left hPval hs), min_self]
  rw [hmin]
  exact mul_le_mul_of_nonneg_left hP hs

/-- The upper channel of a point-interval product against a valid interval. -/
theorem le_pMulPoint_hi (s : PInt) (hs : 0 ≤ s.toQ) (P : PQI)
    (hPval : P.lo.toQ ≤ P.hi.toQ) {q : ℚ} (hP : q ≤ P.hi.toQ) :
    s.toQ * q ≤ ((⟨s, s⟩ : PQI).mul P).hi.toQ := by
  have h1 := PQI.le_mul_hi (⟨s, s⟩ : PQI) P
  rw [PQI.toQI_hi] at h1
  refine (mul_le_mul_of_nonneg_left hP hs).trans ?_
  have hmax : max4 (s.toQ * P.lo.toQ) (s.toQ * P.hi.toQ) (s.toQ * P.lo.toQ) (s.toQ * P.hi.toQ)
      = s.toQ * P.hi.toQ := by
    simp only [max4, max_eq_right (mul_le_mul_of_nonneg_left hPval hs), max_self]
  rw [hmax] at h1
  exact h1

theorem pAtanLoPoly_le (s : PInt) (hs : 0 ≤ s.toQ) :
    (pAtanLoPoly s).toQ ≤ atanNLoQ' s.toQ := by
  have hUval : (QI.const (QR.mul s.toQR s.toQR)).lo.toQ
      ≤ (QI.const (QR.mul s.toQR s.toQR)).hi.toQ := le_refl _
  have h1 : covers (atanPolyP 0 10 ((⟨s, s⟩ : PQI).mul ⟨s, s⟩)).toQI
      (atanPolyQI 0 10 (QI.const (QR.mul s.toQR s.toQR))) = true :=
    covers_trans
      (covers_atanPolyP 0 10 _ _ (covers_refl _) (wfI_toQI (wfI_mul (⟨s, s⟩ : PQI) ⟨s, s⟩)))
      (covers_atanPolyQI_mono 0 10 (covers_mul_point s s)
        (wfI_toQI (wfI_mul (⟨s, s⟩ : PQI) ⟨s, s⟩)) hUval)
  have hPlo : (atanPolyP 0 10 ((⟨s, s⟩ : PQI).mul ⟨s, s⟩)).lo.toQ
      ≤ atanPolyQ 0 10 (s.toQ * s.toQ) := by
    have h4 := covers_lo_le h1
    have h3 : (atanPolyQI 0 10 (QI.const (QR.mul s.toQR s.toQR))).lo.toQ
        = atanPolyQ 0 10 ((QR.mul s.toQR s.toQR).toQ) :=
      congrArg QInterval.lo (toQI_atanPolyQI_const 0 10 (QR.mul s.toQR s.toQR))
    rw [h3, toQ_mul_QR, PInt.toQR_toQ] at h4
    rw [PQI.toQI_lo] at h4
    exact h4
  have hPval : (atanPolyP 0 10 ((⟨s, s⟩ : PQI).mul ⟨s, s⟩)).lo.toQ
      ≤ (atanPolyP 0 10 ((⟨s, s⟩ : PQI).mul ⟨s, s⟩)).hi.toQ :=
    wfI_atanPolyP 0 10 ((⟨s, s⟩ : PQI).mul ⟨s, s⟩)
  have h2 := pMulPoint_lo_le s hs (atanPolyP 0 10 ((⟨s, s⟩ : PQI).mul ⟨s, s⟩))
    hPval hPlo
  calc (pAtanLoPoly s).toQ
      = ((⟨s, s⟩ : PQI).mul (atanPolyP 0 10 ((⟨s, s⟩ : PQI).mul ⟨s, s⟩))).lo.toQ := rfl
    _ ≤ s.toQ * atanPolyQ 0 10 (s.toQ * s.toQ) := h2
    _ = atanNLoQ' s.toQ := (atanNLoQ'_eq_poly s.toQ).symm

theorem pAtanHiPoly_ge (s : PInt) (hs : 0 ≤ s.toQ) :
    atanNHiQ' s.toQ ≤ (pAtanHiPoly s).toQ := by
  have hUval : (QI.const (QR.mul s.toQR s.toQR)).lo.toQ
      ≤ (QI.const (QR.mul s.toQR s.toQR)).hi.toQ := le_refl _
  have h1 : covers (atanPolyP 0 9 ((⟨s, s⟩ : PQI).mul ⟨s, s⟩)).toQI
      (atanPolyQI 0 9 (QI.const (QR.mul s.toQR s.toQR))) = true :=
    covers_trans
      (covers_atanPolyP 0 9 _ _ (covers_refl _) (wfI_toQI (wfI_mul (⟨s, s⟩ : PQI) ⟨s, s⟩)))
      (covers_atanPolyQI_mono 0 9 (covers_mul_point s s)
        (wfI_toQI (wfI_mul (⟨s, s⟩ : PQI) ⟨s, s⟩)) hUval)
  have hPhi : atanPolyQ 0 9 (s.toQ * s.toQ)
      ≤ (atanPolyP 0 9 ((⟨s, s⟩ : PQI).mul ⟨s, s⟩)).hi.toQ := by
    have h4 := covers_hi_le h1
    have h3 : (atanPolyQI 0 9 (QI.const (QR.mul s.toQR s.toQR))).hi.toQ
        = atanPolyQ 0 9 ((QR.mul s.toQR s.toQR).toQ) :=
      congrArg QInterval.hi (toQI_atanPolyQI_const 0 9 (QR.mul s.toQR s.toQR))
    rw [h3, toQ_mul_QR, PInt.toQR_toQ] at h4
    rw [PQI.toQI_hi] at h4
    exact h4
  have hPval : (atanPolyP 0 9 ((⟨s, s⟩ : PQI).mul ⟨s, s⟩)).lo.toQ
      ≤ (atanPolyP 0 9 ((⟨s, s⟩ : PQI).mul ⟨s, s⟩)).hi.toQ :=
    wfI_atanPolyP 0 9 ((⟨s, s⟩ : PQI).mul ⟨s, s⟩)
  have h2 := le_pMulPoint_hi s hs (atanPolyP 0 9 ((⟨s, s⟩ : PQI).mul ⟨s, s⟩))
    hPval hPhi
  calc atanNHiQ' s.toQ
      = s.toQ * atanPolyQ 0 9 (s.toQ * s.toQ) := atanNHiQ'_eq_poly s.toQ
    _ ≤ ((⟨s, s⟩ : PQI).mul (atanPolyP 0 9 ((⟨s, s⟩ : PQI).mul ⟨s, s⟩))).hi.toQ := h2
    _ = (pAtanHiPoly s).toQ := rfl

/-! ## The guarded packed value bracket (`0 ≤ lo ≤ hi < 1`) -/

/-- `0` on the packed grid. -/
def pZero : PInt := ⟨(0 : Int)⟩

theorem pZero_toQ : pZero.toQ = 0 := by
  show ((0 : Int) : ℚ) / (pS : ℚ) = 0
  simp

/-- The value-side guard of the native `atan` node: `-1 < lo` and `hi < 1`
(the open interval, so every branch test of `atanPtLoQR`/`atanPtHiQR` is
decided by the sign of the endpoint alone). -/
def pAtanValOK (V : PQI) : Bool := PInt.lt pNegOne V.lo && PInt.lt V.hi pOne

theorem pAtanValOK_lo {V : PQI} (h : pAtanValOK V = true) : -1 < V.lo.toQ := by
  rw [pAtanValOK, Bool.and_eq_true] at h
  have h1 : pNegOne.toQ < V.lo.toQ := (PInt.toQ_lt pNegOne V.lo).mp h.1
  rwa [pNegOne_toQ] at h1

theorem pAtanValOK_hi {V : PQI} (h : pAtanValOK V = true) : V.hi.toQ < 1 := by
  rw [pAtanValOK, Bool.and_eq_true] at h
  have h2 : V.hi.toQ < pOne.toQ := (PInt.toQ_lt V.hi pOne).mp h.2
  rwa [pOne_toQ] at h2

theorem atanNLoQ'_neg (s : ℚ) : atanNLoQ' (-s) = -atanNLoQ' s := by
  rw [atanNLoQ'_eq_poly, atanNLoQ'_eq_poly]
  ring

theorem atanNHiQ'_neg (s : ℚ) : atanNHiQ' (-s) = -atanNHiQ' s := by
  rw [atanNHiQ'_eq_poly, atanNHiQ'_eq_poly]
  ring

theorem toQ_dNegOne : (QR.neg dOne).toQ = -1 := by
  rw [toQ_neg, toQ_dOne]

/-- `-Hi(|s|)` is below `atanNHiQ' s` for `s ≤ 0` (odd extension). -/
theorem neg_pAtanHiPoly_le {s : PInt} (hs : s.toQ ≤ 0) :
    ((pAtanHiPoly s.neg).neg).toQ ≤ atanNHiQ' s.toQ := by
  have hnn : 0 ≤ (s.neg).toQ := by rw [PInt.toQ_neg]; linarith
  have h := pAtanHiPoly_ge s.neg hnn
  rw [PInt.toQ_neg] at h
  have hodd := atanNHiQ'_neg s.toQ
  rw [hodd] at h
  calc ((pAtanHiPoly s.neg).neg).toQ = -(pAtanHiPoly s.neg).toQ := PInt.toQ_neg _
    _ ≤ atanNHiQ' s.toQ := by linarith

/-- `-Lo(|s|)` is above `atanNLoQ' s` for `s ≤ 0` (odd extension). -/
theorem neg_pAtanLoPoly_le {s : PInt} (hs : s.toQ ≤ 0) :
    atanNLoQ' s.toQ ≤ ((pAtanLoPoly s.neg).neg).toQ := by
  have hnn : 0 ≤ (s.neg).toQ := by rw [PInt.toQ_neg]; linarith
  have h := pAtanLoPoly_le s.neg hnn
  rw [PInt.toQ_neg] at h
  have hodd := atanNLoQ'_neg s.toQ
  rw [hodd] at h
  calc atanNLoQ' s.toQ ≤ -(pAtanLoPoly s.neg).toQ := by linarith
    _ = ((pAtanLoPoly s.neg).neg).toQ := (PInt.toQ_neg _).symm

/-- **Packed `atan` value bracket** with sign dispatch: `[Lo(lo), Hi(hi)]` for a
nonnegative box, `[-Hi(|lo|), Hi(hi)]` for a box straddling `0`, and
`[-Hi(|lo|), -Lo(|hi|)]` for a negative box — the three `atanValueWide`
branch combinations the guard admits. -/
def pAtanValueP (V : PQI) : PQI :=
  if PInt.le pZero V.lo then ⟨pAtanLoPoly V.lo, pAtanHiPoly V.hi⟩
  else if PInt.le pZero V.hi then ⟨(pAtanHiPoly V.lo.neg).neg, pAtanHiPoly V.hi⟩
  else ⟨(pAtanHiPoly V.lo.neg).neg, (pAtanLoPoly V.hi.neg).neg⟩

/-- The branch tests of `atanPtLoQR` on a point `q` with `q < 1`. -/
theorem atanPtLoQR_of_lt_one {q : QR} (h1 : q.toQ < 1) :
    atanPtLoQR q
      = if dZero.le q = true then atanNLoQR q
        else if (QR.neg dOne).le q = true then atanNHiQR q
        else QR.sub (atanNLoQR (QR.inv (QR.neg q))) qHalfPiHiR := by
  unfold atanPtLoQR
  rw [if_neg (by
    intro h
    have h' := (toQ_le dOne q).mp h
    rw [toQ_dOne] at h'
    linarith)]

/-- The branch tests of `atanPtHiQR` on a point `q` with `q < 1`. -/
theorem atanPtHiQR_of_lt_one {q : QR} (h1 : q.toQ < 1) :
    atanPtHiQR q
      = if dZero.le q = true then atanNHiQR q
        else if (QR.neg dOne).le q = true then atanNLoQR q
        else QR.sub (atanNHiQR (QR.inv (QR.neg q))) qHalfPiLoR := by
  unfold atanPtHiQR
  rw [if_neg (by
    intro h
    have h' := (toQ_le dOne q).mp h
    rw [toQ_dOne] at h'
    linarith)]

/-- **Value-channel dominance** on the guard `-1 < lo`, `hi < 1`. -/
theorem covers_pAtanValueP {V : PQI} (hV : wfI V) (hOK : pAtanValOK V = true) :
    covers (pAtanValueP V).toQI (atanValueWide V.toQI) = true := by
  have hlo := pAtanValOK_lo hOK
  have hhi := pAtanValOK_hi hOK
  have hV' : V.lo.toQ ≤ V.hi.toQ := hV
  have hhi1 : (V.toQI.hi).toQ < 1 := by rw [PQI.toQI_hi]; exact hhi
  have hlo1 : (V.toQI.lo).toQ < 1 := by rw [PQI.toQI_lo]; linarith
  have hLm1 : ((QR.neg dOne).le (V.toQI.lo)) = true := by
    rw [toQ_le, toQ_dNegOne, PQI.toQI_lo]
    exact le_of_lt hlo
  by_cases hp0 : PInt.le pZero V.lo = true
  · -- nonnegative box: branch 2 / branch 2
    have hp : 0 ≤ V.lo.toQ := by
      have := (PInt.toQ_le pZero V.lo).mp hp0
      rwa [pZero_toQ] at this
    have hp' : 0 ≤ V.hi.toQ := le_trans hp hV'
    have hL2 : (dZero.le (V.toQI.lo)) = true :=
      (toQ_le dZero (V.toQI.lo)).mpr (by rw [toQ_dZero, PQI.toQI_lo]; exact hp)
    have hH2 : (dZero.le (V.toQI.hi)) = true :=
      (toQ_le dZero (V.toQI.hi)).mpr (by rw [toQ_dZero, PQI.toQI_hi]; exact hp')
    have hdef : pAtanValueP V = ⟨pAtanLoPoly V.lo, pAtanHiPoly V.hi⟩ := by
      rw [pAtanValueP, if_pos hp0]
    rw [hdef]
    unfold atanValueWide
    rw [covers, Bool.and_eq_true]
    constructor
    · rw [toQ_le, atanPtLoQR_of_lt_one hlo1, if_pos hL2, toQ_atanNLoQR, PQI.toQI_lo,
        PQI.toQI_lo]
      exact pAtanLoPoly_le V.lo hp
    · rw [toQ_le, atanPtHiQR_of_lt_one hhi1, if_pos hH2, toQ_atanNHiQR, PQI.toQI_hi,
        PQI.toQI_hi]
      exact pAtanHiPoly_ge V.hi hp'
  · -- `lo < 0`: the low end is branch 3
    have hn : V.lo.toQ < 0 := by
      by_contra hc
      push_neg at hc
      exact hp0 ((PInt.toQ_le pZero V.lo).mpr (by rw [pZero_toQ]; exact hc))
    have hL3 : (dZero.le (V.toQI.lo)) = false := by
      cases h : dZero.le (V.toQI.lo)
      · rfl
      · exfalso
        have := (toQ_le dZero (V.toQI.lo)).mp h
        rw [toQ_dZero, PQI.toQI_lo] at this
        linarith
    have hlowP : ((pAtanHiPoly V.lo.neg).neg).toQ ≤ atanNHiQ' V.lo.toQ :=
      neg_pAtanHiPoly_le (s := V.lo) (le_of_lt hn)
    by_cases hpz : PInt.le pZero V.hi = true
    · -- straddling: branch 3 / branch 2
      have hp : 0 ≤ V.hi.toQ := by
        have := (PInt.toQ_le pZero V.hi).mp hpz
        rwa [pZero_toQ] at this
      have hH2 : (dZero.le (V.toQI.hi)) = true :=
        (toQ_le dZero (V.toQI.hi)).mpr (by rw [toQ_dZero, PQI.toQI_hi]; exact hp)
      have hdef : pAtanValueP V
          = ⟨(pAtanHiPoly V.lo.neg).neg, pAtanHiPoly V.hi⟩ := by
        rw [pAtanValueP, if_neg hp0, if_pos hpz]
      rw [hdef]
      unfold atanValueWide
      rw [covers, Bool.and_eq_true]
      constructor
      · rw [toQ_le, atanPtLoQR_of_lt_one hlo1, if_neg (by rw [hL3]; decide),
          if_pos hLm1, toQ_atanNHiQR, PQI.toQI_lo, PQI.toQI_lo]
        show ((pAtanHiPoly V.lo.neg).neg).toQ ≤ atanNHiQ' V.lo.toQ
        exact hlowP
      · rw [toQ_le, atanPtHiQR_of_lt_one hhi1, if_pos hH2, toQ_atanNHiQR,
          PQI.toQI_hi, PQI.toQI_hi]
        show (pAtanHiPoly V.hi).toQ ≥ atanNHiQ' V.hi.toQ
        exact pAtanHiPoly_ge V.hi hp
    · -- negative box: branch 3 / branch 3
      have hn2 : V.hi.toQ < 0 := by
        by_contra hc
        push_neg at hc
        exact hpz ((PInt.toQ_le pZero V.hi).mpr (by rw [pZero_toQ]; exact hc))
      have hH3 : (dZero.le (V.toQI.hi)) = false := by
        cases h : dZero.le (V.toQI.hi)
        · rfl
        · exfalso
          have := (toQ_le dZero (V.toQI.hi)).mp h
          rw [toQ_dZero, PQI.toQI_hi] at this
          linarith
      have hHm1 : ((QR.neg dOne).le (V.toQI.hi)) = true := by
        rw [toQ_le, toQ_dNegOne, PQI.toQI_hi]
        linarith
      have hdef : pAtanValueP V
          = ⟨(pAtanHiPoly V.lo.neg).neg, (pAtanLoPoly V.hi.neg).neg⟩ := by
        rw [pAtanValueP, if_neg hp0, if_neg hpz]
      have hupP : atanNLoQ' V.hi.toQ ≤ ((pAtanLoPoly V.hi.neg).neg).toQ :=
      neg_pAtanLoPoly_le (s := V.hi) (le_of_lt hn2)
      rw [hdef]
      unfold atanValueWide
      rw [covers, Bool.and_eq_true]
      constructor
      · rw [toQ_le, atanPtLoQR_of_lt_one hlo1, if_neg (by rw [hL3]; decide),
          if_pos hLm1, toQ_atanNHiQR, PQI.toQI_lo, PQI.toQI_lo]
        show ((pAtanHiPoly V.lo.neg).neg).toQ ≤ atanNHiQ' V.lo.toQ
        exact hlowP
      · rw [toQ_le, atanPtHiQR_of_lt_one hhi1, if_neg (by rw [hH3]; decide),
          if_pos hHm1, toQ_atanNLoQR]
        show atanNLoQ' V.hi.toQR.toQ ≤ ((pAtanLoPoly V.hi.neg).neg).toQR.toQ
        rw [PInt.toQR_toQ, PInt.toQR_toQ]
        exact hupP

/-! ## The exact `atanFirst` delegation (`atanSqMin` antitone) -/

/-- `atanSqMin` is antitone under containment (both intervals valid). -/
theorem atanSqMin_mono {I J : QI} (h : covers I J = true)
    (hIv : I.lo.toQ ≤ I.hi.toQ) (hJv : J.lo.toQ ≤ J.hi.toQ) :
    (atanSqMin I).toQ ≤ (atanSqMin J).toQ := by
  have hlo : I.lo.toQ ≤ J.lo.toQ := (toQ_le _ _).mp (by
    rw [covers, Bool.and_eq_true] at h; exact h.1)
  have hhi : J.hi.toQ ≤ I.hi.toQ := (toQ_le _ _).mp (by
    rw [covers, Bool.and_eq_true] at h; exact h.2)
  by_cases hst : (I.lo.le dZero && QR.le dZero I.hi) = true
  · have h1 : (atanSqMin I).toQ = 0 := by
      rw [atanSqMin, if_pos hst, toQ_dZero]
    rw [h1]
    exact atanSqMin_nonneg J
  · have hIsign : 0 < I.lo.toQ ∨ I.hi.toQ < 0 := by
      by_contra hc
      push_neg at hc
      apply hst
      rw [Bool.and_eq_true]
      exact ⟨(toQ_le _ _).mpr (by rw [toQ_dZero]; linarith),
             (toQ_le _ _).mpr (by rw [toQ_dZero]; linarith)⟩
    have hJst : (J.lo.le dZero && QR.le dZero J.hi) = false := by
      cases h : (J.lo.le dZero && QR.le dZero J.hi)
      · rfl
      · exfalso
        have hJ0 : J.lo.toQ ≤ 0 := (toQ_le _ _).mp (Bool.and_eq_true_iff.mp h).1 |>.trans_eq toQ_dZero
        have hJ1 : 0 ≤ J.hi.toQ := by
          have := (toQ_le _ _).mp (Bool.and_eq_true_iff.mp h).2
          rwa [toQ_dZero] at this
        rcases hIsign with hp | hn
        · linarith
        · linarith
    have hIeq : (atanSqMin I).toQ = min (I.lo.toQ * I.lo.toQ) (I.hi.toQ * I.hi.toQ) := by
      rw [atanSqMin, if_neg hst, toQ_min, toQ_mul, toQ_mul]
    have hJeq : (atanSqMin J).toQ = min (J.lo.toQ * J.lo.toQ) (J.hi.toQ * J.hi.toQ) := by
      rw [atanSqMin, if_neg (by rw [hJst]; decide), toQ_min, toQ_mul, toQ_mul]
    rw [hIeq, hJeq]
    rcases hIsign with hp | hn
    · rw [min_eq_left (by nlinarith : I.lo.toQ * I.lo.toQ ≤ I.hi.toQ * I.hi.toQ),
          min_eq_left (by nlinarith : J.lo.toQ * J.lo.toQ ≤ J.hi.toQ * J.hi.toQ)]
      nlinarith
    · rw [min_eq_right (by nlinarith : I.hi.toQ * I.hi.toQ ≤ I.lo.toQ * I.lo.toQ),
          min_eq_right (by nlinarith : J.hi.toQ * J.hi.toQ ≤ J.lo.toQ * J.lo.toQ)]
      nlinarith

theorem atanR_nonneg (V : QI) : 0 ≤ (atanR V).toQ := by
  rw [toQ_atanR]
  have h1 : (0 : ℚ) ≤ max V.lo.toQ (-V.lo.toQ) := by
    rcases le_total 0 V.lo.toQ with h | h
    · exact le_trans h (le_max_left _ _)
    · exact le_trans (by linarith : (0 : ℚ) ≤ -V.lo.toQ) (le_max_right _ _)
  exact le_trans h1 (le_max_left _ _)

/-- **`atanFirst` is monotone under containment**: the packed `packQI` of the
covering interval's bracket contains the covered interval's bracket. -/
theorem covers_atanFirst {V : PQI} {W : QI} (h : covers V.toQI W = true) (hV : wfI V)
    (hW : W.lo.toQ ≤ W.hi.toQ) :
    covers (packQI (atanFirstRaw V.toQI)).toQI (atanFirst W) = true := by
  have hR : (atanR W).toQ ≤ (atanR (V.toQI)).toQ := atanR_mono h hW
  have hmSq : (atanSqMin (V.toQI)).toQ ≤ (atanSqMin W).toQ :=
    atanSqMin_mono h (wfI_toQI hV) hW
  have hraw : covers (atanFirstRaw V.toQI) (atanFirstRaw W) = true := by
    rw [covers, Bool.and_eq_true]
    constructor
    · rw [toQ_le, atanFirstRaw_lo_toQ, atanFirstRaw_lo_toQ]
      exact inv_le_inv_pos (by nlinarith [sq_nonneg (atanR W).toQ, atanR_nonneg W])
        (by nlinarith [sq_nonneg (atanR W).toQ, atanR_nonneg W])
    · rw [toQ_le, atanFirstRaw_hi_toQ, atanFirstRaw_hi_toQ]
      exact inv_le_inv_pos (by nlinarith [atanSqMin_nonneg (V.toQI)]) (by nlinarith)
  exact covers_roundQI_p (covers_trans (covers_packQI _) hraw)

/-! ## The constant second channel and the native `atan` jet -/

/-- `13/20` rounded up on the packed grid. -/
def pCap2 : PInt := (packQI (QI.const dCap)).hi

theorem dCap_le_pCap2 : dCap.toQ ≤ pCap2.toQ := by
  have h := covers_hi_le (covers_packQI (QI.const dCap))
  rwa [show (QI.const dCap).hi = dCap from rfl, PQI.toQI_hi] at h

/-- The symmetric constant second-channel bracket `[-13/20, 13/20]`. -/
def pCapSym : PQI := ⟨pCap2.neg, pCap2⟩

theorem atanWideBQR_nonneg (V : QI) : 0 ≤ (atanWideBQR V).toQ := by
  have hR : 0 ≤ (atanR V).toQ := atanR_nonneg V
  have hm : 0 ≤ (atanSqMin V).toQ := atanSqMin_nonneg V
  rcases htest : (atanR V).le dOne with _ | _
  · rw [toQ_atanWideBQR_of_gt htest]
    exact le_min (inv_nonneg.mpr (by linarith)) (by norm_num)
  · rw [toQ_atanWideBQR_of_le htest]
    refine le_min ?_ (by norm_num)
    have hden : (0:ℚ) < (1 + (atanR V).toQ * (atanR V).toQ) * (1 + (atanSqMin V).toQ) := by
      nlinarith [sq_nonneg (atanR V).toQ]
    have he : 2 * (atanR V).toQ
        / ((1 + (atanR V).toQ * (atanR V).toQ) * (1 + (atanSqMin V).toQ))
        = 2 * (atanR V).toQ
          * (((1 + (atanR V).toQ * (atanR V).toQ) * (1 + (atanSqMin V).toQ))⁻¹) := by
      rw [div_eq_mul_inv]
    rw [he]
    exact mul_nonneg (by nlinarith) (inv_nonneg.mpr (le_of_lt hden))

theorem validQI_atanSecondWide (V : QI) :
    (atanSecondWide V).lo.toQ ≤ (atanSecondWide V).hi.toQ := by
  have hb0 : 0 ≤ (atanWideBQR V).toQ := atanWideBQR_nonneg V
  have hv : (atanSecondWideRaw V).lo.toQ ≤ (atanSecondWideRaw V).hi.toQ := by
    rw [show (atanSecondWideRaw V).lo.toQ = -(atanWideBQR V).toQ from by
      rw [show (atanSecondWideRaw V).lo = (atanWideBQR V).neg from rfl, toQ_neg],
      show (atanSecondWideRaw V).hi.toQ = (atanWideBQR V).toQ from rfl]
    linarith
  show (roundQI (atanSecondWideRaw V)).lo.toQ ≤ (roundQI (atanSecondWideRaw V)).hi.toQ
  exact validQI_roundQI hv

/-- The constant bracket contains the kit's wide second channel. -/
theorem covers_pCapSym_atanSecondWide (W : QI) :
    covers pCapSym.toQI (atanSecondWide W) = true := by
  apply covers_roundQI_p
  have hb : (atanWideBQR W).toQ ≤ pCap2.toQ :=
    le_trans (by
      unfold atanWideBQR
      split <;> (rw [toQ_min]; exact min_le_right _ _)) dCap_le_pCap2
  rw [covers, Bool.and_eq_true]
  constructor
  · rw [toQ_le, PQI.toQI_lo]
    show pCap2.neg.toQ ≤ (atanSecondWideRaw W).lo.toQ
    rw [show (atanSecondWideRaw W).lo.toQ = -(atanWideBQR W).toQ from by
      rw [show (atanSecondWideRaw W).lo = (atanWideBQR W).neg from rfl, toQ_neg],
      PInt.toQ_neg]
    linarith
  · rw [toQ_le, PQI.toQI_hi]
    show (atanSecondWideRaw W).hi.toQ ≤ pCap2.toQ
    rw [show (atanSecondWideRaw W).hi.toQ = (atanWideBQR W).toQ from rfl]
    exact hb

/-- **The packed native `atan` jet**: packed value bracket, exact `atanFirst`
brackets (packed outward) and the constant second bracket. -/
def pAtanNativeJet {n : Nat} (w : Fin n → PInt) (A : PJet n) : PJet n :=
  let VB := pVB w A
  let PA : Fin n → PQI := fun i => pPB w A i
  let UFv : PQI := packQI (atanFirstRaw A.v.toQI)
  let UFb : PQI := packQI (atanFirstRaw VB.toQI)
  { v := pAtanValueP A.v
    g := fun i => UFv.mul (A.g i)
    e := fun i j => (((pCapSym.mul (PA j)).mul (PA i)).add (UFb.mul (A.e i j))) }

set_option maxHeartbeats 2000000 in
/-- **The native `atan` jet dominates the kit's wide `atan` step.** -/
theorem coversJet_pAtanNativeJet {n : Nat} (w : Fin n → QR) (wp : Fin n → PInt) (A : PJet n)
    (hW : ∀ i, (w i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (w i).toQ) (hA : wfP A)
    (hOK : pAtanValOK A.v = true) :
    coversJet (pAtanNativeJet wp A).toJet (NLI6.dAtanWide w A.toJet) = true := by
  have hAval : wfJet A.toJet := wfJet_toJet A hA
  have hVBcov : covers (pVB wp A).toQI (NLI6.dVB w A.toJet) = true :=
    covers_pVB_dom w wp A hW hw hA
  have hVBval : (NLI6.dVB w A.toJet).lo.toQ ≤ (NLI6.dVB w A.toJet).hi.toQ :=
    dVB_valid w A.toJet hw hAval
  have hVBp : wfI (pVB wp A) := wfI_of_toQI (wfI_of_covers hVBcov hVBval)
  unfold coversJet PJet.toJet pAtanNativeJet NLI6.dAtanWide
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
        have h1 : covers (((pCapSym.mul (pPB wp A j)).mul (pPB wp A i))).toQI
            ((((atanSecondWide (NLI6.dVB w A.toJet)).mul (NLI6.dPB w A.toJet j)).mul
              (NLI6.dPB w A.toJet i))) = true :=
          PQI.covers_mul
            (PQI.covers_mul (covers_pCapSym_atanSecondWide (NLI6.dVB w A.toJet))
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

#print axioms atanNLoQ'_eq_poly
#print axioms atanNHiQ'_eq_poly
#print axioms covers_atanPolyP
#print axioms toQI_atanPolyQI_const

end Packed
end Kepler.Text.TaylorCert
