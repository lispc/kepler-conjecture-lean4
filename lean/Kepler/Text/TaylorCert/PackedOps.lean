/-
Kepler.Text.TaylorCert.PackedOps — lane `taylor-cert-packed-checker-w1` (2026-12-02).

**Packed interval operations and their outward-rounding containment lemmas.**

Every operation mirrors one `QI` operation of the landed kit (`QI.add`,
`QI.sub`, `QI.mul`, `QI.inv`, plus the scalar products `QR.mul`/`QR.add` used by
`dSum2`/`dErr`) and is proved to *contain* it (`covers_*`): the packed result's
exact rational image is an outer interval of the exact rational result computed
on the images of the inputs.

Rounding is one-sided per endpoint: `pFloor` on lows (`pFloor_le`) and
`pCeil` on highs (`le_pCeil`), both via `Int.ediv` with positive divisor
`2^S`.  `min4_mono`/`max4_mono` give interval-multiplication monotonicity,
which is what lets the four-term `dMul` grouping compose through packed
sub-expressions.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.PackedArith

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Int
open Kepler.Text.TaylorSecond.HOL2 (roundB roundB_pos)
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI roundQI toQI_roundQI toQI_add toQI_sub toQI_neg toQI_mul toQI_inv
   toQ_le toQ_lt toQ_add toQ_sub toQ_neg toQ_mul toQ_inv toQ_min toQ_max
   toQ_dZero toQI_iabs dZero dOne dTwo dZeroI dInvOK)

set_option autoImplicit false

/-! ## Scalar operations (upper bounds for nonnegative sums) -/

/-- `2^(2S)` as an `Int` (reciprocal scale). -/
def pS2 : Int := (pS : Int) * (pS : Int)

theorem pS2_pos : (0 : Int) < pS2 := by
  have h : (0 : Int) < (pS : Int) := by exact_mod_cast (by norm_num [pS] : (0:Nat) < pS)
  exact mul_pos h h

theorem pS2_cast : ((pS2 : Int) : ℚ) = (pS : ℚ) * (pS : ℚ) := by
  simp only [pS2]; push_cast; ring

/-- `ceil(n/2)`. -/
def cdiv2 (n : Int) : Int := -Int.ediv (-n) 2

theorem cdiv2_eq (n : Int) : ((cdiv2 n : Int) : ℚ) = ⌈(n : ℚ) / 2⌉ := by
  have h := Kepler.Text.TaylorSecond.Wt0Jet.ediv_eq_floor (-n) 1
  have h' : ((Int.ediv (-n) 2 : Int) : ℚ) = ⌊(-(n : ℚ)) / 2⌋ := by
    convert h using 2 <;> norm_num
  rw [show ((cdiv2 n : Int) : ℚ) = -((Int.ediv (-n) 2 : Int) : ℚ) by
    simp only [cdiv2]; push_cast; ring]
  rw [h']
  rw [show (-(n : ℚ)) / 2 = -((n : ℚ) / 2) by ring, Int.floor_neg]
  push_cast
  ring

theorem le_cdiv2 (n : Int) : (n : ℚ) / 2 ≤ (cdiv2 n : ℚ) := by
  rw [cdiv2_eq]; exact Int.le_ceil _

namespace PInt

/-- Outward upper product: `ceil(a·b / 2^S)` (for nonnegative products). -/
def mulUp (a b : PInt) : PInt := ⟨pCeil (a.n * b.n)⟩

/-- Outward upper half: `ceil(a/2)` (for nonnegative `a`). -/
def halfUp (a : PInt) : PInt := ⟨cdiv2 a.n⟩

/-- `|I|` upper bound, `max hi (-lo)` (exact on the grid). -/
def iabsUp (I : PQI) : PInt := if I.hi.n ≤ -I.lo.n then ⟨-I.lo.n⟩ else ⟨I.hi.n⟩

theorem toQ_mulUp (a b : PInt) : a.toQ * b.toQ ≤ (a.mulUp b).toQ := by
  have h1 : ((a.n * b.n : Int) : ℚ) / (pS : ℚ) ≤ ((pCeil (a.n * b.n) : Int) : ℚ) :=
    le_pCeil (a.n * b.n)
  have h2 : ((a.n * b.n : Int) : ℚ) / (pS : ℚ) / (pS : ℚ)
      ≤ ((pCeil (a.n * b.n) : Int) : ℚ) / (pS : ℚ) :=
    div_le_div_of_nonneg_right h1 (le_of_lt pS_pos)
  calc a.toQ * b.toQ = ((a.n * b.n : Int) : ℚ) / (pS : ℚ) / (pS : ℚ) := by
        simp only [toQ]; push_cast; field_simp
    _ ≤ ((pCeil (a.n * b.n) : Int) : ℚ) / (pS : ℚ) := h2
    _ = (a.mulUp b).toQ := by simp only [mulUp, toQ]

theorem toQ_halfUp (a : PInt) : a.toQ / 2 ≤ (a.halfUp).toQ := by
  have h1 : (a.n : ℚ) / 2 ≤ ((cdiv2 a.n : Int) : ℚ) := le_cdiv2 a.n
  have h2 : (a.n : ℚ) / 2 / (pS : ℚ) ≤ ((cdiv2 a.n : Int) : ℚ) / (pS : ℚ) :=
    div_le_div_of_nonneg_right h1 (le_of_lt pS_pos)
  calc a.toQ / 2 = (a.n : ℚ) / 2 / (pS : ℚ) := by simp only [toQ]; try ring
    _ ≤ ((cdiv2 a.n : Int) : ℚ) / (pS : ℚ) := h2
    _ = (a.halfUp).toQ := by simp only [halfUp, toQ]

theorem mulUp_mono_left {a a' : PInt} (h : a.n ≤ a'.n) (b : PInt) (hb : 0 ≤ b.n) :
    (a.mulUp b).n ≤ (a'.mulUp b).n := by
  simp only [mulUp]
  exact pCeil_mono (Int.mul_le_mul_of_nonneg_right h hb)

theorem mulUp_mono_right (a : PInt) {b b' : PInt} (h : b.n ≤ b'.n) (ha : 0 ≤ a.n) :
    (a.mulUp b).n ≤ (a.mulUp b').n := by
  simp only [mulUp]
  exact pCeil_mono (Int.mul_le_mul_of_nonneg_left h ha)

theorem toQ_iabsUp (I : PQI) :
    (PInt.iabsUp I).toQ = if I.hi.n ≤ -I.lo.n then -I.lo.toQ else I.hi.toQ := by
  simp only [iabsUp, toQ]
  by_cases h : I.hi.n ≤ -I.lo.n
  · rw [if_pos h, if_pos h, Int.cast_neg, neg_div]
  · rw [if_neg h, if_neg h]

/-- `QI.iabs` in `toQ` form. -/
theorem toQ_iabs_QI (A : QI) : (A.iabs).toQ = Max.max A.hi.toQ (-A.lo.toQ) := by
  rw [toQI_iabs]
  simp only [QInterval.iabs, QI.toQI]

/-- `max |A.lo| |A.hi|` is below the packed `iabsUp` of any covering interval. -/
theorem iabs_le_iabsUp {I : PQI} {A : QI} (hlo : I.lo.toQ ≤ A.lo.toQ)
    (hhi : A.hi.toQ ≤ I.hi.toQ) : (A.iabs).toQ ≤ (PInt.iabsUp I).toQ := by
  rw [toQ_iabs_QI, toQ_iabsUp]
  by_cases h : I.hi.n ≤ -I.lo.n
  · rw [if_pos h]
    have h'' : I.hi.toQ ≤ -I.lo.toQ := by
      simp only [PInt.toQ]
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt pS_pos)
    apply max_le
    · linarith
    · linarith
  · rw [if_neg h]
    have h'' : -I.lo.toQ ≤ I.hi.toQ := by
      simp only [PInt.toQ]
      rw [← neg_div]
      apply div_le_div_of_nonneg_right _ (le_of_lt pS_pos)
      have hlt : (-I.lo.n : Int) ≤ I.hi.n := by omega
      exact_mod_cast hlt
    apply max_le
    · linarith
    · linarith

end PInt

/-! ## The `min4` / `max4` corner forms -/

/-- `min/max` of `y·m` over `y ∈ [c,d]` (restated from `QInterval.lean`). -/
theorem mul_bounds_right {c d y : ℚ} (hc : c ≤ y) (hd : y ≤ d) (m : ℚ) :
    min (c * m) (d * m) ≤ y * m ∧ y * m ≤ max (c * m) (d * m) := by
  rcases le_total 0 m with hm | hm
  · have h1 : c * m ≤ y * m := mul_le_mul_of_nonneg_right hc hm
    have h2 : y * m ≤ d * m := mul_le_mul_of_nonneg_right hd hm
    exact ⟨by rwa [min_eq_left (le_trans h1 h2)], by rwa [max_eq_right (le_trans h1 h2)]⟩
  · have h1 : d * m ≤ y * m := mul_le_mul_of_nonpos_right hd hm
    have h2 : y * m ≤ c * m := mul_le_mul_of_nonpos_right hc hm
    exact ⟨by rwa [min_eq_right (le_trans h1 h2)], by rwa [max_eq_left (le_trans h1 h2)]⟩

/-- `min/max` of `m·y` over `y ∈ [a,b]`. -/
theorem mul_bounds_left {a b x : ℚ} (ha : a ≤ x) (hb : x ≤ b) (m : ℚ) :
    min (m * a) (m * b) ≤ m * x ∧ m * x ≤ max (m * a) (m * b) := by
  have h := mul_bounds_right ha hb m
  rwa [← mul_comm m a, ← mul_comm m b, ← mul_comm m x] at h

/-- `min` of the four corner products (the `QInterval.mul` low end). -/
def min4 (a b c d : ℚ) : ℚ := min (min a b) (min c d)

/-- `max` of the four corner products. -/
def max4 (a b c d : ℚ) : ℚ := max (max a b) (max c d)

/-- Each corner product is bounded below by `min4` (restated `mul_mem_Icc`
from `QInterval.lean`, which is private there). -/
theorem min4_le_corner {a b c d x y : ℚ} (h1 : a ≤ x) (h2 : x ≤ b) (h3 : c ≤ y)
    (h4 : y ≤ d) : min4 (a * c) (a * d) (b * c) (b * d) ≤ x * y := by
  obtain ⟨hxy1, _⟩ := mul_bounds_left h3 h4 x
  obtain ⟨hxc1, _⟩ := mul_bounds_right h1 h2 c
  obtain ⟨hxd1, _⟩ := mul_bounds_right h1 h2 d
  refine le_trans ?_ hxy1
  exact le_min
    (le_trans (le_min (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_left _ _))) hxc1)
    (le_trans (le_min (le_trans (min_le_left _ _) (min_le_right _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _))) hxd1)

/-- Dual: every corner lies below `max4`. -/
theorem corner_le_max4 {a b c d x y : ℚ} (h1 : a ≤ x) (h2 : x ≤ b) (h3 : c ≤ y)
    (h4 : y ≤ d) : x * y ≤ max4 (a * c) (a * d) (b * c) (b * d) := by
  obtain ⟨_, hxy2⟩ := mul_bounds_left h3 h4 x
  obtain ⟨_, hxc2⟩ := mul_bounds_right h1 h2 c
  obtain ⟨_, hxd2⟩ := mul_bounds_right h1 h2 d
  refine le_trans hxy2 ?_
  exact max_le
    (le_trans hxc2 (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) (le_max_right _ _))))
    (le_trans hxd2 (max_le (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _))))

/-- **`min4` is monotone under outward widening of both intervals.** -/
theorem min4_mono {a1 a2 b1 b2 a1' a2' b1' b2' : ℚ}
    (ha1 : a1 ≤ a1') (ha2' : a1' ≤ a2') (ha2 : a2' ≤ a2)
    (hb1 : b1 ≤ b1') (hb2' : b1' ≤ b2') (hb2 : b2' ≤ b2) :
    min4 (a1 * b1) (a1 * b2) (a2 * b1) (a2 * b2)
      ≤ min4 (a1' * b1') (a1' * b2') (a2' * b1') (a2' * b2') := by
  have ha12 : a1 ≤ a2 := le_trans ha1 (le_trans ha2' ha2)
  have hb12 : b1 ≤ b2 := le_trans hb1 (le_trans hb2' hb2)
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  · exact min4_le_corner ha1 (le_trans ha2' ha2) hb1 (le_trans hb2' hb2)
  · exact min4_le_corner ha1 (le_trans ha2' ha2) (le_trans hb1 hb2') hb2
  · exact min4_le_corner (le_trans ha1 ha2') ha2 hb1 (le_trans hb2' hb2)
  · exact min4_le_corner (le_trans ha1 ha2') ha2 (le_trans hb1 hb2') hb2

/-- **`max4` is monotone under outward widening of both intervals.** -/
theorem max4_mono {a1 a2 b1 b2 a1' a2' b1' b2' : ℚ}
    (ha1 : a1 ≤ a1') (ha2' : a1' ≤ a2') (ha2 : a2' ≤ a2)
    (hb1 : b1 ≤ b1') (hb2' : b1' ≤ b2') (hb2 : b2' ≤ b2) :
    max4 (a1' * b1') (a1' * b2') (a2' * b1') (a2' * b2')
      ≤ max4 (a1 * b1) (a1 * b2) (a2 * b1) (a2 * b2) := by
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · exact corner_le_max4 ha1 (le_trans ha2' ha2) hb1 (le_trans hb2' hb2)
  · exact corner_le_max4 ha1 (le_trans ha2' ha2) (le_trans hb1 hb2') hb2
  · exact corner_le_max4 (le_trans ha1 ha2') ha2 hb1 (le_trans hb2' hb2)
  · exact corner_le_max4 (le_trans ha1 ha2') ha2 (le_trans hb1 hb2') hb2


/-! ## Interval operations (all `toQ`-level) -/

namespace PQI

/-- Exact interval addition (no rounding). -/
def add (I J : PQI) : PQI := ⟨I.lo.add J.lo, I.hi.add J.hi⟩

/-- Exact interval negation. -/
def neg (I : PQI) : PQI := ⟨I.hi.neg, I.lo.neg⟩

/-- Exact interval subtraction. -/
def sub (I J : PQI) : PQI := I.add J.neg

theorem toQ_lo (I : PQI) : I.toQI.lo.toQ = I.lo.toQ := PInt.toQR_toQ I.lo

theorem toQ_hi (I : PQI) : I.toQI.hi.toQ = I.hi.toQ := PInt.toQR_toQ I.hi

theorem lo_add_toQ (I J : PQI) : (I.add J).toQI.lo.toQ = I.lo.toQ + J.lo.toQ := by
  simp only [add, PQI.toQI, PInt.toQR, PInt.add, QR.toQ, PInt.toQ]
  rw [pD_cast]
  push_cast
  ring

theorem hi_add_toQ (I J : PQI) : (I.add J).toQI.hi.toQ = I.hi.toQ + J.hi.toQ := by
  simp only [add, PQI.toQI, PInt.toQR, PInt.add, QR.toQ, PInt.toQ]
  rw [pD_cast]
  push_cast
  ring

theorem lo_neg_toQ (I : PQI) : I.neg.toQI.lo.toQ = -I.hi.toQ := by
  simp only [neg, PQI.toQI, PInt.toQR, PInt.neg, QR.toQ, PInt.toQ]
  rw [pD_cast]
  push_cast
  ring

theorem hi_neg_toQ (I : PQI) : I.neg.toQI.hi.toQ = -I.lo.toQ := by
  simp only [neg, PQI.toQI, PInt.toQR, PInt.neg, QR.toQ, PInt.toQ]
  rw [pD_cast]
  push_cast
  ring

/-- Exact interval addition contains the exact addition of any covered pair. -/
theorem covers_add {I J : PQI} {A B : QI} (hI : covers I.toQI A = true)
    (hJ : covers J.toQI B = true) : covers (I.add J).toQI (A.add B) = true := by
  rw [covers, Bool.and_eq_true] at hI hJ ⊢
  obtain ⟨h1, h2⟩ := hI
  obtain ⟨h3, h4⟩ := hJ
  refine ⟨?_, ?_⟩
  · rw [toQ_le] at h1 h3 ⊢
    rw [toQ_lo I] at h1
    rw [toQ_lo J] at h3
    rw [lo_add_toQ, show (A.add B).lo = A.lo.add B.lo from rfl, toQ_add]
    linarith
  · rw [toQ_le] at h2 h4 ⊢
    rw [toQ_hi I] at h2
    rw [toQ_hi J] at h4
    rw [hi_add_toQ, show (A.add B).hi = A.hi.add B.hi from rfl, toQ_add]
    linarith

/-- Exact interval negation contains the negation of any covered interval. -/
theorem covers_neg {I : PQI} {A : QI} (hI : covers I.toQI A = true) :
    covers I.neg.toQI A.neg = true := by
  rw [covers, Bool.and_eq_true] at hI ⊢
  obtain ⟨h1, h2⟩ := hI
  refine ⟨?_, ?_⟩
  · rw [toQ_le] at h1 h2 ⊢
    rw [toQ_hi I] at h2
    rw [lo_neg_toQ]
    rw [show A.neg.lo = A.hi.neg from rfl, toQ_neg]
    linarith
  · rw [toQ_le] at h1 h2 ⊢
    rw [toQ_lo I] at h1
    rw [hi_neg_toQ]
    rw [show A.neg.hi = A.lo.neg from rfl, toQ_neg]
    linarith

/-- Exact interval subtraction contains the subtraction of any covered pair. -/
theorem covers_sub {I J : PQI} {A B : QI} (hI : covers I.toQI A = true)
    (hJ : covers J.toQI B = true) : covers (I.sub J).toQI (A.sub B) = true :=
  covers_add hI (covers_neg hJ)

/-- Packed multiplication: `floor` of the four-corner min, `ceil` of the max. -/
def mul (I J : PQI) : PQI :=
  let m := min (min (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
    (min (I.hi.n * J.lo.n) (I.hi.n * J.hi.n))
  let M := max (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
    (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n))
  ⟨⟨pFloor m⟩, ⟨pCeil M⟩⟩

/-- The packed corner products, in `toQ` form (two factors of `1/2^S`). -/
theorem mul_lo_toQ (I J : PQI) :
    (I.mul J).toQI.lo.toQ
      = ((pFloor (min (min (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
          (min (I.hi.n * J.lo.n) (I.hi.n * J.hi.n))) : Int) : ℚ) / (pS : ℚ) := by
  simp only [mul, PQI.toQI, PInt.toQR, QR.toQ, PInt.toQ]
  rw [pD_cast]

theorem mul_hi_toQ (I J : PQI) :
    (I.mul J).toQI.hi.toQ
      = ((pCeil (max (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
          (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n))) : Int) : ℚ) / (pS : ℚ) := by
  simp only [mul, PQI.toQI, PInt.toQR, QR.toQ, PInt.toQ]
  rw [pD_cast]

theorem mul_lo_le (I J : PQI) :
    (I.mul J).toQI.lo.toQ
      ≤ min4 (I.lo.toQ * J.lo.toQ) (I.lo.toQ * J.hi.toQ)
          (I.hi.toQ * J.lo.toQ) (I.hi.toQ * J.hi.toQ) := by
  rw [mul_lo_toQ]
  have hfl := pFloor_le (min (min (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
          (min (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)))
  have h1 : ((pFloor (min (min (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
          (min (I.hi.n * J.lo.n) (I.hi.n * J.hi.n))) : Int) : ℚ) / (pS : ℚ)
      ≤ (((min (min (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
          (min (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) : Int) : ℚ) / (pS : ℚ)) / (pS : ℚ) :=
    div_le_div_of_nonneg_right hfl (le_of_lt pS_pos)
  refine h1.trans ?_
  have hmin : ∀ p : Int, (min (min (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
          (min (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) : Int) ≤ p →
      (((min (min (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
          (min (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) : Int) : ℚ) / (pS : ℚ)) / (pS : ℚ)
        ≤ (((p : Int) : ℚ) / (pS : ℚ)) / (pS : ℚ) := by
    intro p hp
    apply div_le_div_of_nonneg_right _ (le_of_lt pS_pos)
    apply div_le_div_of_nonneg_right _ (le_of_lt pS_pos)
    exact_mod_cast hp
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  · refine (hmin (I.lo.n * J.lo.n) (min_le_of_left_le (min_le_left _ _))).trans_eq ?_
    simp only [PInt.toQ]; push_cast; ring
  · refine (hmin (I.lo.n * J.hi.n) (min_le_of_left_le (min_le_right _ _))).trans_eq ?_
    simp only [PInt.toQ]; push_cast; ring
  · refine (hmin (I.hi.n * J.lo.n) (min_le_of_right_le (min_le_left _ _))).trans_eq ?_
    simp only [PInt.toQ]; push_cast; ring
  · refine (hmin (I.hi.n * J.hi.n) (min_le_of_right_le (min_le_right _ _))).trans_eq ?_
    simp only [PInt.toQ]; push_cast; ring

theorem le_mul_hi (I J : PQI) :
    max4 (I.lo.toQ * J.lo.toQ) (I.lo.toQ * J.hi.toQ)
        (I.hi.toQ * J.lo.toQ) (I.hi.toQ * J.hi.toQ)
      ≤ (I.mul J).toQI.hi.toQ := by
  rw [mul_hi_toQ]
  have hM : ∀ p : Int,
      p ≤ (max (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
        (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) : Int) →
      (((p : Int) : ℚ) / (pS : ℚ)) / (pS : ℚ)
        ≤ ((pCeil (max (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
            (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n))) : Int) : ℚ) / (pS : ℚ) := by
    intro p hp
    have h1 : ((p : ℚ)) ≤ ((max (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
        (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) : Int) : ℚ) := by exact_mod_cast hp
    have h2 : ((p : ℚ) / (pS : ℚ)) / (pS : ℚ)
        ≤ (((max (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
        (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) : Int) : ℚ) / (pS : ℚ)) / (pS : ℚ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt pS_pos)
      exact div_le_div_of_nonneg_right h1 (le_of_lt pS_pos)
    have h3 : (((max (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
        (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) : Int) : ℚ) / (pS : ℚ)) / (pS : ℚ)
        ≤ ((pCeil (max (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
            (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n))) : Int) : ℚ) / (pS : ℚ) :=
      div_le_div_of_nonneg_right
        (le_pCeil (max (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
            (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)))) (le_of_lt pS_pos)
    exact h2.trans h3
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · rw [show I.lo.toQ * J.lo.toQ = (((I.lo.n * J.lo.n : Int) : ℚ) / (pS : ℚ)) / (pS : ℚ)
        from by simp only [PInt.toQ]; push_cast; ring]
    exact hM _ (le_trans (le_max_left (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
      (le_max_left (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
        (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n))))
  · rw [show I.lo.toQ * J.hi.toQ = (((I.lo.n * J.hi.n : Int) : ℚ) / (pS : ℚ)) / (pS : ℚ)
        from by simp only [PInt.toQ]; push_cast; ring]
    exact hM _ (le_trans (le_max_right (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
      (le_max_left (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
        (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n))))
  · rw [show I.hi.toQ * J.lo.toQ = (((I.hi.n * J.lo.n : Int) : ℚ) / (pS : ℚ)) / (pS : ℚ)
        from by simp only [PInt.toQ]; push_cast; ring]
    exact hM _ (le_trans (le_max_left (I.hi.n * J.lo.n) (I.hi.n * J.hi.n))
      (le_max_right (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
        (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n))))
  · rw [show I.hi.toQ * J.hi.toQ = (((I.hi.n * J.hi.n : Int) : ℚ) / (pS : ℚ)) / (pS : ℚ)
        from by simp only [PInt.toQ]; push_cast; ring]
    exact hM _ (le_trans (le_max_right (I.hi.n * J.lo.n) (I.hi.n * J.hi.n))
      (le_max_right (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
        (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n))))

/-- `QI.mul`'s low end in `toQ` form. -/
theorem QI_mul_lo_toQ (A B : QI) :
    (A.mul B).lo.toQ = min4 (A.lo.toQ * B.lo.toQ) (A.lo.toQ * B.hi.toQ)
      (A.hi.toQ * B.lo.toQ) (A.hi.toQ * B.hi.toQ) := by
  have h := congrArg (fun I : QInterval => I.lo) (toQI_mul A B)
  simp only [QI.toQI] at h
  rw [h]
  simp only [QInterval.mul, QInterval.lo, min4, Rat.cast_min, Rat.cast_mul]

/-- `QI.mul`'s high end in `toQ` form. -/
theorem QI_mul_hi_toQ (A B : QI) :
    (A.mul B).hi.toQ = max4 (A.lo.toQ * B.lo.toQ) (A.lo.toQ * B.hi.toQ)
      (A.hi.toQ * B.lo.toQ) (A.hi.toQ * B.hi.toQ) := by
  have h := congrArg (fun I : QInterval => I.hi) (toQI_mul A B)
  simp only [QI.toQI] at h
  rw [h]
  simp only [QInterval.mul, QInterval.hi, max4, Rat.cast_max, Rat.cast_mul]

/-- **Packed multiplication contains the exact interval multiplication.** -/
theorem covers_mul {I J : PQI} {A B : QI} (hI : covers I.toQI A = true)
    (hJ : covers J.toQI B = true) (hA : A.lo.toQ ≤ A.hi.toQ) (hB : B.lo.toQ ≤ B.hi.toQ) :
    covers (I.mul J).toQI (A.mul B) = true := by
  rw [covers, Bool.and_eq_true] at hI hJ ⊢
  obtain ⟨h1, h2⟩ := hI
  obtain ⟨h3, h4⟩ := hJ
  rw [toQ_le] at h1 h2 h3 h4
  rw [toQ_lo I] at h1
  rw [toQ_hi I] at h2
  rw [toQ_lo J] at h3
  rw [toQ_hi J] at h4
  refine ⟨?_, ?_⟩
  · rw [toQ_le, QI_mul_lo_toQ]
    exact (mul_lo_le I J).trans (min4_mono h1 hA h2 h3 hB h4)
  · rw [toQ_le, QI_mul_hi_toQ]
    exact (max4_mono h1 hA h2 h3 hB h4).trans (le_mul_hi I J)

end PQI

#print axioms cdiv2_eq
#print axioms PInt.toQ_mulUp
#print axioms PInt.toQ_halfUp
#print axioms PInt.toQ_iabsUp
#print axioms PQI.covers_add
#print axioms PQI.covers_neg
#print axioms PQI.covers_sub
#print axioms PQI.covers_mul
#print axioms min4_mono
#print axioms max4_mono

end Packed
end Kepler.Text.TaylorCert
