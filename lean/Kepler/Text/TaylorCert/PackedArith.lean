/-
Kepler.Text.TaylorCert.PackedArith — lane `taylor-cert-packed-checker-w1` (2026-12-02).

**Shared-scale packed dyadic arithmetic** for the TaylorCert S1 checker.

The landed S1 checker (`S1Trace`/`S1Sem`/`S1Step`/`S1Sound`) evaluates the kit's
`evalStep` on *exact* rationals `QR = (num, den)` (`QI` intervals).  Every
multiplication composes denominators, so the kernel replay of a 93-node leaf
runs on numbers of tens of thousands of bits and costs 1.52 s (C549) / 18.85 s
(Ox `vol_t` slice) per leaf.

This module replaces the representation with a **single shared binary scale**
`2^-S` (`S = 96`): a `PInt` is one `Int` whose value is `n / 2^S`, a `PQI` is a
pair.  All operations are `Int`-only and stay at 56–112 bits:

* `add`/`sub`/`neg`/`max`/`min` are **exact** on the grid (no rounding);
* `mul`/`inv`/`half`/`sqrt` round **outward** to the grid (`floor` on the low
  end, `ceil` on the high end, via `Int.ediv`, whose divisor is positive);
* every rounding direction is proved (`covers_*`): the packed result contains
  the exact rational result of the same operation on the images.

The bridge to the landed semantics is `PInt.toQR` (`⟨n, 2^S - 1⟩`, so
`toQ = n/2^S` *exactly*) and `PQI.toQI`; the packing is therefore lossless as a
*map* and only the operations round.  `covers_roundQI_p` is the key glue: a
packed (i.e. `2^-S`-grid) interval containing an exact rational interval also
contains the kit's `roundQI` image of it, because `2^-S` is coarser than
`2^-256`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.S1Trace

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Int
open Kepler.Text.TaylorSecond.HOL2 (roundB roundB_pos)
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI roundQI toQI_roundQI outer_roundOutK ediv_num_lo ediv_num_hi ediv_eq_floor
   toQ_le toQ_lt toQ_dZero toQ_add toQ_sub toQ_neg toQ_mul dZero dOne dTwo dZeroI
   dPos dNeg dInvOK dSqrtOK)

set_option autoImplicit false

/-! ## The scale -/

/-- The shared scale `2^S` (`S = 96`). -/
def pS : Nat := 2 ^ 96

/-- The offset denominator of a packed number (`pD + 1 = pS`). -/
def pD : Nat := pS - 1

theorem pD_succ : pD + 1 = pS := Nat.sub_add_cancel (by norm_num [pS])

theorem pD_cast : ((pD : ℚ) + 1) = (pS : ℚ) := by
  have h := congrArg (fun n : Nat => (n : ℚ)) pD_succ
  push_cast at h
  exact h

theorem pS_pos : (0 : ℚ) < (pS : ℚ) := by
  have : (0 : Nat) < pS := by norm_num [pS]
  exact_mod_cast this

/-- `2^S * 2^208 = 2^256`, so packed endpoints are `roundQI`-grid points. -/
theorem pS_mul_pow : pS * 2 ^ 160 = roundB := by
  rw [pS, roundB, ← Nat.pow_add]

/-- `2^S` divides the kit's `2^256` grid. -/
theorem pS_dvd_roundB : pS ∣ roundB := ⟨2 ^ 160, pS_mul_pow.symm⟩

theorem pS_cast_dvd : (pS : ℚ) * (2 : ℚ) ^ 160 = (roundB : ℚ) := by
  have h := congrArg (fun n : Nat => (n : ℚ)) pS_mul_pow
  push_cast at h ⊢
  linarith

/-! ## Packed numbers and intervals -/

/-- A packed dyadic number: value `n / 2^S`. -/
structure PInt where
  n : Int
  deriving DecidableEq, Repr

/-- A packed interval. -/
structure PQI where
  lo : PInt
  hi : PInt
  deriving DecidableEq, Repr

namespace PInt

/-- The exact rational `n / 2^S`. -/
def toQ (x : PInt) : ℚ := (x.n : ℚ) / (pS : ℚ)

/-- The exact `QR` representation (`den = 2^S - 1`). -/
def toQR (x : PInt) : QR := ⟨x.n, pD⟩

theorem toQR_toQ (x : PInt) : x.toQR.toQ = x.toQ := by
  simp only [toQR, QR.toQ, toQ, pD_cast]

theorem toQ_inj {a b : PInt} (h : a.toQ = b.toQ) : a = b := by
  have h' : (a.n : ℚ) = (b.n : ℚ) := by
    simp only [toQ] at h
    exact (div_left_inj' (ne_of_gt pS_pos)).mp h
  have : a.n = b.n := by exact_mod_cast h'
  cases a; cases b; simp_all

theorem toQ_le_iff (a b : PInt) : a.toQ ≤ b.toQ ↔ a.n ≤ b.n := by
  simp only [toQ]
  constructor
  · intro h
    have h' : (a.n : ℚ) ≤ (b.n : ℚ) := (div_le_div_iff_of_pos_right pS_pos).mp h
    exact_mod_cast h'
  · intro h
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt pS_pos)

def add (a b : PInt) : PInt := ⟨a.n + b.n⟩

def neg (a : PInt) : PInt := ⟨-a.n⟩

def sub (a b : PInt) : PInt := ⟨a.n - b.n⟩

def le (a b : PInt) : Bool := decide (a.n ≤ b.n)

def lt (a b : PInt) : Bool := decide (a.n < b.n)

def max (a b : PInt) : PInt := if a.le b then b else a

def min (a b : PInt) : PInt := if a.le b then a else b

/-- `0 < n` (`⇔ 0 < toQ`). -/
def pos (a : PInt) : Bool := decide (0 < a.n)

/-- `n < 0` (`⇔ toQ < 0`). -/
def negb (a : PInt) : Bool := decide (a.n < 0)

theorem toQ_add (a b : PInt) : (a.add b).toQ = a.toQ + b.toQ := by
  simp only [add, toQ]; push_cast; ring

theorem toQ_neg (a : PInt) : a.neg.toQ = -a.toQ := by
  simp only [neg, toQ]; push_cast; ring

theorem toQ_sub (a b : PInt) : (a.sub b).toQ = a.toQ - b.toQ := by
  simp only [sub, toQ]; push_cast; ring

theorem toQ_le (a b : PInt) : a.le b = true ↔ a.toQ ≤ b.toQ := by
  simp only [le, decide_eq_true_eq]
  exact (toQ_le_iff a b).symm

theorem toQ_lt (a b : PInt) : a.lt b = true ↔ a.toQ < b.toQ := by
  simp only [lt, decide_eq_true_eq, toQ]
  constructor
  · intro h
    have h' : (a.n : ℚ) < (b.n : ℚ) := by exact_mod_cast h
    exact div_lt_div_of_pos_right h' pS_pos
  · intro h
    have h' : (a.n : ℚ) < (b.n : ℚ) := (div_lt_div_iff_of_pos_right pS_pos).mp h
    exact_mod_cast h'

theorem toQ_max (a b : PInt) : (a.max b).toQ = Max.max a.toQ b.toQ := by
  simp only [max]
  by_cases h : a.n ≤ b.n
  · rw [if_pos (by simpa only [le, decide_eq_true_eq] using h), max_eq_right ((toQ_le_iff a b).mpr h)]
  · rw [if_neg (by simpa only [le, decide_eq_true_eq] using h),
      max_eq_left (le_of_not_ge (fun hh => h ((toQ_le_iff a b).mp hh)))]

theorem toQ_min (a b : PInt) : (a.min b).toQ = Min.min a.toQ b.toQ := by
  simp only [min]
  by_cases h : a.n ≤ b.n
  · rw [if_pos (by simpa only [le, decide_eq_true_eq] using h), min_eq_left ((toQ_le_iff a b).mpr h)]
  · rw [if_neg (by simpa only [le, decide_eq_true_eq] using h),
      min_eq_right (le_of_not_ge (fun hh => h ((toQ_le_iff a b).mp hh)))]

theorem toQ_pos (a : PInt) : a.pos = true ↔ 0 < a.toQ := by
  simp only [pos, decide_eq_true_eq, toQ]
  constructor
  · intro h
    exact div_pos (by exact_mod_cast h) pS_pos
  · intro h
    have h' : (0 : ℚ) < (a.n : ℚ) := by
      by_contra hle
      rw [not_lt] at hle
      have : (a.n : ℚ) / (pS : ℚ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle (le_of_lt pS_pos)
      linarith
    exact_mod_cast h'

theorem toQ_negb (a : PInt) : a.negb = true ↔ a.toQ < 0 := by
  simp only [negb, decide_eq_true_eq, toQ]
  constructor
  · intro h
    exact div_neg_of_neg_of_pos (by exact_mod_cast h) pS_pos
  · intro h
    have h' : (a.n : ℚ) < 0 := by
      by_contra hle
      rw [not_lt] at hle
      have : 0 ≤ (a.n : ℚ) / (pS : ℚ) := div_nonneg hle (le_of_lt pS_pos)
      linarith
    exact_mod_cast h'

end PInt

namespace PQI

/-- The exact `QI` image (same rationals, `den = 2^S - 1`). -/
def toQI (I : PQI) : QI := ⟨I.lo.toQR, I.hi.toQR⟩

theorem toQI_lo (I : PQI) : I.toQI.lo.toQ = I.lo.toQ := PInt.toQR_toQ I.lo

theorem toQI_hi (I : PQI) : I.toQI.hi.toQ = I.hi.toQ := PInt.toQR_toQ I.hi

/-- Outward packing of an exact `QI`: `floor` on the low end, `ceil` on the
high end (both `Int.ediv` with positive divisor `2^S`). -/
def pack (I : QI) : PQI :=
  ⟨⟨Int.ediv (I.lo.n * (pS : Int)) ((I.lo.d : Int) + 1)⟩,
   ⟨-Int.ediv (-(I.hi.n * (pS : Int))) ((I.hi.d : Int) + 1)⟩⟩

end PQI

/-! ## Grid floor / ceiling lemmas -/

/-- `floor` to the `2^-S` grid. -/
def pFloor (n : Int) : Int := Int.ediv n (pS : Int)

/-- `ceil` to the `2^-S` grid. -/
def pCeil (n : Int) : Int := -Int.ediv (-n) (pS : Int)

theorem pFloor_eq (n : Int) : ((pFloor n : Int) : ℚ) = ⌊(n : ℚ) / (pS : ℚ)⌋ := by
  have hd : ((pD : Int) + 1) = (pS : Int) := by
    have := pD_succ
    omega
  simp only [pFloor]
  rw [← hd]
  rw [ediv_eq_floor]
  congr 1
  rw [pD_cast]

theorem pCeil_eq_negFloor (n : Int) : pCeil n = -pFloor (-n) := rfl

theorem pCeil_eq (n : Int) : ((pCeil n : Int) : ℚ) = ⌈(n : ℚ) / (pS : ℚ)⌉ := by
  have h1 : ((pCeil n : Int) : ℚ) = -⌊(-(n : ℚ)) / (pS : ℚ)⌋ := by
    rw [pCeil_eq_negFloor]
    push_cast
    rw [pFloor_eq]
    push_cast
    ring
  rw [h1, show (-(n : ℚ)) / (pS : ℚ) = -((n : ℚ) / (pS : ℚ)) by ring, Int.floor_neg]
  push_cast
  ring

theorem pFloor_le (n : Int) : (pFloor n : ℚ) ≤ (n : ℚ) / (pS : ℚ) := by
  rw [pFloor_eq]; exact Int.floor_le _

theorem le_pCeil (n : Int) : (n : ℚ) / (pS : ℚ) ≤ (pCeil n : ℚ) := by
  rw [pCeil_eq]; exact Int.le_ceil _

theorem pFloor_mono {a b : Int} (h : a ≤ b) : pFloor a ≤ pFloor b := by
  have hq : ((pFloor a : Int) : ℚ) ≤ (b : ℚ) / (pS : ℚ) := by
    rw [pFloor_eq a]
    calc (⌊(a : ℚ) / (pS : ℚ)⌋ : ℚ) ≤ (a : ℚ) / (pS : ℚ) := Int.floor_le _
      _ ≤ (b : ℚ) / (pS : ℚ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt pS_pos)
  have h2 : (pFloor a : Int) ≤ ⌊(b : ℚ) / (pS : ℚ)⌋ := Int.le_floor (α := ℚ) |>.mpr hq
  have hb : (⌊(b : ℚ) / (pS : ℚ)⌋ : Int) = pFloor b := by
    have hh : ((⌊(b : ℚ) / (pS : ℚ)⌋ : Int) : ℚ) = ((pFloor b : Int) : ℚ) := by
      rw [pFloor_eq b]
    exact Int.cast_injective hh
  rwa [hb] at h2

theorem pCeil_mono {a b : Int} (h : a ≤ b) : pCeil a ≤ pCeil b := by
  have hq : (a : ℚ) / (pS : ℚ) ≤ ((pCeil b : Int) : ℚ) := by
    rw [pCeil_eq b]
    calc (a : ℚ) / (pS : ℚ) ≤ (b : ℚ) / (pS : ℚ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt pS_pos)
      _ ≤ (⌈(b : ℚ) / (pS : ℚ)⌉ : ℚ) := Int.le_ceil _
  have h2 : ⌈(a : ℚ) / (pS : ℚ)⌉ ≤ (pCeil b : Int) := Int.ceil_le (α := ℚ) |>.mpr hq
  have ha : (⌈(a : ℚ) / (pS : ℚ)⌉ : Int) = pCeil a := by
    have hh : ((⌈(a : ℚ) / (pS : ℚ)⌉ : Int) : ℚ) = ((pCeil a : Int) : ℚ) := by
      rw [pCeil_eq a]
    exact Int.cast_injective hh
  rwa [ha] at h2

/-- **Grid absorption**: a `2^-S`-grid point below `x` is below the `2^-256`
floor of `x` (since `2^S ∣ 2^256`). -/
theorem le_floorFine {p x : ℚ} (hp : ∃ k : Int, p = (k : ℚ) / (pS : ℚ)) (h : p ≤ x) :
    p ≤ ⌊x * (roundB : ℚ)⌋ / (roundB : ℚ) := by
  obtain ⟨k, rfl⟩ := hp
  have hB : (0 : ℚ) < (roundB : ℚ) := by exact_mod_cast roundB_pos
  have hpB : ((k : ℚ) / (pS : ℚ)) * (roundB : ℚ) = ((k * (2 : Int) ^ 160 : Int) : ℚ) := by
    calc ((k : ℚ) / (pS : ℚ)) * (roundB : ℚ)
        = ((k : ℚ) / (pS : ℚ)) * ((pS : ℚ) * (2 : ℚ) ^ 160) := by rw [pS_cast_dvd]
      _ = (k : ℚ) * (2 : ℚ) ^ 160 := by
            have hpS0 : (pS : ℚ) ≠ 0 := ne_of_gt pS_pos
            field_simp
      _ = ((k * (2 : Int) ^ 160 : Int) : ℚ) := by push_cast; ring
  have h2 : ((k * (2 : Int) ^ 160 : Int) : ℚ) ≤ (⌊x * (roundB : ℚ)⌋ : ℚ) := by
    have hle : ((k * (2 : Int) ^ 160 : Int) : ℚ) ≤ x * (roundB : ℚ) := by
      rw [← hpB]
      exact mul_le_mul_of_nonneg_right h (le_of_lt hB)
    exact_mod_cast Int.le_floor (α := ℚ) |>.mpr hle
  rw [le_div_iff₀ hB]
  rw [hpB]
  exact h2

/-- **Grid absorption for `ceil`** (dual form). -/
theorem ceilFine_le {p x : ℚ} (hp : ∃ k : Int, p = (k : ℚ) / (pS : ℚ)) (h : x ≤ p) :
    ⌈x * (roundB : ℚ)⌉ / (roundB : ℚ) ≤ p := by
  obtain ⟨k, rfl⟩ := hp
  have hB : (0 : ℚ) < (roundB : ℚ) := by exact_mod_cast roundB_pos
  have hpB : ((k : ℚ) / (pS : ℚ)) * (roundB : ℚ) = ((k * (2 : Int) ^ 160 : Int) : ℚ) := by
    calc ((k : ℚ) / (pS : ℚ)) * (roundB : ℚ)
        = ((k : ℚ) / (pS : ℚ)) * ((pS : ℚ) * (2 : ℚ) ^ 160) := by rw [pS_cast_dvd]
      _ = (k : ℚ) * (2 : ℚ) ^ 160 := by
            have hpS0 : (pS : ℚ) ≠ 0 := ne_of_gt pS_pos
            field_simp
      _ = ((k * (2 : Int) ^ 160 : Int) : ℚ) := by push_cast; ring
  have h2 : (⌈x * (roundB : ℚ)⌉ : ℚ) ≤ ((k * (2 : Int) ^ 160 : Int) : ℚ) := by
    have hle : x * (roundB : ℚ) ≤ ((k * (2 : Int) ^ 160 : Int) : ℚ) := by
      rw [← hpB]
      exact mul_le_mul_of_nonneg_right h (le_of_lt hB)
    exact_mod_cast Int.ceil_le (α := ℚ) |>.mpr hle
  rw [div_le_iff₀ hB]
  rw [hpB]
  exact h2

/-- Every `PInt` value is a `2^-S`-grid point. -/
theorem pInt_grid (a : PInt) : ∃ k : Int, a.toQ = (k : ℚ) / (pS : ℚ) := ⟨a.n, rfl⟩

/-- `roundQI`'s low end is the `2^-256` floor, in `toQ` form. -/
theorem roundQI_lo_toQ (I : QI) :
    (roundQI I).lo.toQ = ⌊I.lo.toQ * (roundB : ℚ)⌋ / (roundB : ℚ) := by
  have h := congrArg (fun J : QInterval => J.lo) (toQI_roundQI I)
  simp only [QI.toQI] at h
  rw [h]
  simp only [Kepler.Text.TaylorSecond.Wt0Jet.roundOutK, Kepler.Text.TaylorSecond.Wt0Jet.qBz]
  rw [ediv_num_lo]

/-- `roundQI`'s high end is the `2^-256` ceiling, in `toQ` form. -/
theorem roundQI_hi_toQ (I : QI) :
    (roundQI I).hi.toQ = ⌈I.hi.toQ * (roundB : ℚ)⌉ / (roundB : ℚ) := by
  have h := congrArg (fun J : QInterval => J.hi) (toQI_roundQI I)
  simp only [QI.toQI] at h
  rw [h]
  simp only [Kepler.Text.TaylorSecond.Wt0Jet.roundOutK, Kepler.Text.TaylorSecond.Wt0Jet.qBz]
  rw [ediv_num_hi]

/-- **Packed containment absorbs `roundQI`**: if a packed interval contains an
exact rational interval, it contains the kit's rounded image. -/
theorem covers_roundQI_p {P : PQI} {I : QI} (h : covers P.toQI I = true) :
    covers P.toQI (roundQI I) = true := by
  rw [covers, Bool.and_eq_true] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [toQ_le] at h1 ⊢
    rw [roundQI_lo_toQ]
    have hg : ∃ k : Int, P.toQI.lo.toQ = (k : ℚ) / (pS : ℚ) := ⟨P.lo.n, by rw [PQI.toQI_lo]; rfl⟩
    exact le_floorFine hg h1
  · rw [toQ_le] at h2 ⊢
    rw [roundQI_hi_toQ]
    have hg : ∃ k : Int, P.toQI.hi.toQ = (k : ℚ) / (pS : ℚ) := ⟨P.hi.n, by rw [PQI.toQI_hi]; rfl⟩
    exact ceilFine_le hg h2

#print axioms pFloor_eq
#print axioms pCeil_eq
#print axioms le_floorFine
#print axioms ceilFine_le
#print axioms covers_roundQI_p

end Packed
end Kepler.Text.TaylorCert
