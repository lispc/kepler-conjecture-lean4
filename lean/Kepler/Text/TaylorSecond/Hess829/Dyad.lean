/-
Kepler.Text.TaylorSecond.Hess829.Dyad — lane `829-dyadic-backend-w1` (2026-12-04).

Minimal Dyadic numeric backend: exact binary fixed-point scalars
`m * 2^e` (`m : Int` mantissa, `e : Int` exponent) with

* exact `add`/`sub`/`neg`/`mul` (exponent alignment for add/sub),
* `shiftUp`/`shiftDown` (structural exponent moves), `normalize`
  (strip powers of two; fuel-bounded, proof-oriented),
* decidable comparisons (`leB`/`ltB`) and `min`/`max`/`min4`/`max4`,
* directed rounding to the `2^-256` certificate grid (`gridFloor`/`gridCeil`;
  exact left shifts when the value is grid-representable, Euclidean division
  by `2^k` (floor semantics, kernel-accelerated) otherwise — no general
  rational division anywhere),
* `toQ`/`toReal` readings with a full soundness suite (`toQ_*` value lemmas,
  floor/ceil specs, outward-rounding corollaries).

Representation inspired by LeanCert `LeanCert/Core/Dyadic.lean`
(https://github.com/alerad/leancert, tag v4.32.2.1, Apache License 2.0);
this is a minimal independent implementation for the 829 M4b kernel
checkers (no LeanCert dependency, no native path — kernel-only; all cost
claims re-measured in this lane's `Evidence.md`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Wt0W.Wt0JetKit

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text.TaylorSecond.Wt0Jet
open Kepler.Text.TaylorSecond.HOL2 (roundB)

set_option autoImplicit false

/-- A dyadic rational `m * 2^e`. -/
structure DY where
  m : Int
  e : Int
  deriving DecidableEq, Repr

namespace DY

/-- The rational value. -/
def toQ (x : DY) : ℚ := (x.m : ℚ) * 2 ^ (x.e : Int)

/-- The real value. -/
noncomputable def toReal (x : DY) : ℝ := (x.m : ℝ) * 2 ^ (x.e : Int)

/-- `toReal` is the real reading of `toQ`. -/
theorem toReal_eq_toQ (x : DY) : x.toReal = ((x.toQ : ℚ) : ℝ) := by
  simp only [toReal, toQ]
  push_cast
  ring

private theorem two_ne_zero_Q : (2 : ℚ) ≠ 0 := by norm_num

private theorem two_pos_Q : (0 : ℚ) < 2 := by norm_num

/-- Cast of a left shift. -/
theorem cast_shiftLeft (m : Int) (k : Nat) :
    ((Int.shiftLeft m k : Int) : ℚ) = (m : ℚ) * 2 ^ (k : Int) := by
  rw [show Int.shiftLeft m k = m * 2 ^ k from Int.shiftLeft_eq m k]
  push_cast
  rw [zpow_natCast]

/-! ## Exact ring operations -/

/-- Negation (exact). -/
def neg (x : DY) : DY := ⟨-x.m, x.e⟩

/-- Multiplication (exact: mantissa product, exponent sum). -/
def mul (a b : DY) : DY := ⟨a.m * b.m, a.e + b.e⟩

/-- Addition with exponent alignment (exact). -/
def add (a b : DY) : DY :=
  ⟨Int.shiftLeft a.m (a.e - min a.e b.e).toNat
    + Int.shiftLeft b.m (b.e - min a.e b.e).toNat, min a.e b.e⟩

/-- Subtraction (exact). -/
def sub (a b : DY) : DY := a.add b.neg

theorem toQ_neg (x : DY) : (x.neg).toQ = -x.toQ := by
  simp only [neg, toQ]
  push_cast
  ring

theorem toQ_mul (a b : DY) : (a.mul b).toQ = a.toQ * b.toQ := by
  simp only [mul, toQ]
  rw [Int.cast_mul, zpow_add₀ two_ne_zero_Q]
  ring

theorem toQ_add (a b : DY) : (a.add b).toQ = a.toQ + b.toQ := by
  have e1 : ((a.e - min a.e b.e).toNat : Int) + min a.e b.e = a.e := by omega
  have e2 : ((b.e - min a.e b.e).toNat : Int) + min a.e b.e = b.e := by omega
  simp only [add, toQ]
  rw [Int.cast_add, cast_shiftLeft, cast_shiftLeft, add_mul, mul_assoc, mul_assoc,
    ← zpow_add₀ two_ne_zero_Q, ← zpow_add₀ two_ne_zero_Q, e1, e2]

theorem toQ_sub (a b : DY) : (a.sub b).toQ = a.toQ - b.toQ := by
  rw [sub, toQ_add, toQ_neg, sub_eq_add_neg]

/-! ## Structural shifts and normalize -/

/-- Multiply by `2^k` (exponent move, exact). -/
def shiftUp (x : DY) (k : Nat) : DY := ⟨x.m, x.e + k⟩

/-- Divide by `2^k` (exponent move, exact). -/
def shiftDown (x : DY) (k : Nat) : DY := ⟨x.m, x.e - k⟩

theorem toQ_shiftUp (x : DY) (k : Nat) :
    (x.shiftUp k).toQ = x.toQ * 2 ^ (k : Int) := by
  simp only [shiftUp, toQ]
  rw [zpow_add₀ two_ne_zero_Q]
  ring

theorem toQ_shiftDown (x : DY) (k : Nat) :
    (x.shiftDown k).toQ = x.toQ / 2 ^ (k : Int) := by
  simp only [shiftDown, toQ]
  rw [zpow_sub₀ two_ne_zero_Q]
  ring

/-- Fuel-bounded power-of-two stripping (proof-oriented; not the hot path). -/
def normalizeAux : Nat → DY → DY
  | 0, x => x
  | fuel + 1, x =>
      if x.m % 2 = 0 then
        normalizeAux fuel ⟨Int.ediv x.m 2, x.e + 1⟩
      else x

/-- Strip powers of two from the mantissa (value-preserving). -/
def normalize (x : DY) : DY := normalizeAux x.m.natAbs x

theorem toQ_normalizeAux (fuel : Nat) (x : DY) :
    (normalizeAux fuel x).toQ = x.toQ := by
  induction fuel generalizing x with
  | zero => rfl
  | succ fuel ih =>
      rw [normalizeAux]
      split
      · rename_i h
        rw [ih]
        have h2 : Int.ediv x.m 2 * 2 = x.m := by
          have h1 : Int.ediv x.m 2 * 2 ≤ x.m :=
            Int.ediv_mul_le x.m (by norm_num : (2 : Int) ≠ 0)
          have h3 : x.m < (Int.ediv x.m 2 + 1) * 2 :=
            Int.lt_ediv_add_one_mul_self x.m (by norm_num : (0 : Int) < 2)
          omega
        have h2q : ((Int.ediv x.m 2 : Int) : ℚ) * 2 = (x.m : ℚ) := by
          exact_mod_cast h2
        simp only [toQ]
        rw [zpow_add₀ two_ne_zero_Q, zpow_one]
        calc ((Int.ediv x.m 2 : Int) : ℚ) * (2 ^ (x.e : Int) * 2)
            = ((Int.ediv x.m 2 : Int) : ℚ) * 2 * 2 ^ (x.e : Int) := by ring
          _ = (x.m : ℚ) * 2 ^ (x.e : Int) := by rw [h2q]
      · rfl

theorem toQ_normalize (x : DY) : (x.normalize).toQ = x.toQ :=
  toQ_normalizeAux _ _

/-! ## Comparisons -/

/-- Decidable `≤` (exact: exponent alignment, then `Int` compare). -/
def leB (a b : DY) : Bool :=
  decide (Int.shiftLeft a.m (a.e - min a.e b.e).toNat
    ≤ Int.shiftLeft b.m (b.e - min a.e b.e).toNat)

/-- Decidable `<` (exact). -/
def ltB (a b : DY) : Bool :=
  decide (Int.shiftLeft a.m (a.e - min a.e b.e).toNat
    < Int.shiftLeft b.m (b.e - min a.e b.e).toNat)

/-- The aligned-mantissa factorisation of a value (`2^min` factored left). -/
private theorem toQ_eq_shifted (x : DY) (e0 : Int) (h : e0 ≤ x.e) :
    x.toQ = 2 ^ (e0 : Int) * ((Int.shiftLeft x.m (x.e - e0).toNat : Int) : ℚ) := by
  have e1 : e0 + ((x.e - e0).toNat : Int) = x.e := by omega
  simp only [toQ]
  rw [cast_shiftLeft, mul_left_comm, ← zpow_add₀ two_ne_zero_Q, e1]

theorem toQ_leB (a b : DY) : (a.leB b = true) ↔ a.toQ ≤ b.toQ := by
  simp only [leB, decide_eq_true_eq]
  have ha := toQ_eq_shifted a (min a.e b.e) (min_le_left _ _)
  have hb := toQ_eq_shifted b (min a.e b.e) (min_le_right _ _)
  have hpos : (0 : ℚ) < 2 ^ ((min a.e b.e : Int)) := zpow_pos two_pos_Q _
  rw [ha, hb]
  constructor
  · intro h
    have h' : ((Int.shiftLeft a.m (a.e - min a.e b.e).toNat : Int) : ℚ)
        ≤ ((Int.shiftLeft b.m (b.e - min a.e b.e).toNat : Int) : ℚ) := by
      exact_mod_cast h
    exact mul_le_mul_of_nonneg_left h' (le_of_lt hpos)
  · intro h
    have h' := (mul_le_mul_iff_right₀ hpos).mp h
    exact_mod_cast h'

theorem toQ_ltB (a b : DY) : (a.ltB b = true) ↔ a.toQ < b.toQ := by
  simp only [ltB, decide_eq_true_eq]
  have ha := toQ_eq_shifted a (min a.e b.e) (min_le_left _ _)
  have hb := toQ_eq_shifted b (min a.e b.e) (min_le_right _ _)
  have hpos : (0 : ℚ) < 2 ^ ((min a.e b.e : Int)) := zpow_pos two_pos_Q _
  rw [ha, hb]
  constructor
  · intro h
    have h' : ((Int.shiftLeft a.m (a.e - min a.e b.e).toNat : Int) : ℚ)
        < ((Int.shiftLeft b.m (b.e - min a.e b.e).toNat : Int) : ℚ) := by
      exact_mod_cast h
    exact mul_lt_mul_of_pos_left h' hpos
  · intro h
    have h' := lt_of_mul_lt_mul_left h (le_of_lt hpos)
    exact_mod_cast h'

/-- `min` by value. -/
def min (a b : DY) : DY := if a.leB b then a else b

/-- `max` by value. -/
def max (a b : DY) : DY := if a.leB b then b else a

/-- Four-way `min`. -/
def min4 (a b c d : DY) : DY := (a.min b).min (c.min d)

/-- Four-way `max`. -/
def max4 (a b c d : DY) : DY := (a.max b).max (c.max d)

/-! ## Directed rounding to the `2^-256` grid -/

/-- Floor to the `2^-256` grid mantissa: exact left shift when the value is
grid-representable, Euclidean division by `2^k` (floor semantics) otherwise. -/
def gridFloor (x : DY) : Int :=
  if h : 0 ≤ x.e + 256 then
    Int.shiftLeft x.m (x.e + 256).toNat
  else
    Int.ediv x.m (2 ^ (-256 - x.e).toNat)

/-- Ceil to the `2^-256` grid mantissa. -/
def gridCeil (x : DY) : Int := -gridFloor ⟨-x.m, x.e⟩

/-- Floor spec: the grid floor is the floor of `value * 2^256`. -/
theorem toQ_gridFloor (x : DY) :
    ((x.gridFloor : Int) : ℚ) = ⌊x.toQ * ((roundB : ℚ))⌋ := by
  have hB1 : ((roundB : ℚ)) = (2 : ℚ) ^ (256 : Nat) := by norm_num [roundB]
  have hB : ((roundB : ℚ)) = (2 : ℚ) ^ (((256 : Nat)) : Int) := by
    rw [hB1, zpow_natCast]
  simp only [gridFloor]
  split
  · rename_i h
    have e1 : ((x.e + 256).toNat : Int) = x.e + (((256 : Nat)) : Int) := by omega
    have hx : x.toQ * ((roundB : ℚ))
        = ((Int.shiftLeft x.m (x.e + 256).toNat : Int) : ℚ) := by
      rw [cast_shiftLeft, e1, hB]
      simp only [toQ]
      rw [zpow_add₀ two_ne_zero_Q]
      ring
    rw [hx, Int.floor_intCast]
  · rename_i h
    set k := (-256 - x.e).toNat with hk
    have hkZ : (k : Int) = -256 - x.e := by omega
    have h2 : (1 : Nat) ≤ 2 ^ k := pow_pos (by norm_num : (0 : Nat) < 2) k
    have hcast : ((2 ^ k - 1 : Nat) : Int) + 1 = ((2 : Int) ^ k) := by
      have h3 := Nat.sub_add_cancel h2
      have h4 : (((2 ^ k - 1 : Nat) : Int) + 1) = (((2 ^ k - 1 + 1 : Nat)) : Int) := by
        push_cast
        ring
      rw [h4, h3]
      push_cast
      ring
    have hden : (((2 ^ k - 1 : Nat) : ℚ)) + 1 = (2 : ℚ) ^ ((k : Int)) := by
      have h3 : ((2 ^ k - 1 : Nat) : ℚ) + 1 = ((2 ^ k : Nat) : ℚ) := by
        have h4 : (2 ^ k - 1 : Nat) + 1 = 2 ^ k := Nat.sub_add_cancel h2
        have h5 : (((2 ^ k - 1 : Nat) : ℚ)) + 1
            = (((2 ^ k - 1 : Nat) + 1 : Nat) : ℚ) := by
          push_cast
          ring
        rw [h5, h4]
      rw [h3]
      push_cast
      rw [zpow_natCast]
    have hspec := Kepler.Text.TaylorSecond.Wt0Jet.ediv_eq_floor x.m (2 ^ k - 1)
    rw [hcast, hden] at hspec
    have hx : x.toQ * ((roundB : ℚ)) = (x.m : ℚ) / (2 : ℚ) ^ ((k : Int)) := by
      rw [hB]
      have h5 : x.toQ * (2 : ℚ) ^ (((256 : Nat)) : Int)
          = (x.m : ℚ) * 2 ^ (x.e + ((256 : Nat) : Int)) := by
        simp only [toQ]
        rw [zpow_add₀ two_ne_zero_Q]
        ring
      rw [h5]
      have h6 : x.e + ((256 : Nat) : Int) = -(k : Int) := by omega
      rw [h6, zpow_neg, div_eq_mul_inv]
    rw [hx]
    exact hspec

/-- Ceil spec: the grid ceil is the ceil of `value * 2^256`. -/
theorem toQ_gridCeil (x : DY) :
    ((x.gridCeil : Int) : ℚ) = ⌈x.toQ * ((roundB : ℚ))⌉ := by
  simp only [gridCeil]
  rw [Int.cast_neg, toQ_gridFloor]
  have hneg : (⟨-x.m, x.e⟩ : DY).toQ = -x.toQ := by
    show (⟨-x.m, x.e⟩ : DY).toQ = _
    exact toQ_neg x
  rw [hneg, neg_mul, Int.floor_neg, Int.cast_neg, neg_neg]

/-- Outward (floor side): the grid floor does not exceed the value. -/
theorem gridFloor_le (x : DY) : ((x.gridFloor : Int) : ℚ) ≤ x.toQ * ((roundB : ℚ)) := by
  rw [toQ_gridFloor]
  exact Int.floor_le _

/-- Outward (ceil side): the value does not exceed the grid ceil. -/
theorem le_gridCeil (x : DY) : x.toQ * ((roundB : ℚ)) ≤ ((x.gridCeil : Int) : ℚ) := by
  rw [toQ_gridCeil]
  exact Int.le_ceil _

/-- Grid rounding is exact on grid-aligned values (floor side). -/
theorem gridFloor_aligned (m : Int) : (⟨m, -256⟩ : DY).gridFloor = m := by
  have h : (0:Int) ≤ (⟨m, -256⟩ : DY).e + 256 := by norm_num
  rw [gridFloor, dif_pos h]
  show Int.shiftLeft m 0 = m
  rw [show Int.shiftLeft m 0 = m from Int.shiftLeft_zero m]

/-- Grid rounding is exact on grid-aligned values (ceil side). -/
theorem gridCeil_aligned (m : Int) : (⟨m, -256⟩ : DY).gridCeil = m := by
  have h : (⟨m, -256⟩ : DY).gridCeil = -((⟨-m, -256⟩ : DY).gridFloor) := rfl
  rw [h, gridFloor_aligned, neg_neg]

end DY

/-! ## Value lemmas for `min`/`max` (root `min`/`max` statements) -/

theorem DY.toQ_min (a b : DY) : (a.min b).toQ = Min.min a.toQ b.toQ := by
  simp only [DY.min]
  by_cases h : a.toQ ≤ b.toQ
  · rw [if_pos ((DY.toQ_leB a b).mpr h), min_eq_left h]
  · rw [if_neg (fun hh => h ((DY.toQ_leB a b).mp hh)), min_eq_right (le_of_not_ge h)]

theorem DY.toQ_max (a b : DY) : (a.max b).toQ = Max.max a.toQ b.toQ := by
  simp only [DY.max]
  by_cases h : a.toQ ≤ b.toQ
  · rw [if_pos ((DY.toQ_leB a b).mpr h), max_eq_right h]
  · rw [if_neg (fun hh => h ((DY.toQ_leB a b).mp hh)), max_eq_left (le_of_not_ge h)]

theorem DY.toQ_min4 (a b c d : DY) :
    (a.min4 b c d).toQ = Min.min (Min.min a.toQ b.toQ) (Min.min c.toQ d.toQ) := by
  simp only [DY.min4, DY.toQ_min]

theorem DY.toQ_max4 (a b c d : DY) :
    (a.max4 b c d).toQ = Max.max (Max.max a.toQ b.toQ) (Max.max c.toQ d.toQ) := by
  simp only [DY.max4, DY.toQ_max]

#print axioms DY.toQ_add
#print axioms DY.toQ_mul
#print axioms DY.toQ_leB
#print axioms DY.toQ_gridFloor
#print axioms DY.toQ_gridCeil
#print axioms DY.toQ_normalize
#print axioms DY.toQ_min4
#print axioms DY.toQ_max4

end Hess829
end Kepler.Text.TaylorSecond
