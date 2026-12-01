/-
Kepler.Text.TaylorSecond.Wt0JetKit — lane `wt0-jet-checker-w1` (2026-11-29).

The computable floor of the wt0 strict-HOL second-order leaf: exact rationals
as `(num, den)` pairs stored with an *offset* denominator (`den + 1`, so
positivity is automatic and no well-formedness hypotheses appear anywhere),
and rounding to the `1/2^256` grid via `Int.ediv`.  Every operation is
kernel-reducible (`Int`/`Nat` primitives only), so a single kernel `decide`
can replay the whole 264-node jet.  (`Rat`'s arithmetic is `@[irreducible]`
in Lean core and therefore does *not* reduce in the kernel, which is what
blocks a direct `decide` on the `ℚ`-valued jet.)

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Wt0W.Wt0RoundKit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt

namespace Kepler.Text.TaylorSecond
namespace Wt0Jet

set_option autoImplicit false

open Kepler.Text
open HOL2

/-! ## Exact rationals as offset-denominator pairs -/

/-- An exact rational `n / (d + 1)`.  The `+ 1` keeps every denominator
positive without proof fields, so the kernel can compute with the data. -/
structure QR where
  n : Int
  d : Nat
  deriving DecidableEq, Repr

/-- The rational value of a `QR`. -/
def QR.toQ (x : QR) : ℚ := (x.n : ℚ) / ((x.d : ℚ) + 1)

def QR.add (a b : QR) : QR :=
  ⟨a.n * ((b.d : Int) + 1) + b.n * ((a.d : Int) + 1), (a.d + 1) * (b.d + 1) - 1⟩

def QR.sub (a b : QR) : QR :=
  ⟨a.n * ((b.d : Int) + 1) - b.n * ((a.d : Int) + 1), (a.d + 1) * (b.d + 1) - 1⟩

def QR.neg (a : QR) : QR := ⟨-a.n, a.d⟩

def QR.mul (a b : QR) : QR := ⟨a.n * b.n, (a.d + 1) * (b.d + 1) - 1⟩

/-- Reciprocal, sign-preserving; total (`0⁻¹ = 0`, exactly as in `ℚ`). -/
def QR.inv (a : QR) : QR :=
  if a.n = 0 then ⟨0, 0⟩
  else if a.n < 0 then ⟨-((a.d : Int) + 1), a.n.natAbs - 1⟩
  else ⟨(a.d : Int) + 1, a.n.natAbs - 1⟩

/-- Decidable comparison `a ≤ b`. -/
def QR.le (a b : QR) : Bool :=
  decide (a.n * ((b.d : Int) + 1) ≤ b.n * ((a.d : Int) + 1))

/-- Decidable comparison `a < b`. -/
def QR.lt (a b : QR) : Bool :=
  decide (a.n * ((b.d : Int) + 1) < b.n * ((a.d : Int) + 1))

def QR.max (a b : QR) : QR := if a.le b then b else a

def QR.min (a b : QR) : QR := if a.le b then a else b

/-- Floor to an integer (`Int.ediv` is floor division for positive divisors). -/
def QR.floor (a : QR) : Int := Int.ediv a.n ((a.d : Int) + 1)

/-- Ceiling to an integer. -/
def QR.ceil (a : QR) : Int := -Int.ediv (-a.n) ((a.d : Int) + 1)

/-! ### Bridge lemmas (`QR` → `ℚ`) -/

theorem dsucc_cast (a b : Nat) :
    ((((a + 1) * (b + 1) - 1 : Nat)) : ℚ) + 1
      = ((a + 1 : Nat) : ℚ) * ((b + 1 : Nat) : ℚ) := by
  have h : ((a + 1) * (b + 1) - 1 + 1 : Nat) = (a + 1) * (b + 1) :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b)))
  have h2 : ((((a + 1) * (b + 1) - 1 : Nat)) : ℚ) + 1
      = ((((a + 1) * (b + 1) - 1 + 1 : Nat)) : ℚ) := by push_cast; ring
  rw [h2, h]
  push_cast
  ring

theorem toQ_add (a b : QR) : (a.add b).toQ = a.toQ + b.toQ := by
  simp only [QR.add, QR.toQ]
  rw [dsucc_cast a.d b.d]
  push_cast
  rw [div_add_div _ _ (by positivity) (by positivity)]
  ring

theorem toQ_sub (a b : QR) : (a.sub b).toQ = a.toQ - b.toQ := by
  simp only [QR.sub, QR.toQ]
  rw [dsucc_cast a.d b.d]
  push_cast
  rw [div_sub_div _ _ (by positivity) (by positivity)]
  ring

theorem toQ_neg (a : QR) : (a.neg).toQ = -a.toQ := by
  simp only [QR.neg, QR.toQ]
  push_cast
  ring

theorem toQ_mul (a b : QR) : (a.mul b).toQ = a.toQ * b.toQ := by
  simp only [QR.mul, QR.toQ]
  rw [dsucc_cast a.d b.d]
  push_cast
  rw [div_mul_div_comm]

theorem toQ_inv (a : QR) : (a.inv).toQ = (a.toQ)⁻¹ := by
  by_cases h0 : a.n = 0
  · simp only [QR.inv, if_pos h0, QR.toQ]
    rw [h0]
    push_cast
    simp
  · have hpos : 0 < a.n.natAbs := Int.natAbs_pos.mpr h0
    have hsucc : ((a.n.natAbs - 1 : Nat) : ℚ) + 1 = |(a.n : ℚ)| := by
      have h1 : a.n.natAbs - 1 + 1 = a.n.natAbs := Nat.sub_add_cancel hpos
      have h2 : (((a.n.natAbs - 1 : Nat)) : ℚ) + 1
          = (((a.n.natAbs - 1 + 1 : Nat)) : ℚ) := by push_cast; ring
      rw [h2, h1, Nat.cast_natAbs]
      push_cast; ring
    have h2 : (a.toQ)⁻¹ = ((a.d : ℚ) + 1) / (a.n : ℚ) := by
      simp only [QR.toQ]; rw [inv_div]
    rw [h2]
    simp only [QR.inv, if_neg h0, QR.toQ]
    by_cases hneg : a.n < 0
    · simp only [if_pos hneg]
      rw [hsucc]
      have hn : (a.n : ℚ) < 0 := by exact_mod_cast hneg
      rw [abs_of_neg hn]
      push_cast
      rw [neg_div_neg_eq]
    · simp only [if_neg hneg]
      rw [hsucc]
      have hn : (0 : ℚ) ≤ (a.n : ℚ) := by
        have : (0 : Int) ≤ a.n := Int.not_lt.mp hneg
        exact_mod_cast this
      rw [abs_of_nonneg hn]
      push_cast
      ring

theorem toQ_le (a b : QR) : (a.le b = true) ↔ a.toQ ≤ b.toQ := by
  simp only [QR.le, QR.toQ, decide_eq_true_eq]
  constructor
  · intro h
    have h' : (a.n : ℚ) * ((b.d : ℚ) + 1) ≤ (b.n : ℚ) * ((a.d : ℚ) + 1) := by
      exact_mod_cast h
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · intro h
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
    have h' : ((a.n * ((b.d : Int) + 1) : Int) : ℚ) ≤ ((b.n * ((a.d : Int) + 1) : Int) : ℚ) := by
      push_cast; linarith
    exact_mod_cast h'

theorem toQ_lt (a b : QR) : (a.lt b = true) ↔ a.toQ < b.toQ := by
  simp only [QR.lt, QR.toQ, decide_eq_true_eq]
  constructor
  · intro h
    have h' : (a.n : ℚ) * ((b.d : ℚ) + 1) < (b.n : ℚ) * ((a.d : ℚ) + 1) := by
      exact_mod_cast h
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  · intro h
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h
    have h' : ((a.n * ((b.d : Int) + 1) : Int) : ℚ) < ((b.n * ((a.d : Int) + 1) : Int) : ℚ) := by
      push_cast; linarith
    exact_mod_cast h'

theorem toQ_max (a b : QR) : (a.max b).toQ = max a.toQ b.toQ := by
  simp only [QR.max]
  by_cases h : a.toQ ≤ b.toQ
  · rw [if_pos ((toQ_le a b).mpr h), max_eq_right h]
  · rw [if_neg (fun hh => h ((toQ_le a b).mp hh)), max_eq_left (le_of_not_ge h)]

theorem toQ_min (a b : QR) : (a.min b).toQ = min a.toQ b.toQ := by
  simp only [QR.min]
  by_cases h : a.toQ ≤ b.toQ
  · rw [if_pos ((toQ_le a b).mpr h), min_eq_left h]
  · rw [if_neg (fun hh => h ((toQ_le a b).mp hh)), min_eq_right (le_of_not_ge h)]

theorem toQ_min4 (a b c d : QR) :
    (QR.min (QR.min a b) (QR.min c d)).toQ = min (min a.toQ b.toQ) (min c.toQ d.toQ) := by
  rw [toQ_min (QR.min a b) (QR.min c d), toQ_min a b, toQ_min c d]

theorem toQ_max4 (a b c d : QR) :
    (QR.max (QR.max a b) (QR.max c d)).toQ = max (max a.toQ b.toQ) (max c.toQ d.toQ) := by
  rw [toQ_max (QR.max a b) (QR.max c d), toQ_max a b, toQ_max c d]

/-- `Int.ediv` is the floor of the exact quotient. -/
theorem ediv_eq_floor (n : Int) (d : Nat) :
    ((Int.ediv n ((d : Int) + 1) : Int) : ℚ) = ⌊(n : ℚ) / ((d : ℚ) + 1)⌋ := by
  have hd' : (0 : ℚ) < (d : ℚ) + 1 := by positivity
  have hd'' : (0 : Int) < (d : Int) + 1 := by positivity
  have h1 : ((Int.ediv n ((d : Int) + 1) : Int) : ℚ) ≤ (n : ℚ) / ((d : ℚ) + 1) := by
    have h := Int.ediv_mul_le n (ne_of_gt hd'')
    have h' : ((Int.ediv n ((d : Int) + 1) : Int) : ℚ) * ((d : ℚ) + 1) ≤ (n : ℚ) := by
      exact_mod_cast h
    exact (le_div_iff₀ hd').mpr h'
  have h2 : (n : ℚ) / ((d : ℚ) + 1) < ((Int.ediv n ((d : Int) + 1) : Int) : ℚ) + 1 := by
    have h := Int.lt_ediv_add_one_mul_self n hd''
    have h' : (n : ℚ) < (((Int.ediv n ((d : Int) + 1) : Int) : ℚ) + 1) * ((d : ℚ) + 1) := by
      exact_mod_cast h
    exact (div_lt_iff₀ hd').mpr h'
  have h3 : ⌊(n : ℚ) / ((d : ℚ) + 1)⌋ = Int.ediv n ((d : Int) + 1) :=
    Int.floor_eq_iff.mpr ⟨h1, h2⟩
  rw [h3]

theorem toQ_floor (a : QR) : ((a.floor : Int) : ℚ) = ⌊a.toQ⌋ := by
  simp only [QR.floor, QR.toQ]
  exact ediv_eq_floor a.n a.d

theorem toQ_ceil (a : QR) : ((a.ceil : Int) : ℚ) = ⌈a.toQ⌉ := by
  simp only [QR.ceil, QR.toQ]
  rw [show ((-Int.ediv (-a.n) ((a.d : Int) + 1) : Int) : ℚ)
      = -((Int.ediv (-a.n) ((a.d : Int) + 1) : Int) : ℚ) by push_cast; ring]
  rw [ediv_eq_floor (-a.n) a.d]
  simp only [Int.cast_neg, Int.cast_natCast]
  rw [show ((-(a.n : ℚ)) / ((a.d : ℚ) + 1)) = -((a.n : ℚ) / ((a.d : ℚ) + 1)) by ring]
  rw [Int.floor_neg]
  push_cast
  ring

/-- `num/den` as an offset pair. -/
theorem ediv_num_lo (q : ℚ) : ((Int.ediv q.num (q.den : Int) : Int) : ℚ) = ⌊q⌋ := by
  have hd : (((q.den - 1 : Nat)) : Int) + 1 = (q.den : Int) := by
    have h := Nat.sub_add_cancel q.den_pos
    omega
  rw [← hd, ediv_eq_floor]
  have hq : ((q.den - 1 : Nat) : ℚ) + 1 = (q.den : ℚ) := by
    have h := Nat.sub_add_cancel q.den_pos
    exact_mod_cast congrArg (fun n : Nat => (n : ℚ)) h
  rw [hq, Rat.num_div_den]

theorem ediv_num_hi (q : ℚ) : ((-Int.ediv (-q.num) (q.den : Int) : Int) : ℚ) = ⌈q⌉ := by
  have hd : (((q.den - 1 : Nat)) : Int) + 1 = (q.den : Int) := by
    have h := Nat.sub_add_cancel q.den_pos
    omega
  rw [show ((-Int.ediv (-q.num) (q.den : Int) : Int) : ℚ)
      = -((Int.ediv (-q.num) (q.den : Int) : Int) : ℚ) by push_cast; ring]
  rw [← hd, ediv_eq_floor]
  have hq : ((q.den - 1 : Nat) : ℚ) + 1 = (q.den : ℚ) := by
    have h := Nat.sub_add_cancel q.den_pos
    exact_mod_cast congrArg (fun n : Nat => (n : ℚ)) h
  rw [hq]
  simp only [Int.cast_neg, Int.cast_natCast]
  rw [show ((-(q.num : ℚ)) / (q.den : ℚ)) = -q by rw [neg_div, Rat.num_div_den]]
  rw [Int.floor_neg]
  push_cast
  ring

/-! ## Exact rational intervals -/

/-- An interval with `QR` endpoints. -/
structure QI where
  lo : QR
  hi : QR
  deriving DecidableEq, Repr

/-- The `QInterval` value of a `QI`. -/
def QI.toQI (I : QI) : QInterval := ⟨I.lo.toQ, I.hi.toQ⟩

def QI.const (q : QR) : QI := ⟨q, q⟩

def QI.add (I J : QI) : QI := ⟨I.lo.add J.lo, I.hi.add J.hi⟩

def QI.neg (I : QI) : QI := ⟨I.hi.neg, I.lo.neg⟩

def QI.sub (I J : QI) : QI := I.add J.neg

def QI.mul (I J : QI) : QI :=
  ⟨QR.min (QR.min (I.lo.mul J.lo) (I.lo.mul J.hi))
     (QR.min (I.hi.mul J.lo) (I.hi.mul J.hi)),
   QR.max (QR.max (I.lo.mul J.lo) (I.lo.mul J.hi))
     (QR.max (I.hi.mul J.lo) (I.hi.mul J.hi))⟩

def QI.inv (I : QI) : QI := ⟨QR.min I.lo.inv I.hi.inv, QR.max I.lo.inv I.hi.inv⟩

def QI.scale (q : QR) (I : QI) : QI := (QI.const q).mul I

/-- HOL's `iabs = max hi (-lo)`. -/
def QI.iabs (I : QI) : QR := QR.max I.hi I.lo.neg

/-- Extensionality for `QInterval` values. -/
theorem QInterval.ext' (a b : QInterval) (h1 : a.lo = b.lo) (h2 : a.hi = b.hi) :
    a = b := by cases a; cases b; simp_all

theorem toQI_const (q : QR) : (QI.const q).toQI = QInterval.const q.toQ := rfl

theorem toQI_add (I J : QI) : (I.add J).toQI = I.toQI.add J.toQI := by
  apply QInterval.ext'
  · simp only [QI.add, QI.toQI, QInterval.add]; rw [toQ_add]
  · simp only [QI.add, QI.toQI, QInterval.add]; rw [toQ_add]

theorem toQI_neg (I : QI) : (I.neg).toQI = I.toQI.neg := by
  apply QInterval.ext'
  · simp only [QI.neg, QI.toQI, QInterval.neg]; rw [toQ_neg]
  · simp only [QI.neg, QI.toQI, QInterval.neg]; rw [toQ_neg]

theorem toQI_sub (I J : QI) : (I.sub J).toQI = I.toQI.sub J.toQI := by
  show (I.add J.neg).toQI = I.toQI.add J.toQI.neg
  rw [toQI_add, toQI_neg]

theorem toQI_mul (I J : QI) : (I.mul J).toQI = I.toQI.mul J.toQI := by
  apply QInterval.ext'
  · simp only [QI.mul, QI.toQI, QInterval.mul]
    rw [toQ_min4]
    simp only [toQ_mul]
  · simp only [QI.mul, QI.toQI, QInterval.mul]
    rw [toQ_max4]
    simp only [toQ_mul]

theorem toQI_inv (I : QI) :
    (I.inv).toQI = I.toQI.inv := by
  apply QInterval.ext'
  · simp only [QI.inv, QI.toQI, QInterval.inv]
    rw [toQ_min]
    simp only [toQ_inv]
  · simp only [QI.inv, QI.toQI, QInterval.inv]
    rw [toQ_max]
    simp only [toQ_inv]

theorem toQI_iabs (I : QI) : (I.iabs).toQ = QInterval.iabs I.toQI := by
  simp only [QI.iabs, QInterval.iabs, QI.toQI]
  rw [toQ_max, toQ_neg]

/-! ## Kernel-reducible grid rounding -/

/-- A grid endpoint as a rational. -/
def qBz (z : Int) : ℚ := (z : ℚ) / (roundB : ℚ)

/-- Outward rounding of a `QInterval` to the `1/2^256` grid, through
`Rat.num`/`Rat.den` and `Int.ediv` (all kernel-reducible). -/
def roundOutK (I : QInterval) : QInterval :=
  ⟨qBz (Int.ediv (I.lo * (roundB : ℚ)).num ((I.lo * (roundB : ℚ)).den : Int)),
   qBz (- Int.ediv (-(I.hi * (roundB : ℚ)).num) ((I.hi * (roundB : ℚ)).den : Int))⟩

/-- `roundOutK` is an exact outer rounding. -/
theorem outer_roundOutK (I : QInterval) : QInterval.Outer I (roundOutK I) := by
  have h1 : ⌊I.lo * (roundB : ℚ)⌋ ≤ I.lo * (roundB : ℚ) := Int.floor_le _
  have h2 : I.hi * (roundB : ℚ) ≤ ⌈I.hi * (roundB : ℚ)⌉ := Int.le_ceil _
  constructor
  · simp only [roundOutK, QInterval.lo, qBz, ediv_num_lo]
    exact (div_le_iff₀ roundB_pos).mpr (by linarith)
  · simp only [roundOutK, QInterval.hi, qBz, ediv_num_hi]
    rw [le_div_iff₀ roundB_pos]
    linarith

/-- The grid-rounded jet (same function, outer channels). -/
def gridJetK {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {f : (Fin 3 → ℝ) → ℝ} (J : HOL2Jet D c wQ f) : HOL2Jet D c wQ f where
  v := roundOutK J.v
  g := fun i => roundOutK (J.g i)
  e := fun i j h => roundOutK (J.e i j h)
  hc := J.hc
  diff2c := J.diff2c
  v_mem := QInterval.mem_of_outer (outer_roundOutK J.v) J.v_mem
  g_mem := fun i => QInterval.mem_of_outer (outer_roundOutK (J.g i)) (J.g_mem i)
  e_mem := fun x hx i j h =>
    QInterval.mem_of_outer (outer_roundOutK (J.e i j h)) (J.e_mem x hx i j h)

/-- Grid rounding of a `QI` (denominator stored as `roundB - 1`). -/
def roundQI (I : QI) : QI :=
  ⟨⟨Int.ediv (I.lo.n * (roundB : Int)) ((I.lo.d : Int) + 1), roundB - 1⟩,
   ⟨-Int.ediv (-(I.hi.n * (roundB : Int))) ((I.hi.d : Int) + 1), roundB - 1⟩⟩

theorem roundQI_dsucc : ((roundB - 1 : Nat) : ℚ) + 1 = (roundB : ℚ) := by
  have h : roundB - 1 + 1 = roundB := Nat.sub_add_cancel (by norm_num [roundB])
  exact_mod_cast congrArg (fun n : Nat => (n : ℚ)) h

theorem roundB_ne : (roundB : ℚ) ≠ 0 := ne_of_gt roundB_pos

theorem ediv_grid_lo (n : Int) (d : Nat) :
    ((Int.ediv (n * (roundB : Int)) ((d : Int) + 1) : Int) : ℚ)
      = ⌊((n : ℚ) / ((d : ℚ) + 1)) * (roundB : ℚ)⌋ := by
  rw [ediv_eq_floor (n * (roundB : Int)) d]
  congr 1
  push_cast
  ring

theorem ediv_grid_hi (n : Int) (d : Nat) :
    ((-Int.ediv (-(n * (roundB : Int))) ((d : Int) + 1) : Int) : ℚ)
      = ⌈((n : ℚ) / ((d : ℚ) + 1)) * (roundB : ℚ)⌉ := by
  rw [show ((-Int.ediv (-(n * (roundB : Int))) ((d : Int) + 1) : Int) : ℚ)
      = -((Int.ediv (-(n * (roundB : Int))) ((d : Int) + 1) : Int) : ℚ) by push_cast; ring]
  rw [ediv_eq_floor (-(n * (roundB : Int))) d]
  rw [show (((-(n * (roundB : Int)) : Int) : ℚ) / ((d : ℚ) + 1))
      = -(((n : ℚ) / ((d : ℚ) + 1)) * (roundB : ℚ)) by push_cast; ring]
  rw [Int.floor_neg]
  push_cast
  ring

theorem toQI_roundQI (I : QI) : (roundQI I).toQI = roundOutK I.toQI := by
  apply QInterval.ext'
  · simp only [roundQI, roundOutK, QI.toQI, QInterval.lo, qBz, QR.toQ, roundQI_dsucc,
      ediv_grid_lo, ediv_num_lo]
  · simp only [roundQI, roundOutK, QI.toQI, QInterval.hi, qBz, QR.toQ, roundQI_dsucc,
      ediv_grid_hi, ediv_num_hi]

/-! ## Node data and the jet relation -/

/-- The ten stored channels of a node: value, centre gradient, box Hessian
(lower triangle `00 10 20 11 21 22`). -/
structure JetD where
  v : QI
  g0 : QI
  g1 : QI
  g2 : QI
  e00 : QI
  e10 : QI
  e20 : QI
  e11 : QI
  e21 : QI
  e22 : QI
  deriving DecidableEq, Repr

def JetD.gAt (X : JetD) (i : Fin 3) : QI :=
  if i.val = 0 then X.g0 else if i.val = 1 then X.g1 else X.g2

def JetD.eAt (X : JetD) (i j : Fin 3) (_ : j ≤ i) : QI :=
  if i.val = 0 then X.e00
  else if i.val = 1 then (if j.val = 0 then X.e10 else X.e11)
  else (if j.val = 0 then X.e20 else if j.val = 1 then X.e21 else X.e22)

/-- Canonical (symmetric) Hessian accessor, exactly `HOL2.eL`. -/
def JetD.eL (X : JetD) (i j : Fin 3) : QI :=
  if h : j ≤ i then X.eAt i j h else X.eAt j i (le_of_lt (lt_of_not_ge h))

theorem JetD.eAt_00 (X : JetD) (h : (0 : Fin 3) ≤ 0) : X.eAt 0 0 h = X.e00 := rfl
theorem JetD.eAt_10 (X : JetD) (h : (0 : Fin 3) ≤ 1) : X.eAt 1 0 h = X.e10 := rfl
theorem JetD.eAt_20 (X : JetD) (h : (0 : Fin 3) ≤ 2) : X.eAt 2 0 h = X.e20 := rfl
theorem JetD.eAt_11 (X : JetD) (h : (1 : Fin 3) ≤ 1) : X.eAt 1 1 h = X.e11 := rfl
theorem JetD.eAt_21 (X : JetD) (h : (1 : Fin 3) ≤ 2) : X.eAt 2 1 h = X.e21 := rfl
theorem JetD.eAt_22 (X : JetD) (h : (2 : Fin 3) ≤ 2) : X.eAt 2 2 h = X.e22 := rfl

/-- The relation the checker certifies: the true jet's channels are *exactly*
the stored grid values. -/
structure JetEq {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {f : (Fin 3 → ℝ) → ℝ} (J : HOL2Jet D c wQ f) (X : JetD) : Prop where
  v : J.v = X.v.toQI
  g : ∀ i, J.g i = (X.gAt i).toQI
  e : ∀ i j (h : j ≤ i), J.e i j h = (X.eAt i j h).toQI

/-- Transport a `JetEq` across an equality of the *data* side: a node's literal
`dLit` data may be checked equal to the step's canonical value by `decide`. -/
theorem JetEq.of_eq {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {f : (Fin 3 → ℝ) → ℝ} {J : HOL2Jet D c wQ f} {X X' : JetD}
    (h : JetEq J X) (hX : X = X') : JetEq J X' := hX ▸ h

theorem eL_eq {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {f : (Fin 3 → ℝ) → ℝ} {J : HOL2Jet D c wQ f} {X : JetD}
    (h : JetEq J X) (i j : Fin 3) :
    HOL2.eL J i j = (JetD.eL X i j).toQI := by
  by_cases hle : j ≤ i
  · rw [show HOL2.eL J i j = J.e i j hle from dif_pos hle,
        show JetD.eL X i j = X.eAt i j hle from dif_pos hle, h.e i j hle]
  · rw [show HOL2.eL J i j = J.e j i (le_of_lt (lt_of_not_ge hle)) from dif_neg hle,
        show JetD.eL X i j = X.eAt j i (le_of_lt (lt_of_not_ge hle)) from dif_neg hle,
        h.e j i (le_of_lt (lt_of_not_ge hle))]

/-! ## Derived quantities on the checker side -/

def dTwo : QR := ⟨2, 0⟩
def dHalf : QR := ⟨1, 1⟩
def dZero : QR := ⟨0, 0⟩
def dOne : QR := ⟨1, 0⟩

theorem toQ_dTwo : dTwo.toQ = 2 := by norm_num [dTwo, QR.toQ]
theorem toQ_dHalf : dHalf.toQ = (1 / 2 : ℚ) := by norm_num [dHalf, QR.toQ]
theorem toQ_dZero : dZero.toQ = 0 := by norm_num [dZero, QR.toQ]
theorem toQ_dOne : dOne.toQ = 1 := by norm_num [dOne, QR.toQ]

def dSum2 (w0 w1 w2 : QR) (X : JetD) : QR :=
  QR.add (QR.add (QR.mul w0 (X.gAt 0).iabs) (QR.mul w1 (X.gAt 1).iabs))
    (QR.mul w2 (X.gAt 2).iabs)

def dErr (w0 w1 w2 : QR) (X : JetD) : QR :=
  QR.add (QR.add (QR.mul w0 (QR.mul w0 (X.eL 0 0).iabs))
      (QR.mul w1 (QR.add (QR.mul w1 (X.eL 1 1).iabs)
        (QR.mul dTwo (QR.mul w0 (X.eL 1 0).iabs)))))
    (QR.mul w2 (QR.add (QR.add (QR.mul w2 (X.eL 2 2).iabs)
        (QR.mul dTwo (QR.mul w0 (X.eL 2 0).iabs)))
      (QR.mul dTwo (QR.mul w1 (X.eL 2 1).iabs))))

def dInfl (w0 w1 w2 : QR) (X : JetD) : QR :=
  QR.add (dSum2 w0 w1 w2 X) (QR.mul dHalf (dErr w0 w1 w2 X))

def dVB (w0 w1 w2 : QR) (X : JetD) : QI :=
  ⟨QR.sub X.v.lo (dInfl w0 w1 w2 X), QR.add X.v.hi (dInfl w0 w1 w2 X)⟩

def dPB (w0 w1 w2 : QR) (X : JetD) (i : Fin 3) : QI :=
  let s : QR := QR.add (QR.add (QR.mul w0 (X.eL i 0).iabs) (QR.mul w1 (X.eL i 1).iabs))
    (QR.mul w2 (X.eL i 2).iabs)
  ⟨QR.sub (X.gAt i).lo s, QR.add (X.gAt i).hi s⟩

/-! ## Bridges for the derived quantities -/

theorem sum2q_eq {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {f : (Fin 3 → ℝ) → ℝ} {J : HOL2Jet D c wQ f} {X : JetD}
    {w0 w1 w2 : QR} (ha : JetEq J X)
    (hW0 : w0.toQ = wQ 0) (hW1 : w1.toQ = wQ 1) (hW2 : w2.toQ = wQ 2) :
    HOL2.sum2q (wQ := wQ) J = (dSum2 w0 w1 w2 X).toQ := by
  simp only [HOL2.sum2q, dSum2, toQ_add, toQ_mul, toQI_iabs]
  rw [← hW0, ← hW1, ← hW2]
  rw [← ha.g 0, ← ha.g 1, ← ha.g 2]

theorem errq_eq {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {f : (Fin 3 → ℝ) → ℝ} {J : HOL2Jet D c wQ f} {X : JetD}
    {w0 w1 w2 : QR} (ha : JetEq J X)
    (hW0 : w0.toQ = wQ 0) (hW1 : w1.toQ = wQ 1) (hW2 : w2.toQ = wQ 2) :
    HOL2.errq (wQ := wQ) J = (dErr w0 w1 w2 X).toQ := by
  simp only [HOL2.errq, dErr, toQ_add, toQ_mul, toQI_iabs, toQ_dTwo]
  rw [← hW0, ← hW1, ← hW2]
  rw [← eL_eq ha 0 0, ← eL_eq ha 1 1, ← eL_eq ha 2 2,
      ← eL_eq ha 1 0, ← eL_eq ha 2 0, ← eL_eq ha 2 1]
  try ring

theorem infl_eq {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {f : (Fin 3 → ℝ) → ℝ} {J : HOL2Jet D c wQ f} {X : JetD}
    {w0 w1 w2 : QR} (ha : JetEq J X)
    (hW0 : w0.toQ = wQ 0) (hW1 : w1.toQ = wQ 1) (hW2 : w2.toQ = wQ 2) :
    HOL2.sum2q (wQ := wQ) J + HOL2.errq (wQ := wQ) J / 2
      = (dInfl w0 w1 w2 X).toQ := by
  simp only [dInfl, toQ_add, toQ_mul, toQ_dHalf]
  rw [sum2q_eq ha hW0 hW1 hW2, errq_eq ha hW0 hW1 hW2]
  ring

theorem VBq_eq {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {f : (Fin 3 → ℝ) → ℝ} {J : HOL2Jet D c wQ f} {X : JetD}
    {w0 w1 w2 : QR} (ha : JetEq J X)
    (hW0 : w0.toQ = wQ 0) (hW1 : w1.toQ = wQ 1) (hW2 : w2.toQ = wQ 2) :
    HOL2.VBq (wQ := wQ) J = (dVB w0 w1 w2 X).toQI := by
  have hv : J.v.lo = (X.v).lo.toQ := by rw [ha.v]; rfl
  have hvh : J.v.hi = (X.v).hi.toQ := by rw [ha.v]; rfl
  apply QInterval.ext'
  · simp only [HOL2.VBq, dVB, QI.toQI, QInterval.lo, QInterval.hi, toQ_sub, toQ_add]
    rw [infl_eq ha hW0 hW1 hW2, ← hv]
  · simp only [HOL2.VBq, dVB, QI.toQI, QInterval.lo, QInterval.hi, toQ_sub, toQ_add]
    rw [infl_eq ha hW0 hW1 hW2, ← hvh]

theorem PBq_eq {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {f : (Fin 3 → ℝ) → ℝ} {J : HOL2Jet D c wQ f} {X : JetD}
    {w0 w1 w2 : QR} (ha : JetEq J X)
    (hW0 : w0.toQ = wQ 0) (hW1 : w1.toQ = wQ 1) (hW2 : w2.toQ = wQ 2)
    (i : Fin 3) :
    HOL2.PBq (wQ := wQ) J i = (dPB w0 w1 w2 X i).toQI := by
  have hgl : (J.g i).lo = (X.gAt i).lo.toQ := by rw [ha.g i]; rfl
  have hgh : (J.g i).hi = (X.gAt i).hi.toQ := by rw [ha.g i]; rfl
  have he0 : (HOL2.eL J i 0).iabs
      = ({ lo := (X.eL i 0).lo.toQ, hi := (X.eL i 0).hi.toQ } : QInterval).iabs := by
    rw [eL_eq ha i 0]
    rfl
  have he1 : (HOL2.eL J i 1).iabs
      = ({ lo := (X.eL i 1).lo.toQ, hi := (X.eL i 1).hi.toQ } : QInterval).iabs := by
    rw [eL_eq ha i 1]
    rfl
  have he2 : (HOL2.eL J i 2).iabs
      = ({ lo := (X.eL i 2).lo.toQ, hi := (X.eL i 2).hi.toQ } : QInterval).iabs := by
    rw [eL_eq ha i 2]
    rfl
  apply QInterval.ext'
  · simp only [HOL2.PBq, dPB, QI.toQI, QInterval.lo, QInterval.hi, toQ_sub, toQ_add,
      toQ_mul, toQI_iabs, Fin.sum_univ_three]
    rw [← hgl, ← he0, ← he1, ← he2, ← hW0, ← hW1, ← hW2]
    try ring
  · simp only [HOL2.PBq, dPB, QI.toQI, QInterval.lo, QInterval.hi, toQ_sub, toQ_add,
      toQ_mul, toQI_iabs, Fin.sum_univ_three]
    rw [← hgh, ← he0, ← he1, ← he2, ← hW0, ← hW1, ← hW2]
    try ring

/-! ## Checker data constructors -/

def dZeroI : QI := QI.const dZero

/-- The unary data of `inv` on `I` (value / first / second). -/
def invFirst (I : QI) : QI := (I.inv.mul I.inv).neg
def invSecond (I : QI) : QI := (QI.const dTwo).mul ((I.inv.mul I.inv).mul I.inv)

/-- The unary data of `sqrt` on value arm `V` (first derivative only). -/
def sqFirst (V : QI) : QI := (QI.scale dTwo V).inv
def sqSecond (V W : QI) : QI := ((QI.scale dTwo V).inv.mul (QI.scale dTwo W).inv).neg

/-- Literal node data (used for measurement nodes whose formula is not modelled). -/
def dLit (v g0 g1 g2 e00 e10 e20 e11 e21 e22 : QI) : JetD :=
  ⟨v, g0, g1, g2, e00, e10, e20, e11, e21, e22⟩

def dRat (q : QR) : JetD where
  v := roundQI (QI.const q)
  g0 := roundQI dZeroI
  g1 := roundQI dZeroI
  g2 := roundQI dZeroI
  e00 := roundQI dZeroI
  e10 := roundQI dZeroI
  e20 := roundQI dZeroI
  e11 := roundQI dZeroI
  e21 := roundQI dZeroI
  e22 := roundQI dZeroI

def dCst (V : QI) : JetD where
  v := roundQI V
  g0 := roundQI dZeroI
  g1 := roundQI dZeroI
  g2 := roundQI dZeroI
  e00 := roundQI dZeroI
  e10 := roundQI dZeroI
  e20 := roundQI dZeroI
  e11 := roundQI dZeroI
  e21 := roundQI dZeroI
  e22 := roundQI dZeroI

def dCoordK (cq : QR) (a b c : QI) : JetD where
  v := roundQI (QI.const cq)
  g0 := roundQI a
  g1 := roundQI b
  g2 := roundQI c
  e00 := roundQI dZeroI
  e10 := roundQI dZeroI
  e20 := roundQI dZeroI
  e11 := roundQI dZeroI
  e21 := roundQI dZeroI
  e22 := roundQI dZeroI

def dAdd (A B : JetD) : JetD where
  v := roundQI (A.v.add B.v)
  g0 := roundQI (A.g0.add B.g0)
  g1 := roundQI (A.g1.add B.g1)
  g2 := roundQI (A.g2.add B.g2)
  e00 := roundQI (A.e00.add B.e00)
  e10 := roundQI (A.e10.add B.e10)
  e20 := roundQI (A.e20.add B.e20)
  e11 := roundQI (A.e11.add B.e11)
  e21 := roundQI (A.e21.add B.e21)
  e22 := roundQI (A.e22.add B.e22)

def dSub (A B : JetD) : JetD where
  v := roundQI (A.v.sub B.v)
  g0 := roundQI (A.g0.sub B.g0)
  g1 := roundQI (A.g1.sub B.g1)
  g2 := roundQI (A.g2.sub B.g2)
  e00 := roundQI (A.e00.sub B.e00)
  e10 := roundQI (A.e10.sub B.e10)
  e20 := roundQI (A.e20.sub B.e20)
  e11 := roundQI (A.e11.sub B.e11)
  e21 := roundQI (A.e21.sub B.e21)
  e22 := roundQI (A.e22.sub B.e22)

def dMul (w0 w1 w2 : QR) (A B : JetD) : JetD :=
  let VA := dVB w0 w1 w2 A
  let VB := dVB w0 w1 w2 B
  let PA : Fin 3 → QI := fun i => dPB w0 w1 w2 A i
  let PB : Fin 3 → QI := fun i => dPB w0 w1 w2 B i
  { v := roundQI (A.v.mul B.v)
    g0 := roundQI ((A.v.mul B.g0).add (B.v.mul A.g0))
    g1 := roundQI ((A.v.mul B.g1).add (B.v.mul A.g1))
    g2 := roundQI ((A.v.mul B.g2).add (B.v.mul A.g2))
    e00 := roundQI (((VA.mul B.e00).add ((PB 0).mul (PA 0))).add
      (((VB.mul A.e00).add ((PA 0).mul (PB 0)))))
    e10 := roundQI (((VA.mul B.e10).add ((PB 1).mul (PA 0))).add
      (((VB.mul A.e10).add ((PA 1).mul (PB 0)))))
    e20 := roundQI (((VA.mul B.e20).add ((PB 2).mul (PA 0))).add
      (((VB.mul A.e20).add ((PA 2).mul (PB 0)))))
    e11 := roundQI (((VA.mul B.e11).add ((PB 1).mul (PA 1))).add
      (((VB.mul A.e11).add ((PA 1).mul (PB 1)))))
    e21 := roundQI (((VA.mul B.e21).add ((PB 2).mul (PA 1))).add
      (((VB.mul A.e21).add ((PA 2).mul (PB 1)))))
    e22 := roundQI (((VA.mul B.e22).add ((PB 2).mul (PA 2))).add
      (((VB.mul A.e22).add ((PA 2).mul (PB 2))))) }

def dInv (w0 w1 w2 : QR) (A : JetD) : JetD :=
  let VB := dVB w0 w1 w2 A
  let PA : Fin 3 → QI := fun i => dPB w0 w1 w2 A i
  let UBf := invFirst VB
  let UBs := invSecond VB
  { v := roundQI A.v.inv
    g0 := roundQI ((invFirst A.v).mul A.g0)
    g1 := roundQI ((invFirst A.v).mul A.g1)
    g2 := roundQI ((invFirst A.v).mul A.g2)
    e00 := roundQI (((UBs.mul (PA 0)).mul (PA 0)).add (UBf.mul A.e00))
    e10 := roundQI (((UBs.mul (PA 0)).mul (PA 1)).add (UBf.mul A.e10))
    e20 := roundQI (((UBs.mul (PA 0)).mul (PA 2)).add (UBf.mul A.e20))
    e11 := roundQI (((UBs.mul (PA 1)).mul (PA 1)).add (UBf.mul A.e11))
    e21 := roundQI (((UBs.mul (PA 1)).mul (PA 2)).add (UBf.mul A.e21))
    e22 := roundQI (((UBs.mul (PA 2)).mul (PA 2)).add (UBf.mul A.e22)) }

def dSqrt (w0 w1 w2 : QR) (V1 V2 : QI) (A : JetD) : JetD :=
  let VB := dVB w0 w1 w2 A
  let PA : Fin 3 → QI := fun i => dPB w0 w1 w2 A i
  let UBf := sqFirst V2
  let UBs := sqSecond V2 VB
  { v := roundQI V1
    g0 := roundQI ((sqFirst V1).mul A.g0)
    g1 := roundQI ((sqFirst V1).mul A.g1)
    g2 := roundQI ((sqFirst V1).mul A.g2)
    e00 := roundQI (((UBs.mul (PA 0)).mul (PA 0)).add (UBf.mul A.e00))
    e10 := roundQI (((UBs.mul (PA 0)).mul (PA 1)).add (UBf.mul A.e10))
    e20 := roundQI (((UBs.mul (PA 0)).mul (PA 2)).add (UBf.mul A.e20))
    e11 := roundQI (((UBs.mul (PA 1)).mul (PA 1)).add (UBf.mul A.e11))
    e21 := roundQI (((UBs.mul (PA 1)).mul (PA 2)).add (UBf.mul A.e21))
    e22 := roundQI (((UBs.mul (PA 2)).mul (PA 2)).add (UBf.mul A.e22)) }

/-! ## Step lemmas -/

theorem toQ_const_zero : (dZeroI).toQI = QInterval.const 0 := by
  apply QInterval.ext' <;>
    simp [dZeroI, QI.const, QI.toQI, QR.toQ, dZero, QInterval.const]

theorem stepAdd {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {fa fb : (Fin 3 → ℝ) → ℝ} {Ja : HOL2Jet D c wQ fa} {Jb : HOL2Jet D c wQ fb}
    {Xa Xb : JetD} (ha : JetEq Ja Xa) (hb : JetEq Jb Xb) :
    JetEq (gridJetK (hAdd Ja Jb)) (dAdd Xa Xb) where
  v := by
    show roundOutK (QInterval.add Ja.v Jb.v) = (roundQI (QI.add Xa.v Xb.v)).toQI
    rw [toQI_roundQI, ha.v, hb.v, toQI_add]
  g := by
    intro i
    fin_cases i
    · show roundOutK (QInterval.add (Ja.g 0) (Jb.g 0)) = (roundQI (QI.add (Xa.gAt 0) (Xb.gAt 0))).toQI
      rw [toQI_roundQI, ha.g 0, hb.g 0, toQI_add]
    · show roundOutK (QInterval.add (Ja.g 1) (Jb.g 1)) = (roundQI (QI.add (Xa.gAt 1) (Xb.gAt 1))).toQI
      rw [toQI_roundQI, ha.g 1, hb.g 1, toQI_add]
    · show roundOutK (QInterval.add (Ja.g 2) (Jb.g 2)) = (roundQI (QI.add (Xa.gAt 2) (Xb.gAt 2))).toQI
      rw [toQI_roundQI, ha.g 2, hb.g 2, toQI_add]
  e := by
    intro i j h
    fin_cases i
    · fin_cases j
      · show roundOutK (QInterval.add (Ja.e 0 0 h) (Jb.e 0 0 h)) = (roundQI (QI.add (Xa.eAt 0 0 h) (Xb.eAt 0 0 h))).toQI
        rw [toQI_roundQI, ha.e 0 0 h, hb.e 0 0 h, toQI_add]
      · exact absurd h (by simp [Fin.le_def])
      · exact absurd h (by simp [Fin.le_def])
    · fin_cases j
      · show roundOutK (QInterval.add (Ja.e 1 0 h) (Jb.e 1 0 h)) = (roundQI (QI.add (Xa.eAt 1 0 h) (Xb.eAt 1 0 h))).toQI
        rw [toQI_roundQI, ha.e 1 0 h, hb.e 1 0 h, toQI_add]
      · show roundOutK (QInterval.add (Ja.e 1 1 h) (Jb.e 1 1 h)) = (roundQI (QI.add (Xa.eAt 1 1 h) (Xb.eAt 1 1 h))).toQI
        rw [toQI_roundQI, ha.e 1 1 h, hb.e 1 1 h, toQI_add]
      · exact absurd h (by simp [Fin.le_def])
    · fin_cases j
      · show roundOutK (QInterval.add (Ja.e 2 0 h) (Jb.e 2 0 h)) = (roundQI (QI.add (Xa.eAt 2 0 h) (Xb.eAt 2 0 h))).toQI
        rw [toQI_roundQI, ha.e 2 0 h, hb.e 2 0 h, toQI_add]
      · show roundOutK (QInterval.add (Ja.e 2 1 h) (Jb.e 2 1 h)) = (roundQI (QI.add (Xa.eAt 2 1 h) (Xb.eAt 2 1 h))).toQI
        rw [toQI_roundQI, ha.e 2 1 h, hb.e 2 1 h, toQI_add]
      · show roundOutK (QInterval.add (Ja.e 2 2 h) (Jb.e 2 2 h)) = (roundQI (QI.add (Xa.eAt 2 2 h) (Xb.eAt 2 2 h))).toQI
        rw [toQI_roundQI, ha.e 2 2 h, hb.e 2 2 h, toQI_add]

theorem stepSub {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {fa fb : (Fin 3 → ℝ) → ℝ} {Ja : HOL2Jet D c wQ fa} {Jb : HOL2Jet D c wQ fb}
    {Xa Xb : JetD} (ha : JetEq Ja Xa) (hb : JetEq Jb Xb) :
    JetEq (gridJetK (hSub Ja Jb)) (dSub Xa Xb) where
  v := by
    show roundOutK (QInterval.sub Ja.v Jb.v) = (roundQI (QI.sub Xa.v Xb.v)).toQI
    rw [toQI_roundQI, ha.v, hb.v, toQI_sub]
  g := by
    intro i
    fin_cases i
    · show roundOutK (QInterval.sub (Ja.g 0) (Jb.g 0)) = (roundQI (QI.sub (Xa.gAt 0) (Xb.gAt 0))).toQI
      rw [toQI_roundQI, ha.g 0, hb.g 0, toQI_sub]
    · show roundOutK (QInterval.sub (Ja.g 1) (Jb.g 1)) = (roundQI (QI.sub (Xa.gAt 1) (Xb.gAt 1))).toQI
      rw [toQI_roundQI, ha.g 1, hb.g 1, toQI_sub]
    · show roundOutK (QInterval.sub (Ja.g 2) (Jb.g 2)) = (roundQI (QI.sub (Xa.gAt 2) (Xb.gAt 2))).toQI
      rw [toQI_roundQI, ha.g 2, hb.g 2, toQI_sub]
  e := by
    intro i j h
    fin_cases i
    · fin_cases j
      · show roundOutK (QInterval.sub (Ja.e 0 0 h) (Jb.e 0 0 h)) = (roundQI (QI.sub (Xa.eAt 0 0 h) (Xb.eAt 0 0 h))).toQI
        rw [toQI_roundQI, ha.e 0 0 h, hb.e 0 0 h, toQI_sub]
      · exact absurd h (by simp [Fin.le_def])
      · exact absurd h (by simp [Fin.le_def])
    · fin_cases j
      · show roundOutK (QInterval.sub (Ja.e 1 0 h) (Jb.e 1 0 h)) = (roundQI (QI.sub (Xa.eAt 1 0 h) (Xb.eAt 1 0 h))).toQI
        rw [toQI_roundQI, ha.e 1 0 h, hb.e 1 0 h, toQI_sub]
      · show roundOutK (QInterval.sub (Ja.e 1 1 h) (Jb.e 1 1 h)) = (roundQI (QI.sub (Xa.eAt 1 1 h) (Xb.eAt 1 1 h))).toQI
        rw [toQI_roundQI, ha.e 1 1 h, hb.e 1 1 h, toQI_sub]
      · exact absurd h (by simp [Fin.le_def])
    · fin_cases j
      · show roundOutK (QInterval.sub (Ja.e 2 0 h) (Jb.e 2 0 h)) = (roundQI (QI.sub (Xa.eAt 2 0 h) (Xb.eAt 2 0 h))).toQI
        rw [toQI_roundQI, ha.e 2 0 h, hb.e 2 0 h, toQI_sub]
      · show roundOutK (QInterval.sub (Ja.e 2 1 h) (Jb.e 2 1 h)) = (roundQI (QI.sub (Xa.eAt 2 1 h) (Xb.eAt 2 1 h))).toQI
        rw [toQI_roundQI, ha.e 2 1 h, hb.e 2 1 h, toQI_sub]
      · show roundOutK (QInterval.sub (Ja.e 2 2 h) (Jb.e 2 2 h)) = (roundQI (QI.sub (Xa.eAt 2 2 h) (Xb.eAt 2 2 h))).toQI
        rw [toQI_roundQI, ha.e 2 2 h, hb.e 2 2 h, toQI_sub]


theorem stepMul {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {fa fb : (Fin 3 → ℝ) → ℝ} {Ja : HOL2Jet D c wQ fa} {Jb : HOL2Jet D c wQ fb}
    {Xa Xb : JetD} (ha : JetEq Ja Xa) (hb : JetEq Jb Xb)
    {w0 w1 w2 : QR} (hW0 : w0.toQ = wQ 0) (hW1 : w1.toQ = wQ 1) (hW2 : w2.toQ = wQ 2)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ)) :
    JetEq (gridJetK (hMul Ja Jb hconv hw)) (dMul w0 w1 w2 Xa Xb) where
  v := by
    show roundOutK (QInterval.mul Ja.v Jb.v) = (roundQI (QI.mul Xa.v Xb.v)).toQI
    rw [toQI_roundQI, ha.v, hb.v, toQI_mul]
  g := by
    intro i
    fin_cases i
    · show roundOutK (QInterval.add (QInterval.mul Ja.v (Jb.g 0)) (QInterval.mul Jb.v (Ja.g 0)))
        = (roundQI (QI.add (QI.mul Xa.v (Xb.gAt 0)) (QI.mul Xb.v (Xa.gAt 0)))).toQI
      rw [toQI_roundQI, ha.v, hb.g 0, hb.v, ha.g 0, toQI_add, toQI_mul, toQI_mul]
    · show roundOutK (QInterval.add (QInterval.mul Ja.v (Jb.g 1)) (QInterval.mul Jb.v (Ja.g 1)))
        = (roundQI (QI.add (QI.mul Xa.v (Xb.gAt 1)) (QI.mul Xb.v (Xa.gAt 1)))).toQI
      rw [toQI_roundQI, ha.v, hb.g 1, hb.v, ha.g 1, toQI_add, toQI_mul, toQI_mul]
    · show roundOutK (QInterval.add (QInterval.mul Ja.v (Jb.g 2)) (QInterval.mul Jb.v (Ja.g 2)))
        = (roundQI (QI.add (QI.mul Xa.v (Xb.gAt 2)) (QI.mul Xb.v (Xa.gAt 2)))).toQI
      rw [toQI_roundQI, ha.v, hb.g 2, hb.v, ha.g 2, toQI_add, toQI_mul, toQI_mul]
  e := by
    intro i j h
    fin_cases i
    · fin_cases j
      · show roundOutK (QInterval.add (QInterval.add (QInterval.mul (HOL2.VBq Ja) (Jb.e 0 0 _)) (QInterval.mul (HOL2.PBq Jb 0) (HOL2.PBq Ja 0))) (QInterval.add (QInterval.mul (HOL2.VBq Jb) (Ja.e 0 0 _)) (QInterval.mul (HOL2.PBq Ja 0) (HOL2.PBq Jb 0)))) = (roundQI (QI.add (QI.add (QI.mul (dVB w0 w1 w2 Xa) (Xb.e00)) (QI.mul (dPB w0 w1 w2 Xb 0) (dPB w0 w1 w2 Xa 0))) (QI.add (QI.mul (dVB w0 w1 w2 Xb) (Xa.e00)) (QI.mul (dPB w0 w1 w2 Xa 0) (dPB w0 w1 w2 Xb 0))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [VBq_eq ha hW0 hW1 hW2, VBq_eq hb hW0 hW1 hW2,
          PBq_eq hb hW0 hW1 hW2 0, PBq_eq ha hW0 hW1 hW2 0, PBq_eq ha hW0 hW1 hW2 0, PBq_eq hb hW0 hW1 hW2 0, ha.e 0 0 _, hb.e 0 0 _, toQI_add, toQI_mul]
        rfl
      · exact absurd h (by simp [Fin.le_def])
      · exact absurd h (by simp [Fin.le_def])
    · fin_cases j
      · show roundOutK (QInterval.add (QInterval.add (QInterval.mul (HOL2.VBq Ja) (Jb.e 1 0 _)) (QInterval.mul (HOL2.PBq Jb 1) (HOL2.PBq Ja 0))) (QInterval.add (QInterval.mul (HOL2.VBq Jb) (Ja.e 1 0 _)) (QInterval.mul (HOL2.PBq Ja 1) (HOL2.PBq Jb 0)))) = (roundQI (QI.add (QI.add (QI.mul (dVB w0 w1 w2 Xa) (Xb.e10)) (QI.mul (dPB w0 w1 w2 Xb 1) (dPB w0 w1 w2 Xa 0))) (QI.add (QI.mul (dVB w0 w1 w2 Xb) (Xa.e10)) (QI.mul (dPB w0 w1 w2 Xa 1) (dPB w0 w1 w2 Xb 0))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [VBq_eq ha hW0 hW1 hW2, VBq_eq hb hW0 hW1 hW2,
          PBq_eq hb hW0 hW1 hW2 1, PBq_eq ha hW0 hW1 hW2 0, PBq_eq ha hW0 hW1 hW2 1, PBq_eq hb hW0 hW1 hW2 0, ha.e 1 0 _, hb.e 1 0 _, toQI_add, toQI_mul]
        rfl
      · show roundOutK (QInterval.add (QInterval.add (QInterval.mul (HOL2.VBq Ja) (Jb.e 1 1 _)) (QInterval.mul (HOL2.PBq Jb 1) (HOL2.PBq Ja 1))) (QInterval.add (QInterval.mul (HOL2.VBq Jb) (Ja.e 1 1 _)) (QInterval.mul (HOL2.PBq Ja 1) (HOL2.PBq Jb 1)))) = (roundQI (QI.add (QI.add (QI.mul (dVB w0 w1 w2 Xa) (Xb.e11)) (QI.mul (dPB w0 w1 w2 Xb 1) (dPB w0 w1 w2 Xa 1))) (QI.add (QI.mul (dVB w0 w1 w2 Xb) (Xa.e11)) (QI.mul (dPB w0 w1 w2 Xa 1) (dPB w0 w1 w2 Xb 1))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [VBq_eq ha hW0 hW1 hW2, VBq_eq hb hW0 hW1 hW2,
          PBq_eq hb hW0 hW1 hW2 1, PBq_eq ha hW0 hW1 hW2 1, PBq_eq ha hW0 hW1 hW2 1, PBq_eq hb hW0 hW1 hW2 1, ha.e 1 1 _, hb.e 1 1 _, toQI_add, toQI_mul]
        rfl
      · exact absurd h (by simp [Fin.le_def])
    · fin_cases j
      · show roundOutK (QInterval.add (QInterval.add (QInterval.mul (HOL2.VBq Ja) (Jb.e 2 0 _)) (QInterval.mul (HOL2.PBq Jb 2) (HOL2.PBq Ja 0))) (QInterval.add (QInterval.mul (HOL2.VBq Jb) (Ja.e 2 0 _)) (QInterval.mul (HOL2.PBq Ja 2) (HOL2.PBq Jb 0)))) = (roundQI (QI.add (QI.add (QI.mul (dVB w0 w1 w2 Xa) (Xb.e20)) (QI.mul (dPB w0 w1 w2 Xb 2) (dPB w0 w1 w2 Xa 0))) (QI.add (QI.mul (dVB w0 w1 w2 Xb) (Xa.e20)) (QI.mul (dPB w0 w1 w2 Xa 2) (dPB w0 w1 w2 Xb 0))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [VBq_eq ha hW0 hW1 hW2, VBq_eq hb hW0 hW1 hW2,
          PBq_eq hb hW0 hW1 hW2 2, PBq_eq ha hW0 hW1 hW2 0, PBq_eq ha hW0 hW1 hW2 2, PBq_eq hb hW0 hW1 hW2 0, ha.e 2 0 _, hb.e 2 0 _, toQI_add, toQI_mul]
        rfl
      · show roundOutK (QInterval.add (QInterval.add (QInterval.mul (HOL2.VBq Ja) (Jb.e 2 1 _)) (QInterval.mul (HOL2.PBq Jb 2) (HOL2.PBq Ja 1))) (QInterval.add (QInterval.mul (HOL2.VBq Jb) (Ja.e 2 1 _)) (QInterval.mul (HOL2.PBq Ja 2) (HOL2.PBq Jb 1)))) = (roundQI (QI.add (QI.add (QI.mul (dVB w0 w1 w2 Xa) (Xb.e21)) (QI.mul (dPB w0 w1 w2 Xb 2) (dPB w0 w1 w2 Xa 1))) (QI.add (QI.mul (dVB w0 w1 w2 Xb) (Xa.e21)) (QI.mul (dPB w0 w1 w2 Xa 2) (dPB w0 w1 w2 Xb 1))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [VBq_eq ha hW0 hW1 hW2, VBq_eq hb hW0 hW1 hW2,
          PBq_eq hb hW0 hW1 hW2 2, PBq_eq ha hW0 hW1 hW2 1, PBq_eq ha hW0 hW1 hW2 2, PBq_eq hb hW0 hW1 hW2 1, ha.e 2 1 _, hb.e 2 1 _, toQI_add, toQI_mul]
        rfl
      · show roundOutK (QInterval.add (QInterval.add (QInterval.mul (HOL2.VBq Ja) (Jb.e 2 2 _)) (QInterval.mul (HOL2.PBq Jb 2) (HOL2.PBq Ja 2))) (QInterval.add (QInterval.mul (HOL2.VBq Jb) (Ja.e 2 2 _)) (QInterval.mul (HOL2.PBq Ja 2) (HOL2.PBq Jb 2)))) = (roundQI (QI.add (QI.add (QI.mul (dVB w0 w1 w2 Xa) (Xb.e22)) (QI.mul (dPB w0 w1 w2 Xb 2) (dPB w0 w1 w2 Xa 2))) (QI.add (QI.mul (dVB w0 w1 w2 Xb) (Xa.e22)) (QI.mul (dPB w0 w1 w2 Xa 2) (dPB w0 w1 w2 Xb 2))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [VBq_eq ha hW0 hW1 hW2, VBq_eq hb hW0 hW1 hW2,
          PBq_eq hb hW0 hW1 hW2 2, PBq_eq ha hW0 hW1 hW2 2, PBq_eq ha hW0 hW1 hW2 2, PBq_eq hb hW0 hW1 hW2 2, ha.e 2 2 _, hb.e 2 2 _, toQI_add, toQI_mul]
        rfl


/-! ## Jet-side unary data (matching `invUnaryBox` / `sqrtUnaryBox`) -/

def QF.invFirst (I : QInterval) : QInterval := (I.inv.mul I.inv).neg
def QF.invSecond (I : QInterval) : QInterval :=
  QInterval.scale 2 ((I.inv.mul I.inv).mul I.inv)
def QF.sqFirst (V : QInterval) : QInterval := (QInterval.scale 2 V).inv
def QF.sqSecond (V W : QInterval) : QInterval :=
  ((QInterval.scale 2 V).inv.mul (QInterval.scale 2 W).inv).neg

theorem toQI_scale (q : QR) (I : QI) :
    (QI.scale q I).toQI = QInterval.scale q.toQ I.toQI := by
  show ((QI.const q).mul I).toQI = (QInterval.const q.toQ).mul I.toQI
  rw [toQI_mul, toQI_const]

theorem toQI_invFirst (I : QI) :
    (invFirst I).toQI = QF.invFirst I.toQI := by
  simp only [invFirst, QF.invFirst]
  rw [toQI_neg, toQI_mul, toQI_inv]

theorem toQI_invSecond (I : QI) :
    (invSecond I).toQI = QF.invSecond I.toQI := by
  simp only [invSecond, QF.invSecond]
  rw [toQI_mul, toQI_const, toQ_dTwo, toQI_mul, toQI_mul, toQI_inv]
  rfl

theorem toQI_sqFirst (V : QI) :
    (sqFirst V).toQI = QF.sqFirst V.toQI := by
  simp only [sqFirst, QF.sqFirst]
  rw [toQI_inv, toQI_scale, toQ_dTwo]

theorem toQI_sqSecond (V W : QI) :
    (sqSecond V W).toQI = QF.sqSecond V.toQI W.toQI := by
  simp only [sqSecond, QF.sqSecond]
  rw [toQI_neg, toQI_mul, toQI_inv, toQI_scale, toQ_dTwo,
    toQI_inv, toQI_scale, toQ_dTwo]

/-! ## Base steps -/

theorem stepRat {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    (q : QR) (q' : ℚ) (hq : q.toQ = q') (hc : c ∈ D) :
    JetEq (gridJetK (hRat q' D c wQ hc)) (dRat q) where
  v := by
    show roundOutK (QInterval.const q') = (roundQI (QI.const q)).toQI
    rw [toQI_roundQI, toQI_const, hq]
  g := by
    intro i
    fin_cases i <;>
      (show roundOutK (QInterval.const 0) = (roundQI dZeroI).toQI
       rw [toQI_roundQI, toQ_const_zero])
  e := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first
        | (show roundOutK (QInterval.const 0) = (roundQI dZeroI).toQI
           rw [toQI_roundQI, toQ_const_zero])
        | exact absurd h (by simp [Fin.le_def])

theorem stepCst {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    (a : ℝ) (V : QI) (hmem : V.toQI.mem a) (hc : c ∈ D) :
    JetEq (gridJetK (hCst a V.toQI hmem D c wQ hc)) (dCst V) where
  v := by
    show roundOutK V.toQI = (roundQI V).toQI
    rw [toQI_roundQI]
  g := by
    intro i
    fin_cases i <;>
      (show roundOutK (QInterval.const 0) = (roundQI dZeroI).toQI
       rw [toQI_roundQI, toQ_const_zero])
  e := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first
        | (show roundOutK (QInterval.const 0) = (roundQI dZeroI).toQI
           rw [toQI_roundQI, toQ_const_zero])
        | exact absurd h (by simp [Fin.le_def])

theorem stepCoordK {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    (i : Fin 3) (cQ : Fin 3 → ℚ) (cq : QR) (hcq : cq.toQ = cQ i)
    (a b c₀ : QI)
    (ha : a.toQI = (if (0 : Fin 3) = i then QInterval.const 1 else QInterval.const 0))
    (hb : b.toQI = (if (1 : Fin 3) = i then QInterval.const 1 else QInterval.const 0))
    (hcc : c₀.toQI = (if (2 : Fin 3) = i then QInterval.const 1 else QInterval.const 0))
    (hcdef : c = fun k => ((cQ k : ℚ) : ℝ)) (hc : c ∈ D) :
    JetEq (gridJetK (hCoord (wQ := wQ) i cQ D hcdef hc)) (dCoordK cq a b c₀) where
  v := by
    show roundOutK (QInterval.const (cQ i)) = (roundQI (QI.const cq)).toQI
    rw [toQI_roundQI, toQI_const, ← hcq]
  g := by
    intro j
    fin_cases j
    · show roundOutK (if (0 : Fin 3) = i then QInterval.const 1 else QInterval.const 0)
        = (roundQI a).toQI
      rw [toQI_roundQI, ha]
    · show roundOutK (if (1 : Fin 3) = i then QInterval.const 1 else QInterval.const 0)
        = (roundQI b).toQI
      rw [toQI_roundQI, hb]
    · show roundOutK (if (2 : Fin 3) = i then QInterval.const 1 else QInterval.const 0)
        = (roundQI c₀).toQI
      rw [toQI_roundQI, hcc]
  e := by
    intro i' j h
    fin_cases i' <;> fin_cases j <;>
      first
        | (show roundOutK (QInterval.const 0) = (roundQI dZeroI).toQI
           rw [toQI_roundQI, toQ_const_zero])
        | exact absurd h (by simp [Fin.le_def])


theorem stepInv {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {fa : (Fin 3 → ℝ) → ℝ} {Ja : HOL2Jet D c wQ fa} {Xa : JetD} (ha : JetEq Ja Xa)
    {w0 w1 w2 : QR} (hW0 : w0.toQ = wQ 0) (hW1 : w1.toQ = wQ 1) (hW2 : w2.toQ = wQ 2)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    (hI : 0 < Ja.v.lo ∨ Ja.v.hi < 0)
    (hB : 0 < (HOL2.VBq (wQ := wQ) Ja).lo ∨ (HOL2.VBq (wQ := wQ) Ja).hi < 0)
    :
    JetEq (gridJetK (hComp (fun t : ℝ => t⁻¹) Ja (invUnaryBox Ja.v hI)
      (invUnaryBox (HOL2.VBq (wQ := wQ) Ja) hB) hconv hw)) (dInv w0 w1 w2 Xa) where
  v := by
    show roundOutK (QInterval.inv Ja.v) = (roundQI (QI.inv Xa.v)).toQI
    rw [toQI_roundQI, toQI_inv, ← ha.v]
  g := by
    intro i
    fin_cases i
    · show roundOutK (QInterval.mul (QF.invFirst Ja.v) (Ja.g 0))
        = (roundQI (QI.mul (invFirst Xa.v) (Xa.gAt 0))).toQI
      rw [toQI_roundQI, toQI_mul, toQI_invFirst, ← ha.v, ← ha.g 0]
    · show roundOutK (QInterval.mul (QF.invFirst Ja.v) (Ja.g 1))
        = (roundQI (QI.mul (invFirst Xa.v) (Xa.gAt 1))).toQI
      rw [toQI_roundQI, toQI_mul, toQI_invFirst, ← ha.v, ← ha.g 1]
    · show roundOutK (QInterval.mul (QF.invFirst Ja.v) (Ja.g 2))
        = (roundQI (QI.mul (invFirst Xa.v) (Xa.gAt 2))).toQI
      rw [toQI_roundQI, toQI_mul, toQI_invFirst, ← ha.v, ← ha.g 2]
  e := by
    intro i j h
    fin_cases i
    · fin_cases j
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul (QF.invSecond (HOL2.VBq Ja)) (HOL2.PBq Ja 0)) (HOL2.PBq Ja 0)) (QInterval.mul (QF.invFirst (HOL2.VBq Ja)) (Ja.e 0 0 _))) = (roundQI (QI.add (QI.mul (QI.mul (invSecond (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 0)) (dPB w0 w1 w2 Xa 0)) (QI.mul (invFirst (dVB w0 w1 w2 Xa)) (Xa.eAt 0 0 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 0,
          PBq_eq ha hW0 hW1 hW2 0, ha.e 0 0 _,
          ← toQI_add, ← toQI_mul, ← toQI_invFirst, ← toQI_invSecond]
      · exact absurd h (by simp [Fin.le_def])
      · exact absurd h (by simp [Fin.le_def])
    · fin_cases j
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul (QF.invSecond (HOL2.VBq Ja)) (HOL2.PBq Ja 0)) (HOL2.PBq Ja 1)) (QInterval.mul (QF.invFirst (HOL2.VBq Ja)) (Ja.e 1 0 _))) = (roundQI (QI.add (QI.mul (QI.mul (invSecond (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 0)) (dPB w0 w1 w2 Xa 1)) (QI.mul (invFirst (dVB w0 w1 w2 Xa)) (Xa.eAt 1 0 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 0,
          PBq_eq ha hW0 hW1 hW2 1, ha.e 1 0 _,
          ← toQI_add, ← toQI_mul, ← toQI_invFirst, ← toQI_invSecond]
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul (QF.invSecond (HOL2.VBq Ja)) (HOL2.PBq Ja 1)) (HOL2.PBq Ja 1)) (QInterval.mul (QF.invFirst (HOL2.VBq Ja)) (Ja.e 1 1 _))) = (roundQI (QI.add (QI.mul (QI.mul (invSecond (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 1)) (dPB w0 w1 w2 Xa 1)) (QI.mul (invFirst (dVB w0 w1 w2 Xa)) (Xa.eAt 1 1 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 1,
          PBq_eq ha hW0 hW1 hW2 1, ha.e 1 1 _,
          ← toQI_add, ← toQI_mul, ← toQI_invFirst, ← toQI_invSecond]
      · exact absurd h (by simp [Fin.le_def])
    · fin_cases j
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul (QF.invSecond (HOL2.VBq Ja)) (HOL2.PBq Ja 0)) (HOL2.PBq Ja 2)) (QInterval.mul (QF.invFirst (HOL2.VBq Ja)) (Ja.e 2 0 _))) = (roundQI (QI.add (QI.mul (QI.mul (invSecond (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 0)) (dPB w0 w1 w2 Xa 2)) (QI.mul (invFirst (dVB w0 w1 w2 Xa)) (Xa.eAt 2 0 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 0,
          PBq_eq ha hW0 hW1 hW2 2, ha.e 2 0 _,
          ← toQI_add, ← toQI_mul, ← toQI_invFirst, ← toQI_invSecond]
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul (QF.invSecond (HOL2.VBq Ja)) (HOL2.PBq Ja 1)) (HOL2.PBq Ja 2)) (QInterval.mul (QF.invFirst (HOL2.VBq Ja)) (Ja.e 2 1 _))) = (roundQI (QI.add (QI.mul (QI.mul (invSecond (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 1)) (dPB w0 w1 w2 Xa 2)) (QI.mul (invFirst (dVB w0 w1 w2 Xa)) (Xa.eAt 2 1 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 1,
          PBq_eq ha hW0 hW1 hW2 2, ha.e 2 1 _,
          ← toQI_add, ← toQI_mul, ← toQI_invFirst, ← toQI_invSecond]
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul (QF.invSecond (HOL2.VBq Ja)) (HOL2.PBq Ja 2)) (HOL2.PBq Ja 2)) (QInterval.mul (QF.invFirst (HOL2.VBq Ja)) (Ja.e 2 2 _))) = (roundQI (QI.add (QI.mul (QI.mul (invSecond (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 2)) (dPB w0 w1 w2 Xa 2)) (QI.mul (invFirst (dVB w0 w1 w2 Xa)) (Xa.eAt 2 2 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 2,
          PBq_eq ha hW0 hW1 hW2 2, ha.e 2 2 _,
          ← toQI_add, ← toQI_mul, ← toQI_invFirst, ← toQI_invSecond]

def dSlackOk (w0 w1 w2 : QR) (X : JetD) : Bool := (dInfl w0 w1 w2 X).lt X.v.lo

theorem slack_of_check {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {f : (Fin 3 → ℝ) → ℝ} {J : HOL2Jet D c wQ f} {X : JetD}
    {w0 w1 w2 : QR} (ha : JetEq J X)
    (hW0 : w0.toQ = wQ 0) (hW1 : w1.toQ = wQ 1) (hW2 : w2.toQ = wQ 2)
    (hck : dSlackOk w0 w1 w2 X = true) :
    0 < HOL2.slack J := by
  have hlt : (dInfl w0 w1 w2 X).toQ < X.v.lo.toQ := (toQ_lt _ _).mp hck
  have hinfl := infl_eq ha hW0 hW1 hW2
  have hv : J.v.lo = X.v.lo.toQ := by rw [ha.v]; rfl
  have hq : (0 : ℚ) < J.v.lo - (HOL2.sum2q (wQ := wQ) J + HOL2.errq (wQ := wQ) J / 2) := by
    rw [hv, hinfl]
    linarith
  show (0 : ℝ) < (J.v.lo : ℝ) - ((HOL2.sum2q (wQ := wQ) J + HOL2.errq (wQ := wQ) J / 2 : ℚ) : ℝ)
  exact_mod_cast hq


/-! ## Decidable side conditions (all `by decide` in generated nodes) -/

def dPos (x : QR) : Bool := decide (0 < x.n)
def dNeg (x : QR) : Bool := decide (x.n < 0)
def dNe (x : QR) : Bool := decide (x.n ≠ 0)
def dInvOK (I : QI) : Bool := dPos I.lo || dNeg I.hi

theorem dPos_sound {x : QR} (h : dPos x = true) : 0 < x.toQ := by
  simp only [dPos, decide_eq_true_eq] at h
  simp only [QR.toQ]
  have hd : (0:ℚ) < (x.d : ℚ) + 1 := by positivity
  exact div_pos (by exact_mod_cast h) hd

theorem dNeg_sound {x : QR} (h : dNeg x = true) : x.toQ < 0 := by
  simp only [dNeg, decide_eq_true_eq] at h
  simp only [QR.toQ]
  have hd : (0:ℚ) < (x.d : ℚ) + 1 := by positivity
  exact div_neg_of_neg_of_pos (by exact_mod_cast h) hd

theorem dNe_sound {x : QR} (h : dNe x = true) : x.n ≠ 0 := by
  simpa only [dNe, decide_eq_true_eq] using h

theorem dInvOK_sound {I : QI} (h : dInvOK I = true) : 0 < I.lo.toQ ∨ I.hi.toQ < 0 := by
  simp only [dInvOK, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl (dPos_sound h)
  · exact Or.inr (dNeg_sound h)

/-- The `sqrt` square-bracket test: `V` encloses `sqrt` on `I`, and all the
interval order/positivity facts needed to build the `UnaryBox` are decided here. -/
def dSqrtOK (I V : QI) : Bool :=
  dPos I.lo && I.lo.le I.hi && dPos V.lo && V.lo.le V.hi
    && (QR.le dZero V.hi) && (QR.le (V.lo.mul V.lo) I.lo)
    && (QR.le I.hi (V.hi.mul V.hi))

/-- Everything a `sqrt` node needs, decided by `dSqrtOK`. -/
structure SqrtSide (I V : QI) : Prop where
  lo_pos : 0 < I.lo.toQ
  lo_hi : I.lo.toQ ≤ I.hi.toQ
  Vlo_pos : 0 < V.lo.toQ
  Vlo_hi : V.lo.toQ ≤ V.hi.toQ
  Vhi_nn : (0:ℚ) ≤ V.hi.toQ
  sq_lo : V.lo.toQ ^ 2 ≤ I.lo.toQ
  hi_sq : I.hi.toQ ≤ V.hi.toQ ^ 2

theorem dSqrtOK_sound {I V : QI} (h : dSqrtOK I V = true) : SqrtSide I V := by
  simp only [dSqrtOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact
    { lo_pos := dPos_sound h1
      lo_hi := (toQ_le _ _).mp h2
      Vlo_pos := dPos_sound h3
      Vlo_hi := (toQ_le _ _).mp h4
      Vhi_nn := by rw [← toQ_dZero]; exact (toQ_le _ _).mp h5
      sq_lo := by rw [sq, ← toQ_mul]; exact (toQ_le _ _).mp h6
      hi_sq := by rw [sq, ← toQ_mul]; exact (toQ_le _ _).mp h7 }

/-- A `QI` interval membership from `QR`-decidable endpoint comparisons and the
two `ℚ`-level inner bounds: the bridge a leaf uses for its transcendental
literals (`π`, `√2`, the magic constants): `I.lo ≤ a ≤ x ≤ b ≤ I.hi`. -/
theorem mem_of_QR_le {I : QI} {a b : QR} (h1 : I.lo.le a = true) (h2 : b.le I.hi = true)
    {x : ℝ} (hx1 : (a.toQ : ℝ) ≤ x) (hx2 : x ≤ (b.toQ : ℝ)) : I.toQI.mem x := by
  constructor
  · have h := (toQ_le I.lo a).mp h1
    exact le_trans (by exact_mod_cast h) hx1
  · have h := (toQ_le b I.hi).mp h2
    exact le_trans hx2 (by exact_mod_cast h)

/-- A `QI` interval contains `√2` when its `QR`-decidable square tests pass
(`0 ≤ lo`, `lo² ≤ 2 ≤ hi²`).  Used for the tight grid-rounded `√2` literal. -/
theorem sqrt2_mem_of_QR {I : QI} (h0 : QR.le dZero I.lo = true)
    (h1 : QR.le (I.lo.mul I.lo) dTwo = true) (h2 : QR.le dTwo (I.hi.mul I.hi) = true)
    (h3 : QR.le dZero I.hi = true) :
    I.toQI.mem (Real.sqrt 2) := by
  have h1' : I.lo.toQ * I.lo.toQ ≤ 2 := by
    have h := (toQ_le (I.lo.mul I.lo) dTwo).mp h1
    rwa [toQ_mul, toQ_dTwo] at h
  have h2' : (2 : ℚ) ≤ I.hi.toQ * I.hi.toQ := by
    have h := (toQ_le dTwo (I.hi.mul I.hi)).mp h2
    rwa [toQ_mul, toQ_dTwo] at h
  constructor
  · have hR : ((I.lo.toQ : ℚ) : ℝ) * ((I.lo.toQ : ℚ) : ℝ) ≤ 2 := by exact_mod_cast h1'
    have hR2 : ((I.lo.toQ : ℚ) : ℝ) ^ 2 ≤ 2 := by rw [sq]; exact hR
    exact Real.le_sqrt_of_sq_le hR2
  · have hR : (2 : ℝ) ≤ ((I.hi.toQ : ℚ) : ℝ) * ((I.hi.toQ : ℚ) : ℝ) := by exact_mod_cast h2'
    have hb : (0 : ℝ) ≤ ((I.hi.toQ : ℚ) : ℝ) := by
      have h := (toQ_le dZero I.hi).mp h3
      rw [toQ_dZero] at h
      exact_mod_cast h
    have hR2 : (2:ℝ) ≤ ((I.hi.toQ : ℚ) : ℝ) ^ 2 := by rw [sq]; exact hR
    exact (Real.sqrt_le_left hb).mpr hR2

theorem QR.le_refl (x : QR) : x.le x = true := (toQ_le x x).mpr le_rfl

/-- `V` encloses `sqrt` on `I` whenever the square test passes and `I.lo > 0`. -/
theorem sqrtV_mem {I V : QInterval} (hI : 0 < I.lo)
    (h1 : (0:ℚ) ≤ V.lo) (h2 : (0:ℚ) ≤ V.hi)
    (h3 : V.lo ^ 2 ≤ I.lo) (h4 : I.hi ≤ V.hi ^ 2) :
    ∀ t, I.mem t → V.mem (Real.sqrt t) := by
  intro t ht
  have hIR : (0:ℝ) < (I.lo : ℝ) := by exact_mod_cast hI
  have ht0 : (0:ℝ) < t := lt_of_lt_of_le hIR ht.1
  have h1R : (0:ℝ) ≤ (V.lo : ℝ) := by exact_mod_cast h1
  have h2R : (0:ℝ) ≤ (V.hi : ℝ) := by exact_mod_cast h2
  have h3R : (V.lo : ℝ) ^ 2 ≤ (I.lo : ℝ) := by exact_mod_cast h3
  have h4R : (I.hi : ℝ) ≤ (V.hi : ℝ) ^ 2 := by exact_mod_cast h4
  constructor
  · have hle : (V.lo : ℝ) ≤ Real.sqrt (I.lo : ℝ) := Real.le_sqrt_of_sq_le h3R
    have hmono : Real.sqrt (I.lo : ℝ) ≤ Real.sqrt t := Real.sqrt_le_sqrt ht.1
    linarith
  · have hle : Real.sqrt (I.hi : ℝ) ≤ (V.hi : ℝ) := (Real.sqrt_le_left h2R).mpr h4R
    have hmono : Real.sqrt t ≤ Real.sqrt (I.hi : ℝ) := Real.sqrt_le_sqrt ht.2
    linarith



/-! ## Unary-box construction from data (opaque jet, so the rewrites are cheap) -/

/-- The `inv` value side condition, transported from the data through `JetEq`. -/
theorem dInvOK_v {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {f : (Fin 3 → ℝ) → ℝ} {J : HOL2Jet D c wQ f} {X : JetD} (h : JetEq J X)
    (hd : dInvOK X.v = true) : 0 < J.v.lo ∨ J.v.hi < 0 := by
  rw [h.v]; exact dInvOK_sound hd

/-- The `inv` box side condition (`VBq` channel). -/
theorem dInvOK_vB {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {f : (Fin 3 → ℝ) → ℝ} {J : HOL2Jet D c wQ f} {X : JetD} (h : JetEq J X)
    {w0 w1 w2 : QR} (hW0 : w0.toQ = wQ 0) (hW1 : w1.toQ = wQ 1) (hW2 : w2.toQ = wQ 2)
    (hd : dInvOK (dVB w0 w1 w2 X) = true) :
    0 < (HOL2.VBq (wQ := wQ) J).lo ∨ (HOL2.VBq (wQ := wQ) J).hi < 0 := by
  rw [VBq_eq h hW0 hW1 hW2]; exact dInvOK_sound hd

/-- The unary `inv` certificate, built from the `dInvOK` data through `JetEq`. -/
noncomputable def invBoxOf {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {f : (Fin 3 → ℝ) → ℝ} {J : HOL2Jet D c wQ f} {X : JetD} (h : JetEq J X)
    (hd : dInvOK X.v = true) : UnaryBox (fun t : ℝ => t⁻¹) J.v :=
  invUnaryBox J.v (dInvOK_v h hd)

/-- The unary `inv` certificate on the `VBq` channel. -/
noncomputable def invBoxOfB {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {f : (Fin 3 → ℝ) → ℝ} {J : HOL2Jet D c wQ f} {X : JetD} (h : JetEq J X)
    {w0 w1 w2 : QR} (hW0 : w0.toQ = wQ 0) (hW1 : w1.toQ = wQ 1) (hW2 : w2.toQ = wQ 2)
    (hd : dInvOK (dVB w0 w1 w2 X) = true) :
    UnaryBox (fun t : ℝ => t⁻¹) (HOL2.VBq (wQ := wQ) J) :=
  invUnaryBox (HOL2.VBq (wQ := wQ) J) (dInvOK_vB h hW0 hW1 hW2 hd)

/-- The unary `sqrt` certificate, built from the `dSqrtOK` data through `JetEq`. -/
noncomputable def sqrtBoxOf {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {f : (Fin 3 → ℝ) → ℝ} {J : HOL2Jet D c wQ f} {X : JetD} (h : JetEq J X)
    {V : QI} (hd : dSqrtOK X.v V = true) : UnaryBox Real.sqrt J.v :=
  sqrtUnaryBox J.v V.toQI
    (by rw [h.v]; exact (dSqrtOK_sound hd).lo_hi)
    (dSqrtOK_sound hd).Vlo_hi
    (by rw [h.v]; exact (dSqrtOK_sound hd).lo_pos)
    (dSqrtOK_sound hd).Vlo_pos
    (by
      intro t ht
      have hs := dSqrtOK_sound hd
      have hv : J.v = X.v.toQI := h.v
      refine sqrtV_mem (I := J.v) (V := V.toQI) (by rw [hv]; exact hs.lo_pos)
        (le_of_lt hs.Vlo_pos) hs.Vhi_nn ?_ ?_ t ht
      · rw [hv]; exact hs.sq_lo
      · rw [hv]; exact hs.hi_sq)

/-- The unary `sqrt` certificate on the `VBq` channel. -/
noncomputable def sqrtBoxOfB {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {f : (Fin 3 → ℝ) → ℝ} {J : HOL2Jet D c wQ f} {X : JetD} (h : JetEq J X)
    {w0 w1 w2 : QR} (hW0 : w0.toQ = wQ 0) (hW1 : w1.toQ = wQ 1) (hW2 : w2.toQ = wQ 2)
    {V : QI} (hd : dSqrtOK (dVB w0 w1 w2 X) V = true) :
    UnaryBox Real.sqrt (HOL2.VBq (wQ := wQ) J) :=
  sqrtUnaryBox (HOL2.VBq (wQ := wQ) J) V.toQI
    (by rw [VBq_eq h hW0 hW1 hW2]; exact (dSqrtOK_sound hd).lo_hi)
    (dSqrtOK_sound hd).Vlo_hi
    (by rw [VBq_eq h hW0 hW1 hW2]; exact (dSqrtOK_sound hd).lo_pos)
    (dSqrtOK_sound hd).Vlo_pos
    (by
      intro t ht
      have hs := dSqrtOK_sound hd
      have hv : HOL2.VBq (wQ := wQ) J = (dVB w0 w1 w2 X).toQI := VBq_eq h hW0 hW1 hW2
      refine sqrtV_mem (I := HOL2.VBq (wQ := wQ) J) (V := V.toQI) (by rw [hv]; exact hs.lo_pos)
        (le_of_lt hs.Vlo_pos) hs.Vhi_nn ?_ ?_ t ht
      · rw [hv]; exact hs.sq_lo
      · rw [hv]; exact hs.hi_sq)

theorem stepSqrt {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {fa : (Fin 3 → ℝ) → ℝ} {Ja : HOL2Jet D c wQ fa} {Xa : JetD} (ha : JetEq Ja Xa)
    {w0 w1 w2 : QR} (hW0 : w0.toQ = wQ 0) (hW1 : w1.toQ = wQ 1) (hW2 : w2.toQ = wQ 2)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    (V1 V2 : QI)
    (hc1 : dSqrtOK Xa.v V1 = true) (hc2 : dSqrtOK (dVB w0 w1 w2 Xa) V2 = true) :
    JetEq (gridJetK (hComp Real.sqrt Ja
      (sqrtUnaryBox Ja.v V1.toQI
        (by rw [ha.v]; exact (dSqrtOK_sound hc1).lo_hi)
        (dSqrtOK_sound hc1).Vlo_hi
        (by rw [ha.v]; exact (dSqrtOK_sound hc1).lo_pos)
        (dSqrtOK_sound hc1).Vlo_pos
        (by
          intro t ht
          have h := dSqrtOK_sound hc1
          have hv : Ja.v = Xa.v.toQI := ha.v
          refine sqrtV_mem (I := Ja.v) (V := V1.toQI) (by rw [hv]; exact h.lo_pos)
            (le_of_lt h.Vlo_pos) h.Vhi_nn ?_ ?_ t ht
          · rw [hv]; exact h.sq_lo
          · rw [hv]; exact h.hi_sq))
      (sqrtUnaryBox (HOL2.VBq (wQ := wQ) Ja) V2.toQI
        (by rw [VBq_eq ha hW0 hW1 hW2]; exact (dSqrtOK_sound hc2).lo_hi)
        (dSqrtOK_sound hc2).Vlo_hi
        (by rw [VBq_eq ha hW0 hW1 hW2]; exact (dSqrtOK_sound hc2).lo_pos)
        (dSqrtOK_sound hc2).Vlo_pos
        (by
          intro t ht
          have h := dSqrtOK_sound hc2
          have hv : HOL2.VBq (wQ := wQ) Ja = (dVB w0 w1 w2 Xa).toQI := VBq_eq ha hW0 hW1 hW2
          refine sqrtV_mem (I := HOL2.VBq (wQ := wQ) Ja) (V := V2.toQI)
            (by rw [hv]; exact h.lo_pos) (le_of_lt h.Vlo_pos) h.Vhi_nn ?_ ?_ t ht
          · rw [hv]; exact h.sq_lo
          · rw [hv]; exact h.hi_sq))
      hconv hw)) (dSqrt w0 w1 w2 V1 V2 Xa) where
  v := by
    show roundOutK V1.toQI = (roundQI V1).toQI
    rw [toQI_roundQI]
  g := by
    intro i
    fin_cases i
    · show roundOutK (QInterval.mul (QF.sqFirst V1.toQI) (Ja.g 0))
        = (roundQI (QI.mul (sqFirst V1) (Xa.gAt 0))).toQI
      rw [toQI_roundQI, toQI_mul, ← toQI_sqFirst, ← ha.g 0]
    · show roundOutK (QInterval.mul (QF.sqFirst V1.toQI) (Ja.g 1))
        = (roundQI (QI.mul (sqFirst V1) (Xa.gAt 1))).toQI
      rw [toQI_roundQI, toQI_mul, ← toQI_sqFirst, ← ha.g 1]
    · show roundOutK (QInterval.mul (QF.sqFirst V1.toQI) (Ja.g 2))
        = (roundQI (QI.mul (sqFirst V1) (Xa.gAt 2))).toQI
      rw [toQI_roundQI, toQI_mul, ← toQI_sqFirst, ← ha.g 2]
  e := by
    intro i j h
    fin_cases i
    · fin_cases j
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul (QF.sqSecond V2.toQI (HOL2.VBq Ja)) (HOL2.PBq Ja 0)) (HOL2.PBq Ja 0)) (QInterval.mul (QF.sqFirst V2.toQI) (Ja.e 0 0 _))) = (roundQI (QI.add (QI.mul (QI.mul (sqSecond V2 (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 0)) (dPB w0 w1 w2 Xa 0)) (QI.mul (sqFirst V2) (Xa.eAt 0 0 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 0,
          ha.e 0 0 _, ← toQI_add, ← toQI_mul, ← toQI_sqFirst, ← toQI_sqSecond]

      · exact absurd h (by simp)
      · exact absurd h (by simp)
    · fin_cases j
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul (QF.sqSecond V2.toQI (HOL2.VBq Ja)) (HOL2.PBq Ja 0)) (HOL2.PBq Ja 1)) (QInterval.mul (QF.sqFirst V2.toQI) (Ja.e 1 0 _))) = (roundQI (QI.add (QI.mul (QI.mul (sqSecond V2 (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 0)) (dPB w0 w1 w2 Xa 1)) (QI.mul (sqFirst V2) (Xa.eAt 1 0 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 0,
          PBq_eq ha hW0 hW1 hW2 1, ha.e 1 0 _, ← toQI_add, ← toQI_mul,
          ← toQI_sqFirst, ← toQI_sqSecond]

      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul (QF.sqSecond V2.toQI (HOL2.VBq Ja)) (HOL2.PBq Ja 1)) (HOL2.PBq Ja 1)) (QInterval.mul (QF.sqFirst V2.toQI) (Ja.e 1 1 _))) = (roundQI (QI.add (QI.mul (QI.mul (sqSecond V2 (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 1)) (dPB w0 w1 w2 Xa 1)) (QI.mul (sqFirst V2) (Xa.eAt 1 1 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 1,
          ha.e 1 1 _, ← toQI_add, ← toQI_mul, ← toQI_sqFirst, ← toQI_sqSecond]

      · exact absurd h (by simp)
    · fin_cases j
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul (QF.sqSecond V2.toQI (HOL2.VBq Ja)) (HOL2.PBq Ja 0)) (HOL2.PBq Ja 2)) (QInterval.mul (QF.sqFirst V2.toQI) (Ja.e 2 0 _))) = (roundQI (QI.add (QI.mul (QI.mul (sqSecond V2 (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 0)) (dPB w0 w1 w2 Xa 2)) (QI.mul (sqFirst V2) (Xa.eAt 2 0 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 0,
          PBq_eq ha hW0 hW1 hW2 2, ha.e 2 0 _, ← toQI_add, ← toQI_mul,
          ← toQI_sqFirst, ← toQI_sqSecond]

      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul (QF.sqSecond V2.toQI (HOL2.VBq Ja)) (HOL2.PBq Ja 1)) (HOL2.PBq Ja 2)) (QInterval.mul (QF.sqFirst V2.toQI) (Ja.e 2 1 _))) = (roundQI (QI.add (QI.mul (QI.mul (sqSecond V2 (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 1)) (dPB w0 w1 w2 Xa 2)) (QI.mul (sqFirst V2) (Xa.eAt 2 1 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 1,
          PBq_eq ha hW0 hW1 hW2 2, ha.e 2 1 _, ← toQI_add, ← toQI_mul,
          ← toQI_sqFirst, ← toQI_sqSecond]

      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul (QF.sqSecond V2.toQI (HOL2.VBq Ja)) (HOL2.PBq Ja 2)) (HOL2.PBq Ja 2)) (QInterval.mul (QF.sqFirst V2.toQI) (Ja.e 2 2 _))) = (roundQI (QI.add (QI.mul (QI.mul (sqSecond V2 (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 2)) (dPB w0 w1 w2 Xa 2)) (QI.mul (sqFirst V2) (Xa.eAt 2 2 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 2,
          ha.e 2 2 _, ← toQI_add, ← toQI_mul, ← toQI_sqFirst, ← toQI_sqSecond]


/-! ## Box-parameterised unary steps

The `sqrt` / `inv` steps below take their two `UnaryBox` certificates as *opaque
parameters* plus four data equations.  A leaf can therefore name each box as a
`noncomputable def` (`uC*`/`uB*`) and supply the four equations by `rfl`; the heavy
`sqrtUnaryBox` / `invUnaryBox` proof terms are elaborated once in the def bodies and
never re-checked at the step application. -/

/-- Box-parameterised `sqrt` step. -/
theorem stepSqrtBox {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {fa : (Fin 3 → ℝ) → ℝ} {Ja : HOL2Jet D c wQ fa} {Xa : JetD} (ha : JetEq Ja Xa)
    {w0 w1 w2 : QR} (hW0 : w0.toQ = wQ 0) (hW1 : w1.toQ = wQ 1) (hW2 : w2.toQ = wQ 2)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    (V1 V2 : QI)
    (uC : UnaryBox Real.sqrt Ja.v)
    (uB : UnaryBox Real.sqrt (HOL2.VBq (wQ := wQ) Ja))
    (eqUv : uC.value = V1.toQI) (eqUf : uC.first = QF.sqFirst V1.toQI)
    (eqBf : uB.first = QF.sqFirst V2.toQI)
    (eqBs : uB.second = QF.sqSecond V2.toQI (HOL2.VBq (wQ := wQ) Ja)) :
    JetEq (gridJetK (hComp Real.sqrt Ja uC uB hconv hw)) (dSqrt w0 w1 w2 V1 V2 Xa) where
  v := by
    show roundOutK uC.value = (roundQI V1).toQI
    rw [toQI_roundQI, eqUv]
  g := by
    intro i
    fin_cases i
    · show roundOutK (QInterval.mul uC.first (Ja.g 0))
        = (roundQI (QI.mul (sqFirst V1) (Xa.gAt 0))).toQI
      rw [toQI_roundQI, toQI_mul, toQI_sqFirst, ← eqUf, ← ha.g 0]
    · show roundOutK (QInterval.mul uC.first (Ja.g 1))
        = (roundQI (QI.mul (sqFirst V1) (Xa.gAt 1))).toQI
      rw [toQI_roundQI, toQI_mul, toQI_sqFirst, ← eqUf, ← ha.g 1]
    · show roundOutK (QInterval.mul uC.first (Ja.g 2))
        = (roundQI (QI.mul (sqFirst V1) (Xa.gAt 2))).toQI
      rw [toQI_roundQI, toQI_mul, toQI_sqFirst, ← eqUf, ← ha.g 2]
  e := by
    intro i j h
    fin_cases i
    · fin_cases j
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul uB.second (HOL2.PBq Ja 0)) (HOL2.PBq Ja 0)) (QInterval.mul uB.first (Ja.e 0 0 _))) = (roundQI (QI.add (QI.mul (QI.mul (sqSecond V2 (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 0)) (dPB w0 w1 w2 Xa 0)) (QI.mul (sqFirst V2) (Xa.eAt 0 0 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [eqBs, eqBf, VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 0,
          ha.e 0 0 _, ← toQI_add, ← toQI_mul, ← toQI_sqFirst, ← toQI_sqSecond]
      · exact absurd h (by simp)
      · exact absurd h (by simp)
    · fin_cases j
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul uB.second (HOL2.PBq Ja 0)) (HOL2.PBq Ja 1)) (QInterval.mul uB.first (Ja.e 1 0 _))) = (roundQI (QI.add (QI.mul (QI.mul (sqSecond V2 (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 0)) (dPB w0 w1 w2 Xa 1)) (QI.mul (sqFirst V2) (Xa.eAt 1 0 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [eqBs, eqBf, VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 0,
          PBq_eq ha hW0 hW1 hW2 1, ha.e 1 0 _, ← toQI_add, ← toQI_mul,
          ← toQI_sqFirst, ← toQI_sqSecond]
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul uB.second (HOL2.PBq Ja 1)) (HOL2.PBq Ja 1)) (QInterval.mul uB.first (Ja.e 1 1 _))) = (roundQI (QI.add (QI.mul (QI.mul (sqSecond V2 (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 1)) (dPB w0 w1 w2 Xa 1)) (QI.mul (sqFirst V2) (Xa.eAt 1 1 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [eqBs, eqBf, VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 1,
          ha.e 1 1 _, ← toQI_add, ← toQI_mul, ← toQI_sqFirst, ← toQI_sqSecond]
      · exact absurd h (by simp)
    · fin_cases j
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul uB.second (HOL2.PBq Ja 0)) (HOL2.PBq Ja 2)) (QInterval.mul uB.first (Ja.e 2 0 _))) = (roundQI (QI.add (QI.mul (QI.mul (sqSecond V2 (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 0)) (dPB w0 w1 w2 Xa 2)) (QI.mul (sqFirst V2) (Xa.eAt 2 0 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [eqBs, eqBf, VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 0,
          PBq_eq ha hW0 hW1 hW2 2, ha.e 2 0 _, ← toQI_add, ← toQI_mul,
          ← toQI_sqFirst, ← toQI_sqSecond]
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul uB.second (HOL2.PBq Ja 1)) (HOL2.PBq Ja 2)) (QInterval.mul uB.first (Ja.e 2 1 _))) = (roundQI (QI.add (QI.mul (QI.mul (sqSecond V2 (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 1)) (dPB w0 w1 w2 Xa 2)) (QI.mul (sqFirst V2) (Xa.eAt 2 1 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [eqBs, eqBf, VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 1,
          PBq_eq ha hW0 hW1 hW2 2, ha.e 2 1 _, ← toQI_add, ← toQI_mul,
          ← toQI_sqFirst, ← toQI_sqSecond]
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul uB.second (HOL2.PBq Ja 2)) (HOL2.PBq Ja 2)) (QInterval.mul uB.first (Ja.e 2 2 _))) = (roundQI (QI.add (QI.mul (QI.mul (sqSecond V2 (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 2)) (dPB w0 w1 w2 Xa 2)) (QI.mul (sqFirst V2) (Xa.eAt 2 2 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [eqBs, eqBf, VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 2,
          ha.e 2 2 _, ← toQI_add, ← toQI_mul, ← toQI_sqFirst, ← toQI_sqSecond]

/-- Box-parameterised `inv` step. -/
theorem stepInvBox {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {fa : (Fin 3 → ℝ) → ℝ} {Ja : HOL2Jet D c wQ fa} {Xa : JetD} (ha : JetEq Ja Xa)
    {w0 w1 w2 : QR} (hW0 : w0.toQ = wQ 0) (hW1 : w1.toQ = wQ 1) (hW2 : w2.toQ = wQ 2)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    (uC : UnaryBox (fun t : ℝ => t⁻¹) Ja.v)
    (uB : UnaryBox (fun t : ℝ => t⁻¹) (HOL2.VBq (wQ := wQ) Ja))
    (eqUv : uC.value = Ja.v.inv) (eqUf : uC.first = QF.invFirst Ja.v)
    (eqBf : uB.first = QF.invFirst (HOL2.VBq (wQ := wQ) Ja))
    (eqBs : uB.second = QF.invSecond (HOL2.VBq (wQ := wQ) Ja)) :
    JetEq (gridJetK (hComp (fun t : ℝ => t⁻¹) Ja uC uB hconv hw)) (dInv w0 w1 w2 Xa) where
  v := by
    show roundOutK uC.value = (roundQI (QI.inv Xa.v)).toQI
    rw [toQI_roundQI, toQI_inv, ← ha.v, eqUv]
  g := by
    intro i
    fin_cases i
    · show roundOutK (QInterval.mul uC.first (Ja.g 0))
        = (roundQI (QI.mul (invFirst Xa.v) (Xa.gAt 0))).toQI
      rw [toQI_roundQI, toQI_mul, toQI_invFirst, ← ha.v, ← eqUf, ← ha.g 0]
    · show roundOutK (QInterval.mul uC.first (Ja.g 1))
        = (roundQI (QI.mul (invFirst Xa.v) (Xa.gAt 1))).toQI
      rw [toQI_roundQI, toQI_mul, toQI_invFirst, ← ha.v, ← eqUf, ← ha.g 1]
    · show roundOutK (QInterval.mul uC.first (Ja.g 2))
        = (roundQI (QI.mul (invFirst Xa.v) (Xa.gAt 2))).toQI
      rw [toQI_roundQI, toQI_mul, toQI_invFirst, ← ha.v, ← eqUf, ← ha.g 2]
  e := by
    intro i j h
    fin_cases i
    · fin_cases j
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul uB.second (HOL2.PBq Ja 0)) (HOL2.PBq Ja 0)) (QInterval.mul uB.first (Ja.e 0 0 _))) = (roundQI (QI.add (QI.mul (QI.mul (invSecond (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 0)) (dPB w0 w1 w2 Xa 0)) (QI.mul (invFirst (dVB w0 w1 w2 Xa)) (Xa.eAt 0 0 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [eqBs, eqBf, VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 0,
          ha.e 0 0 _, ← toQI_add, ← toQI_mul, ← toQI_invFirst, ← toQI_invSecond]
      · exact absurd h (by simp [Fin.le_def])
      · exact absurd h (by simp [Fin.le_def])
    · fin_cases j
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul uB.second (HOL2.PBq Ja 0)) (HOL2.PBq Ja 1)) (QInterval.mul uB.first (Ja.e 1 0 _))) = (roundQI (QI.add (QI.mul (QI.mul (invSecond (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 0)) (dPB w0 w1 w2 Xa 1)) (QI.mul (invFirst (dVB w0 w1 w2 Xa)) (Xa.eAt 1 0 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [eqBs, eqBf, VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 0,
          PBq_eq ha hW0 hW1 hW2 1, ha.e 1 0 _, ← toQI_add, ← toQI_mul,
          ← toQI_invFirst, ← toQI_invSecond]
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul uB.second (HOL2.PBq Ja 1)) (HOL2.PBq Ja 1)) (QInterval.mul uB.first (Ja.e 1 1 _))) = (roundQI (QI.add (QI.mul (QI.mul (invSecond (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 1)) (dPB w0 w1 w2 Xa 1)) (QI.mul (invFirst (dVB w0 w1 w2 Xa)) (Xa.eAt 1 1 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [eqBs, eqBf, VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 1,
          ha.e 1 1 _, ← toQI_add, ← toQI_mul, ← toQI_invFirst, ← toQI_invSecond]
      · exact absurd h (by simp [Fin.le_def])
    · fin_cases j
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul uB.second (HOL2.PBq Ja 0)) (HOL2.PBq Ja 2)) (QInterval.mul uB.first (Ja.e 2 0 _))) = (roundQI (QI.add (QI.mul (QI.mul (invSecond (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 0)) (dPB w0 w1 w2 Xa 2)) (QI.mul (invFirst (dVB w0 w1 w2 Xa)) (Xa.eAt 2 0 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [eqBs, eqBf, VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 0,
          PBq_eq ha hW0 hW1 hW2 2, ha.e 2 0 _, ← toQI_add, ← toQI_mul,
          ← toQI_invFirst, ← toQI_invSecond]
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul uB.second (HOL2.PBq Ja 1)) (HOL2.PBq Ja 2)) (QInterval.mul uB.first (Ja.e 2 1 _))) = (roundQI (QI.add (QI.mul (QI.mul (invSecond (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 1)) (dPB w0 w1 w2 Xa 2)) (QI.mul (invFirst (dVB w0 w1 w2 Xa)) (Xa.eAt 2 1 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [eqBs, eqBf, VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 1,
          PBq_eq ha hW0 hW1 hW2 2, ha.e 2 1 _, ← toQI_add, ← toQI_mul,
          ← toQI_invFirst, ← toQI_invSecond]
      · show roundOutK (QInterval.add (QInterval.mul (QInterval.mul uB.second (HOL2.PBq Ja 2)) (HOL2.PBq Ja 2)) (QInterval.mul uB.first (Ja.e 2 2 _))) = (roundQI (QI.add (QI.mul (QI.mul (invSecond (dVB w0 w1 w2 Xa)) (dPB w0 w1 w2 Xa 2)) (dPB w0 w1 w2 Xa 2)) (QI.mul (invFirst (dVB w0 w1 w2 Xa)) (Xa.eAt 2 2 (by decide))))).toQI
        rw [toQI_roundQI]
        congr 1
        simp only [eqBs, eqBf, VBq_eq ha hW0 hW1 hW2, PBq_eq ha hW0 hW1 hW2 2,
          ha.e 2 2 _, ← toQI_add, ← toQI_mul, ← toQI_invFirst, ← toQI_invSecond]

/-! ## Generic NLI certificate: data, checker, and the seven arithmetic spec lemmas -/

/-- **`qadd_spec`** — exact interval addition. -/
theorem qadd_spec (A B : QI) : (QI.add A B).toQI = A.toQI.add B.toQI := toQI_add A B

/-- **`qsub_spec`** — exact interval subtraction. -/
theorem qsub_spec (A B : QI) : (QI.sub A B).toQI = A.toQI.sub B.toQI := toQI_sub A B

/-- **`qneg_spec`** — exact interval negation. -/
theorem qneg_spec (A : QI) : (QI.neg A).toQI = A.toQI.neg := toQI_neg A

/-- **`qmul_spec`** — interval multiplication followed by outward grid rounding. -/
theorem qmul_spec (A B : QI) :
    (roundQI (QI.mul A B)).toQI = roundOutK (A.toQI.mul B.toQI) := by
  rw [toQI_roundQI, toQI_mul]

/-- **`qiabs_spec`** — HOL's `iabs = max hi (-lo)`. -/
theorem qiabs_spec (A : QI) : (QI.iabs A).toQ = QInterval.iabs A.toQI := toQI_iabs A

/-- **`qle_spec`** — the decidable order is the rational order. -/
theorem qle_spec (x y : QR) : (x.le y = true) ↔ x.toQ ≤ y.toQ := toQ_le x y

theorem roundB_int_dsucc : (((roundB - 1 : Nat)) : Int) + 1 = (roundB : Int) := by
  have h : roundB - 1 + 1 = roundB := Nat.sub_add_cancel (by norm_num [roundB])
  omega

theorem mulB_eq (z : Int) : Int.ediv (z * (roundB : Int)) (roundB : Int) = z := by
  have hB : (roundB : Int) ≠ 0 := by
    have : (0 : Nat) < roundB := by norm_num [roundB]
    omega
  exact Int.ediv_eq_of_eq_mul_left hB rfl

theorem ceilB_eq (z : Int) : -Int.ediv (-(z * (roundB : Int))) (roundB : Int) = z := by
  rw [show -(z * (roundB : Int)) = (-z) * (roundB : Int) by ring, mulB_eq, Int.neg_neg]

theorem QI.ext' (a b : QI) (h1 : a.lo = b.lo) (h2 : a.hi = b.hi) : a = b := by
  cases a; cases b; simp_all

/-- **`qround_idem`** — grid rounding is idempotent (the fixed-point circuit). -/
theorem qround_idem (I : QI) : roundQI (roundQI I) = roundQI I := by
  apply QI.ext'
  · simp only [roundQI, roundB_int_dsucc]
    rw [mulB_eq]
  · simp only [roundQI, roundB_int_dsucc]
    rw [ceilB_eq]

def nthOpt : List JetD → Nat → Option JetD
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nthOpt xs n

/-- One DAG node: `op` tag, two absolute operand indices, four `QR` payload slots
(constants and unary-bracket endpoints). -/
structure NNode where
  op : Nat
  a : Nat
  b : Nat
  p0 : QR
  p1 : QR
  p2 : QR
  p3 : QR
  deriving DecidableEq, Repr

/-- A generic NLI certificate: the box (`lo`/`hi`), the centre `cq`, the widths `wq`,
and the DAG in evaluation order (operand indices are absolute). -/
structure NLICert where
  lo : Fin 3 → QR
  hi : Fin 3 → QR
  cq : Fin 3 → QR
  wq : Fin 3 → QR
  nodes : List NNode
  deriving Repr

/-- Operand lookup in the reversed accumulator. -/
def idxGet? (prev : List JetD) (i : Nat) : Option JetD :=
  nthOpt prev (prev.length - 1 - i)

/-- One evaluation step.  Tags: `0` cst, `1` coord, `2` add, `3` sub, `4` mul,
`5` inv, `6` sqrt (the `sqrt` node also verifies its two square brackets). -/
noncomputable def evalStep (w0 w1 w2 : QR) (prev : List JetD) (n : NNode) : Option JetD :=
  match n.op with
  | 0 => some (dRat n.p0)
  | 1 => some (dCoordK n.p0
      (if n.a = 0 then QI.const dOne else dZeroI)
      (if n.a = 1 then QI.const dOne else dZeroI)
      (if n.a = 2 then QI.const dOne else dZeroI))
  | 2 => match idxGet? prev n.a, idxGet? prev n.b with
         | some A, some B => some (dAdd A B)
         | _, _ => none
  | 3 => match idxGet? prev n.a, idxGet? prev n.b with
         | some A, some B => some (dSub A B)
         | _, _ => none
  | 4 => match idxGet? prev n.a, idxGet? prev n.b with
         | some A, some B => some (dMul w0 w1 w2 A B)
         | _, _ => none
  | 5 => match idxGet? prev n.a with
         | some A => if dInvOK A.v && dInvOK (dVB w0 w1 w2 A)
                     then some (dInv w0 w1 w2 A) else none
         | none => none
  | 6 => match idxGet? prev n.a with
         | some A =>
           if dSqrtOK A.v ⟨n.p0, n.p1⟩ && dSqrtOK (dVB w0 w1 w2 A) ⟨n.p2, n.p3⟩
           then some (dSqrt w0 w1 w2 ⟨n.p0, n.p1⟩ ⟨n.p2, n.p3⟩ A) else none
         | none => none
  | _ => none

/-- Fold the DAG; `none` on any malformed operand or failed side condition. -/
noncomputable def evalAll (w0 w1 w2 : QR) : List NNode → List JetD → Option (List JetD)
  | [], acc => some acc
  | n :: ns, acc =>
    match evalStep w0 w1 w2 acc n with
    | some X => evalAll w0 w1 w2 ns (X :: acc)
    | none => none

/-- The box endpoints are ordered (`lo ≤ hi` on each coordinate). -/
def dBoxOK (cert : NLICert) : Bool :=
  (cert.lo 0).le (cert.hi 0) && (cert.lo 1).le (cert.hi 1) && (cert.lo 2).le (cert.hi 2)

/-- **The generic checker**: box well-formed, DAG evaluates, and the root's
slack (centre lower bound minus the box-wide inflation) is positive. -/
noncomputable def checkNLI (cert : NLICert) : Bool :=
  dBoxOK cert && (match evalAll (cert.wq 0) (cert.wq 1) (cert.wq 2) cert.nodes [] with
    | some (root :: _) => dSlackOk (cert.wq 0) (cert.wq 1) (cert.wq 2) root
    | _ => false)

end Wt0Jet
end Kepler.Text.TaylorSecond
