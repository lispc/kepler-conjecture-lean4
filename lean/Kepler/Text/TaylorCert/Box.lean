/-
Kepler.Text.TaylorCert.Box — lane `taylor-cert-checker-w1` (2026-12-02).

**Axis-aligned rational boxes with an explicit Taylor centre.**

The box is `[lo, hi]` with exact `QR` endpoints; the Taylor centre `c` is a
separate `QR` point that need not be the geometric centre (HOL's
`m_taylor_interval` uses the box centre, but the certificate format keeps the
two separate so the generator can pick a better point).  `width` is the exact
rational radius `max(c - lo, hi - c)`, which bounds `|x - c|` on the box even
when `c` lies outside it.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.Expr

namespace Kepler.Text.TaylorCert

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI toQ_sub toQ_max toQ_le)

set_option autoImplicit false

/-- An axis-aligned rational box `[lo, hi]` in `Fin n → ℝ`. -/
structure Box (n : Nat) where
  lo : Fin n → QR
  hi : Fin n → QR
  deriving Repr, DecidableEq

namespace Box

variable {n : Nat}

/-- The point set of the box (rational endpoints cast to `ℝ`). -/
def toSet (B : Box n) : Set (Fin n → ℝ) :=
  {x | ∀ i, (B.lo i).toQ ≤ x i ∧ x i ≤ (B.hi i).toQ}

/-- Every coordinate interval is non-empty. -/
def valid (B : Box n) : Prop := ∀ i, (B.lo i).toQ ≤ (B.hi i).toQ

/-- Data-level validity check (all endpoints in order). -/
def check (B : Box n) : Bool :=
  (List.finRange n).all (fun i => (B.lo i).le (B.hi i))

/-- The data check is exactly validity. -/
theorem check_eq_true {B : Box n} : B.check = true ↔ B.valid := by
  simp only [check, valid, List.all_eq_true, List.mem_finRange]
  constructor
  · intro h i; exact (toQ_le _ _).mp (h i trivial)
  · intro h i _; exact (toQ_le _ _).mpr (h i)

/-- The exact rational radius around the centre `c` that covers the box:
`max(c - lo, hi - c)`.  When `c` is outside the box one of the two terms is
negative and the other is larger, so this is still `max |x - c|`. -/
def width (B : Box n) (c : Fin n → QR) (i : Fin n) : QR :=
  QR.max ((c i).sub (B.lo i)) ((B.hi i).sub (c i))

/-- `width` in `ℚ`. -/
theorem toQ_width (B : Box n) (c : Fin n → QR) (i : Fin n) :
    (B.width c i).toQ =
      max ((c i).toQ - (B.lo i).toQ) ((B.hi i).toQ - (c i).toQ) := by
  simp only [width, toQ_max, toQ_sub]

/-- Every box point is within the exact radius `width c` of the centre. -/
theorem abs_sub_le_width (B : Box n) (c : Fin n → QR) {x : Fin n → ℝ}
    (hx : x ∈ B.toSet) (i : Fin n) :
    |x i - (c i).toQ| ≤ (B.width c i).toQ := by
  have hxlo : ((B.lo i).toQ : ℝ) ≤ x i := (hx i).1
  have hxhi : x i ≤ ((B.hi i).toQ : ℝ) := (hx i).2
  rw [toQ_width, abs_le]
  have hcast : (((max ((c i).toQ - (B.lo i).toQ) ((B.hi i).toQ - (c i).toQ) : ℚ)) : ℝ)
      = max (((c i).toQ : ℝ) - ((B.lo i).toQ : ℝ))
          (((B.hi i).toQ : ℝ) - ((c i).toQ : ℝ)) := by
    push_cast
    rfl
  rw [hcast]
  constructor
  · have hmax : ((c i).toQ : ℝ) - ((B.lo i).toQ : ℝ) ≤
        max (((c i).toQ : ℝ) - ((B.lo i).toQ : ℝ))
          (((B.hi i).toQ : ℝ) - ((c i).toQ : ℝ)) :=
      le_max_left _ _
    linarith
  · have hmax : ((B.hi i).toQ : ℝ) - ((c i).toQ : ℝ) ≤
        max (((c i).toQ : ℝ) - ((B.lo i).toQ : ℝ))
          (((B.hi i).toQ : ℝ) - ((c i).toQ : ℝ)) :=
      le_max_right _ _
    linarith

/-- Convexity of a box: the segment from any box point to any box point stays
in the box.  This discharges the `hconv` hypothesis of the Taylor bounds. -/
theorem convex_combo (B : Box n) {x c : Fin n → ℝ}
    (hx : x ∈ B.toSet) (hc : c ∈ B.toSet) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ B.toSet := by
  intro t ht i
  have ht0 : (0 : ℝ) ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hxlo : ((B.lo i).toQ : ℝ) ≤ x i := (hx i).1
  have hxhi : x i ≤ ((B.hi i).toQ : ℝ) := (hx i).2
  have hclo : ((B.lo i).toQ : ℝ) ≤ c i := (hc i).1
  have hchi : c i ≤ ((B.hi i).toQ : ℝ) := (hc i).2
  have hconv : c i + t * (x i - c i) = (1 - t) * c i + t * x i := by ring
  constructor
  · show ((B.lo i).toQ : ℝ) ≤ c i + t * (x i - c i)
    rw [hconv]
    have h1 : (0 : ℝ) ≤ 1 - t := by linarith
    have h2 : (1 - t) * ((B.lo i).toQ : ℝ) ≤ (1 - t) * c i :=
      mul_le_mul_of_nonneg_left hclo h1
    have h3 : t * ((B.lo i).toQ : ℝ) ≤ t * x i := mul_le_mul_of_nonneg_left hxlo ht0
    nlinarith
  · show c i + t * (x i - c i) ≤ ((B.hi i).toQ : ℝ)
    rw [hconv]
    have h1 : (0 : ℝ) ≤ 1 - t := by linarith
    have h2 : (1 - t) * c i ≤ (1 - t) * ((B.hi i).toQ : ℝ) :=
      mul_le_mul_of_nonneg_left hchi h1
    have h3 : t * x i ≤ t * ((B.hi i).toQ : ℝ) := mul_le_mul_of_nonneg_left hxhi ht0
    nlinarith

/-- The radius is non-negative on a valid box (its two candidates sum to
`hi - lo`). -/
theorem width_nonneg (B : Box n) {c : Fin n → QR} (hB : B.valid) (i : Fin n) :
    0 ≤ (B.width c i).toQ := by
  rw [toQ_width]
  have h := hB i
  have hsum : (c i).toQ - (B.lo i).toQ + ((B.hi i).toQ - (c i).toQ)
      = (B.hi i).toQ - (B.lo i).toQ := by ring
  rcases le_total ((c i).toQ - (B.lo i).toQ) ((B.hi i).toQ - (c i).toQ) with hle | hle
  · rw [max_eq_right hle]; linarith
  · rw [max_eq_left hle]; linarith

end Box

end Kepler.Text.TaylorCert
