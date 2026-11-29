/-
Kepler.Text.TaylorSecond.Wt0RoundKit — lane `wt0-emitter-v2-w1` (2026-11-28).

Grid transport for the wt0 strict-HOL second-order jet: the same recipe that
made `QitnpeaKit6` compact — every *stored* channel endpoint of a jet is
rounded outward to a multiple of `1 / 2^256`, so emitted literals are
`qB z = z / 2^256` (≤ 78 digits each) instead of exact rationals whose
denominators are products of many large primes (observed up to 10^5 digits
at the wt0 root; see the lane A0 report).

Nothing here changes the jet semantics: `gridJet J` is a `HOL2Jet` for the
same `f`, with strictly outer (hence still sound) channel intervals, and the
derived quantities `sum2q` / `errq` / `VBq` / `PBq` are recomputed from the
rounded channels exactly as `Wt0HOL2Kit` defines them (those are not stored
channels, so they keep small exact denominators: powers of 2 times the `wQ`
denominators).

Proof plumbing (`floor_div_eq_of` / `ceil_div_eq_of` + `norm_num [roundB, qB]`)
is the Qitnpea emitter-v2 pattern, now with the 4.32 Mathlib lemma names
(`Int.floor_le_iff` / `Int.le_floor` / `Int.ceil_le` / `Int.le_ceil_iff`).

No `axiom` / `sorry` / `admit` / `native_decide`; audited at the tail.
-/
import Kepler.Text.TaylorSecond.Wt0W.Wt0HOL2Kit

namespace Kepler.Text.TaylorSecond
namespace HOL2

open Kepler.Text

/-! ## Outward rounding of stored channels -/

/-- Denominator bound: every stored endpoint is a multiple of 1/2^256. -/
def roundB : ℕ := 2 ^ 256

/-- Outward rounding of a `QInterval` to the `1/roundB` grid. -/
def roundOut (I : QInterval) : QInterval :=
  ⟨Rat.floor (I.lo * (roundB : ℚ)) / (roundB : ℚ),
   Rat.ceil (I.hi * (roundB : ℚ)) / (roundB : ℚ)⟩

theorem roundB_pos : (0 : ℚ) < (roundB : ℚ) := by
  norm_num [roundB]

/-- The rounded interval is an exact outer interval. -/
theorem outer_roundOut (I : QInterval) : QInterval.Outer I (roundOut I) := by
  have hB := roundB_pos
  constructor
  · show Rat.floor (I.lo * (roundB : ℚ)) / (roundB : ℚ) ≤ I.lo
    exact (div_le_iff₀ hB).mpr (Rat.floor_le _)
  · show I.hi ≤ Rat.ceil (I.hi * (roundB : ℚ)) / (roundB : ℚ)
    exact (le_div_iff₀ hB).mpr (Rat.le_ceil : I.hi * (roundB : ℚ) ≤ _)

/-- Membership transports through the outward rounding. -/
theorem mem_roundOut {I : QInterval} {x : ℝ} (h : I.mem x) : (roundOut I).mem x :=
  QInterval.mem_of_outer (outer_roundOut I) h

/-- The grid-rounded jet: same function, same box, still-sound outer channels. -/
def gridJet {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    {f : (Fin 3 → ℝ) → ℝ} (J : HOL2Jet D c wQ f) : HOL2Jet D c wQ f where
  v := roundOut J.v
  g := fun i => roundOut (J.g i)
  e := fun i j h => roundOut (J.e i j h)
  hc := J.hc
  diff2c := J.diff2c
  v_mem := mem_roundOut J.v_mem
  g_mem := fun i => mem_roundOut (J.g_mem i)
  e_mem := fun x hx i j h => mem_roundOut (J.e_mem x hx i j h)

/-! ## Proof plumbing (Qitnpea emitter-v2 pattern) -/

/-- Extensionality for `QInterval` literals. -/
theorem QI_eq_of (a b : QInterval) (h1 : a.lo = b.lo) (h2 : a.hi = b.hi) : a = b := by
  cases a; cases b; simp_all

/-- A 2^-256 grid endpoint as an integer numerator over `roundB`. -/
def qB (z : ℤ) : ℚ := (z : ℚ) / (roundB : ℚ)

theorem floor_eq_of {q : ℚ} {z : ℤ} (h1 : (z : ℚ) ≤ q) (h2 : q < (z : ℚ) + 1) :
    q.floor = z := by
  apply le_antisymm
  · rw [← Int.lt_add_one_iff, Rat.floor_lt_iff]; push_cast; exact h2
  · exact Rat.le_floor_iff.mpr h1

theorem ceil_eq_of {q : ℚ} {z : ℤ} (h1 : (z : ℚ) - 1 < q) (h2 : q ≤ (z : ℚ)) :
    q.ceil = z := by
  apply le_antisymm
  · exact Rat.ceil_le_iff.mpr h2
  · rw [← Int.sub_one_lt_iff, Rat.lt_ceil_iff]; push_cast; exact h1

theorem floor_div_eq_of {q : ℚ} {z : ℤ} (h1 : (z : ℚ) ≤ q) (h2 : q < (z : ℚ) + 1) :
    ((q.floor : ℤ) : ℚ) / (roundB : ℚ) = qB z := by
  unfold qB; rw [floor_eq_of h1 h2]

theorem ceil_div_eq_of {q : ℚ} {z : ℤ} (h1 : (z : ℚ) - 1 < q) (h2 : q ≤ (z : ℚ)) :
    ((q.ceil : ℤ) : ℚ) / (roundB : ℚ) = qB z := by
  unfold qB; rw [ceil_eq_of h1 h2]

/-- `roundOut` is idempotent (grid endpoints are integers over `roundB`). -/
theorem roundOut_idem (I : QInterval) : roundOut (roundOut I) = roundOut I := by
  apply QI_eq_of
  · show Rat.floor ((Rat.floor (I.lo * (roundB : ℚ)) / (roundB : ℚ)) * (roundB : ℚ))
      / (roundB : ℚ) = Rat.floor (I.lo * (roundB : ℚ)) / (roundB : ℚ)
    rw [div_mul_cancel₀ _ (ne_of_gt roundB_pos), Rat.floor_intCast]
  · show Rat.ceil ((Rat.ceil (I.hi * (roundB : ℚ)) / (roundB : ℚ)) * (roundB : ℚ))
      / (roundB : ℚ) = Rat.ceil (I.hi * (roundB : ℚ)) / (roundB : ℚ)
    rw [div_mul_cancel₀ _ (ne_of_gt roundB_pos), Rat.ceil_intCast]

#print axioms outer_roundOut
#print axioms mem_roundOut
#print axioms gridJet
#print axioms QI_eq_of
#print axioms floor_div_eq_of
#print axioms ceil_div_eq_of
#print axioms roundOut_idem

end HOL2
end Kepler.Text.TaylorSecond
