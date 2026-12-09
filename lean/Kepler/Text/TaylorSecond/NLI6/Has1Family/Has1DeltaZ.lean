/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1DeltaZ — lane
`t11-782-s3-close-w1` (2026-12-09), T1 integer-scaling optimization probe.

`deltaX` is homogeneous of degree 3, so over a common denominator `D` the
rational corner test `0 < deltaXQ (a_i / D) …` reduces to the integer test
`0 < deltaXZ a_i …` (since `D^3 > 0`).  The integer test is kernel-reducible
(`decide +kernel` on `ℤ`), while the rational one is not: `Rat` normalisation
goes through `Nat.gcd` (well-founded recursion) and the kernel gets stuck.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1DeltaConc

namespace Kepler.Text.TaylorSecond.NLI6.Has1Family

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero QR.toQ)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Integer mirror of `deltaXQ` (same polynomial, `ℤ` coefficients). -/
def deltaXZ (x1 x2 x3 x4 x5 x6 : ℤ) : ℤ :=
  x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) +
    x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6) +
    x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) -
    x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6

/-- Homogeneity (degree 3) of `deltaXQ` over a common denominator `D`. -/
theorem deltaXQ_div (a1 a2 a3 a4 a5 a6 : ℤ) {D : ℚ} (hD : 0 < D) :
    deltaXQ ((a1 : ℚ) / D) ((a2 : ℚ) / D) ((a3 : ℚ) / D) ((a4 : ℚ) / D)
        ((a5 : ℚ) / D) ((a6 : ℚ) / D)
      = (deltaXZ a1 a2 a3 a4 a5 a6 : ℚ) / D ^ 3 := by
  have hD0 : D ≠ 0 := ne_of_gt hD
  unfold deltaXQ deltaXZ
  push_cast
  field_simp

/-- Scaled corner test: a positive integer corner value gives the rational one
at `a_i / D`.  Emitted leaves rewrite their corner goal into this shape and
close it with this lemma. -/
theorem deltaXQ_scaled_pos (a1 a2 a3 a4 a5 a6 : ℤ) {D : ℚ} (hD : 0 < D)
    (hz : 0 < deltaXZ a1 a2 a3 a4 a5 a6) :
    0 < deltaXQ ((a1 : ℚ) / D) ((a2 : ℚ) / D) ((a3 : ℚ) / D)
      ((a4 : ℚ) / D) ((a5 : ℚ) / D) ((a6 : ℚ) / D) := by
  rw [deltaXQ_div a1 a2 a3 a4 a5 a6 hD]
  exact div_pos (by exact_mod_cast hz) (pow_pos hD 3)

/-- Integer corner value of the x-image selected by `s`, scaled by `D`:
`n^2 * K` where `K = D / (den)^2` is precomputed per leaf (as `KL`/`KH`). -/
def cornerZK (LO HI : Fin 6 → QR) (KL KH : Fin 6 → ℤ) (s : Fin 6 → Bool) (i : Fin 6) : ℤ :=
  cond (s i) ((HI i).n * (HI i).n * KH i) ((LO i).n * (LO i).n * KL i)

/-- Bridge: the rational corner value equals the scaled integer one over `D`. -/
theorem cornerPtQ_scaled (LO HI : Fin 6 → QR) (KL KH : Fin 6 → ℤ) {D : ℚ} (hD : 0 < D)
    (hKL : ∀ i, (KL i : ℚ) = D / (((LO i).d : ℚ) + 1) ^ 2)
    (hKH : ∀ i, (KH i : ℚ) = D / (((HI i).d : ℚ) + 1) ^ 2)
    (s : Fin 6 → Bool) (i : Fin 6) :
    cornerPtQ LO HI s i = ((cornerZK LO HI KL KH s i : ℤ) : ℚ) / D := by
  have hD0 : D ≠ 0 := ne_of_gt hD
  unfold cornerPtQ cornerZK QR.toQ
  cases h : s i
  · simp only [h, cond_false]
    push_cast
    rw [hKL i]
    have hd : (((LO i).d : ℚ) + 1) ≠ 0 := by positivity
    field_simp
  · simp only [h, cond_true]
    push_cast
    rw [hKH i]
    have hd : (((HI i).d : ℚ) + 1) ≠ 0 := by positivity
    field_simp

/-- `corner64OK` from 64 integer corner checks (the emitted leaves use this:
one `decide +kernel` per corner on `ℤ`, no rational arithmetic). -/
theorem corner64OK_of_ZK (LO HI : Fin 6 → QR) (KL KH : Fin 6 → ℤ) {D : ℚ} (hD : 0 < D)
    (hKL : ∀ i, (KL i : ℚ) = D / (((LO i).d : ℚ) + 1) ^ 2)
    (hKH : ∀ i, (KH i : ℚ) = D / (((HI i).d : ℚ) + 1) ^ 2)
    (h : ∀ s : Fin 6 → Bool,
      0 < deltaXZ (cornerZK LO HI KL KH s 0) (cornerZK LO HI KL KH s 1)
        (cornerZK LO HI KL KH s 2) (cornerZK LO HI KL KH s 3)
        (cornerZK LO HI KL KH s 4) (cornerZK LO HI KL KH s 5)) :
    corner64OK LO HI := by
  intro s
  have e1 := cornerPtQ_scaled LO HI KL KH hD hKL hKH s 0
  have e2 := cornerPtQ_scaled LO HI KL KH hD hKL hKH s 1
  have e3 := cornerPtQ_scaled LO HI KL KH hD hKL hKH s 2
  have e4 := cornerPtQ_scaled LO HI KL KH hD hKL hKH s 3
  have e5 := cornerPtQ_scaled LO HI KL KH hD hKL hKH s 4
  have e6 := cornerPtQ_scaled LO HI KL KH hD hKL hKH s 5
  simp only [e1, e2, e3, e4, e5, e6]
  exact deltaXQ_scaled_pos _ _ _ _ _ _ hD (h s)

#print axioms deltaXQ_div
#print axioms deltaXQ_scaled_pos
#print axioms cornerPtQ_scaled
#print axioms corner64OK_of_ZK

end Kepler.Text.TaylorSecond.NLI6.Has1Family
