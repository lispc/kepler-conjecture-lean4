/-
Kepler.Text.TaylorCert.PackedMulS — lane `t11-222-packed-muls-w1` (2026-12-06).

**Sign-dispatched packed interval multiplication** (the HOL `interval_mul`
design): instead of the four-corner `min`/`max` of `PQI.mul`, dispatch on the
operand signs and keep two corner products per branch (the straddling ×
straddling branch keeps four, as it must).  `mulS I J` is *exactly* `PQI.mul I J`
on valid intervals (`mulS_eq`), so every landed containment lemma transfers:

* `covers_mulS` — `mulS` contains the exact `QI.mul` of any covered pair (same
  hypotheses as the landed `PQI.covers_mul`);
* `wfI_mulS` — `mulS` preserves interval validity.

Why: the price of the T11 `2_2_2` packed chain is 100% the 36 Hessian-channel
interval products (`t11-222-perfprobe-w1` README).  `mulS` is the measured
5.8× per-product speedup of `PQI.mul` (77 µs vs 447 µs, kernel `decide`).

Note on the replica: the timing replica (`PerfMulS3.lean`) computes, in the
`0 ≤ J.lo ∧ I.hi ≤ 0` branch, the high end as `pCeil (I.lo*J.lo)`; that is an
*under*-approximation of the true corner `I.hi*J.lo` (unsound as an interval,
harmless in a timing-only artifact).  This module uses the true corner, at the
same two products per branch.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no landed statement or
definition is modified (this file only adds definitions and lemmas).
-/
import Kepler.Text.TaylorCert.PackedDom
import Kepler.Text.TaylorCert.PackedExt

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Int
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI roundQI toQ_le toQ_add toQ_sub toQ_neg toQ_mul dZero dOne dZeroI)
open Kepler.Text.TaylorCert.S1Trace (covers_refl)

set_option autoImplicit false

namespace PQI

/-- **Sign-dispatched interval product** (same value as `PQI.mul` on valid
intervals, two corner products per branch).  Nine branches: `J ≥ 0` / `J ≤ 0` /
`J` straddling, each against `I ≥ 0` / `I ≤ 0` / `I` straddling. -/
def mulS (I J : PQI) : PQI :=
  if 0 ≤ J.lo.n then
    if 0 ≤ I.lo.n then ⟨⟨pFloor (I.lo.n * J.lo.n)⟩, ⟨pCeil (I.hi.n * J.hi.n)⟩⟩
    else if I.hi.n ≤ 0 then ⟨⟨pFloor (I.lo.n * J.hi.n)⟩, ⟨pCeil (I.hi.n * J.lo.n)⟩⟩
    else ⟨⟨pFloor (I.lo.n * J.hi.n)⟩, ⟨pCeil (I.hi.n * J.hi.n)⟩⟩
  else if J.hi.n ≤ 0 then
    if 0 ≤ I.lo.n then ⟨⟨pFloor (I.hi.n * J.lo.n)⟩, ⟨pCeil (I.lo.n * J.hi.n)⟩⟩
    else if I.hi.n ≤ 0 then ⟨⟨pFloor (I.hi.n * J.hi.n)⟩, ⟨pCeil (I.lo.n * J.lo.n)⟩⟩
    else ⟨⟨pFloor (I.hi.n * J.lo.n)⟩, ⟨pCeil (I.lo.n * J.lo.n)⟩⟩
  else
    if 0 ≤ I.lo.n then ⟨⟨pFloor (I.hi.n * J.lo.n)⟩, ⟨pCeil (I.hi.n * J.hi.n)⟩⟩
    else if I.hi.n ≤ 0 then ⟨⟨pFloor (I.lo.n * J.hi.n)⟩, ⟨pCeil (I.lo.n * J.lo.n)⟩⟩
    else ⟨⟨pFloor (min (I.lo.n * J.hi.n) (I.hi.n * J.lo.n))⟩,
          ⟨pCeil (max (I.lo.n * J.lo.n) (I.hi.n * J.hi.n))⟩⟩

/-- **`mulS` is `PQI.mul` on valid intervals.**  Each of the nine sign branches
selects the corner that is the `min`/`max` of the four. -/
theorem mulS_eq (I J : PQI) (hI : wfI I) (hJ : wfI J) : mulS I J = I.mul J := by
  have hIle : I.lo.n ≤ I.hi.n := (PInt.toQ_le_iff I.lo I.hi).mp hI
  have hJle : J.lo.n ≤ J.hi.n := (PInt.toQ_le_iff J.lo J.hi).mp hJ
  simp only [mulS, mul]
  by_cases hJ0 : 0 ≤ J.lo.n
  · -- `J ≥ 0`
    by_cases hI0 : 0 ≤ I.lo.n
    · -- `I ≥ 0`: min `I.lo*J.lo`, max `I.hi*J.hi`
      have hm : min (min (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
          (min (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) = I.lo.n * J.lo.n := by
        apply le_antisymm
        · exact (min_le_left _ _).trans (min_le_left _ _)
        · exact le_min (le_min (le_refl _) (by nlinarith))
            (le_min (by nlinarith) (by nlinarith))
      have hM : max (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
          (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) = I.hi.n * J.hi.n := by
        apply le_antisymm
        · exact max_le (max_le (by nlinarith) (by nlinarith))
            (max_le (by nlinarith) (le_refl _))
        · exact (le_max_right _ _).trans (le_max_right _ _)
      rw [if_pos hJ0, if_pos hI0, hm, hM]
    · by_cases hI1 : I.hi.n ≤ 0
      · -- `I ≤ 0`: min `I.lo*J.hi`, max `I.hi*J.lo`
        have hm : min (min (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
            (min (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) = I.lo.n * J.hi.n := by
          apply le_antisymm
          · exact (min_le_left _ _).trans (min_le_right _ _)
          · exact le_min (le_min (by nlinarith) (le_refl _))
              (le_min (by nlinarith) (by nlinarith))
        have hM : max (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
            (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) = I.hi.n * J.lo.n := by
          apply le_antisymm
          · exact max_le (max_le (by nlinarith) (by nlinarith))
              (max_le (le_refl _) (by nlinarith))
          · exact (le_max_left _ _).trans (le_max_right _ _)
        rw [if_pos hJ0, if_neg hI0, if_pos hI1, hm, hM]
      · -- `I` straddles: min `I.lo*J.hi`, max `I.hi*J.hi`
        have hm : min (min (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
            (min (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) = I.lo.n * J.hi.n := by
          apply le_antisymm
          · exact (min_le_left _ _).trans (min_le_right _ _)
          · exact le_min (le_min (by nlinarith) (le_refl _))
              (le_min (by nlinarith) (by nlinarith))
        have hM : max (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
            (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) = I.hi.n * J.hi.n := by
          apply le_antisymm
          · exact max_le (max_le (by nlinarith) (by nlinarith))
              (max_le (by nlinarith) (le_refl _))
          · exact (le_max_right _ _).trans (le_max_right _ _)
        rw [if_pos hJ0, if_neg hI0, if_neg hI1, hm, hM]
  · by_cases hJ1 : J.hi.n ≤ 0
    · -- `J ≤ 0`
      by_cases hI0 : 0 ≤ I.lo.n
      · -- `I ≥ 0`: min `I.hi*J.lo`, max `I.lo*J.hi`
        have hm : min (min (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
            (min (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) = I.hi.n * J.lo.n := by
          apply le_antisymm
          · exact (min_le_right _ _).trans (min_le_left _ _)
          · exact le_min (le_min (by nlinarith) (by nlinarith))
              (le_min (le_refl _) (by nlinarith))
        have hM : max (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
            (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) = I.lo.n * J.hi.n := by
          apply le_antisymm
          · exact max_le (max_le (by nlinarith) (le_refl _))
              (max_le (by nlinarith) (by nlinarith))
          · exact (le_max_right _ _).trans (le_max_left _ _)
        rw [if_neg hJ0, if_pos hJ1, if_pos hI0, hm, hM]
      · by_cases hI1 : I.hi.n ≤ 0
        · -- `I ≤ 0`: min `I.hi*J.hi`, max `I.lo*J.lo`
          have hm : min (min (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
              (min (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) = I.hi.n * J.hi.n := by
            apply le_antisymm
            · exact (min_le_right _ _).trans (min_le_right _ _)
            · exact le_min (le_min (by nlinarith) (by nlinarith))
                (le_min (by nlinarith) (le_refl _))
          have hM : max (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
              (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) = I.lo.n * J.lo.n := by
            apply le_antisymm
            · exact max_le (max_le (le_refl _) (by nlinarith))
                (max_le (by nlinarith) (by nlinarith))
            · exact (le_max_left _ _).trans (le_max_left _ _)
          rw [if_neg hJ0, if_pos hJ1, if_neg hI0, if_pos hI1, hm, hM]
        · -- `I` straddles: min `I.hi*J.lo`, max `I.lo*J.lo`
          have hm : min (min (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
              (min (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) = I.hi.n * J.lo.n := by
            apply le_antisymm
            · exact (min_le_right _ _).trans (min_le_left _ _)
            · exact le_min (le_min (by nlinarith) (by nlinarith))
                (le_min (le_refl _) (by nlinarith))
          have hM : max (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
              (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) = I.lo.n * J.lo.n := by
            apply le_antisymm
            · exact max_le (max_le (le_refl _) (by nlinarith))
                (max_le (by nlinarith) (by nlinarith))
            · exact (le_max_left _ _).trans (le_max_left _ _)
          rw [if_neg hJ0, if_pos hJ1, if_neg hI0, if_neg hI1, hm, hM]
    · -- `J` straddles
      by_cases hI0 : 0 ≤ I.lo.n
      · -- `I ≥ 0`: min `I.hi*J.lo`, max `I.hi*J.hi`
        have hm : min (min (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
            (min (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) = I.hi.n * J.lo.n := by
          apply le_antisymm
          · exact (min_le_right _ _).trans (min_le_left _ _)
          · exact le_min (le_min (by nlinarith) (by nlinarith))
              (le_min (le_refl _) (by nlinarith))
        have hM : max (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
            (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) = I.hi.n * J.hi.n := by
          apply le_antisymm
          · exact max_le (max_le (by nlinarith) (by nlinarith))
              (max_le (by nlinarith) (le_refl _))
          · exact (le_max_right _ _).trans (le_max_right _ _)
        rw [if_neg hJ0, if_neg hJ1, if_pos hI0, hm, hM]
      · by_cases hI1 : I.hi.n ≤ 0
        · -- `I ≤ 0`: min `I.lo*J.hi`, max `I.lo*J.lo`
          have hm : min (min (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
              (min (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) = I.lo.n * J.hi.n := by
            apply le_antisymm
            · exact (min_le_left _ _).trans (min_le_right _ _)
            · exact le_min (le_min (by nlinarith) (le_refl _))
                (le_min (by nlinarith) (by nlinarith))
          have hM : max (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
              (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n)) = I.lo.n * J.lo.n := by
            apply le_antisymm
            · exact max_le (max_le (le_refl _) (by nlinarith))
                (max_le (by nlinarith) (by nlinarith))
            · exact (le_max_left _ _).trans (le_max_left _ _)
          rw [if_neg hJ0, if_neg hJ1, if_neg hI0, if_pos hI1, hm, hM]
        · -- both straddle: min of the two negative corners, max of the two positive
          have hm1 : min (I.lo.n * J.lo.n) (I.lo.n * J.hi.n) = I.lo.n * J.hi.n := by
            exact Int.min_eq_right (by nlinarith)
          have hm2 : min (I.hi.n * J.lo.n) (I.hi.n * J.hi.n) = I.hi.n * J.lo.n := by
            exact Int.min_eq_left (by nlinarith)
          have hM1 : max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n) = I.lo.n * J.lo.n := by
            exact Int.max_eq_left (by nlinarith)
          have hM2 : max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n) = I.hi.n * J.hi.n := by
            exact Int.max_eq_right (by nlinarith)
          rw [if_neg hJ0, if_neg hJ1, if_neg hI0, if_neg hI1, hm1, hm2, hM1, hM2]

/-- **`mulS` contains the exact interval multiplication** (same statement as the
landed `PQI.covers_mul`). -/
theorem covers_mulS {I J : PQI} {A B : QI} (hI : covers I.toQI A = true)
    (hJ : covers J.toQI B = true) (hA : A.lo.toQ ≤ A.hi.toQ) (hB : B.lo.toQ ≤ B.hi.toQ) :
    covers (I.mulS J).toQI (A.mul B) = true := by
  have hwI : wfI I := wfI_of_toQI (wfI_of_covers hI hA)
  have hwJ : wfI J := wfI_of_toQI (wfI_of_covers hJ hB)
  rw [mulS_eq I J hwI hwJ]
  exact covers_mul hI hJ hA hB

/-- `mulS` preserves interval validity. -/
theorem wfI_mulS {I J : PQI} (hI : wfI I) (hJ : wfI J) : wfI (I.mulS J) := by
  rw [mulS_eq I J hI hJ]
  exact wfI_mul I J

end PQI

#print axioms PQI.mulS_eq
#print axioms PQI.covers_mulS
#print axioms PQI.wfI_mulS

end Packed
end Kepler.Text.TaylorCert
