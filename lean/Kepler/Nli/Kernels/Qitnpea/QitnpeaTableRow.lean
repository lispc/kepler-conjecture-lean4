/-
Kepler.Nli.Kernels.Qitnpea.QitnpeaTableRow — QITNPEA corner table, part 3/4:
one corner row, `rowComp_sound`.

Part 3 of the probe sample (`T3_row.lean`): the fourteen `dihY` slots of a row,
the four-`solY` and six-`lmfun·dihY` sums, `rowComp` (lower dyadic end plus the
twenty-fact guard bundle) and `rowComp_sound` — the *row-level* soundness that
the generic `Kepler.Nli.RowCert.sound` field needs.  This is the part that is
**not** generic: it is QITNPEA's own `gamma4fgcy` development.

Provenance: verbatim body of `T3_row.lean`, lane `nli-corner-table-w1`;
namespace `QITNPEATable` and every statement byte-identical.

No `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.Kernels.Qitnpea.QitnpeaTablePoly

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000000

namespace QITNPEATable

open Kepler.Interval
open Kepler.Text

/-! ## 9. The whole row: `gamma4fgcy` lower bound + the guard bundle -/

/-- Taylor order of the sample. -/
def TN : ℕ := 40

/-- Working granularity of the sample (`2^-140`). -/
def OUT : ℤ := -140

/-- The fourteen `dihY` slots of one row (indices 0 … 13), in the exact order
in which `vol4f` uses them: slots 0–11 are the four `solY` triples, slots 0–2
and 12–13 plus slot 5 are the six `lmfun`-weighted terms. -/
def rowDih (r : List ℤ) (i : ℕ) (N : ℕ) (OUT : ℤ) : DInterval × Bool :=
  match i with
  | 0 => dihYAt (rowItv r 0) (rowItv r 1) (rowItv r 2) (rowItv r 3) (rowItv r 4) (rowItv r 5) N OUT
  | 1 => dihYAt (rowItv r 1) (rowItv r 2) (rowItv r 0) (rowItv r 4) (rowItv r 5) (rowItv r 3) N OUT
  | 2 => dihYAt (rowItv r 2) (rowItv r 0) (rowItv r 1) (rowItv r 5) (rowItv r 3) (rowItv r 4) N OUT
  | 3 => dihYAt (rowItv r 0) (rowItv r 4) (rowItv r 5) (rowItv r 3) (rowItv r 1) (rowItv r 2) N OUT
  | 4 => dihYAt (rowItv r 4) (rowItv r 5) (rowItv r 0) (rowItv r 1) (rowItv r 2) (rowItv r 3) N OUT
  | 5 => dihYAt (rowItv r 5) (rowItv r 0) (rowItv r 4) (rowItv r 2) (rowItv r 3) (rowItv r 1) N OUT
  | 6 => dihYAt (rowItv r 3) (rowItv r 4) (rowItv r 2) (rowItv r 0) (rowItv r 1) (rowItv r 5) N OUT
  | 7 => dihYAt (rowItv r 4) (rowItv r 2) (rowItv r 3) (rowItv r 1) (rowItv r 5) (rowItv r 0) N OUT
  | 8 => dihYAt (rowItv r 2) (rowItv r 3) (rowItv r 4) (rowItv r 5) (rowItv r 0) (rowItv r 1) N OUT
  | 9 => dihYAt (rowItv r 3) (rowItv r 1) (rowItv r 5) (rowItv r 0) (rowItv r 4) (rowItv r 2) N OUT
  | 10 => dihYAt (rowItv r 1) (rowItv r 5) (rowItv r 3) (rowItv r 4) (rowItv r 2) (rowItv r 0) N OUT
  | 11 => dihYAt (rowItv r 5) (rowItv r 3) (rowItv r 1) (rowItv r 2) (rowItv r 0) (rowItv r 4) N OUT
  | 12 => dihYAt (rowItv r 3) (rowItv r 2) (rowItv r 4) (rowItv r 0) (rowItv r 5) (rowItv r 1) N OUT
  | 13 => dihYAt (rowItv r 4) (rowItv r 0) (rowItv r 5) (rowItv r 1) (rowItv r 3) (rowItv r 2) N OUT
  | _ => (ZERO_I, false)

/-- The `lmfun` slot of one row. -/
def rowL (r : List ℤ) (i : ℕ) : DInterval :=
  match i with
  | 0 => lmfunAt (rowItv r 0)
  | 1 => lmfunAt (rowItv r 1)
  | 2 => lmfunAt (rowItv r 2)
  | 3 => lmfunAt (rowItv r 3)
  | 4 => lmfunAt (rowItv r 4)
  | 5 => lmfunAt (rowItv r 5)
  | _ => ZERO_I

/-- The four-`solY` sum interval of a row. -/
def rowS (r : List ℤ) (N : ℕ) (OUT : ℤ) : DInterval :=
  solSumI (rowDih r 0 N OUT).1 (rowDih r 1 N OUT).1 (rowDih r 2 N OUT).1
    (rowDih r 3 N OUT).1 (rowDih r 4 N OUT).1 (rowDih r 5 N OUT).1
    (rowDih r 6 N OUT).1 (rowDih r 7 N OUT).1 (rowDih r 8 N OUT).1
    (rowDih r 9 N OUT).1 (rowDih r 10 N OUT).1 (rowDih r 11 N OUT).1

/-- The six `lmfun · dihY` sum interval of a row. -/
def rowD (r : List ℤ) (N : ℕ) (OUT : ℤ) : DInterval :=
  dSumI (rowL r 0) (rowL r 1) (rowL r 2) (rowL r 3) (rowL r 4) (rowL r 5)
    (rowDih r 0 N OUT).1 (rowDih r 1 N OUT).1 (rowDih r 2 N OUT).1
    (rowDih r 12 N OUT).1 (rowDih r 13 N OUT).1 (rowDih r 5 N OUT).1

/-- `gamma4fgcy`'s lower bound at one row, plus the row's guard bundle (the
`Bool` is right-nested so that `Bool.and_eq_true` + `obtain` extracts the
twenty individual facts). -/
def rowComp (r : List ℤ) (N : ℕ) (OUT : ℤ) : Dy × Bool :=
  (Kepler.Interval.Dyadic.dsub (Kepler.Interval.Dyadic.add (volYLo r OUT).1 (Kepler.Interval.Dyadic.mul (abI OUT).1.2.lo (rowD r N OUT).lo))
      (Kepler.Interval.Dyadic.mul (abI OUT).1.1.hi (rowS r N OUT).hi),
   (rowDih r 0 N OUT).2 && ((rowDih r 1 N OUT).2 && ((rowDih r 2 N OUT).2 && ((rowDih r 3 N
   OUT).2 && ((rowDih r 4 N OUT).2 && ((rowDih r 5 N OUT).2 && ((rowDih r 6 N OUT).2 &&
   ((rowDih r 7 N OUT).2 && ((rowDih r 8 N OUT).2 && ((rowDih r 9 N OUT).2 && ((rowDih r 10
   N OUT).2 && ((rowDih r 11 N OUT).2 && ((rowDih r 12 N OUT).2 && ((rowDih r 13 N OUT).2 &&
   ((volYLo r OUT).2 && ((abI OUT).2 && (Kepler.Interval.Dyadic.isNN (rowS r N OUT).hi && (Kepler.Interval.Dyadic.isNN (rowD
   r N OUT).lo && (Kepler.Interval.Dyadic.isNN (abI OUT).1.1.hi && (Kepler.Interval.Dyadic.isNN (abI
   OUT).1.2.lo))))))))))))))))))))

/-- **`cornerLB_le`**, proven once for an arbitrary row: whenever the row's
guard bundle passes, the computed dyadic lower end is a lower bound of
`gamma4fgcy` at that row's corner. -/
theorem rowComp_sound (r : List ℤ) (hbpi : PiBracket) (hm1 : Mm1Bracket)
    (hm2 : Mm2Bracket) (hg : (rowComp r TN OUT).2 = true) :
    (rowComp r TN OUT).1.toReal ≤ rowG4 r := by
  have hJ1 := rowItv_mem r 0
  have hJ2 := rowItv_mem r 1
  have hJ3 := rowItv_mem r 2
  have hJ4 := rowItv_mem r 3
  have hJ5 := rowItv_mem r 4
  have hJ6 := rowItv_mem r 5
  unfold rowComp at hg ⊢
  simp only [Bool.and_eq_true] at hg
  obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10,
    hg11, hg12, hg13, hg14, hgv, hgab, hgS, hgD, hgA, hgB⟩ := hg
  have q1 : (rowDih r 0 TN OUT).1.mem (dihY (rowPt r 0) (rowPt r 1) (rowPt r 2)
      (rowPt r 3) (rowPt r 4) (rowPt r 5)) :=
    dihYAt_sound hJ1 hJ2 hJ3 hJ4 hJ5 hJ6 hbpi hg1
  have q2 : (rowDih r 1 TN OUT).1.mem (dihY (rowPt r 1) (rowPt r 2) (rowPt r 0)
      (rowPt r 4) (rowPt r 5) (rowPt r 3)) :=
    dihYAt_sound hJ2 hJ3 hJ1 hJ5 hJ6 hJ4 hbpi hg2
  have q3 : (rowDih r 2 TN OUT).1.mem (dihY (rowPt r 2) (rowPt r 0) (rowPt r 1)
      (rowPt r 5) (rowPt r 3) (rowPt r 4)) :=
    dihYAt_sound hJ3 hJ1 hJ2 hJ6 hJ4 hJ5 hbpi hg3
  have q4 : (rowDih r 3 TN OUT).1.mem (dihY (rowPt r 0) (rowPt r 4) (rowPt r 5)
      (rowPt r 3) (rowPt r 1) (rowPt r 2)) :=
    dihYAt_sound hJ1 hJ5 hJ6 hJ4 hJ2 hJ3 hbpi hg4
  have q5 : (rowDih r 4 TN OUT).1.mem (dihY (rowPt r 4) (rowPt r 5) (rowPt r 0)
      (rowPt r 1) (rowPt r 2) (rowPt r 3)) :=
    dihYAt_sound hJ5 hJ6 hJ1 hJ2 hJ3 hJ4 hbpi hg5
  have q6 : (rowDih r 5 TN OUT).1.mem (dihY (rowPt r 5) (rowPt r 0) (rowPt r 4)
      (rowPt r 2) (rowPt r 3) (rowPt r 1)) :=
    dihYAt_sound hJ6 hJ1 hJ5 hJ3 hJ4 hJ2 hbpi hg6
  have q7 : (rowDih r 6 TN OUT).1.mem (dihY (rowPt r 3) (rowPt r 4) (rowPt r 2)
      (rowPt r 0) (rowPt r 1) (rowPt r 5)) :=
    dihYAt_sound hJ4 hJ5 hJ3 hJ1 hJ2 hJ6 hbpi hg7
  have q8 : (rowDih r 7 TN OUT).1.mem (dihY (rowPt r 4) (rowPt r 2) (rowPt r 3)
      (rowPt r 1) (rowPt r 5) (rowPt r 0)) :=
    dihYAt_sound hJ5 hJ3 hJ4 hJ2 hJ6 hJ1 hbpi hg8
  have q9 : (rowDih r 8 TN OUT).1.mem (dihY (rowPt r 2) (rowPt r 3) (rowPt r 4)
      (rowPt r 5) (rowPt r 0) (rowPt r 1)) :=
    dihYAt_sound hJ3 hJ4 hJ5 hJ6 hJ1 hJ2 hbpi hg9
  have q10 : (rowDih r 9 TN OUT).1.mem (dihY (rowPt r 3) (rowPt r 1) (rowPt r 5)
      (rowPt r 0) (rowPt r 4) (rowPt r 2)) :=
    dihYAt_sound hJ4 hJ2 hJ6 hJ1 hJ5 hJ3 hbpi hg10
  have q11 : (rowDih r 10 TN OUT).1.mem (dihY (rowPt r 1) (rowPt r 5) (rowPt r 3)
      (rowPt r 4) (rowPt r 2) (rowPt r 0)) :=
    dihYAt_sound hJ2 hJ6 hJ4 hJ5 hJ3 hJ1 hbpi hg11
  have q12 : (rowDih r 11 TN OUT).1.mem (dihY (rowPt r 5) (rowPt r 3) (rowPt r 1)
      (rowPt r 2) (rowPt r 0) (rowPt r 4)) :=
    dihYAt_sound hJ6 hJ4 hJ2 hJ3 hJ1 hJ5 hbpi hg12
  have q13 : (rowDih r 12 TN OUT).1.mem (dihY (rowPt r 3) (rowPt r 2) (rowPt r 4)
      (rowPt r 0) (rowPt r 5) (rowPt r 1)) :=
    dihYAt_sound hJ4 hJ3 hJ5 hJ1 hJ6 hJ2 hbpi hg13
  have q14 : (rowDih r 13 TN OUT).1.mem (dihY (rowPt r 4) (rowPt r 0) (rowPt r 5)
      (rowPt r 1) (rowPt r 3) (rowPt r 2)) :=
    dihYAt_sound hJ5 hJ1 hJ6 hJ2 hJ4 hJ3 hbpi hg14
  have hS : (rowS r TN OUT).mem
      (solY (rowPt r 0) (rowPt r 1) (rowPt r 2) (rowPt r 3) (rowPt r 4) (rowPt r 5) +
       solY (rowPt r 0) (rowPt r 4) (rowPt r 5) (rowPt r 3) (rowPt r 1) (rowPt r 2) +
       solY (rowPt r 3) (rowPt r 4) (rowPt r 2) (rowPt r 0) (rowPt r 1) (rowPt r 5) +
       solY (rowPt r 3) (rowPt r 1) (rowPt r 5) (rowPt r 0) (rowPt r 4) (rowPt r 2)) :=
    solSumI_mem hbpi q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12
  have hD : (rowD r TN OUT).mem
      (lmfun (rowPt r 0 / 2) * dihY (rowPt r 0) (rowPt r 1) (rowPt r 2) (rowPt r 3)
        (rowPt r 4) (rowPt r 5) +
       lmfun (rowPt r 1 / 2) * dihY (rowPt r 1) (rowPt r 2) (rowPt r 0) (rowPt r 4)
        (rowPt r 5) (rowPt r 3) +
       lmfun (rowPt r 2 / 2) * dihY (rowPt r 2) (rowPt r 0) (rowPt r 1) (rowPt r 5)
        (rowPt r 3) (rowPt r 4) +
       lmfun (rowPt r 3 / 2) * dihY (rowPt r 3) (rowPt r 2) (rowPt r 4) (rowPt r 0)
        (rowPt r 5) (rowPt r 1) +
       lmfun (rowPt r 4 / 2) * dihY (rowPt r 4) (rowPt r 0) (rowPt r 5) (rowPt r 1)
        (rowPt r 3) (rowPt r 2) +
       lmfun (rowPt r 5 / 2) * dihY (rowPt r 5) (rowPt r 0) (rowPt r 4) (rowPt r 2)
        (rowPt r 3) (rowPt r 1)) :=
    dSumI_mem (lmfunAt_mem hJ1) (lmfunAt_mem hJ2) (lmfunAt_mem hJ3)
      (lmfunAt_mem hJ4) (lmfunAt_mem hJ5) (lmfunAt_mem hJ6)
      q1 q2 q3 q13 q14 q6
  have hV := volYLo_le r hgv
  have hA := abI_fst_le hbpi hm1 hgab
  have hB := abI_snd_le hbpi hm2 hgab
  have hS0 : (0:ℝ) ≤ (rowS r TN OUT).hi.toReal := (Kepler.Interval.Dyadic.isNN_iff _).mp hgS
  have hD0 : (0:ℝ) ≤ (rowD r TN OUT).lo.toReal := (Kepler.Interval.Dyadic.isNN_iff _).mp hgD
  have hAh0 : (0:ℝ) ≤ (abI OUT).1.1.hi.toReal := (Kepler.Interval.Dyadic.isNN_iff _).mp hgA
  have hBl0 : (0:ℝ) ≤ (abI OUT).1.2.lo.toReal := (Kepler.Interval.Dyadic.isNN_iff _).mp hgB
  have hApi : (0:ℝ) < 2 * mm1 / Real.pi := by
    have h1 : (0:ℝ) < mm1 := by linarith [hm1.1]
    exact div_pos (by linarith) Real.pi_pos
  have hBpi : (0:ℝ) < 8 * mm2 / Real.pi := by
    have h1 : (0:ℝ) < mm2 := by linarith [hm2.1]
    exact div_pos (by linarith) Real.pi_pos
  have hstep1 : (2 * mm1 / Real.pi) *
      (solY (rowPt r 0) (rowPt r 1) (rowPt r 2) (rowPt r 3) (rowPt r 4) (rowPt r 5) +
       solY (rowPt r 0) (rowPt r 4) (rowPt r 5) (rowPt r 3) (rowPt r 1) (rowPt r 2) +
       solY (rowPt r 3) (rowPt r 4) (rowPt r 2) (rowPt r 0) (rowPt r 1) (rowPt r 5) +
       solY (rowPt r 3) (rowPt r 1) (rowPt r 5) (rowPt r 0) (rowPt r 4) (rowPt r 2))
      ≤ (abI OUT).1.1.hi.toReal * (rowS r TN OUT).hi.toReal := by
    exact (mul_le_mul_of_nonneg_left hS.2 (le_of_lt hApi)).trans
      (mul_le_mul_of_nonneg_right hA hS0)
  have hstep2 : (abI OUT).1.2.lo.toReal * (rowD r TN OUT).lo.toReal
      ≤ (8 * mm2 / Real.pi) *
      (lmfun (rowPt r 0 / 2) * dihY (rowPt r 0) (rowPt r 1) (rowPt r 2) (rowPt r 3)
        (rowPt r 4) (rowPt r 5) +
       lmfun (rowPt r 1 / 2) * dihY (rowPt r 1) (rowPt r 2) (rowPt r 0) (rowPt r 4)
        (rowPt r 5) (rowPt r 3) +
       lmfun (rowPt r 2 / 2) * dihY (rowPt r 2) (rowPt r 0) (rowPt r 1) (rowPt r 5)
        (rowPt r 3) (rowPt r 4) +
       lmfun (rowPt r 3 / 2) * dihY (rowPt r 3) (rowPt r 2) (rowPt r 4) (rowPt r 0)
        (rowPt r 5) (rowPt r 1) +
       lmfun (rowPt r 4 / 2) * dihY (rowPt r 4) (rowPt r 0) (rowPt r 5) (rowPt r 1)
        (rowPt r 3) (rowPt r 2) +
       lmfun (rowPt r 5 / 2) * dihY (rowPt r 5) (rowPt r 0) (rowPt r 4) (rowPt r 2)
        (rowPt r 3) (rowPt r 1)) := by
    exact (mul_le_mul_of_nonneg_right hB hD0).trans
      (mul_le_mul_of_nonneg_left hD.1 (le_of_lt hBpi))
  have hLBval : (Kepler.Interval.Dyadic.dsub (Kepler.Interval.Dyadic.add (volYLo r OUT).1
      (Kepler.Interval.Dyadic.mul (abI OUT).1.2.lo (rowD r TN OUT).lo))
      (Kepler.Interval.Dyadic.mul (abI OUT).1.1.hi (rowS r TN OUT).hi)).toReal
      = (volYLo r OUT).1.toReal
        + (abI OUT).1.2.lo.toReal * (rowD r TN OUT).lo.toReal
        - (abI OUT).1.1.hi.toReal * (rowS r TN OUT).hi.toReal := by
    rw [Dyadic.toReal_dsub, Dyadic.toReal_add, Dyadic.toReal_mul, Dyadic.toReal_mul]
  rw [hLBval]
  unfold rowG4 gamma4fgcy vol4f
  linarith [hV, hstep1, hstep2]

end QITNPEATable
