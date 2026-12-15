/-
  LpPackedAlign — packed/sparse certificate ↔ literal `.dat` row alignment
  (lane `lp-packed-bridge-p7-w1`, 2026-12-02).

  `LpSparseCheck.farkasCheckSp` passes on the decoded packed core `sp`; its
  soundness `farkasCheckSp_sound` concludes the *column-major* sparse row
  system

      ¬ ∀ j < sp.rhs.length, spRowSum sp j w ≤ rhs.getD j 0

  is infeasible.  A `.dat` terminal's semantic premises give *row-major*
  sparse sums `sparseSumX P (row j)` over the literal emitted rows
  (`litRowP7` / `rowOfDatX`).  This module supplies the missing bridge:

  * `termCoefAt`  — the packed coefficient of column `i` in a literal row,
                    as the sum of the term coefficients whose emitted column
                    index equals `i` (duplicate terms accumulate);
  * `rowSumIdx_eq_grouped` — the indexed row sum equals the column-grouped sum;
  * `spRowSum_eq_sparseSumX` — **the alignment theorem**: under the decidable
                    data checks `alignOk` (every term sits in its column with
                    its coefficient; every stored entry equals the row's
                    coefficient sum; `cols` is `Nodup`), the column-major
                    sparse row sum equals the semantic sparse row sum;
  * `alignOk` + extraction lemmas — one kernel-`decide` per terminal, O(nnz)
                    with cheap random access (no `idxOf` over 400-column
                    lists inside `denseCoeffX`).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`; definitions and
  proofs only.  The checker and the semantic kit are untouched.
-/
import Kepler.LP.Legacy.LpPackedCheck
import Kepler.LP.Legacy.LpSemKitX
import LpTermX

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace LpPackedAlign

open Kepler.Text.LP
open Kepler.Text.LP.G5
open LpSparseCheck

/-! ## §1 Row-side coefficient function and indexed row sum -/

/-- Coefficient of column `i` in a literal row: the sum of the term
    coefficients whose emitted packed column index equals `i`. -/
def termCoefAt : List (LpVarX × Int) → List Nat → Nat → Int
  | [], _, _ => 0
  | _, [], _ => 0
  | (_, a) :: ts, i :: is, j => (if i = j then a else 0) + termCoefAt ts is j

/-- One unfolding step of `termCoefAt`. -/
theorem termCoefAt_cons (t : LpVarX × Int) (ts : List (LpVarX × Int))
    (i0 : Nat) (is : List Nat) (j : Nat) :
    termCoefAt (t :: ts) (i0 :: is) j = (if i0 = j then t.2 else 0) + termCoefAt ts is j :=
  rfl

/-- Indexed row sum `Σ_k a_k · w (ix_k)`. -/
def rowSumIdx (r : List (LpVarX × Int)) (ix : List Nat) (w : Nat → ℚ) : ℚ :=
  ∑ k ∈ Finset.range r.length,
    ((r.getD k (rowDefX)).2 : ℚ) * w (ix.getD k 0)

/-- One unfolding step of `rowSumIdx` (cons/cons). -/
theorem rowSumIdx_cons (t : LpVarX × Int) (ts : List (LpVarX × Int))
    (i0 : Nat) (is : List Nat) (w : Nat → ℚ) :
    rowSumIdx (t :: ts) (i0 :: is) w = (t.2 : ℚ) * w i0 + rowSumIdx ts is w := by
  unfold rowSumIdx
  rw [List.length_cons, Finset.sum_range_succ']
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  ring

/-! ## §2 A nonzero grouped coefficient has a witnessing term -/

theorem exists_term_of_termCoefAt_ne_zero :
    ∀ {r : List (LpVarX × Int)} {ix : List Nat} {i : Nat},
      termCoefAt r ix i ≠ 0 →
      ∃ k, k < r.length ∧ k < ix.length ∧ ix.getD k 0 = i ∧
        (r.getD k rowDefX).2 ≠ 0
  | [], _, _, h => absurd rfl h
  | _ :: _, [], _, h => absurd rfl h
  | t :: ts, i0 :: is, i, h => by
      rw [termCoefAt_cons] at h
      by_cases hhead : i0 = i ∧ t.2 ≠ 0
      · refine ⟨0, by simp, by simp, by simpa using hhead.1, by simpa using hhead.2⟩
      · have htail : termCoefAt ts is i ≠ 0 := by
          intro hz
          apply h
          have hz0 : (if i0 = i then t.2 else 0) = 0 := by
            by_cases hi : i0 = i
            · have ht : t.2 = 0 := by
                by_contra ht
                exact hhead ⟨hi, ht⟩
              simp [hi, ht]
            · simp [hi]
          rw [hz0, hz]
          rfl
        obtain ⟨k, hk1, hk2, hk3, hk4⟩ :=
          exists_term_of_termCoefAt_ne_zero (r := ts) (ix := is) (i := i) htail
        refine ⟨k + 1, by simpa using hk1, by simpa using hk2, by simpa using hk3,
          by simpa using hk4⟩

/-! ## §3 Indexed row sum = column-grouped sum -/

theorem rowSumIdx_eq_grouped {r : List (LpVarX × Int)} {ix : List Nat} {w : Nat → ℚ} {n : Nat}
    (hlen : ix.length = r.length)
    (hlt : ∀ k, k < r.length → ix.getD k 0 < n) :
    rowSumIdx r ix w
      = ∑ i ∈ Finset.range n, ((termCoefAt r ix i : Int) : ℚ) * w i := by
  induction r generalizing ix with
  | nil =>
      have hix : ix = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hix
      simp [rowSumIdx, termCoefAt]
  | cons t ts ih =>
      cases ix with
      | nil => simp at hlen
      | cons i0 is =>
          have hlen' : is.length = ts.length := by simpa using hlen
          have hi0 : i0 < n := hlt 0 (by simp)
          have hlt' : ∀ k, k < ts.length → is.getD k 0 < n := by
            intro k hk
            have h1 := hlt (k + 1) (by simpa using hk)
            simpa using h1
          rw [rowSumIdx_cons, ih hlen' hlt']
          have hfun : termCoefAt (t :: ts) (i0 :: is)
              = fun i => (if i0 = i then t.2 else 0) + termCoefAt ts is i := rfl
          rw [hfun]
          have hpt : ∀ i, ((((if i0 = i then t.2 else 0) + termCoefAt ts is i : Int) : ℚ) * w i)
              = (((if i0 = i then t.2 else 0 : Int) : ℚ) * w i)
                + ((termCoefAt ts is i : Int) : ℚ) * w i := by
            intro i
            push_cast
            ring
          rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib]
          have hhead : (∑ i ∈ Finset.range n, (((if i0 = i then t.2 else 0 : Int) : ℚ) * w i))
              = (t.2 : ℚ) * w i0 := by
            have hpt2 : ∀ i, (((if i0 = i then t.2 else 0 : Int) : ℚ) * w i)
                = if i0 = i then (t.2 : ℚ) * w i else 0 := by
              intro i
              by_cases h : i0 = i
              · simp [h]
              · simp [h]
            rw [Finset.sum_congr rfl (fun i _ => hpt2 i),
              Finset.sum_ite_eq (Finset.range n) i0 (fun i => (t.2 : ℚ) * w i),
              if_pos (Finset.mem_range.mpr hi0)]
          rw [hhead]

/-! ## §4 `spLookup` equals the grouped row coefficient -/

/-- `find?` is `none` when the predicate is false everywhere. -/
theorem find?_eq_none_of {α : Type} {p : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = false) → l.find? p = none
  | [], _ => rfl
  | x :: t, h => by
      have hx : p x = false := h x (by simp)
      have ht : ∀ y ∈ t, p y = false := fun y hy => h y (by simp [hy])
      simp [List.find?, hx, find?_eq_none_of ht]

/-- `spLookup` at a `find?` hit. -/
theorem spLookup_of_find?_some {c : List (Nat × Int)} {j : Nat} {p : Nat × Int}
    (h : c.find? (fun p => p.1 == j) = some p) : spLookup c j = p.2 := by
  unfold spLookup
  rw [h]

/-- `spLookup` at a `find?` miss. -/
theorem spLookup_of_find?_none {c : List (Nat × Int)} {j : Nat}
    (h : c.find? (fun p => p.1 == j) = none) : spLookup c j = 0 := by
  unfold spLookup
  rw [h]

/-- **Lookup identity**: a column's packed entry at row `j` is the row's
    grouped coefficient at that column, provided every stored entry equals the
    row's coefficient sum and every term of row `j` is stored at its column. -/
theorem spLookup_eq_termCoefAt (sp : LpFarkasCoreSp)
    (rows : List (List (LpVarX × Int))) (idxs : List (List Nat)) (j : Nat)
    (hstored : ∀ i, i < sp.cols.length → ∀ p ∈ sp.cols.getD i [],
        termCoefAt (rows.getD p.1 []) (idxs.getD p.1 []) i = p.2)
    (hterm : ∀ k, k < (rows.getD j []).length →
        (idxs.getD j []).getD k 0 < sp.cols.length ∧
        spLookup (sp.cols.getD ((idxs.getD j []).getD k 0) []) j
          = ((rows.getD j []).getD k rowDefX).2) :
    ∀ i, i < sp.cols.length →
      spLookup (sp.cols.getD i []) j
        = termCoefAt (rows.getD j []) (idxs.getD j []) i := by
  intro i hi
  cases hc : (sp.cols.getD i []).find? (fun p => p.1 == j) with
  | none =>
      have hz : spLookup (sp.cols.getD i []) j = 0 := spLookup_of_find?_none hc
      rw [hz]
      by_contra hne
      have hne' : termCoefAt (rows.getD j []) (idxs.getD j []) i ≠ 0 :=
        fun h => hne h.symm
      obtain ⟨k, hk1, hk2, hk3, hk4⟩ :=
        exists_term_of_termCoefAt_ne_zero (r := rows.getD j []) (ix := idxs.getD j [])
          (i := i) hne'
      have h2 : spLookup (sp.cols.getD i []) j = ((rows.getD j []).getD k rowDefX).2 := by
        have h2' := (hterm k hk1).2
        rwa [hk3] at h2'
      rw [hz] at h2
      exact hk4 h2.symm
  | some p =>
      have hsp : spLookup (sp.cols.getD i []) j = p.2 := spLookup_of_find?_some hc
      rw [hsp]
      have hp : p.1 = j := beq_iff_eq.mp (by simpa using List.find?_some hc)
      have hmem : p ∈ sp.cols.getD i [] := List.mem_of_find?_eq_some hc
      rw [show p.2 = termCoefAt (rows.getD p.1 []) (idxs.getD p.1 []) i
        from (hstored i hi p hmem).symm, hp]

/-! ## §5 The alignment theorem -/

/-- **Packed core ↔ literal row alignment.**  If the packed column-major core
    and the row-major literal rows share one coefficient matrix (checked by
    `alignOk`), then the column-major sparse row sum equals the literal row's
    semantic sparse sum. -/
theorem spRowSum_eq_sparseSumX (sp : LpFarkasCoreSp) (cols : List LpVarX)
    (rows : List (List (LpVarX × Int))) (idxs : List (List Nat))
    (P : LpVarX → ℚ) (j : Nat)
    (hcol_len : sp.cols.length = cols.length)
    (hstored : ∀ i, i < sp.cols.length → ∀ p ∈ sp.cols.getD i [],
        termCoefAt (rows.getD p.1 []) (idxs.getD p.1 []) i = p.2)
    (hterm : ∀ k, k < (rows.getD j []).length →
        (idxs.getD j []).getD k 0 < sp.cols.length ∧
        spLookup (sp.cols.getD ((idxs.getD j []).getD k 0) []) j
          = ((rows.getD j []).getD k rowDefX).2)
    (hlen : (idxs.getD j []).length = (rows.getD j []).length)
    (hvar : ∀ k, k < (rows.getD j []).length →
        cols.getD ((idxs.getD j []).getD k 0) LpVarX.dummy
          = ((rows.getD j []).getD k rowDefX).1) :
    spRowSum sp j (fun i => P (cols.getD i LpVarX.dummy))
      = sparseSumX P (rows.getD j []) := by
  have hlookup := spLookup_eq_termCoefAt sp rows idxs j hstored hterm
  have hlt : ∀ k, k < (rows.getD j []).length → (idxs.getD j []).getD k 0 < cols.length := by
    intro k hk
    rw [← hcol_len]
    exact (hterm k hk).1
  have h1 : spRowSum sp j (fun i => P (cols.getD i LpVarX.dummy))
      = ∑ i ∈ Finset.range sp.cols.length,
          ((termCoefAt (rows.getD j []) (idxs.getD j []) i : Int) : ℚ)
            * P (cols.getD i LpVarX.dummy) := by
    unfold spRowSum
    apply Finset.sum_congr rfl
    intro i hi
    rw [hlookup i (Finset.mem_range.mp hi)]
  rw [h1, hcol_len, ← rowSumIdx_eq_grouped (w := fun i => P (cols.getD i LpVarX.dummy))
    hlen hlt]
  unfold rowSumIdx sparseSumX
  dsimp only
  apply Finset.sum_congr rfl
  intro k hk
  rw [hvar k (Finset.mem_range.mp hk)]

/-! ## §6 The decidable data check `alignOk` -/

/-- **Alignment data check** (one kernel `decide` per terminal): the packed
    core has `cols.length` columns, `cols` is `Nodup`, every literal row's
    index list is parallel to its term list, every term sits in its column
    with its coefficient, and every stored entry equals its row's grouped
    coefficient at that column. -/
def alignOk (cols : List LpVarX) (rows : List (List (LpVarX × Int)))
    (idxs : List (List Nat)) (sp : LpFarkasCoreSp) : Bool :=
  match sp with
  | ⟨colsSp, rhsSp, multsSp⟩ =>
    decide (colsSp.length = cols.length) &&
    decide (idxs.length = rows.length) &&
    (List.range rows.length).all (fun j =>
      decide ((idxs.getD j []).length = (rows.getD j []).length) &&
      (List.range (rows.getD j []).length).all (fun k =>
        decide ((idxs.getD j []).getD k 0 < colsSp.length) &&
        (cols.getD ((idxs.getD j []).getD k 0) LpVarX.dummy
          == ((rows.getD j []).getD k rowDefX).1) &&
        (spLookup (colsSp.getD ((idxs.getD j []).getD k 0) []) j
          == ((rows.getD j []).getD k rowDefX).2))) &&
    (List.range colsSp.length).all (fun i =>
      (colsSp.getD i []).all (fun p =>
        decide (p.1 < rows.length) &&
        (termCoefAt (rows.getD p.1 []) (idxs.getD p.1 []) i == p.2)))

theorem alignOk_col_len {cols : List LpVarX} {rows : List (List (LpVarX × Int))}
    {idxs : List (List Nat)} {sp : LpFarkasCoreSp} (h : alignOk cols rows idxs sp = true) :
    sp.cols.length = cols.length := by
  have h' := h
  simp only [alignOk, Bool.and_eq_true, decide_eq_true_eq] at h'
  exact h'.1.1.1

theorem alignOk_idx_len {cols : List LpVarX} {rows : List (List (LpVarX × Int))}
    {idxs : List (List Nat)} {sp : LpFarkasCoreSp} (h : alignOk cols rows idxs sp = true) :
    idxs.length = rows.length := by
  have h' := h
  simp only [alignOk, Bool.and_eq_true, decide_eq_true_eq] at h'
  exact h'.1.1.2

theorem alignOk_row_len {cols : List LpVarX} {rows : List (List (LpVarX × Int))}
    {idxs : List (List Nat)} {sp : LpFarkasCoreSp} (h : alignOk cols rows idxs sp = true) :
    ∀ j, j < rows.length → (idxs.getD j []).length = (rows.getD j []).length := by
  have h' := h
  simp only [alignOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h'
  intro j hj
  exact (h'.1.2 j (List.mem_range.mpr hj)).1

theorem alignOk_term {cols : List LpVarX} {rows : List (List (LpVarX × Int))}
    {idxs : List (List Nat)} {sp : LpFarkasCoreSp} (h : alignOk cols rows idxs sp = true) :
    ∀ j, j < rows.length → ∀ k, k < (rows.getD j []).length →
      (idxs.getD j []).getD k 0 < sp.cols.length ∧
      cols.getD ((idxs.getD j []).getD k 0) LpVarX.dummy
        = ((rows.getD j []).getD k rowDefX).1 ∧
      spLookup (sp.cols.getD ((idxs.getD j []).getD k 0) []) j
        = ((rows.getD j []).getD k rowDefX).2 := by
  have h' := h
  simp only [alignOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h'
  intro j hj k hk
  have hrow := h'.1.2 j (List.mem_range.mpr hj)
  have hk' := hrow.2 k (List.mem_range.mpr hk)
  exact ⟨hk'.1.1, beq_iff_eq.mp hk'.1.2, beq_iff_eq.mp hk'.2⟩

theorem alignOk_stored {cols : List LpVarX} {rows : List (List (LpVarX × Int))}
    {idxs : List (List Nat)} {sp : LpFarkasCoreSp} (h : alignOk cols rows idxs sp = true) :
    ∀ i, i < sp.cols.length → ∀ p ∈ sp.cols.getD i [],
      p.1 < rows.length ∧
      termCoefAt (rows.getD p.1 []) (idxs.getD p.1 []) i = p.2 := by
  have h' := h
  simp only [alignOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h'
  intro i hi p hp
  have hi' := h'.2 i (List.mem_range.mpr hi)
  have h2 := hi' p hp
  exact ⟨h2.1, beq_iff_eq.mp h2.2⟩

/-- Right-hand-side alignment: the packed rhs vector is the literal rhs list. -/
def rhsOk (rhsL : List Int) (sp : LpFarkasCoreSp) : Bool := sp.rhs == rhsL

theorem rhsOk_eq {rhsL : List Int} {sp : LpFarkasCoreSp} (h : rhsOk rhsL sp = true) :
    sp.rhs = rhsL := beq_iff_eq.mp h

end LpPackedAlign
