
/-
  LpRowMaj2 — chunked row-major check (constant-depth column access)
  (lane `lp-align-share-w1`, 2026-12-02).

  `LpRowMaj.alignRM` is a single-pass row-major check, but its per-term
  column lookups (terminal columns and the column accumulator) walk a flat
  417-element list; the kernel costs ~70 us per list-cons step, so
  O(nnz x ncols) cons steps still dominates.

  This module keeps the same *mathematical* check but stores both the
  terminal column list and the accumulator as a **list of chunks** (the
  terminal's data leaf carries the chunked columns as literal data).  Lookups
  and updates then walk `#chunks/2 + chunk/2` cons cells instead of
  `ncols/2`, and the flatten of the chunked accumulator is proved (once) to
  be the flat `colAcc` of `LpRowMaj`, so `alignRM2_sound` reuses the whole
  Farkas bridge.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import LpRowMaj

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Kepler.Text.LP.G5

open Kepler.Text.LP
open LpPackedAlign

/-! ## §1 `addAt` under append -/

theorem addAt_append_left (l l' : List Int) (p : Nat) (v : Int) (h : p < l.length) :
    addAt (l ++ l') p v = addAt l p v ++ l' := by
  induction l generalizing p with
  | nil => simp at h
  | cons x xs ih =>
      cases p with
      | zero => rfl
      | succ p =>
          have h' : p < xs.length := by simpa using h
          simp only [List.cons_append, addAt]
          rw [ih p h']

theorem addAt_append_right (l l' : List Int) (p : Nat) (v : Int) (h : l.length ≤ p) :
    addAt (l ++ l') p v = l ++ addAt l' (p - l.length) v := by
  induction l generalizing p with
  | nil => simp
  | cons x xs ih =>
      cases p with
      | zero => simp at h
      | succ p =>
          have h' : xs.length ≤ p := by simpa using h
          simp only [List.cons_append, addAt, List.length_cons]
          rw [ih p h']
          rw [Nat.add_sub_add_right]

theorem getD_append_right {α : Type} (l l' : List α) (p : Nat) (d : α) (h : l.length ≤ p) :
    (l ++ l').getD p d = l'.getD (p - l.length) d := by
  induction l generalizing p with
  | nil => simp
  | cons x xs ih =>
      cases p with
      | zero => simp at h
      | succ p =>
          have h' : xs.length ≤ p := by simpa using h
          simp only [List.cons_append, List.getD_cons_succ, List.length_cons]
          rw [ih p h']
          rw [Nat.add_sub_add_right]

/-- `rowSumIdx` only depends on the weights at the row's positions. -/
theorem rowSumIdx_congr (r : List (LpVarX × Int)) (ix : List Nat) {w w' : Nat → ℚ}
    (h : ∀ k, k < r.length → w (ix.getD k 0) = w' (ix.getD k 0)) :
    rowSumIdx r ix w = rowSumIdx r ix w' := by
  unfold rowSumIdx
  apply Finset.sum_congr rfl
  intro k hk
  rw [h k (Finset.mem_range.mp hk)]

/-! ## §2 Chunked column access -/

/-- Chunk-wise column lookup (chunks of width 20): walk the chunks, then
    inside one chunk.  The width is a literal, so no `List.length` is
    recomputed on the walk. -/
def chunkAt : List (List LpVarX) → Nat → LpVarX
  | [], _ => LpVarX.dummy
  | c :: cs, p =>
      if p < 20 then c.getD p LpVarX.dummy else chunkAt cs (p - 20)

/-- `chunkAt` is the flat `getD`, for chunks of uniform width 20. -/
theorem chunkAt_flatten (cs : List (List LpVarX)) (h20 : ∀ c ∈ cs, c.length = 20) (p : Nat) :
    chunkAt cs p = cs.flatten.getD p LpVarX.dummy := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih =>
      have hc : c.length = 20 := h20 c (by simp)
      have hcs : ∀ c' ∈ cs, c'.length = 20 := fun c' hc' => h20 c' (by simp [hc'])
      by_cases h : p < 20
      · rw [chunkAt, if_pos h, List.flatten_cons, List.getD_append _ _ _ _ (by rw [hc]; exact h)]
      · rw [chunkAt, if_neg h, ih hcs, List.flatten_cons,
          getD_append_right _ _ _ _ (by rw [hc]; exact Nat.le_of_not_lt h), hc]

/-- Chunk-wise accumulator update (width 20). -/
def chunkAddAt : List (List Int) → Nat → Int → List (List Int)
  | [], _, _ => []
  | c :: cs, p, v =>
      if p < 20 then addAt c p v :: cs
      else c :: chunkAddAt cs (p - 20) v

theorem flatten_chunkAddAt (cs : List (List Int)) (h20 : ∀ c ∈ cs, c.length = 20)
    (p : Nat) (v : Int) :
    (chunkAddAt cs p v).flatten = addAt cs.flatten p v := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih =>
      have hc : c.length = 20 := h20 c (by simp)
      have hcs : ∀ c' ∈ cs, c'.length = 20 := fun c' hc' => h20 c' (by simp [hc'])
      by_cases h : p < 20
      · rw [chunkAddAt, if_pos h, List.flatten_cons, List.flatten_cons,
          addAt_append_left _ _ _ _ (by rw [hc]; exact h)]
      · rw [chunkAddAt, if_neg h, List.flatten_cons, List.flatten_cons,
          ih hcs, addAt_append_right _ _ _ _ (by rw [hc]; exact Nat.le_of_not_lt h), hc]

/-! ## §3 Chunked accumulator over the terminal -/

theorem chunkAddAt_h20 (cs : List (List Int)) (h : ∀ c ∈ cs, c.length = 20) (p : Nat) (v : Int) :
    ∀ c ∈ chunkAddAt cs p v, c.length = 20 := by
  intro c hc
  induction cs generalizing p with
  | nil => simp [chunkAddAt] at hc
  | cons d ds ih =>
      have hd : d.length = 20 := h d (by simp)
      have hds : ∀ c' ∈ ds, c'.length = 20 := fun c' hc' => h c' (by simp [hc'])
      by_cases hp : p < 20
      · simp only [chunkAddAt, if_pos hp] at hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · rw [addAt_length]; exact hd
        · exact hds c hc'
      · simp only [chunkAddAt, if_neg hp] at hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hd
        · exact ih hds (p - 20) hc'

/-- Add one row's multiplied coefficients into the chunked accumulator. -/
def chunkAddRow (acc : List (List Int)) (m : Int) :
    List (LpVarX × Int) → List Nat → List (List Int)
  | [], _ => acc
  | _, [] => acc
  | (_, c) :: ts, p :: ps => chunkAddRow (chunkAddAt acc p (m * c)) m ts ps

theorem chunkAddRow_h20 (acc : List (List Int)) (h : ∀ c ∈ acc, c.length = 20)
    (m : Int) (r : List (LpVarX × Int)) (ix : List Nat) :
    ∀ c ∈ chunkAddRow acc m r ix, c.length = 20 := by
  induction r generalizing acc ix with
  | nil => exact h
  | cons t ts ih =>
      cases ix with
      | nil => exact h
      | cons p ps => exact ih (chunkAddAt acc p (m * t.2)) (chunkAddAt_h20 acc h p (m * t.2)) ps

theorem flatten_chunkAddRow (acc : List (List Int)) (h20 : ∀ c ∈ acc, c.length = 20)
    (m : Int) (r : List (LpVarX × Int)) (ix : List Nat) :
    (chunkAddRow acc m r ix).flatten = addRow acc.flatten m r ix := by
  induction r generalizing acc ix with
  | nil => rfl
  | cons t ts ih =>
      cases ix with
      | nil => rfl
      | cons p ps =>
          rw [chunkAddRow, ih _ (chunkAddAt_h20 acc h20 p (m * t.2)) ps, addRow, flatten_chunkAddAt _ h20]

/-- Chunked accumulator over the whole terminal. -/
def chunkColAcc (acc : List (List Int)) : List RMData → List (List Int)
  | [] => acc
  | d :: ds => chunkColAcc (chunkAddRow acc (d.mult : Int) d.row d.idx) ds

theorem chunkColAcc_h20 (acc : List (List Int)) (h : ∀ c ∈ acc, c.length = 20)
    (ds : List RMData) : ∀ c ∈ chunkColAcc acc ds, c.length = 20 := by
  induction ds generalizing acc with
  | nil => exact h
  | cons d ds ih => exact ih _ (chunkAddRow_h20 acc h (d.mult : Int) d.row d.idx)

theorem flatten_chunkColAcc (acc : List (List Int)) (h20 : ∀ c ∈ acc, c.length = 20)
    (ds : List RMData) :
    (chunkColAcc acc ds).flatten = colAcc acc.flatten ds := by
  induction ds generalizing acc with
  | nil => rfl
  | cons d ds ih =>
      rw [chunkColAcc, ih _ (chunkAddRow_h20 acc h20 (d.mult : Int) d.row d.idx),
        colAcc, flatten_chunkAddRow _ h20]

/-- The all-zero accumulator in the chunks' own shape (width 20). -/
def zeroChunks (cs : List (List LpVarX)) : List (List Int) :=
  cs.map (fun _ => List.replicate 20 0)

theorem zeroChunks_h20 (cs : List (List LpVarX)) : ∀ c ∈ zeroChunks cs, c.length = 20 := by
  intro c hc
  simp only [zeroChunks, List.mem_map] at hc
  obtain ⟨c0, _, rfl⟩ := hc
  simp

theorem flatten_zeroChunks (cs : List (List LpVarX)) :
    (zeroChunks cs).flatten = List.replicate (cs.length * 20) (0 : Int) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      have ih' : (List.map (fun _ => List.replicate 20 (0 : Int)) cs).flatten
          = List.replicate (cs.length * 20) 0 := by simpa [zeroChunks] using ih
      rw [zeroChunks, List.map_cons, List.flatten_cons, ih', List.length_cons]
      rw [show (cs.length + 1) * 20 = 20 + cs.length * 20 by ring, List.replicate_add]

/-- One row with chunked column lookups and the chunked accumulator. -/
def rowChunkAcc (colsChunks : List (List LpVarX)) (ncols : Nat) (acc : List (List Int)) (m : Int) :
    List (LpVarX × Int) → List Nat → Bool × List (List Int)
  | [], [] => (true, acc)
  | (v, c) :: ts, p :: ps =>
      let r := rowChunkAcc colsChunks ncols (chunkAddAt acc p (m * c)) m ts ps
      (decide (p < ncols) && (chunkAt colsChunks p == v) && r.1, r.2)
  | _, _ => (false, acc)

theorem rowChunkAcc_var (colsChunks : List (List LpVarX)) (ncols : Nat) :
    ∀ (m : Int) (acc : List (List Int)) (row : List (LpVarX × Int)) (idx : List Nat),
      (rowChunkAcc colsChunks ncols acc m row idx).1 = true →
      idx.length = row.length ∧ ∀ k, k < row.length →
        idx.getD k 0 < ncols ∧
        chunkAt colsChunks (idx.getD k 0) = (row.getD k rowDefX).1 := by
  intro m acc row
  induction row generalizing acc with
  | nil =>
      intro idx h
      cases idx with
      | nil => exact ⟨rfl, fun k hk => absurd hk (by simp)⟩
      | cons p ps => simp [rowChunkAcc] at h
  | cons t ts ih =>
      intro idx h
      cases idx with
      | nil => simp [rowChunkAcc] at h
      | cons p ps =>
          simp only [rowChunkAcc, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨hp, hv⟩, htail⟩ := h
          obtain ⟨hlen, hspec⟩ := ih _ ps htail
          refine ⟨by simp [hlen], fun k hk => ?_⟩
          cases k with
          | zero => simpa using ⟨hp, beq_iff_eq.mp hv⟩
          | succ k =>
              have hk' : k < ts.length := by simpa using hk
              simpa using hspec k hk'

theorem rowChunkAcc_acc (colsChunks : List (List LpVarX)) (ncols : Nat) (m : Int) :
    ∀ (acc : List (List Int)) (row : List (LpVarX × Int)) (idx : List Nat),
      (rowChunkAcc colsChunks ncols acc m row idx).2 = chunkAddRow acc m row idx := by
  intro acc row
  induction row generalizing acc with
  | nil => intro idx; cases idx <;> rfl
  | cons t ts ih =>
      intro idx
      cases idx with
      | nil => rfl
      | cons p ps =>
          simp only [rowChunkAcc, chunkAddRow]
          exact ih (chunkAddAt acc p (m * t.2)) ps

/-- Chunked single-pass terminal fold (column sums zero + rhs negative in the
    base case). -/
def alignFold2 (colsChunks : List (List LpVarX)) (ncols : Nat) (acc : List (List Int))
    (rhsAcc : Int) : List RMData → Bool
  | [] => (acc == zeroChunks colsChunks) && decide (rhsAcc < 0)
  | d :: ds =>
      let r := rowChunkAcc colsChunks ncols acc (d.mult : Int) d.row d.idx
      r.1 && alignFold2 colsChunks ncols r.2 (rhsAcc + (d.mult : Int) * d.rhs) ds

/-- **Chunked row-major terminal alignment check.** -/
def alignRM2 (ncols : Nat) (colsChunks : List (List LpVarX)) (ds : List RMData) : Bool :=
  alignFold2 colsChunks ncols (zeroChunks colsChunks) 0 ds

theorem alignFold2_var (colsChunks : List (List LpVarX)) (ncols : Nat) :
    ∀ (acc : List (List Int)) (rhsAcc : Int) (ds : List RMData),
      alignFold2 colsChunks ncols acc rhsAcc ds = true →
      ∀ d ∈ ds, d.idx.length = d.row.length ∧ ∀ k, k < d.row.length →
        d.idx.getD k 0 < ncols ∧
        chunkAt colsChunks (d.idx.getD k 0) = (d.row.getD k rowDefX).1 := by
  intro acc rhsAcc ds
  induction ds generalizing acc rhsAcc with
  | nil => intro h d hd; simp at hd
  | cons d ds ih =>
      intro h x hx
      simp only [alignFold2, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with hxd | hx'
      · rw [hxd]
        exact rowChunkAcc_var colsChunks ncols (d.mult : Int) acc d.row d.idx h.1
      · exact ih _ _ h.2 x hx'

theorem alignFold2_acc (colsChunks : List (List LpVarX)) (ncols : Nat) :
    ∀ (acc : List (List Int)) (rhsAcc : Int) (ds : List RMData),
      alignFold2 colsChunks ncols acc rhsAcc ds = true →
      chunkColAcc acc ds == zeroChunks colsChunks := by
  intro acc rhsAcc ds
  induction ds generalizing acc rhsAcc with
  | nil =>
      intro h
      simp only [alignFold2, Bool.and_eq_true] at h
      exact h.1
  | cons d ds ih =>
      intro h
      simp only [alignFold2, Bool.and_eq_true] at h
      have h' := ih _ _ h.2
      rw [rowChunkAcc_acc] at h'
      exact h'

theorem alignFold2_rhs (colsChunks : List (List LpVarX)) (ncols : Nat) :
    ∀ (acc : List (List Int)) (rhsAcc : Int) (ds : List RMData),
      alignFold2 colsChunks ncols acc rhsAcc ds = true →
      rhsAcc + rhsSumOf ds < 0 := by
  intro acc rhsAcc ds
  induction ds generalizing acc rhsAcc with
  | nil =>
      intro h
      simp only [alignFold2, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa [rhsSumOf] using h.2
  | cons d ds ih =>
      intro h
      simp only [alignFold2, Bool.and_eq_true] at h
      have h' := ih _ _ h.2
      simp only [rhsSumOf, List.map_cons, List.sum_cons] at h' ⊢
      linarith

theorem sum_length_chunks (cs : List (List LpVarX)) (h20 : ∀ c ∈ cs, c.length = 20) :
    (cs.map List.length).sum = cs.length * 20 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      have hcs : ∀ c' ∈ cs, c'.length = 20 := fun c' hc' => h20 c' (by simp [hc'])
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih hcs]
      rw [h20 c (by simp)]
      ring

/-- **Chunked Farkas bridge**: the chunked check and row satisfaction at a
    nonnegative point are contradictory.  `ncols` must be the flat length of
    the (uniform-width-20) chunks. -/
theorem alignRM2_sound (ncols : Nat) (colsChunks : List (List LpVarX))
    (ds : List RMData) (hnle : ncols ≤ colsChunks.flatten.length)
    (h20 : ∀ c ∈ colsChunks, c.length = 20)
    (h : alignRM2 ncols colsChunks ds = true) (w : Nat → ℚ)
    (hrow : ∀ d ∈ ds, rowSumIdx d.row d.idx w ≤ (d.rhs : ℚ)) : False := by
  have hv := alignFold2_var colsChunks ncols _ 0 ds h
  have hacc := alignFold2_acc colsChunks ncols _ 0 ds h
  have hneg := alignFold2_rhs colsChunks ncols _ 0 ds h
  have hlen : ∀ d ∈ ds, d.idx.length = d.row.length := fun d hd => (hv d hd).1
  have hlt : ∀ d ∈ ds, ∀ k, k < d.row.length → d.idx.getD k 0 < ncols :=
    fun d hd k hk => (hv d hd).2 k hk |>.1
  have hacc' : colAcc (List.replicate colsChunks.flatten.length 0) ds
      = List.replicate colsChunks.flatten.length 0 := by
    have hbeq := beq_iff_eq.mp hacc
    have hfl := congrArg List.flatten hbeq
    rw [flatten_chunkColAcc _ (zeroChunks_h20 colsChunks), flatten_zeroChunks] at hfl
    rw [List.length_flatten, sum_length_chunks colsChunks h20]
    exact hfl
  have hneg' : rhsSumOf ds < 0 := by
    simpa using hneg
  have hlt' : ∀ d ∈ ds, ∀ k, k < d.row.length →
      d.idx.getD k 0 < colsChunks.flatten.length := by
    intro d hd k hk
    exact lt_of_lt_of_le (hlt d hd k hk) hnle
  exact alignCore_sound colsChunks.flatten ds w hlen hlt' hacc' hneg' hrow

end Kepler.Text.LP.G5
