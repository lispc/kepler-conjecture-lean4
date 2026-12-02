/-
  LpRowMaj — row-major Farkas check and shared terminal alignment
  (lane `lp-align-share-w1`, 2026-12-02).

  The per-terminal alignment used to be a data check against the packed
  column-major certificate (`alignOk`), whose per-term random access into the
  decoded packed structures dominates the kernel cost (measured: one `getD`
  into the decoded 691-row/417-column data costs ~25-40 ms; the align is
  O(nnz) such accesses).

  This module replaces it by a **single-pass row-major** check that needs no
  random access at all:

  * `RMData` — one row of the terminal: the literal row (variables and
    coefficients), the packed column positions, the multiplier and the rhs;
  * `rowCheckAcc` — walks one row once, checking each position's column
    identity and accumulating the mult-weighted coefficient at that position;
  * `alignRMFold` — one linear pass over the rows: the same row walk, the
    mult-weighted column sums (the `Aᵀ·mult` vector), the mult-weighted rhs
    sum; the base case checks column sums zero and `Σ mult·rhs < 0`;
  * `alignRM` — the decidable per-terminal data check (one kernel `decide`);
  * `alignRM_sound` — **the shared Farkas bridge**: row satisfaction at a
    nonnegative point plus a passing `alignRM` are contradictory.  (Regrouping
    reuses `LpPackedAlign.rowSumIdx_eq_grouped`.)

  The row side is the shared template table (`LpAlignFamP{p}`); a terminal
  only carries `FamX` instances, packed positions and multipliers.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import LpPackedAlign
import LpTermX

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Kepler.Text.LP.G5

open Kepler.Text.LP
open LpPackedAlign

/-! ## §1 One row of the row-major certificate -/

/-- One terminal row: literal row, packed column positions (parallel),
    multiplier, right-hand side. -/
structure RMData where
  /-- literal row `(variable, coefficient)` (shared template instance) -/
  row : List (LpVarX × Int)
  /-- packed column position of each row term -/
  idx : List Nat
  /-- archived multiplier -/
  mult : Nat
  /-- literal right-hand side -/
  rhs : Int
  deriving Repr, Inhabited

/-! ## §2 Column accumulator (one linear pass) -/

/-- Add `v` to position `i` of a coefficient vector (out-of-range: dropped). -/
def addAt : List Int → Nat → Int → List Int
  | [], _, _ => []
  | x :: xs, 0, v => (x + v) :: xs
  | x :: xs, i + 1, v => x :: addAt xs i v

theorem addAt_length (l : List Int) (i : Nat) (v : Int) : (addAt l i v).length = l.length := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i => simp [addAt, ih]

theorem addAt_getD_self (l : List Int) (i : Nat) (v : Int) (hi : i < l.length) :
    (addAt l i v).getD i 0 = l.getD i 0 + v := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero => simp [addAt]
      | succ i =>
          have hi' : i < xs.length := by simpa using hi
          simpa [addAt] using ih i hi'

theorem addAt_getD_ne (l : List Int) (i : Nat) (v : Int) (i' : Nat) (h : i' ≠ i) :
    (addAt l i v).getD i' 0 = l.getD i' 0 := by
  induction l generalizing i i' with
  | nil => cases i' <;> simp [addAt]
  | cons x xs ih =>
      cases i with
      | zero =>
          cases i' with
          | zero => exact absurd rfl h
          | succ i' => simp [addAt]
      | succ i =>
          cases i' with
          | zero => simp [addAt]
          | succ i' =>
              change (x :: addAt xs i v).getD (i' + 1) 0 = (x :: xs).getD (i' + 1) 0
              simpa using ih i i' (fun hh => h (by simpa using hh))

/-- Add one row's multiplied coefficients into the accumulator. -/
def addRow (acc : List Int) (m : Int) : List (LpVarX × Int) → List Nat → List Int
  | [], _ => acc
  | _, [] => acc
  | (_, c) :: ts, p :: ps => addRow (addAt acc p (m * c)) m ts ps

theorem addRow_length (acc : List Int) (m : Int) (r : List (LpVarX × Int)) (ix : List Nat) :
    (addRow acc m r ix).length = acc.length := by
  induction r generalizing acc ix with
  | nil => rfl
  | cons t ts ih =>
      cases ix with
      | nil => rfl
      | cons p ps => rw [addRow, ih, addAt_length]

theorem addRow_getD (acc : List Int) (m : Int) (r : List (LpVarX × Int))
    (ix : List Nat) (i : Nat) (hi : i < acc.length) :
    (addRow acc m r ix).getD i 0 = acc.getD i 0 + m * termCoefAt r ix i := by
  induction r generalizing acc ix with
  | nil => simp [addRow, termCoefAt]
  | cons t ts ih =>
      cases ix with
      | nil => simp [addRow, termCoefAt]
      | cons p ps =>
          by_cases hp : p = i
          · subst hp
            show (addRow (addAt acc p (m * t.2)) m ts ps).getD p 0
                = acc.getD p 0 + m * termCoefAt (t :: ts) (p :: ps) p
            rw [ih (addAt acc p (m * t.2)) ps (by rw [addAt_length]; exact hi)]
            rw [addAt_getD_self _ _ _ hi]
            rw [termCoefAt_cons, if_pos rfl]
            ring
          · show (addRow (addAt acc p (m * t.2)) m ts ps).getD i 0
                = acc.getD i 0 + m * termCoefAt (t :: ts) (p :: ps) i
            rw [ih (addAt acc p (m * t.2)) ps (by rw [addAt_length]; exact hi)]
            rw [addAt_getD_ne _ _ _ _ (Ne.symm hp)]
            rw [termCoefAt_cons, if_neg hp]
            ring

/-- Accumulate the whole terminal (one linear pass over the row list). -/
def colAcc (acc : List Int) : List RMData → List Int
  | [] => acc
  | d :: ds => colAcc (addRow acc (d.mult : Int) d.row d.idx) ds

theorem colAcc_length (acc : List Int) (ds : List RMData) :
    (colAcc acc ds).length = acc.length := by
  induction ds generalizing acc with
  | nil => rfl
  | cons d ds ih => rw [colAcc, ih, addRow_length]

theorem colAcc_getD (acc : List Int) (ds : List RMData) (i : Nat) (hi : i < acc.length) :
    (colAcc acc ds).getD i 0
      = acc.getD i 0 + (ds.map (fun d => (d.mult : Int) * termCoefAt d.row d.idx i)).sum := by
  induction ds generalizing acc with
  | nil => simp [colAcc]
  | cons d ds ih =>
      rw [colAcc, ih _ (by rw [addRow_length]; exact hi), addRow_getD _ _ _ _ _ hi]
      simp only [List.map_cons, List.sum_cons]
      ring

/-! ## §3 Single-pass per-row check and terminal fold -/

/-- Walk one row once: check every packed position is in range and its column
    is the row's variable, and accumulate the mult-weighted coefficient at
    that position.  Unequal row/index lengths fail. -/
def rowCheckAcc (cols : List LpVarX) (ncols : Nat) (acc : List Int) (m : Int) :
    List (LpVarX × Int) → List Nat → Bool × List Int
  | [], [] => (true, acc)
  | (v, c) :: ts, p :: ps =>
      let r := rowCheckAcc cols ncols (addAt acc p (m * c)) m ts ps
      (decide (p < ncols) && (cols.getD p LpVarX.dummy == v) && r.1, r.2)
  | _, _ => (false, acc)

/-- The variable/position facts extracted from a passing row check. -/
theorem rowCheckAcc_var (cols : List LpVarX) (ncols : Nat) :
    ∀ (m : Int) (acc : List Int) (row : List (LpVarX × Int)) (idx : List Nat),
      (rowCheckAcc cols ncols acc m row idx).1 = true →
      idx.length = row.length ∧ ∀ k, k < row.length →
        idx.getD k 0 < ncols ∧
        cols.getD (idx.getD k 0) LpVarX.dummy = (row.getD k rowDefX).1 := by
  intro m acc row
  induction row generalizing acc with
  | nil =>
      intro idx h
      cases idx with
      | nil => exact ⟨rfl, fun k hk => absurd hk (by simp)⟩
      | cons p ps => simp [rowCheckAcc] at h
  | cons t ts ih =>
      intro idx h
      cases idx with
      | nil => simp [rowCheckAcc] at h
      | cons p ps =>
          simp only [rowCheckAcc, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨hp, hv⟩, htail⟩ := h
          obtain ⟨hlen, hspec⟩ := ih _ ps htail
          refine ⟨by simp [hlen], fun k hk => ?_⟩
          cases k with
          | zero => simpa using ⟨hp, beq_iff_eq.mp hv⟩
          | succ k =>
              have hk' : k < ts.length := by simpa using hk
              simpa using hspec k hk'

/-- The accumulator after a row check is the `addRow` accumulator. -/
theorem rowCheckAcc_acc (cols : List LpVarX) (ncols : Nat) (m : Int) :
    ∀ (acc : List Int) (row : List (LpVarX × Int)) (idx : List Nat),
      (rowCheckAcc cols ncols acc m row idx).2 = addRow acc m row idx := by
  intro acc row
  induction row generalizing acc with
  | nil => intro idx; cases idx <;> rfl
  | cons t ts ih =>
      intro idx
      cases idx with
      | nil => rfl
      | cons p ps =>
          simp only [rowCheckAcc, addRow]
          exact ih (addAt acc p (m * t.2)) ps

/-- **Single-pass terminal fold**: per-row column identity checks, the
    mult-weighted column accumulator (checked all-zero) and the mult-weighted
    rhs sum (checked negative) in one traversal. -/
def alignRMFold (cols : List LpVarX) (ncols : Nat) (acc : List Int) (rhsAcc : Int) :
    List RMData → Bool
  | [] => (acc == List.replicate ncols 0) && decide (rhsAcc < 0)
  | d :: ds =>
      let r := rowCheckAcc cols ncols acc (d.mult : Int) d.row d.idx
      r.1 && alignRMFold cols ncols r.2 (rhsAcc + (d.mult : Int) * d.rhs) ds

/-- **Row-major terminal alignment check** (one kernel `decide` per terminal). -/
def alignRM (cols : List LpVarX) (ds : List RMData) : Bool :=
  alignRMFold cols cols.length (List.replicate cols.length 0) 0 ds

/-- `Σ mult·rhs` of a row list. -/
def rhsSumOf (ds : List RMData) : Int :=
  (ds.map (fun d => (d.mult : Int) * d.rhs)).sum

theorem alignRMFold_var (cols : List LpVarX) (ncols : Nat) :
    ∀ (acc : List Int) (rhsAcc : Int) (ds : List RMData),
      alignRMFold cols ncols acc rhsAcc ds = true →
      ∀ d ∈ ds, d.idx.length = d.row.length ∧ ∀ k, k < d.row.length →
        d.idx.getD k 0 < ncols ∧
        cols.getD (d.idx.getD k 0) LpVarX.dummy = (d.row.getD k rowDefX).1 := by
  intro acc rhsAcc ds
  induction ds generalizing acc rhsAcc with
  | nil => intro h d hd; simp at hd
  | cons d ds ih =>
      intro h x hx
      simp only [alignRMFold, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with hxd | hx'
      · rw [hxd]
        exact rowCheckAcc_var cols ncols (d.mult : Int) acc d.row d.idx h.1
      · exact ih _ _ h.2 x hx'

theorem alignRMFold_acc (cols : List LpVarX) (ncols : Nat) :
    ∀ (acc : List Int) (rhsAcc : Int) (ds : List RMData),
      alignRMFold cols ncols acc rhsAcc ds = true →
      colAcc acc ds == List.replicate ncols 0 := by
  intro acc rhsAcc ds
  induction ds generalizing acc rhsAcc with
  | nil =>
      intro h
      simp only [alignRMFold, Bool.and_eq_true] at h
      exact h.1
  | cons d ds ih =>
      intro h
      simp only [alignRMFold, Bool.and_eq_true] at h
      have h' := ih _ _ h.2
      rw [rowCheckAcc_acc] at h'
      exact h'

theorem alignRMFold_rhs (cols : List LpVarX) (ncols : Nat) :
    ∀ (acc : List Int) (rhsAcc : Int) (ds : List RMData),
      alignRMFold cols ncols acc rhsAcc ds = true →
      rhsAcc + rhsSumOf ds < 0 := by
  intro acc rhsAcc ds
  induction ds generalizing acc rhsAcc with
  | nil =>
      intro h
      simp only [alignRMFold, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa [rhsSumOf] using h.2
  | cons d ds ih =>
      intro h
      simp only [alignRMFold, Bool.and_eq_true] at h
      have h' := ih _ _ h.2
      simp only [rhsSumOf, List.map_cons, List.sum_cons] at h' ⊢
      linarith

theorem alignRM_var {cols : List LpVarX} {ds : List RMData}
    (h : alignRM cols ds = true) :
    ∀ d ∈ ds, d.idx.length = d.row.length ∧ ∀ k, k < d.row.length →
      d.idx.getD k 0 < cols.length ∧
      cols.getD (d.idx.getD k 0) LpVarX.dummy = (d.row.getD k rowDefX).1 :=
  alignRMFold_var cols cols.length (List.replicate cols.length 0) 0 ds h

theorem alignRM_acc {cols : List LpVarX} {ds : List RMData}
    (h : alignRM cols ds = true) :
    colAcc (List.replicate cols.length 0) ds = List.replicate cols.length 0 :=
  beq_iff_eq.mp (alignRMFold_acc cols cols.length (List.replicate cols.length 0) 0 ds h)

theorem alignRM_rhs {cols : List LpVarX} {ds : List RMData}
    (h : alignRM cols ds = true) : rhsSumOf ds < 0 := by
  have := alignRMFold_rhs cols cols.length (List.replicate cols.length 0) 0 ds h
  simpa using this

theorem replicate_getD {n i : Nat} (h : i < n) :
    (List.replicate n (0 : Int)).getD i 0 = 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      cases i with
      | zero => rfl
      | succ i => simpa using ih (by omega)

/-! ## §4 Regrouping (`Σ_j mult_j · row j = Σ_i colSum_i · w_i`) -/

/-- Cast of a list sum of integers. -/
theorem sum_map_cast (l : List Int) :
    (l.map (fun z => (z : ℚ))).sum = ((l.sum : Int) : ℚ) := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
      show ((z : ℚ) + (zs.map (fun z => (z : ℚ))).sum) = ((z + zs.sum : Int) : ℚ)
      rw [ih]
      push_cast
      ring

/-- Cast of a mapped list sum. -/
theorem sum_map_cast' (ds : List RMData) (f : RMData → Int) :
    (ds.map (fun d => (f d : ℚ))).sum = ((ds.map f).sum : Int) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      push_cast
      ring

/-- Swap a list of finite sums. -/
theorem list_sum_finset_sum (ds : List RMData) (f : RMData → Nat → ℚ) (w : Nat → ℚ)
    (n : Nat) :
    (ds.map (fun d => ∑ i ∈ Finset.range n, f d i * w i)).sum
      = ∑ i ∈ Finset.range n, (ds.map (fun d => f d i)).sum * w i := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
      rw [List.map_cons, List.sum_cons, ih]
      simp only [List.map_cons, List.sum_cons]
      rw [show (∑ i ∈ Finset.range n, (f d i + (List.map (fun d => f d i) ds).sum) * w i)
            = ∑ i ∈ Finset.range n,
                (f d i * w i + (List.map (fun d => f d i) ds).sum * w i) from by
              apply Finset.sum_congr rfl
              intro i _
              rw [add_mul]]
      rw [Finset.sum_add_distrib]

/-- **Regrouping**: the mult-weighted sum of the row sums equals the
    mult-weighted column sums paired with `w`. -/
theorem rmSum_eq_colAcc (ds : List RMData) (w : Nat → ℚ) (n : Nat)
    (hlen : ∀ d ∈ ds, d.idx.length = d.row.length)
    (hlt : ∀ d ∈ ds, ∀ k, k < d.row.length → d.idx.getD k 0 < n) :
    (ds.map (fun d => (d.mult : ℚ) * rowSumIdx d.row d.idx w)).sum
      = ∑ i ∈ Finset.range n,
          (((ds.map (fun d => (d.mult : Int) * termCoefAt d.row d.idx i)).sum : Int) : ℚ)
            * w i := by
  have hstep : ∀ d ∈ ds,
      (d.mult : ℚ) * rowSumIdx d.row d.idx w
        = ∑ i ∈ Finset.range n,
            (((d.mult : Int) * termCoefAt d.row d.idx i : Int) : ℚ) * w i := by
    intro d hd
    rw [rowSumIdx_eq_grouped (hlen d hd) (hlt d hd)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  rw [List.map_congr_left hstep]
  rw [list_sum_finset_sum ds (fun (d : RMData) (i : Nat) =>
    (((d.mult : Int) * termCoefAt d.row d.idx i : Int) : ℚ)) w n]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sum_map_cast' ds (fun d => (d.mult : Int) * termCoefAt d.row d.idx i)]

/-- Pointwise bound for list sums. -/
theorem list_sum_le_sum {α : Type} (l : List α) (f g : α → ℚ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx := h x (by simp)
      have hxs : (xs.map f).sum ≤ (xs.map g).sum :=
        ih (fun y hy => h y (by simp [hy]))
      linarith

/-- **Shared Farkas core**: the grouping/regrouping argument, taking the
    extracted data facts as hypotheses. -/
theorem alignCore_sound (cols : List LpVarX) (ds : List RMData) (w : Nat → ℚ)
    (hlen : ∀ d ∈ ds, d.idx.length = d.row.length)
    (hlt : ∀ d ∈ ds, ∀ k, k < d.row.length → d.idx.getD k 0 < cols.length)
    (hacc : colAcc (List.replicate cols.length 0) ds = List.replicate cols.length 0)
    (hneg : rhsSumOf ds < 0)
    (hrow : ∀ d ∈ ds, rowSumIdx d.row d.idx w ≤ (d.rhs : ℚ)) : False := by
  have hbound : (ds.map (fun d => (d.mult : ℚ) * rowSumIdx d.row d.idx w)).sum
      ≤ (ds.map (fun d => (d.mult : ℚ) * (d.rhs : ℚ))).sum := by
    apply list_sum_le_sum
    intro d hd
    have hm : (0 : ℚ) ≤ (d.mult : ℚ) := by positivity
    exact mul_le_mul_of_nonneg_left (hrow d hd) hm
  have hzero : (ds.map (fun d => (d.mult : ℚ) * rowSumIdx d.row d.idx w)).sum = 0 := by
    rw [rmSum_eq_colAcc ds w cols.length hlen hlt]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : i < cols.length := Finset.mem_range.mp hi
    have hcol : ((ds.map (fun d => (d.mult : Int) * termCoefAt d.row d.idx i)).sum : Int) = 0 := by
      have hrep : (List.replicate cols.length (0 : Int)).getD i 0 = 0 := replicate_getD hi'
      have hlenacc : i < (List.replicate cols.length (0 : Int)).length := by simpa using hi'
      have hc := congrArg (fun l => l.getD i 0) hacc
      simp only [hrep] at hc
      rw [colAcc_getD _ _ _ hlenacc] at hc
      simp only [hrep, Int.zero_add] at hc
      exact hc
    rw [hcol]
    simp
  have hrhsQ : (ds.map (fun d => (d.mult : ℚ) * (d.rhs : ℚ))).sum = ((rhsSumOf ds : Int) : ℚ) := by
    rw [rhsSumOf, ← sum_map_cast' ds (fun d => (d.mult : Int) * d.rhs)]
    congr 1
    apply List.map_congr_left
    intro d _
    push_cast
    ring
  have hb := hbound
  rw [hrhsQ] at hb
  have h0 : (0 : ℚ) ≤ ((rhsSumOf ds : Int) : ℚ) := by
    rw [← hzero]
    exact hb
  have hnegQ : ((rhsSumOf ds : Int) : ℚ) < 0 := by exact_mod_cast hneg
  linarith

/-- **Shared Farkas bridge (row-major).**  If every row's indexed sum is
    bounded by its rhs at a point `w` and the row-major check passes, then
    there is no such `w`. -/
theorem alignRM_sound (cols : List LpVarX) (ds : List RMData)
    (h : alignRM cols ds = true) (w : Nat → ℚ)
    (hrow : ∀ d ∈ ds, rowSumIdx d.row d.idx w ≤ (d.rhs : ℚ)) : False := by
  have hv := alignRM_var h
  exact alignCore_sound cols ds w
    (fun d hd => (hv d hd).1)
    (fun d hd k hk => (hv d hd).2 k hk |>.1)
    (alignRM_acc h) (alignRM_rhs h) hrow

end Kepler.Text.LP.G5
