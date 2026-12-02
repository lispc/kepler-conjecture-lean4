/-
  LpTermRM — generic row-major terminal assembly (lane `lp-align-share-w1`,
  2026-12-02).

  A terminal is `TermX` (graph, precision, columns, instances, multipliers).
  Its rows are the shared family/precision template rows (`litRowT p blocks
  rhs`) — the 226 x 5 table — and its packed column positions `idxs` come
  from the terminal data.  `TermX.soundRM` proves the terminal contradiction
  from

    * the shared template row = the `.dat` emitted row (`hlit`, one theorem
      per precision from `LpAlignFamP{p}`),
    * `alignRM` passing on the row list (`hcheck`, one kernel `decide`),
    * the semantic premises of the terminal.

  The chain is `alignRM_sound` (LpRowMaj) + `rowSumIdx_eq_sparseSumX`
  (below) + `rowValidOfDatX`; no packed column-major certificate, no
  `getD` random access.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import LpRowMaj
import LpRowMaj2
import LpTermX
import LpAlignSlot

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Kepler.Text.LP.G5

open Kepler.Text.LP
open LpPackedAlign

/-! ## §1 Template rows and the row-sum bridge -/

/-- The shared template row function of a precision: the row of `f` at index
    `i` is the concatenation of `blocks f` evaluated at `(g, i)`, with the
    literal right-hand side `rhs f`. -/
def litRowT (p : Nat) (blocks : FamX → List BRowX) (rhs : FamX → Int) :
    FamX → GraphData → Nat → RowX
  | f, g, i => { terms := termsOfX g i (blocks f), rhs := rhs f }

/-- One unfolding step of `sparseSumX`. -/
theorem sparseSumX_cons (P : LpVarX → ℚ) (t : LpVarX × Int) (ts : List (LpVarX × Int)) :
    sparseSumX P (t :: ts) = (t.2 : ℚ) * P t.1 + sparseSumX P ts := by
  unfold sparseSumX
  rw [List.length_cons, Finset.sum_range_succ']
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  ring

/-- **Indexed row sum = semantic sparse row sum**, given the terminal column
    at each packed position is the row's variable. -/
theorem rowSumIdx_eq_sparseSumX (cols : List LpVarX) (r : List (LpVarX × Int))
    (ix : List Nat) (P : LpVarX → ℚ) (hlen : ix.length = r.length)
    (hvar : ∀ k, k < r.length →
      cols.getD (ix.getD k 0) LpVarX.dummy = (r.getD k rowDefX).1) :
    rowSumIdx r ix (fun i => P (cols.getD i LpVarX.dummy)) = sparseSumX P r := by
  induction r generalizing ix with
  | nil =>
      cases ix with
      | nil => simp [rowSumIdx, sparseSumX]
      | cons p ps => simp at hlen
  | cons t ts ih =>
      cases ix with
      | nil => simp at hlen
      | cons p ps =>
          rw [rowSumIdx_cons, sparseSumX_cons]
          have hv0 : cols.getD p LpVarX.dummy = t.1 := by
            have := hvar 0 (by simp)
            simpa using this
          rw [hv0]
          have hlen' : ps.length = ts.length := by simpa using hlen
          have hvar' : ∀ k, k < ts.length →
              cols.getD (ps.getD k 0) LpVarX.dummy = (ts.getD k rowDefX).1 := by
            intro k hk
            have := hvar (k + 1) (by simpa using hk)
            simpa using this
          rw [ih ps hlen' hvar']

/-! ## §2 Row-major data of a terminal -/

/-- The row-major data list built from three parallel lists (instances,
    packed positions, multipliers).  Truncated at the shortest list. -/
def rmDataGo (rowOf : FamX → Nat → List (LpVarX × Int)) (rhsOf : FamX → Nat → Int) :
    List (FamX × Nat) → List (List Nat) → List Nat → List RMData
  | e :: es, ix :: ixs, m :: ms =>
      { row := rowOf e.1 e.2, idx := ix, mult := m, rhs := rhsOf e.1 e.2 }
        :: rmDataGo rowOf rhsOf es ixs ms
  | _, _, _ => []

/-- Row-major data of a terminal from a literal-row generator. -/
def rmDataT (T : TermX) (lit : FamX → GraphData → Nat → RowX)
    (idxs : List (List Nat)) : List RMData :=
  rmDataGo (fun f i => (lit f T.g i).terms) (fun f i => (lit f T.g i).rhs)
    T.insts idxs T.mults

theorem rmDataGo_length (rowOf : FamX → Nat → List (LpVarX × Int))
    (rhsOf : FamX → Nat → Int) :
    ∀ (insts : List (FamX × Nat)) (idxs : List (List Nat)) (mults : List Nat),
      idxs.length = insts.length → mults.length = insts.length →
      (rmDataGo rowOf rhsOf insts idxs mults).length = insts.length := by
  intro insts
  induction insts with
  | nil =>
      intro idxs mults h1 h2
      cases idxs <;> cases mults <;> simp_all [rmDataGo]
  | cons e es ih =>
      intro idxs mults h1 h2
      cases idxs with
      | nil => simp at h1
      | cons ix ixs =>
          cases mults with
          | nil => simp at h2
          | cons m ms =>
              simp only [rmDataGo, List.length_cons]
              rw [ih ixs ms (by simpa using h1) (by simpa using h2)]

/-- `getD` of the row-major data at an in-range index. -/
theorem rmDataGo_getD_eq (rowOf : FamX → Nat → List (LpVarX × Int))
    (rhsOf : FamX → Nat → Int) :
    ∀ (insts : List (FamX × Nat)) (idxs : List (List Nat)) (mults : List Nat) (j : Nat),
      j < insts.length → idxs.length = insts.length → mults.length = insts.length →
      (rmDataGo rowOf rhsOf insts idxs mults).getD j ⟨[], [], 0, 0⟩
        = { row := rowOf (insts.getD j (FamX.main, 0)).1 (insts.getD j (FamX.main, 0)).2,
            idx := idxs.getD j [],
            mult := mults.getD j 0,
            rhs := rhsOf (insts.getD j (FamX.main, 0)).1 (insts.getD j (FamX.main, 0)).2 } := by
  intro insts
  induction insts with
  | nil => intro idxs mults j hj; simp at hj
  | cons e es ih =>
      intro idxs mults j hj h1 h2
      cases idxs with
      | nil => simp at h1
      | cons ix ixs =>
          cases mults with
          | nil => simp at h2
          | cons m ms =>
              cases j with
              | zero => simp [rmDataGo]
              | succ j =>
                  have hj' : j < es.length := by simpa using hj
                  have h1' : ixs.length = es.length := by simpa using h1
                  have h2' : ms.length = es.length := by simpa using h2
                  simp only [rmDataGo, List.getD_cons_succ, List.length_cons] at *
                  rw [ih ixs ms j hj' h1' h2']

/-- **Generic row-major terminal soundness.**  The literal rows are the
    `.dat` emitted rows, the row-major alignment check passes, and all family
    instances hold at a nonnegative point — contradiction. -/
theorem TermX.soundRM (T : TermX) (p : Nat) (lit : FamX → GraphData → Nat → RowX)
    (hlit : ∀ f g i, lit f g i = rowOfDatX g p f i)
    (idxs : List (List Nat))
    (hlenIdx : idxs.length = T.insts.length)
    (hlenMults : T.mults.length = T.insts.length)
    (hcheck : alignRM T.cols (rmDataT T lit idxs) = true)
    (w : Nat → ℚ)
    (hpre : (∀ i, i < T.ncols → 0 ≤ w i) ∧
      (∀ e ∈ T.insts, semOfX T.g (fun v => w (T.colOf v)) e.1 e.2)) :
    False := by
  set P : LpVarX → ℚ := fun v => w (T.colOf v) with hP
  have hdslen : (rmDataT T lit idxs).length = T.insts.length :=
    rmDataGo_length _ _ T.insts idxs T.mults hlenIdx hlenMults
  have hv := alignRM_var hcheck
  have hrow : ∀ d ∈ rmDataT T lit idxs,
      rowSumIdx d.row d.idx (fun i => P (T.cols.getD i LpVarX.dummy)) ≤ (d.rhs : ℚ) := by
    intro d hd
    obtain ⟨j, hj, hjd⟩ := List.mem_iff_getElem.mp hd
    have hj' : j < T.insts.length := by rw [← hdslen]; exact hj
    have hget : (rmDataT T lit idxs).getD j ⟨[], [], 0, 0⟩
        = { row := (lit (T.insts.getD j (FamX.main, 0)).1 T.g
              (T.insts.getD j (FamX.main, 0)).2).terms,
            idx := idxs.getD j [],
            mult := T.mults.getD j 0,
            rhs := (lit (T.insts.getD j (FamX.main, 0)).1 T.g
              (T.insts.getD j (FamX.main, 0)).2).rhs } :=
      rmDataGo_getD_eq _ _ T.insts idxs T.mults j hj' hlenIdx hlenMults
    have hdval : d = (rmDataT T lit idxs).getD j ⟨[], [], 0, 0⟩ := by
      rw [← hjd, List.getD_eq_getElem (rmDataT T lit idxs) _ hj]
    have hmemd : (rmDataT T lit idxs).getD j ⟨[], [], 0, 0⟩ ∈ rmDataT T lit idxs := by
      rw [List.getD_eq_getElem (rmDataT T lit idxs) _ hj]
      exact List.getElem_mem hj
    have hvd := hv _ hmemd
    rw [hget] at hvd
    rw [hdval, hget]
    set e := T.insts.getD j (FamX.main, 0) with he
    have hmem : e ∈ T.insts := getD_memX hj'
    have hsem : semOfX T.g P e.1 e.2 := hpre.2 e hmem
    have hnn : ∀ v, 0 ≤ P v := fun v => hpre.1 _ (T.colOf_lt v)
    have hrowv := rowValidOfDatX T.g p e.1 e.2 P hnn hsem
    rw [rowSatX] at hrowv
    rw [lsum_eq_sparseSumX] at hrowv
    rw [← hlit e.1 T.g e.2] at hrowv
    have hrowidx := rowSumIdx_eq_sparseSumX T.cols
      (lit e.1 T.g e.2).terms (idxs.getD j []) P
      hvd.1
      (fun k hk => (hvd.2 k hk).2)
    rw [hrowidx]
    exact hrowv
  exact alignRM_sound T.cols (rmDataT T lit idxs) hcheck
    (fun i => P (T.cols.getD i LpVarX.dummy)) hrow

/-- `getD` of a prefix. -/
theorem take_getD {α : Type} (l : List α) (d : α) {n p : Nat} (h : p < n) :
    (l.take n).getD p d = l.getD p d := by
  induction l generalizing n p with
  | nil =>
      cases n with
      | zero => simp at h
      | succ n => rfl
  | cons x xs ih =>
      cases n with
      | zero => simp at h
      | succ n =>
          cases p with
          | zero => rfl
          | succ p =>
              have h' : p < n := by simpa using h
              simpa using ih h'

/-- **Generic chunked-row-major terminal soundness** (same conclusion as
    `TermX.sound`): the literal rows are the `.dat` emitted rows, the chunked
    row-major alignment check passes, and all family instances hold at a
    nonnegative point — contradiction. -/
theorem TermX.soundRM2 (T : TermX) (p : Nat) (lit : FamX → GraphData → Nat → RowX)
    (hlit : ∀ f g i, lit f g i = rowOfDatX g p f i)
    (idxs : List (List Nat))
    (hlenIdx : idxs.length = T.insts.length)
    (hlenMults : T.mults.length = T.insts.length)
    (colsChunks : List (List LpVarX))
    (hnle : T.cols.length ≤ colsChunks.flatten.length)
    (h20 : ∀ c ∈ colsChunks, c.length = 20)
    (hcols : T.cols = colsChunks.flatten.take T.cols.length)
    (hcheck : alignRM2 T.cols.length colsChunks (rmDataT T lit idxs) = true)
    (w : Nat → ℚ)
    (hpre : (∀ i, i < T.ncols → 0 ≤ w i) ∧
      (∀ e ∈ T.insts, semOfX T.g (fun v => w (T.colOf v)) e.1 e.2)) :
    False := by
  set P : LpVarX → ℚ := fun v => w (T.colOf v) with hP
  have hdslen : (rmDataT T lit idxs).length = T.insts.length :=
    rmDataGo_length _ _ T.insts idxs T.mults hlenIdx hlenMults
  have hv := alignFold2_var colsChunks T.cols.length _ 0 (rmDataT T lit idxs) hcheck
  have hrow : ∀ d ∈ rmDataT T lit idxs,
      rowSumIdx d.row d.idx (fun i => P (T.cols.getD i LpVarX.dummy)) ≤ (d.rhs : ℚ) := by
    intro d hd
    obtain ⟨j, hj, hjd⟩ := List.mem_iff_getElem.mp hd
    have hj' : j < T.insts.length := by rw [← hdslen]; exact hj
    have hget : (rmDataT T lit idxs).getD j ⟨[], [], 0, 0⟩
        = { row := (lit (T.insts.getD j (FamX.main, 0)).1 T.g
              (T.insts.getD j (FamX.main, 0)).2).terms,
            idx := idxs.getD j [],
            mult := T.mults.getD j 0,
            rhs := (lit (T.insts.getD j (FamX.main, 0)).1 T.g
              (T.insts.getD j (FamX.main, 0)).2).rhs } :=
      rmDataGo_getD_eq _ _ T.insts idxs T.mults j hj' hlenIdx hlenMults
    have hdval : d = (rmDataT T lit idxs).getD j ⟨[], [], 0, 0⟩ := by
      rw [← hjd, List.getD_eq_getElem (rmDataT T lit idxs) _ hj]
    have hmemd : (rmDataT T lit idxs).getD j ⟨[], [], 0, 0⟩ ∈ rmDataT T lit idxs := by
      rw [List.getD_eq_getElem (rmDataT T lit idxs) _ hj]
      exact List.getElem_mem hj
    have hvd0 := hv _ hmemd
    rw [hget] at hvd0
    rw [hdval, hget]
    -- semantic variable identity: chunkAt = the row's variable = T.cols at pos
    have hvar : ∀ k, k < (lit (T.insts.getD j (FamX.main, 0)).1 T.g
        (T.insts.getD j (FamX.main, 0)).2).terms.length →
        T.cols.getD ((idxs.getD j []).getD k 0) LpVarX.dummy
          = ((lit (T.insts.getD j (FamX.main, 0)).1 T.g
              (T.insts.getD j (FamX.main, 0)).2).terms.getD k rowDefX).1 := by
      intro k hk
      have hvk := hvd0.2 k hk
      have hchunk : chunkAt colsChunks ((idxs.getD j []).getD k 0)
          = colsChunks.flatten.getD ((idxs.getD j []).getD k 0) LpVarX.dummy :=
        chunkAt_flatten colsChunks h20 _
      have htake : T.cols.getD ((idxs.getD j []).getD k 0) LpVarX.dummy
          = colsChunks.flatten.getD ((idxs.getD j []).getD k 0) LpVarX.dummy := by
        rw [hcols]
        exact take_getD _ _ (by simpa using hvk.1)
      rw [htake, ← hchunk]
      exact hvk.2
    set e := T.insts.getD j (FamX.main, 0) with he
    have hmem : e ∈ T.insts := getD_memX hj'
    have hsem : semOfX T.g P e.1 e.2 := hpre.2 e hmem
    have hnn : ∀ v, 0 ≤ P v := fun v => hpre.1 _ (T.colOf_lt v)
    have hrowv := rowValidOfDatX T.g p e.1 e.2 P hnn hsem
    rw [rowSatX] at hrowv
    rw [lsum_eq_sparseSumX] at hrowv
    rw [← hlit e.1 T.g e.2] at hrowv
    have hrowidx := rowSumIdx_eq_sparseSumX T.cols
      (lit e.1 T.g e.2).terms (idxs.getD j []) P
      hvd0.1 hvar
    rw [hrowidx]
    exact hrowv
  exact alignRM2_sound T.cols.length colsChunks (rmDataT T lit idxs) hnle h20 hcheck
    (fun i => P (T.cols.getD i LpVarX.dummy)) hrow

end Kepler.Text.LP.G5
