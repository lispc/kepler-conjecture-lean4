/-
  LpCoreX — the dense/scatter checker bridge for the **extended** row space
  (`LpVarX`), lane `lp-semantic-bridge-full-w1` (2026-12-02).

  A *faithful copy* of the landed `LPRecipeG5Bridge` §6
  (`rowDef` … `sparseCheck_sound`, `LPRecipeG5Bridge.lean:1054-1315`) with
  `LpVar` replaced by `LpVarX` and every declaration suffixed `X`.  The landed
  lemmas are monomorphic in `LpVar`; extending that type in place would change
  the landed statements, so the extension is a separate additive module.
-/
module

public import Kepler.LP.Legacy.LpSemFamX

@[expose] public section

set_option maxHeartbeats 0

namespace Kepler.Text.LP.G5

open Kepler.Text.LP

/-! ## §6 RowX system: scatter into dense columns + checker soundness -/

/-- Default row entry for `List.getD` (in-range indices always hit). -/
def rowDefX : LpVarX × Int := (LpVarX.dummy, 0)

/-- `getD` of a mapped list. -/
theorem getD_mapX {α β : Type} (l : List α) (f : α → β) (j : Nat) (da : α) :
    (l.map f).getD j (f da) = f (l.getD j da) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : l[j]? <;> rfl

/-- `getD` of a mapped list, in range (any default). -/
theorem getD_map_of_ltX {α β : Type} (l : List α) (f : α → β) {j : Nat} (d : β) (da : α)
    (h : j < l.length) : (l.map f).getD j d = f (l.getD j da) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem h]
  rfl

/-- `getD` of `List.range` (in range). -/
theorem getD_rangeX {n i : Nat} {d : Nat} (h : i < n) : (List.range n).getD i d = i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_range h]
  rfl

/-- `getD` of a mapped `List.range` (in range). -/
theorem getD_range_mapX {β : Type} (n i : Nat) (f : Nat → β) (d : β) (h : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

/-- Membership of an in-range `getD` entry. -/
theorem getD_memX {α : Type} {l : List α} {i : Nat} {d : α} (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

/-- Sparse row sum (the semantic side): `Σ aᵢ·Pᵢ` over a sparse row. -/
def sparseSumX (P : LpVarX → ℚ) (r : List (LpVarX × Int)) : ℚ :=
  ∑ j ∈ Finset.range r.length, ((r.getD j rowDefX).2 : ℚ) * P (r.getD j rowDefX).1

/-- `lsum` of a mapped row = sparse sum. -/
theorem lsum_eq_sparseSumX (P : LpVarX → ℚ) (r : List (LpVarX × Int)) :
    lsum (r.map (fun t => (t.2 : ℚ) * P t.1)) = sparseSumX P r := by
  rw [lsum_eq_sum_range, List.length_map]
  unfold sparseSumX
  refine Finset.sum_congr rfl ?_
  intro j hj
  have h0 : ((rowDefX.2 : ℚ) * P rowDefX.1) = 0 := by simp [rowDefX, LpVarX.dummy]
  rw [show (0 : ℚ) = ((rowDefX.2 : ℚ) * P rowDefX.1) from h0.symm]
  rw [getD_mapX (da := rowDefX)]

/-- `rowSatX` in sparse-sum form. -/
theorem rowSat_iff_sparseX (P : LpVarX → ℚ) (r : RowX) :
    rowSatX P r ↔ sparseSumX P r.terms ≤ (r.rhs : ℚ) := by
  unfold rowSatX
  rw [lsum_eq_sparseSumX]

/-- Recursive accumulator version of `denseCoeffX`. -/
def denseFoldX (col : LpVarX → Nat) (i : Nat) : List (LpVarX × Int) → Int → Int
  | [], acc => acc
  | t :: ts, acc => denseFoldX col i ts (if col t.1 == i then acc + t.2 else acc)

/-- `denseCoeffX` as an accumulator fold from `0`. -/
def denseCoeffX (col : LpVarX → Nat) (r : List (LpVarX × Int)) (i : Nat) : Int :=
  denseFoldX col i r 0

/-- `denseFoldX` as a Finset sum of conditional entries. -/
theorem denseFold_eq_sumX (col : LpVarX → Nat) (i : Nat) :
    ∀ (r : List (LpVarX × Int)) (acc : Int),
      (denseFoldX col i r acc : ℚ) = (acc : ℚ) +
        ∑ j ∈ Finset.range r.length,
          (if col (r.getD j rowDefX).1 = i then ((r.getD j rowDefX).2 : ℚ) else 0) := by
  intro r
  induction r with
  | nil => intro acc; simp [denseFoldX]
  | cons t ts ih =>
    intro acc
    rw [denseFoldX]
    rw [ih]
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    have hstep : (((if col t.1 == i then acc + t.2 else acc : Int)) : ℚ)
        = (acc : ℚ) + (if col t.1 = i then ((t.2 : Int) : ℚ) else 0) := by
      by_cases hc : col t.1 = i
      · rw [if_pos (by simp [hc]), if_pos hc]; push_cast; ring
      · rw [if_neg (by simp [hc]), if_neg hc]; ring
    rw [hstep] <;> ring

/-- `denseCoeffX` in Finset-sum form (accumulator `0`). -/
theorem denseCoeff_eq_sumX (col : LpVarX → Nat) (r : List (LpVarX × Int)) (i : Nat) :
    (denseCoeffX col r i : ℚ) =
      ∑ j ∈ Finset.range r.length,
        (if col (r.getD j rowDefX).1 = i then ((r.getD j rowDefX).2 : ℚ) else 0) := by
  simpa [denseCoeffX] using denseFold_eq_sumX col i r 0

/-- **Scatter identity**: the dense column sum over columns equals the sparse
row sum, for any column map whose values on the row are in range (duplicate
variables accumulate correctly; no injectivity needed). -/
theorem sum_denseCoeffX (col : LpVarX → Nat) (ncols : Nat) (r : List (LpVarX × Int))
    (w : Nat → ℚ) (hcol : ∀ j < r.length, col (r.getD j rowDefX).1 < ncols) :
    (∑ i ∈ Finset.range ncols, (denseCoeffX col r i : ℚ) * w i)
      = sparseSumX (fun v => w (col v)) r := by
  calc ∑ i ∈ Finset.range ncols, (denseCoeffX col r i : ℚ) * w i
      = ∑ i ∈ Finset.range ncols,
          (∑ j ∈ Finset.range r.length,
            (if col (r.getD j rowDefX).1 = i then ((r.getD j rowDefX).2 : ℚ) else 0)) * w i := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [denseCoeff_eq_sumX]
    _ = ∑ i ∈ Finset.range ncols, ∑ j ∈ Finset.range r.length,
          ((if col (r.getD j rowDefX).1 = i then ((r.getD j rowDefX).2 : ℚ) else 0) * w i) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Finset.sum_mul]
    _ = ∑ j ∈ Finset.range r.length, ∑ i ∈ Finset.range ncols,
          ((if col (r.getD j rowDefX).1 = i then ((r.getD j rowDefX).2 : ℚ) else 0) * w i) :=
        Finset.sum_comm
    _ = ∑ j ∈ Finset.range r.length, ∑ i ∈ Finset.range ncols,
          (if col (r.getD j rowDefX).1 = i then ((r.getD j rowDefX).2 : ℚ) * w i else 0) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        refine Finset.sum_congr rfl ?_
        intro i _
        by_cases h : col (r.getD j rowDefX).1 = i <;> simp [h]
    _ = ∑ j ∈ Finset.range r.length,
          ((r.getD j rowDefX).2 : ℚ) * w (col (r.getD j rowDefX).1) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        rw [Finset.sum_ite_eq]
        rw [if_pos (Finset.mem_range.mpr (hcol j (Finset.mem_range.mp hj)))]
    _ = sparseSumX (fun v => w (col v)) r := rfl

/-- The dense Farkas core built from sparse rows over a concrete column map
(`cols i` = the i-th column's coefficients in row order). -/
def coreOfRowsX (col : LpVarX → Nat) (ncols : Nat) (rows : List (List (LpVarX × Int)))
    (rhs : List Int) (mults : List Nat) : LpFarkasCoreCol :=
  { nvars := ncols,
    cols := (List.range ncols).map (fun i => rows.map (fun r => denseCoeffX col r i)),
    rhs := rhs, mults := mults }

/-- The `j`-th entry of the `i`-th dense column is the row `j`'s coefficient
at column `i`. -/
theorem coreOfRows_cols_getDX (col : LpVarX → Nat) (ncols : Nat)
    (rows : List (List (LpVarX × Int))) (rhs : List Int) (mults : List Nat)
    {i j : Nat} (hi : i < ncols) (hj : j < rows.length) :
    ((coreOfRowsX col ncols rows rhs mults).cols.getD i []).getD j 0
      = denseCoeffX col (rows.getD j []) i := by
  have h1 : (coreOfRowsX col ncols rows rhs mults).cols.getD i []
      = rows.map (fun r => denseCoeffX col r i) := by
    show ((List.range ncols).map (fun k => rows.map (fun r => denseCoeffX col r k))).getD i []
        = rows.map (fun r => denseCoeffX col r i)
    exact getD_range_mapX ncols i _ [] hi
  rw [h1]
  rw [show (0 : Int) = (fun r => denseCoeffX col r i) [] from rfl]
  exact getD_mapX rows (fun r => denseCoeffX col r i) j []

/-- Dense row satisfaction (the `farkasCheckCol_sound` conclusion shape). -/
def RowsSatisfyX (d : LpFarkasCoreCol) (w : Nat → ℚ) : Prop :=
  ∀ j < d.rhs.length,
    (∑ i ∈ Finset.range d.nvars, ((d.cols.getD i []).getD j 0 : ℚ) * w i)
      ≤ ((d.rhs.getD j 0 : ℚ))

/-- Dense row satisfaction is sparse row satisfaction. -/
theorem rowsSatisfy_iff_sparseX (col : LpVarX → Nat) (ncols : Nat) (rows : List (List (LpVarX × Int)))
    (rhs : List Int) (mults : List Nat) (w : Nat → ℚ)
    (hcol : ∀ r ∈ rows, ∀ j < r.length, col (r.getD j rowDefX).1 < ncols)
    (hlen : rows.length = rhs.length) :
    RowsSatisfyX (coreOfRowsX col ncols rows rhs mults) w ↔
      ∀ j < rows.length, sparseSumX (fun v => w (col v)) (rows.getD j []) ≤ (rhs.getD j 0 : ℚ) := by
  constructor
  · intro hs j hj
    have hj' : j < (coreOfRowsX col ncols rows rhs mults).rhs.length := by
      rw [show (coreOfRowsX col ncols rows rhs mults).rhs.length = rows.length from hlen.symm]
      exact hj
    have h := hs j hj'
    -- dense sum over columns equals the sparse sum of row j
    have hcol' : ∀ k < (rows.getD j []).length,
        col ((rows.getD j []).getD k rowDefX).1 < ncols := by
      intro k hk
      exact hcol (rows.getD j []) (getD_memX hj) k hk
    have hdense : (∑ i ∈ Finset.range (coreOfRowsX col ncols rows rhs mults).nvars,
        (((coreOfRowsX col ncols rows rhs mults).cols.getD i []).getD j 0 : ℚ) * w i)
        = sparseSumX (fun v => w (col v)) (rows.getD j []) := by
      have hnv : (coreOfRowsX col ncols rows rhs mults).nvars = ncols := rfl
      rw [hnv]
      -- evaluate cols.getD i [] = rows.map (denseCoeffX col · i)
      refine (Finset.sum_congr rfl ?_).trans (sum_denseCoeffX col ncols (rows.getD j []) w hcol')
      intro i hi
      rw [show (((coreOfRowsX col ncols rows rhs mults).cols.getD i []).getD j 0 : ℚ)
          = ((denseCoeffX col (rows.getD j []) i : Int) : ℚ) by
        rw [coreOfRows_cols_getDX col ncols rows rhs mults (Finset.mem_range.mp hi) hj]]
    rw [← hdense]
    exact h
  · intro hs j hj
    have hj' : j < (coreOfRowsX col ncols rows rhs mults).rhs.length := hj
    have hcol' : ∀ k < (rows.getD j []).length,
        col ((rows.getD j []).getD k rowDefX).1 < ncols := by
      intro k hk
      have hj2 : j < rows.length := by rw [hlen]; exact hj
      exact hcol (rows.getD j []) (getD_memX hj2) k hk
    have hdense : (∑ i ∈ Finset.range (coreOfRowsX col ncols rows rhs mults).nvars,
        (((coreOfRowsX col ncols rows rhs mults).cols.getD i []).getD j 0 : ℚ) * w i)
        = sparseSumX (fun v => w (col v)) (rows.getD j []) := by
      have hnv : (coreOfRowsX col ncols rows rhs mults).nvars = ncols := rfl
      rw [hnv]
      refine (Finset.sum_congr rfl ?_).trans (sum_denseCoeffX col ncols (rows.getD j []) w hcol')
      intro i hi
      rw [show (((coreOfRowsX col ncols rows rhs mults).cols.getD i []).getD j 0 : ℚ)
          = ((denseCoeffX col (rows.getD j []) i : Int) : ℚ) by
        rw [coreOfRows_cols_getDX col ncols rows rhs mults (Finset.mem_range.mp hi)
          (by rw [hlen]; exact hj)]]
    rw [hdense]
    have : j < rows.length := by rw [hlen]; exact hj
    exact hs j this

/-- **Sparse Farkas soundness**: if the emitted dense core passes
`farkasCheckCol` and every sparse row is satisfied at a rational point, then
contradiction — the checker's column-sum equations transport to the sparse
rows through the scatter identity. -/
theorem sparseCheck_soundX (col : LpVarX → Nat) (ncols : Nat)
    (rows : List (List (LpVarX × Int))) (rhs : List Int) (mults : List Nat)
    (hncols : 0 < ncols)
    (hcol : ∀ r ∈ rows, ∀ j < r.length, col (r.getD j rowDefX).1 < ncols)
    (hcheck : farkasCheckCol (coreOfRowsX col ncols rows rhs mults) = true)
    (w : Nat → ℚ)
    (hsat : ∀ j < rows.length, sparseSumX (fun v => w (col v)) (rows.getD j []) ≤ (rhs.getD j 0 : ℚ)) :
    False := by
  -- unpack the checker
  have h1 : ((coreOfRowsX col ncols rows rhs mults).cols.length ==
        (coreOfRowsX col ncols rows rhs mults).nvars) = true ∧
      ((coreOfRowsX col ncols rows rhs mults).rhs.length ==
        (coreOfRowsX col ncols rows rhs mults).mults.length) = true ∧
      ((coreOfRowsX col ncols rows rhs mults).cols.all
        (fun c => c.length == (coreOfRowsX col ncols rows rhs mults).rhs.length)) = true ∧
      (((List.range (coreOfRowsX col ncols rows rhs mults).nvars).all
        (fun i => coreColSumCol (coreOfRowsX col ncols rows rhs mults).cols
          (coreOfRowsX col ncols rows rhs mults).mults i == 0)) = true) ∧
      coreRhsSum (coreOfRowsX col ncols rows rhs mults).rhs
        (coreOfRowsX col ncols rows rhs mults).mults < 0 := by
    simpa only [farkasCheckCol, coreShapeCol, Bool.and_assoc, Bool.and_eq_true_iff,
      decide_eq_true_eq] using hcheck
  obtain ⟨-, hbm, hlenall, -, -⟩ := h1
  -- rows.length = rhs.length from a nonempty column
  have hlen : rows.length = rhs.length := by
    have hmem : (rows.map (fun r => denseCoeffX col r 0)) ∈
        (coreOfRowsX col ncols rows rhs mults).cols := by
      show (rows.map (fun r => denseCoeffX col r 0)) ∈
        (List.range ncols).map (fun i => rows.map (fun r => denseCoeffX col r i))
      exact List.mem_map.mpr ⟨0, List.mem_range.mpr hncols, rfl⟩
    have hall := List.all_eq_true.mp hlenall _ hmem
    rw [beq_iff_eq, List.length_map] at hall
    exact hall
  -- dense satisfaction, then the checker's soundness
  apply farkasCheckCol_sound (coreOfRowsX col ncols rows rhs mults) hcheck w
  intro j hj
  have hj' : j < rows.length := by rw [hlen]; exact hj
  have hsparse := hsat j hj'
  have hiff := (rowsSatisfy_iff_sparseX col ncols rows rhs mults w hcol hlen).2
    (fun k hk => hsat k hk)
  exact hiff j hj


end Kepler.Text.LP.G5
