/-
  LpTermX — the generic `.dat` terminal assembly for the extended row space,
  lane `lp-semantic-bridge-full-w1` (2026-12-02).

  A `.dat` terminal is

  * a split-adjusted hypermap (`GraphData`),
  * a precision `p`,
  * a list of family instances `(FamX, index)` expanded from the archived
    `constraints ∪ target_variables ∪ variable_bounds` sections (plus the
    `lnsum` main row as the `main` family),
  * the archived int64 multipliers, one per instance,
  * the column map (`cols.idxOf`; the `+1` fixes an always-free padding
    column so `colOf v < ncols` is a theorem, not a per-terminal check).

  Given literal rows `lit` that are proved equal to `rowOfDatX` (per-family
  `litRowP{p}_spec`), `TermX.sound` produces

      (all variables nonnegative) →
      (every family instance's true linear statement holds) → False

  from a kernel `decide` of the `.dat` Farkas check on the literal rows.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`; the checker is the
  landed standard-three `farkasCheckCol` and the soundness chain is
  `sparseCheck_soundX` (a faithful copy of the landed `sparseCheck_sound`).
-/
import Kepler.LP.Legacy.LpCoreX

set_option maxHeartbeats 0

namespace Kepler.Text.LP.G5

open Kepler.Text.LP

/-- The column map never leaves the padded range. -/
theorem idxOf_lt_succ {α : Type} [BEq α] [LawfulBEq α] (l : List α) (a : α) :
    l.idxOf a < l.length + 1 := by
  by_cases h : a ∈ l
  · exact Nat.lt_succ_of_lt (List.idxOf_lt_length_iff.mpr h)
  · rw [List.idxOf_eq_length h]; omega

/-- A `.dat` terminal over the extended family/variable space. -/
structure TermX where
  /-- the split-adjusted hypermap (face cycles) -/
  g : GraphData
  /-- the archived precision -/
  p : Nat
  /-- the LP columns used (`.dat` quantity order, then element) -/
  cols : List LpVarX
  /-- expanded family instances, in archived order (`main` last) -/
  insts : List (FamX × Nat)
  /-- archived int64 multipliers, one per instance -/
  mults : List Nat

namespace TermX

/-- Number of columns: one padding slot past the used columns keeps the
column map total and in range. -/
def ncols (T : TermX) : Nat := T.cols.length + 1

/-- The column map: position in `cols` (the padding slot for absent ones). -/
def colOf (T : TermX) (v : LpVarX) : Nat := T.cols.idxOf v

/-- Every column is in range. -/
theorem colOf_lt (T : TermX) (v : LpVarX) : T.colOf v < T.ncols :=
  idxOf_lt_succ T.cols v

/-- The literal rows of a terminal from a family-level literal-row generator. -/
def rowsOf (T : TermX) (lit : FamX → GraphData → Nat → RowX) :
    List (List (LpVarX × Int)) :=
  T.insts.map (fun e => (lit e.1 T.g e.2).terms)

/-- The literal right-hand sides. -/
def rhsOf (T : TermX) (lit : FamX → GraphData → Nat → RowX) : List Int :=
  T.insts.map (fun e => (lit e.1 T.g e.2).rhs)

/-- The literal Farkas core. -/
def coreOf (T : TermX) (lit : FamX → GraphData → Nat → RowX) : LpFarkasCoreCol :=
  coreOfRowsX T.colOf T.ncols (T.rowsOf lit) (T.rhsOf lit) T.mults

end TermX

/-- **Terminal soundness.**  If every literal row of the terminal is the
`.dat`-convention emitted row of the corresponding family instance, the
literal core passes the Farkas checker, and all variables are nonnegative at
a point satisfying every family's true linear statement, then there is no
such point. -/
theorem TermX.sound (T : TermX) (lit : FamX → GraphData → Nat → RowX)
    (hlit : ∀ (f : FamX) (g : GraphData) (i : Nat), lit f g i = rowOfDatX g T.p f i)
    (hncols : 0 < T.ncols)
    (hcheck : farkasCheckCol (T.coreOf lit) = true)
    (w : Nat → ℚ)
    (hpre : (∀ i, i < T.ncols → 0 ≤ w i) ∧
      (∀ e ∈ T.insts, semOfX T.g (fun v => w (T.colOf v)) e.1 e.2)) :
    False := by
  set P : LpVarX → ℚ := fun v => w (T.colOf v) with hP
  have hcol : ∀ r ∈ T.rowsOf lit, ∀ j < r.length, T.colOf (r.getD j rowDefX).1 < T.ncols := by
    intro r hr j hj
    exact T.colOf_lt _
  have hrows : T.rowsOf lit =
      T.insts.map (fun e => (rowOfDatX T.g T.p e.1 e.2).terms) := by
    unfold TermX.rowsOf
    simp only [hlit]
  have hrhs : T.rhsOf lit =
      T.insts.map (fun e => (rowOfDatX T.g T.p e.1 e.2).rhs) := by
    unfold TermX.rhsOf
    simp only [hlit]
  have hlen : (T.rowsOf lit).length = (T.rhsOf lit).length := by
    rw [hrows, hrhs]; simp
  refine sparseCheck_soundX T.colOf T.ncols (T.rowsOf lit) (T.rhsOf lit) T.mults
    hncols hcol hcheck w ?_
  intro j hj
  have hjl : j < T.insts.length := by
    rw [← List.length_map (f := fun e => (rowOfDatX T.g T.p e.1 e.2).terms)]
    rw [← hrows]
    simpa only [TermX.rowsOf, List.length_map] using hj
  rw [hrows]
  rw [getD_map_of_ltX T.insts
    (fun e => (rowOfDatX T.g T.p e.1 e.2).terms) [] _ hjl]
  rw [hrhs]
  rw [getD_map_of_ltX T.insts
    (fun e => (rowOfDatX T.g T.p e.1 e.2).rhs) 0 _ hjl]
  have hmem : T.insts.getD j (FamX.main, 0) ∈ T.insts := getD_memX hjl
  have hsem : semOfX T.g P (T.insts.getD j (FamX.main, 0)).1
      (T.insts.getD j (FamX.main, 0)).2 := hpre.2 _ hmem
  have hnn : ∀ v, 0 ≤ P v := by
    intro v
    exact hpre.1 _ (T.colOf_lt v)
  have hrow := rowValidOfDatX T.g T.p _ _ P hnn hsem
  rw [rowSatX] at hrow
  rw [lsum_eq_sparseSumX] at hrow
  exact hrow

end Kepler.Text.LP.G5
