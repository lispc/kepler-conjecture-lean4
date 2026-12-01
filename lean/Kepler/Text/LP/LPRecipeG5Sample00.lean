/-
  LpG5Sample00 — the first complete G5 terminal certificate: sample_00
  (`easy_4.dat #58 t0000`, canonical id `"105844038257_t0000"`, p = 3).

  This is the pilot terminal of `lp-recipe-pilot-w1` re-assembled through the
  G5 bridge (`LpG5Bridge`):

  * the core is **computed** from the graph data (W1 list functions) and the
    recipe: `sample00Rows`/`sample00Rhs` are `rowOf g00 3 fam i` (outward
    rounding of the family model row) — no literal 96×150 matrix;
  * `sample00_check : farkasCheckCol sample00Core = true` by kernel `decide`;
  * `sample00_rowsValid` proves the row system valid at any point satisfying
    the LP model rows (`Sample00Sem`, the LP-HL `head.mod`/`body.mod`
    semantic instances) — the recipe-level `hrows` hypothesis of the pilot is
    gone;
  * `sample00_terminal_complete` is the complete terminal: checker PASS ∧
    (semantics ∧ contravening ⇒ False), zero proof hypotheses, zero sorry.
-/
import Kepler.Text.LP.LPRecipeG5Bridge

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace Kepler.Text.LP.G5

open Kepler.Text.LP

/-! ## §1 Graph data (sample_00 = graph 105844038257) -/

/-- sample_00's face cycles (the `.dat` hypermap string token 0 dropped). -/
def faces00 : List (List Nat) :=
  [[0, 1, 2, 3, 4], [0, 4, 5], [5, 4, 3], [5, 3, 6, 7], [6, 3, 2, 8],
   [8, 2, 1], [8, 1, 9], [9, 1, 10], [10, 1, 0], [10, 0, 5, 7, 11],
   [9, 10, 11], [7, 6, 12], [12, 6, 8], [12, 8, 9], [12, 9, 11], [11, 7, 12]]

/-- The graph data of sample_00. -/
def g00 : GraphData := { faces := faces00 }

/-- W1 structure fact: 54 darts. -/
theorem g00_darts : g00.darts.length = 54 := by decide

/-- W1 structure fact: 36 triangle darts. -/
theorem g00_darts3 : (g00.dartsK 3).length = 36 := by decide

/-- W1 structure fact: 8 quad darts. -/
theorem g00_darts4 : (g00.dartsK 4).length = 8 := by decide

/-- W1 structure fact: 10 pentagon darts. -/
theorem g00_darts5 : (g00.dartsK 5).length = 10 := by decide

/-- W1 structure fact: keep-last node order (U-1 semantics). -/
theorem g00_elements : g00.elements = [4, 3, 2, 1, 0, 5, 10, 6, 8, 9, 11, 7, 12] := by
  decide

/-- W1 structure fact: node 4's dart table. -/
theorem g00_node4 : g00.nodeDarts 4 = [(4, 0), (4, 5), (4, 3)] := by decide

/-- W1 structure fact: node 8's dart table. -/
theorem g00_node8 :
    g00.nodeDarts 8 = [(8, 6), (8, 2), (8, 1), (8, 12), (8, 9)] := by decide

/-! ## §2 Column enumeration (sample_00 variable set, 150 columns) -/

/-- sample_00's variable enumeration: azim/rhazim over darts, rho/tau/ln over
nodes/faces.  (Column order is irrelevant to the checker; this order matches
the pilot's 150-column full enumeration.) -/
def sample00Vars : List LpVar :=
  (g00.darts.map LpVar.azim) ++ (g00.darts.map LpVar.rhazim) ++
    (g00.elements.map LpVar.rho) ++
    ((List.range g00.faces.length).map LpVar.tau) ++
    (g00.elements.map LpVar.ln)

/-- sample_00's column map. -/
def colOf (v : LpVar) : Nat := sample00Vars.idxOf v

theorem sample00Vars_length : sample00Vars.length = 150 := by decide

/-! ## §3 Recipe (family × instance indices × int64 multipliers) -/

/-- One recipe entry: family + parallel instance indices / multipliers. -/
structure Inst where
  /-- family -/
  fam : Fam
  /-- instance indices -/
  idxs : List Nat
  /-- int64 multipliers (parallel to `idxs`) -/
  mults : List Nat

/-- The constraint segment of sample_00 (12 entries). -/
def sample00Constr : List Inst :=
  [ ⟨.azim_sum_neg, [0], [235]⟩,
    ⟨.azim_sum, [8], [568]⟩,
    ⟨.rhazim_sum, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
      [907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907]⟩,
    ⟨.tau_sum4_neg, [3, 4], [907, 907]⟩,
    ⟨.tau_sum5_neg, [0, 9], [907, 907]⟩,
    ⟨.tau_sum3_neg, [1, 2, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15],
      [907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907]⟩,
    ⟨.rho_def, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
      [5699, 5699, 5699, 5699, 5699, 5699, 5699, 5699, 5699, 5699, 5699, 5699, 5699]⟩,
    ⟨.tau4, [0, 4], [907, 157]⟩,
    ⟨.tau5, [0, 5], [907, 907]⟩,
    ⟨.ineq114, [1, 4], [907, 907]⟩,
    ⟨.ineq115, [6, 9, 26, 28], [907, 907, 907, 907]⟩,
    ⟨.ineq120, [7], [750]⟩]

/-- The target-variable segment of sample_00. -/
def sample00Targets : List Inst :=
  [ ⟨.ln_hi, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
      [2675, 2675, 2675, 2675, 2675, 2675, 2675, 2675, 2675, 2675, 2675, 2675, 2675]⟩]

/-- The variable-bound segment of sample_00. -/
def sample00Bounds : List Inst :=
  [ ⟨.azim_hi, [4, 6, 9, 18], [235000, 87, 87, 500]⟩,
    ⟨.azim_lo, [19, 22, 44, 46], [218, 218, 218, 218]⟩,
    ⟨.rho_hi, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
      [588, 588, 588, 588, 588, 588, 588, 588, 588, 588, 588, 588, 588]⟩,
    ⟨.tau_lo, [7, 8, 10, 11, 14, 15],
      [907000, 907000, 907000, 907000, 907000, 907000]⟩]

/-- The recipe (three segments concatenated). -/
def sample00Recipe : List Inst :=
  sample00Constr ++ sample00Targets ++ sample00Bounds

/-- Parallel index/multiplier lists (checked by `decide` below). -/
theorem sample00Recipe_parallel :
    sample00Recipe.all (fun e => e.idxs.length == e.mults.length) = true := by
  decide

/-! ## §4b p=3 literal row table (kernel-decidable instantiation of the
generic `rowOf`; each `row3<Fam>_spec` is the G5 `computeRow_sound` instance at
the terminal precision, proven by `norm_num` against the generic spec). -/

/-- p=3 literal row, family `azim_sum`. -/
def row3AzimSum (i : Nat) : Row :=
  { terms := (g00.nodeDarts (el g00 i)).map (fun d => (LpVar.azim d, 1000000)),
    rhs := 6284000 }

/-- G5 instance bridge at the terminal precision: the literal row is
the outward rounding of the family's model row (`computeRow_sound`, p=3). -/
theorem row3AzimSum_spec (i : Nat) :
    row3AzimSum i = emitRow (mulOf .azim_sum) 3 (modelOf g00 .azim_sum i) := by
  unfold row3AzimSum emitRow modelOf q10
  simp only [List.map_map]
  congr 1
  · apply List.map_congr_left
    intro d _
    norm_num [mulOf]
  · norm_num [mulOf, piM]

/-- Row validity from the family's semantic instance. -/
theorem rowValid3_azim_sum (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .azim_sum i) : rowSat P (row3AzimSum i) := by
  rw [row3AzimSum_spec]
  exact rowValidOf g00 3 .azim_sum i P hP h

/-- p=3 literal row, family `azim_sum_neg`. -/
def row3AzimSumNeg (i : Nat) : Row :=
  { terms := (g00.nodeDarts (el g00 i)).map (fun d => (LpVar.azim d, -1000000)),
    rhs := -6283000 }

/-- G5 instance bridge at the terminal precision: the literal row is
the outward rounding of the family's model row (`computeRow_sound`, p=3). -/
theorem row3AzimSumNeg_spec (i : Nat) :
    row3AzimSumNeg i = emitRow (mulOf .azim_sum_neg) 3 (modelOf g00 .azim_sum_neg i) := by
  unfold row3AzimSumNeg emitRow modelOf q10
  simp only [List.map_map]
  congr 1
  · apply List.map_congr_left
    intro d _
    norm_num [mulOf]
  · norm_num [mulOf, piM]

/-- Row validity from the family's semantic instance. -/
theorem rowValid3_azim_sum_neg (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .azim_sum_neg i) : rowSat P (row3AzimSumNeg i) := by
  rw [row3AzimSumNeg_spec]
  exact rowValidOf g00 3 .azim_sum_neg i P hP h

/-- p=3 literal row, family `rhazim_sum`. -/
def row3RhazimSum (i : Nat) : Row :=
  { terms := (LpVar.rho (el g00 i), -6284000) ::
      (g00.nodeDarts (el g00 i)).map (fun d => (LpVar.rhazim d, 1000000)),
    rhs := 0 }

/-- G5 instance bridge at the terminal precision: the literal row is
the outward rounding of the family's model row (`computeRow_sound`, p=3). -/
theorem row3RhazimSum_spec (i : Nat) :
    row3RhazimSum i = emitRow (mulOf .rhazim_sum) 3 (modelOf g00 .rhazim_sum i) := by
  unfold row3RhazimSum emitRow modelOf q10
  simp only [List.map_cons, List.map_map]
  congr 1
  · rw [List.cons.injEq]
    constructor
    · norm_num [mulOf, piM]
    · apply List.map_congr_left
      intro d _
      norm_num [mulOf]
  · norm_num [mulOf]

/-- Row validity from the family's semantic instance. -/
theorem rowValid3_rhazim_sum (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .rhazim_sum i) : rowSat P (row3RhazimSum i) := by
  rw [row3RhazimSum_spec]
  exact rowValidOf g00 3 .rhazim_sum i P hP h

/-- p=3 literal row, family `tau_sum4_neg`. -/
def row3TauSum4 (i : Nat) : Row :=
  { terms := (LpVar.tau i, 1000000) ::
      (pk g00 i).map (fun d => (LpVar.rhazim d, -1000000)),
    rhs := -7385000 }

/-- G5 instance bridge at the terminal precision: the literal row is
the outward rounding of the family's model row (`computeRow_sound`, p=3). -/
theorem row3TauSum4_spec (i : Nat) :
    row3TauSum4 i = emitRow (mulOf .tau_sum4_neg) 3 (modelOf g00 .tau_sum4_neg i) := by
  unfold row3TauSum4 emitRow modelOf q10
  simp only [List.map_cons, List.map_map]
  congr 1
  · rw [List.cons.injEq]
    constructor
    · norm_num [mulOf]
    · apply List.map_congr_left
      intro d _
      norm_num [mulOf]
  · norm_num [mulOf, piM, sol0M]

/-- Row validity from the family's semantic instance. -/
theorem rowValid3_tau_sum4_neg (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .tau_sum4_neg i) : rowSat P (row3TauSum4 i) := by
  rw [row3TauSum4_spec]
  exact rowValidOf g00 3 .tau_sum4_neg i P hP h

/-- p=3 literal row, family `tau_sum5_neg`. -/
def row3TauSum5 (i : Nat) : Row :=
  { terms := (LpVar.tau i, 1000000) ::
      (pk g00 i).map (fun d => (LpVar.rhazim d, -1000000)),
    rhs := -11078000 }

/-- G5 instance bridge at the terminal precision: the literal row is
the outward rounding of the family's model row (`computeRow_sound`, p=3). -/
theorem row3TauSum5_spec (i : Nat) :
    row3TauSum5 i = emitRow (mulOf .tau_sum5_neg) 3 (modelOf g00 .tau_sum5_neg i) := by
  unfold row3TauSum5 emitRow modelOf q10
  simp only [List.map_cons, List.map_map]
  congr 1
  · rw [List.cons.injEq]
    constructor
    · norm_num [mulOf]
    · apply List.map_congr_left
      intro d _
      norm_num [mulOf]
  · norm_num [mulOf, piM, sol0M]

/-- Row validity from the family's semantic instance. -/
theorem rowValid3_tau_sum5_neg (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .tau_sum5_neg i) : rowSat P (row3TauSum5 i) := by
  rw [row3TauSum5_spec]
  exact rowValidOf g00 3 .tau_sum5_neg i P hP h

/-- p=3 literal row, family `tau_sum3_neg`. -/
def row3TauSum3 (i : Nat) : Row :=
  { terms := (LpVar.tau i, 1000000) ::
      (pk g00 i).map (fun d => (LpVar.rhazim d, -1000000)),
    rhs := -3692000 }

/-- G5 instance bridge at the terminal precision: the literal row is
the outward rounding of the family's model row (`computeRow_sound`, p=3). -/
theorem row3TauSum3_spec (i : Nat) :
    row3TauSum3 i = emitRow (mulOf .tau_sum3_neg) 3 (modelOf g00 .tau_sum3_neg i) := by
  unfold row3TauSum3 emitRow modelOf q10
  simp only [List.map_cons, List.map_map]
  congr 1
  · rw [List.cons.injEq]
    constructor
    · norm_num [mulOf]
    · apply List.map_congr_left
      intro d _
      norm_num [mulOf]
  · norm_num [mulOf, piM, sol0M]

/-- Row validity from the family's semantic instance. -/
theorem rowValid3_tau_sum3_neg (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .tau_sum3_neg i) : rowSat P (row3TauSum3 i) := by
  rw [row3TauSum3_spec]
  exact rowValidOf g00 3 .tau_sum3_neg i P hP h

/-- p=3 literal row, family `rho_def`. -/
def row3RhoDef (i : Nat) : Row :=
  { terms := [(LpVar.rho (el g00 i), 1000000), (LpVar.ln (el g00 i), 175000)],
    rhs := 1176000 }

/-- G5 instance bridge at the terminal precision: the literal row is
the outward rounding of the family's model row (`computeRow_sound`, p=3). -/
theorem row3RhoDef_spec (i : Nat) :
    row3RhoDef i = emitRow (mulOf .rho_def) 3 (modelOf g00 .rho_def i) := by
  unfold row3RhoDef emitRow modelOf q10
  norm_num [mulOf, spiM, sol0M, piM]

/-- Row validity from the family's semantic instance. -/
theorem rowValid3_rho_def (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .rho_def i) : rowSat P (row3RhoDef i) := by
  rw [row3RhoDef_spec]
  exact rowValidOf g00 3 .rho_def i P hP h

/-- p=3 literal row, family `tau4`. -/
def row3Tau4 (i : Nat) : Row :=
  { terms := [(LpVar.tau (g00.faceOf (dk g00 4 i)), -1000000)], rhs := -206000 }

/-- G5 instance bridge at the terminal precision: the literal row is
the outward rounding of the family's model row (`computeRow_sound`, p=3). -/
theorem row3Tau4_spec (i : Nat) :
    row3Tau4 i = emitRow (mulOf .tau4) 3 (modelOf g00 .tau4 i) := by
  unfold row3Tau4 emitRow modelOf q10
  norm_num [mulOf]

/-- Row validity from the family's semantic instance. -/
theorem rowValid3_tau4 (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .tau4 i) : rowSat P (row3Tau4 i) := by
  rw [row3Tau4_spec]
  exact rowValidOf g00 3 .tau4 i P hP h

/-- p=3 literal row, family `tau5`. -/
def row3Tau5 (i : Nat) : Row :=
  { terms := [(LpVar.tau (g00.faceOf (dk g00 5 i)), -1000000)], rhs := -481000 }

/-- G5 instance bridge at the terminal precision: the literal row is
the outward rounding of the family's model row (`computeRow_sound`, p=3). -/
theorem row3Tau5_spec (i : Nat) :
    row3Tau5 i = emitRow (mulOf .tau5) 3 (modelOf g00 .tau5 i) := by
  unfold row3Tau5 emitRow modelOf q10
  norm_num [mulOf]

/-- Row validity from the family's semantic instance. -/
theorem rowValid3_tau5 (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .tau5 i) : rowSat P (row3Tau5 i) := by
  rw [row3Tau5_spec]
  exact rowValidOf g00 3 .tau5 i P hP h

/-- p=3 literal row, family `ineq114`. -/
def row3Ineq114 (i : Nat) : Row :=
  { terms := [(LpVar.tau (g00.faceOf (dk g00 3 i)), -1000000),
               (LpVar.azim (dk g00 3 i), 259000)],
    rhs := 320000 }

/-- G5 instance bridge at the terminal precision: the literal row is
the outward rounding of the family's model row (`computeRow_sound`, p=3). -/
theorem row3Ineq114_spec (i : Nat) :
    row3Ineq114 i = emitRow (mulOf .ineq114) 3 (modelOf g00 .ineq114 i) := by
  unfold row3Ineq114 emitRow modelOf q10
  norm_num [mulOf]

/-- Row validity from the family's semantic instance. -/
theorem rowValid3_ineq114 (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .ineq114 i) : rowSat P (row3Ineq114 i) := by
  rw [row3Ineq114_spec]
  exact rowValidOf g00 3 .ineq114 i P hP h

/-- p=3 literal row, family `ineq115`. -/
def row3Ineq115 (i : Nat) : Row :=
  { terms := [(LpVar.tau (g00.faceOf (dk g00 3 i)), -1000000),
               (LpVar.azim (dk g00 3 i), -626000)],
    rhs := -770000 }

/-- G5 instance bridge at the terminal precision: the literal row is
the outward rounding of the family's model row (`computeRow_sound`, p=3). -/
theorem row3Ineq115_spec (i : Nat) :
    row3Ineq115 i = emitRow (mulOf .ineq115) 3 (modelOf g00 .ineq115 i) := by
  unfold row3Ineq115 emitRow modelOf q10
  norm_num [mulOf]

/-- Row validity from the family's semantic instance. -/
theorem rowValid3_ineq115 (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .ineq115 i) : rowSat P (row3Ineq115 i) := by
  rw [row3Ineq115_spec]
  exact rowValidOf g00 3 .ineq115 i P hP h

/-- p=3 literal row, family `ineq120`. -/
def row3Ineq120 (i : Nat) : Row :=
  { terms := [(LpVar.tau (g00.faceOf (dk g00 4 i)), -1000000),
               (LpVar.azim (dk g00 4 i), -758000)],
    rhs := -1433000 }

/-- G5 instance bridge at the terminal precision: the literal row is
the outward rounding of the family's model row (`computeRow_sound`, p=3). -/
theorem row3Ineq120_spec (i : Nat) :
    row3Ineq120 i = emitRow (mulOf .ineq120) 3 (modelOf g00 .ineq120 i) := by
  unfold row3Ineq120 emitRow modelOf q10
  norm_num [mulOf]

/-- Row validity from the family's semantic instance. -/
theorem rowValid3_ineq120 (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .ineq120 i) : rowSat P (row3Ineq120 i) := by
  rw [row3Ineq120_spec]
  exact rowValidOf g00 3 .ineq120 i P hP h

/-- p=3 literal row, family `ln_hi`. -/
def row3LnHi (i : Nat) : Row :=
  { terms := [(LpVar.ln (el g00 i), 1000)], rhs := 1000 }

/-- G5 instance bridge at the terminal precision: the literal row is
the outward rounding of the family's model row (`computeRow_sound`, p=3). -/
theorem row3LnHi_spec (i : Nat) :
    row3LnHi i = emitRow (mulOf .ln_hi) 3 (modelOf g00 .ln_hi i) := by
  unfold row3LnHi emitRow modelOf q10
  norm_num [mulOf]

/-- Row validity from the family's semantic instance. -/
theorem rowValid3_ln_hi (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .ln_hi i) : rowSat P (row3LnHi i) := by
  rw [row3LnHi_spec]
  exact rowValidOf g00 3 .ln_hi i P hP h

/-- p=3 literal row, family `azim_hi`. -/
def row3AzimHi (i : Nat) : Row :=
  { terms := [(LpVar.azim (dr g00 i), 1000)], rhs := 3142 }

/-- G5 instance bridge at the terminal precision: the literal row is
the outward rounding of the family's model row (`computeRow_sound`, p=3). -/
theorem row3AzimHi_spec (i : Nat) :
    row3AzimHi i = emitRow (mulOf .azim_hi) 3 (modelOf g00 .azim_hi i) := by
  unfold row3AzimHi emitRow modelOf q10
  norm_num [mulOf, piM]

/-- Row validity from the family's semantic instance. -/
theorem rowValid3_azim_hi (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .azim_hi i) : rowSat P (row3AzimHi i) := by
  rw [row3AzimHi_spec]
  exact rowValidOf g00 3 .azim_hi i P hP h

/-- p=3 literal row, family `azim_lo`. -/
def row3AzimLo (i : Nat) : Row :=
  { terms := [(LpVar.azim (dr g00 i), -1000)], rhs := 0 }

/-- G5 instance bridge at the terminal precision: the literal row is
the outward rounding of the family's model row (`computeRow_sound`, p=3). -/
theorem row3AzimLo_spec (i : Nat) :
    row3AzimLo i = emitRow (mulOf .azim_lo) 3 (modelOf g00 .azim_lo i) := by
  unfold row3AzimLo emitRow modelOf q10
  norm_num [mulOf]

/-- Row validity from the family's semantic instance. -/
theorem rowValid3_azim_lo (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .azim_lo i) : rowSat P (row3AzimLo i) := by
  rw [row3AzimLo_spec]
  exact rowValidOf g00 3 .azim_lo i P hP h

/-- p=3 literal row, family `rho_hi`. -/
def row3RhoHi (i : Nat) : Row :=
  { terms := [(LpVar.rho (el g00 i), 1000)], rhs := 1176 }

/-- G5 instance bridge at the terminal precision: the literal row is
the outward rounding of the family's model row (`computeRow_sound`, p=3). -/
theorem row3RhoHi_spec (i : Nat) :
    row3RhoHi i = emitRow (mulOf .rho_hi) 3 (modelOf g00 .rho_hi i) := by
  unfold row3RhoHi emitRow modelOf q10
  norm_num [mulOf, spiM, sol0M, piM]

/-- Row validity from the family's semantic instance. -/
theorem rowValid3_rho_hi (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .rho_hi i) : rowSat P (row3RhoHi i) := by
  rw [row3RhoHi_spec]
  exact rowValidOf g00 3 .rho_hi i P hP h

/-- p=3 literal row, family `tau_lo`. -/
def row3TauLo (i : Nat) : Row :=
  { terms := [(LpVar.tau i, -1000)], rhs := 0 }

/-- G5 instance bridge at the terminal precision: the literal row is
the outward rounding of the family's model row (`computeRow_sound`, p=3). -/
theorem row3TauLo_spec (i : Nat) :
    row3TauLo i = emitRow (mulOf .tau_lo) 3 (modelOf g00 .tau_lo i) := by
  unfold row3TauLo emitRow modelOf q10
  norm_num [mulOf]

/-- Row validity from the family's semantic instance. -/
theorem rowValid3_tau_lo (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .tau_lo i) : rowSat P (row3TauLo i) := by
  rw [row3TauLo_spec]
  exact rowValidOf g00 3 .tau_lo i P hP h


/-! ## §4 Computed core and checker -/

/-- p=3 literal main row (`lnsum`, scale class 2). -/
def row3Main : Row :=
  { terms := (g00.elements).map (fun x => (LpVar.ln x, -1000000000)),
    rhs := -12000000000 }

/-- Main row spec: the literal main row is the outward rounding of the model
main row (`12 ≤ Σln` contravening form). -/
theorem row3Main_spec : row3Main = mainRow g00 3 := by
  unfold row3Main mainRow emitRow q10
  simp only [List.map_map]
  congr 1
  · apply List.map_congr_left
    intro x _
    norm_num
  · norm_num

/-- Main row validity from the contravening condition. -/
theorem rowValid3_main (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : 12 ≤ ls P (g00.elements.map LpVar.ln)) : rowSat P row3Main := by
  rw [row3Main_spec]
  exact mainRow_valid g00 3 P hP h

/-- Terminal row dispatch: p=3 literal rows for the 17 sample_00 families
(unused families map to the empty row; `decide` never touches them). -/
def segRow : Fam → Nat → Row
  | .azim_sum, i => row3AzimSum i
  | .azim_sum_neg, i => row3AzimSumNeg i
  | .rhazim_sum, i => row3RhazimSum i
  | .tau_sum4_neg, i => row3TauSum4 i
  | .tau_sum5_neg, i => row3TauSum5 i
  | .tau_sum3_neg, i => row3TauSum3 i
  | .rho_def, i => row3RhoDef i
  | .tau4, i => row3Tau4 i
  | .tau5, i => row3Tau5 i
  | .ineq114, i => row3Ineq114 i
  | .ineq115, i => row3Ineq115 i
  | .ineq120, i => row3Ineq120 i
  | .ln_hi, i => row3LnHi i
  | .azim_hi, i => row3AzimHi i
  | .azim_lo, i => row3AzimLo i
  | .rho_hi, i => row3RhoHi i
  | .tau_lo, i => row3TauLo i
  | _, _ => { terms := [], rhs := 0 }

/-- Emitted rows of a recipe segment (p=3 literal instantiation). -/
def segRows (l : List Inst) : List Row :=
  l.flatMap (fun e => e.idxs.map (fun i => segRow e.fam i))

/-- Multipliers of a recipe segment. -/
def segMults (l : List Inst) : List Nat :=
  l.flatMap (fun e => e.mults)

theorem segRows_append (l1 l2 : List Inst) :
    segRows (l1 ++ l2) = segRows l1 ++ segRows l2 := by
  simp only [segRows, List.flatMap_append]

theorem segMults_append (l1 l2 : List Inst) :
    segMults (l1 ++ l2) = segMults l1 ++ segMults l2 := by
  simp only [segMults, List.flatMap_append]

/-- sample_00's emitted rows (96 rows: 95 recipe rows + main row). -/
def sample00Rows : List Row :=
  segRows sample00Recipe ++ [row3Main]

/-- sample_00's emitted sparse row terms. -/
def sample00Terms : List (List (LpVar × Int)) :=
  sample00Rows.map (fun r => r.terms)

/-- sample_00's emitted rhs vector. -/
def sample00Rhs : List Int :=
  sample00Rows.map (fun r => r.rhs)

/-- sample_00's multiplier vector. -/
def sample00Mults : List Nat :=
  segMults sample00Recipe ++ [1]

/-- Dot product of a multiplier vector with an rhs vector. -/
def dot : List Nat → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | m :: ms, r :: rs => (m : Int) * r + dot ms rs

/-- The dense Farkas core, scattered from the computed sparse rows. -/
def sample00Core : LpFarkasCoreCol :=
  coreOfRows colOf 150 sample00Terms sample00Rhs sample00Mults

/-- Row count = 96 (pilot count). -/
theorem sample00Rows_length : sample00Rows.length = 96 := by decide

/-- Cross-check with the pilot/scale-lane certificate: the computed system's
Farkas residual (weighted rhs sum) is exactly the reference value
`-51,786,948` (order-independent). -/
theorem sample00_residual : dot sample00Mults sample00Rhs = -51786948 := by decide

/-- The computed multiplier vector has the recipe's 96 entries. -/
theorem sample00Mults_length : sample00Mults.length = 96 := by decide

/-- Row/rhs/multiplier vectors are parallel. -/
theorem sample00_lengths : sample00Rows.length = sample00Rhs.length := by decide

/-- Column values stay in range (`colOf` in-range discipline). -/
theorem sample00_hcol :
    ∀ r ∈ sample00Terms, ∀ j < r.length, colOf (r.getD j rowDef).1 < 150 := by
  decide

/-- **Terminal arithmetic gate**: the kernel `farkasCheckCol` passes on the
computed core (columns cancel, rhs sum negative). -/
theorem sample00_check : farkasCheckCol sample00Core = true := by decide

/-- Checker alias (R1 minimal spec name). -/
def checkRecipe (c : LpFarkasCoreCol) : Bool := farkasCheckCol c

/-- Checker soundness, reused from `LPFarkas.lean:439`. -/
theorem checkRecipe_sound (c : LpFarkasCoreCol) (h : checkRecipe c = true) (w : Nat → ℚ) :
    ¬ ∀ j < c.rhs.length,
      (∑ i ∈ Finset.range c.nvars, ((c.cols.getD i []).getD j 0 : ℚ) * w i)
        ≤ ((c.rhs.getD j 0 : ℚ)) :=
  farkasCheckCol_sound c h w

/-! ## §5 Semantics (LP model rows at the graph's canonical sets) -/

/-- The semantic instance premises of sample_00: every recipe row's true
linear expression instance (LP-HL `head.mod`/`body.mod` model rows, with the
model's exact rational `pi`/`sol0`) plus variable nonnegativity. -/
structure Sample00Sem (P : LpVar → ℚ) : Prop where
  /-- LP domain: all variables are nonnegative -/
  nonneg : ∀ v, 0 ≤ P v
  /-- `azim_sum_neg[0]`: node 4 fan sum `= 2π` -/
  azimSumNeg : ∀ i ∈ [0], semOf g00 P .azim_sum_neg i
  /-- `azim_sum[8]`: node 8 fan sum `= 2π` -/
  azimSum : ∀ i ∈ [8], semOf g00 P .azim_sum i
  /-- `rhazim_sum`: `Σ rhazim = 2π·rho` at all 13 nodes -/
  rhazimSum : ∀ i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
    semOf g00 P .rhazim_sum i
  /-- `tau_sum4_neg` at faces 3, 4 -/
  tauSum4 : ∀ i ∈ [3, 4], semOf g00 P .tau_sum4_neg i
  /-- `tau_sum5_neg` at faces 0, 9 -/
  tauSum5 : ∀ i ∈ [0, 9], semOf g00 P .tau_sum5_neg i
  /-- `tau_sum3_neg` at the 12 triangle faces -/
  tauSum3 : ∀ i ∈ [1, 2, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15],
    semOf g00 P .tau_sum3_neg i
  /-- `rho_def`: `rho = (1 + sol0/π) − ln·sol0/π` -/
  rhoDef : ∀ i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], semOf g00 P .rho_def i
  /-- `tau4`: `0.206 ≤ tau` -/
  tau4 : ∀ i ∈ [0, 4], semOf g00 P .tau4 i
  /-- `tau5`: `0.4819 ≤ tau` -/
  tau5 : ∀ i ∈ [0, 5], semOf g00 P .tau5 i
  /-- `ineq114`: `tau − 0.259·azim + 0.32 ≥ 0` -/
  ineq114 : ∀ i ∈ [1, 4], semOf g00 P .ineq114 i
  /-- `ineq115`: `tau + 0.626·azim − 0.77 ≥ 0` -/
  ineq115 : ∀ i ∈ [6, 9, 26, 28], semOf g00 P .ineq115 i
  /-- `ineq120`: `tau + 0.7573·azim − 1.433 ≥ 0` -/
  ineq120 : ∀ i ∈ [7], semOf g00 P .ineq120 i
  /-- `ln_hi`: `ln ≤ 1` -/
  lnHi : ∀ i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], semOf g00 P .ln_hi i
  /-- `azim_hi`: `azim ≤ π` -/
  azimHi : ∀ i ∈ [4, 6, 9, 18], semOf g00 P .azim_hi i
  /-- `azim_lo`: `0 ≤ azim` -/
  azimLo : ∀ i ∈ [19, 22, 44, 46], semOf g00 P .azim_lo i
  /-- `rho_hi`: `rho ≤ 1 + sol0/π` -/
  rhoHi : ∀ i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], semOf g00 P .rho_hi i
  /-- `tau_lo`: `0 ≤ tau` -/
  tauLo : ∀ i ∈ [7, 8, 10, 11, 14, 15], semOf g00 P .tau_lo i
  /-- contravening: `12 ≤ Σ ln` (the main row) -/
  main : 12 ≤ ls P (g00.elements.map LpVar.ln)

/-! ## §6 Row validity (rowsValid from hypothesis to theorem) -/

/-- All rows in a list are satisfied. -/
theorem RowsSat.append {P : LpVar → ℚ} {l1 l2 : List Row}
    (h1 : RowsSat P l1) (h2 : RowsSat P l2) : RowsSat P (l1 ++ l2) := by
  intro r hr
  rw [List.mem_append] at hr
  exact hr.elim (h1 r) (h2 r)

/-- Rows satisfaction of a `flatMap` from per-entry satisfaction. -/
theorem RowsSat.flatMap {α : Type} {P : LpVar → ℚ} {l : List α} {F : α → List Row}
    (h : ∀ a ∈ l, RowsSat P (F a)) : RowsSat P (l.flatMap F) := by
  intro r hr
  rw [List.mem_flatMap] at hr
  obtain ⟨a, ha, hra⟩ := hr
  exact h a ha r hra

/-- Rows satisfaction of a singleton. -/
theorem RowsSat.singleton {P : LpVar → ℚ} {r : Row} (h : rowSat P r) :
    RowsSat P [r] := by
  intro r' hr
  rw [List.mem_singleton] at hr
  exact hr ▸ h

/-- Rows satisfaction of a mapped p=3 instance list from per-instance validity. -/
theorem RowsSat.map_segRow {f : Fam} {idxs : List Nat} {P : LpVar → ℚ}
    (h : ∀ i ∈ idxs, rowSat P (segRow f i)) :
    RowsSat P (idxs.map (fun i => segRow f i)) := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  exact h i hi

/-- The constraint segment's rows are satisfied. -/
theorem sample00Constr_rowsSat (P : LpVar → ℚ) (h : Sample00Sem P) :
    RowsSat P (segRows sample00Constr) := by
  refine RowsSat.flatMap (fun e he => ?_)
  simp only [sample00Constr, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact RowsSat.map_segRow (fun i hi => rowValid3_azim_sum_neg i P h.nonneg (h.azimSumNeg i hi))
  · exact RowsSat.map_segRow (fun i hi => rowValid3_azim_sum i P h.nonneg (h.azimSum i hi))
  · exact RowsSat.map_segRow (fun i hi => rowValid3_rhazim_sum i P h.nonneg (h.rhazimSum i hi))
  · exact RowsSat.map_segRow (fun i hi => rowValid3_tau_sum4_neg i P h.nonneg (h.tauSum4 i hi))
  · exact RowsSat.map_segRow (fun i hi => rowValid3_tau_sum5_neg i P h.nonneg (h.tauSum5 i hi))
  · exact RowsSat.map_segRow (fun i hi => rowValid3_tau_sum3_neg i P h.nonneg (h.tauSum3 i hi))
  · exact RowsSat.map_segRow (fun i hi => rowValid3_rho_def i P h.nonneg (h.rhoDef i hi))
  · exact RowsSat.map_segRow (fun i hi => rowValid3_tau4 i P h.nonneg (h.tau4 i hi))
  · exact RowsSat.map_segRow (fun i hi => rowValid3_tau5 i P h.nonneg (h.tau5 i hi))
  · exact RowsSat.map_segRow (fun i hi => rowValid3_ineq114 i P h.nonneg (h.ineq114 i hi))
  · exact RowsSat.map_segRow (fun i hi => rowValid3_ineq115 i P h.nonneg (h.ineq115 i hi))
  · exact RowsSat.map_segRow (fun i hi => rowValid3_ineq120 i P h.nonneg (h.ineq120 i hi))

/-- The target segment's rows are satisfied. -/
theorem sample00Targets_rowsSat (P : LpVar → ℚ) (h : Sample00Sem P) :
    RowsSat P (segRows sample00Targets) := by
  refine RowsSat.flatMap (fun e he => ?_)
  simp only [sample00Targets, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl
  exact RowsSat.map_segRow (fun i hi => rowValid3_ln_hi i P h.nonneg (h.lnHi i hi))

/-- The bound segment's rows are satisfied. -/
theorem sample00Bounds_rowsSat (P : LpVar → ℚ) (h : Sample00Sem P) :
    RowsSat P (segRows sample00Bounds) := by
  refine RowsSat.flatMap (fun e he => ?_)
  simp only [sample00Bounds, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact RowsSat.map_segRow (fun i hi => rowValid3_azim_hi i P h.nonneg (h.azimHi i hi))
  · exact RowsSat.map_segRow (fun i hi => rowValid3_azim_lo i P h.nonneg (h.azimLo i hi))
  · exact RowsSat.map_segRow (fun i hi => rowValid3_rho_hi i P h.nonneg (h.rhoHi i hi))
  · exact RowsSat.map_segRow (fun i hi => rowValid3_tau_lo i P h.nonneg (h.tauLo i hi))

/-- **rowsValid** (pilot's named hypothesis, now a proved predicate): at every
point satisfying the LP model rows and the contravening condition, all emitted
rows of sample_00 are satisfied. -/
def sample00RowsValid : Prop :=
  ∀ (w : Nat → ℚ), Sample00Sem (fun v => w (colOf v)) → RowsSatisfy sample00Core w

/-- `rowsValid` of sample_00, proved (was the pilot's explicit `hrows`). -/
theorem sample00_rowsValid : sample00RowsValid := by
  intro w hsem
  have hrows : RowsSat (fun v => w (colOf v)) sample00Rows := by
    unfold sample00Rows sample00Recipe
    rw [segRows_append, segRows_append]
    exact RowsSat.append (RowsSat.append (RowsSat.append
      (sample00Constr_rowsSat _ hsem) (sample00Targets_rowsSat _ hsem))
      (sample00Bounds_rowsSat _ hsem))
      (RowsSat.singleton (rowValid3_main _ hsem.nonneg hsem.main))
  -- sparse satisfaction from rowSat
  have hsat : ∀ j < sample00Terms.length,
      sparseSum (fun v => w (colOf v)) (sample00Terms.getD j []) ≤ (sample00Rhs.getD j 0 : ℚ) := by
    intro j hj
    have hjR : j < sample00Rows.length := by
      rw [show sample00Rows.length = sample00Terms.length from by decide]; exact hj
    have hmem : sample00Rows.getD j row3Main ∈ sample00Rows := getD_mem hjR
    have hrow := hrows (sample00Rows.getD j row3Main) hmem
    rw [rowSat_iff_sparse] at hrow
    unfold sample00Terms sample00Rhs
    rw [getD_map_of_lt sample00Rows (fun r => r.terms) [] row3Main hjR]
    rw [getD_map_of_lt sample00Rows (fun r => r.rhs) 0 row3Main hjR]
    exact hrow
  exact (rowsSatisfy_iff_sparse colOf 150 sample00Terms sample00Rhs sample00Mults w
    sample00_hcol sample00_lengths).2 hsat

/-- **The complete terminal soundness**: semantics + contravening is false. -/
def sample00Sound : Prop :=
  ∀ (w : Nat → ℚ), Sample00Sem (fun v => w (colOf v)) →
    (12 ≤ ls (fun v => w (colOf v)) (g00.elements.map LpVar.ln)) → False

/-- The Farkas contradiction from the computed sparse rows. -/
theorem sample00_sparse_unsat (w : Nat → ℚ)
    (h : ∀ j < sample00Terms.length,
      sparseSum (fun v => w (colOf v)) (sample00Terms.getD j []) ≤ (sample00Rhs.getD j 0 : ℚ)) :
    False :=
  sparseCheck_sound colOf 150 sample00Terms sample00Rhs sample00Mults (by decide)
    sample00_hcol sample00_check w (by
      intro j hj
      exact h j hj)

/-- **The first complete G5 terminal certificate**: kernel checker PASS plus
zero-hypothesis soundness (all semantic premises are LP model rows, not proof
gaps). -/
theorem sample00_terminal_complete :
    checkRecipe sample00Core = true ∧ sample00Sound := by
  refine ⟨sample00_check, ?_⟩
  intro w hsem hmain
  have hrowsValid := sample00_rowsValid w hsem
  have hsparse := (rowsSatisfy_iff_sparse colOf 150 sample00Terms sample00Rhs sample00Mults w
    sample00_hcol sample00_lengths).1 hrowsValid
  exact sample00_sparse_unsat w hsparse

end Kepler.Text.LP.G5
