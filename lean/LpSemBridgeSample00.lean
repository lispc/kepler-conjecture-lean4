/-
  LpSemBridgeSample00 — `.dat` certificate → Lean LP terminal semantics,
  sample_00 (`easy_4.dat #58 t0000`, p = 3), lane `lp-semantic-bridge-w1`.

  Object: the archived `.dat` Farkas certificate of the sample_00 terminal —
  the literal 96×104 sparse integer core with the `.dat` multiplier vector and
  the HOL `lnsum` main row — bridged to the **landed semantic terminal**
  `Kepler.Text.LP.G5.Sample00Sem` / `sample00Sound` (`LPRecipeG5Sample00.lean`).

  Three layers:

  1. **Arithmetic**: `emitRowDat_valid` (`LpSemKit`) is the `.dat` rounding
     convention (`⌊a·10^p⌋·10^(p·mul)`, `⌈b·10^(p(mul+1))⌉`) counterpart of
     the landed `emitRow_valid`.
  2. **Row alignment**: the 12 constraint families' literal `.dat` rows
     (`datRow3*`) are proved equal (generic in the instance index) to
     `rowOfDat g00 3 fam i` — the `.dat` emitted row of the landed model row
     `modelOf`.  The 5 bound/target families are the landed literal rows
     (`row3*`), where the two rounding conventions coincide
     (`emitRowDat_zero`).
  3. **Assembly**: the literal core `datCore` (`.dat` rows + `.dat` multipliers)
     is proved **equal by kernel `decide`** to the previous lane's decoded
     packed `.dat` certificate (`LpPackedSample00.core`), the checker passes,
     and every row is semantically valid at any point satisfying `Sample00Sem`.
     Hence `Sample00Sem` + the contravening condition is contradictory.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`; the only `decide`s
  are on literal Int data (checker + data alignment).  The landed definitions
  and the landed terminal statement are untouched; this module is purely
  additive.
-/
import Kepler.LP.LPRecipeG5Sample00
import Kepler.LP.Legacy.LpSemKit
import Kepler.LP.Legacy.LpSparseCheck
import Kepler.LP.Legacy.LpPackedCheck
import LpPackedSample00

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Kepler.Text.LP.G5

open Kepler.Text.LP

/-! ## §1 The `.dat` core columns as `LpVar`s (`.dat` order) -/

/-- The 104 `.dat` core columns as `LpVar`s, in `.dat` order
(qty order, instance = dart position / node label / face index). -/
def datCols : List LpVar := [
  LpVar.azim (4, 0), LpVar.azim (4, 5), LpVar.azim (4, 3), LpVar.azim (8, 6),
  LpVar.azim (8, 2), LpVar.azim (8, 1), LpVar.azim (8, 12), LpVar.azim (8, 9),
  LpVar.rhazim (0, 1), LpVar.rhazim (1, 2), LpVar.rhazim (2, 3), LpVar.rhazim (3, 4),
  LpVar.rhazim (4, 0), LpVar.rhazim (0, 4), LpVar.rhazim (4, 5), LpVar.rhazim (5, 0),
  LpVar.rhazim (5, 4), LpVar.rhazim (4, 3), LpVar.rhazim (3, 5), LpVar.rhazim (5, 3),
  LpVar.rhazim (3, 6), LpVar.rhazim (6, 7), LpVar.rhazim (7, 5), LpVar.rhazim (6, 3),
  LpVar.rhazim (3, 2), LpVar.rhazim (2, 8), LpVar.rhazim (8, 6), LpVar.rhazim (8, 2),
  LpVar.rhazim (2, 1), LpVar.rhazim (1, 8), LpVar.rhazim (8, 1), LpVar.rhazim (1, 9),
  LpVar.rhazim (9, 8), LpVar.rhazim (9, 1), LpVar.rhazim (1, 10), LpVar.rhazim (10, 9),
  LpVar.rhazim (10, 1), LpVar.rhazim (1, 0), LpVar.rhazim (0, 10), LpVar.rhazim (10, 0),
  LpVar.rhazim (0, 5), LpVar.rhazim (5, 7), LpVar.rhazim (7, 11), LpVar.rhazim (11, 10),
  LpVar.rhazim (9, 10), LpVar.rhazim (10, 11), LpVar.rhazim (11, 9), LpVar.rhazim (7, 6),
  LpVar.rhazim (6, 12), LpVar.rhazim (12, 7), LpVar.rhazim (12, 6), LpVar.rhazim (6, 8),
  LpVar.rhazim (8, 12), LpVar.rhazim (12, 8), LpVar.rhazim (8, 9), LpVar.rhazim (9, 12),
  LpVar.rhazim (12, 9), LpVar.rhazim (9, 11), LpVar.rhazim (11, 12), LpVar.rhazim (11, 7),
  LpVar.rhazim (7, 12), LpVar.rhazim (12, 11), LpVar.ln 0, LpVar.ln 1,
  LpVar.ln 2, LpVar.ln 3, LpVar.ln 4, LpVar.ln 5,
  LpVar.ln 6, LpVar.ln 7, LpVar.ln 8, LpVar.ln 9,
  LpVar.ln 10, LpVar.ln 11, LpVar.ln 12, LpVar.rho 0,
  LpVar.rho 1, LpVar.rho 2, LpVar.rho 3, LpVar.rho 4,
  LpVar.rho 5, LpVar.rho 6, LpVar.rho 7, LpVar.rho 8,
  LpVar.rho 9, LpVar.rho 10, LpVar.rho 11, LpVar.rho 12,
  LpVar.tau 0, LpVar.tau 1, LpVar.tau 2, LpVar.tau 3,
  LpVar.tau 4, LpVar.tau 5, LpVar.tau 6, LpVar.tau 7,
  LpVar.tau 8, LpVar.tau 9, LpVar.tau 10, LpVar.tau 11,
  LpVar.tau 12, LpVar.tau 13, LpVar.tau 14, LpVar.tau 15
]


/-- The `.dat` column map: `LpVar` → `.dat` core column index. -/
def colOfDat (v : LpVar) : Nat := datCols.idxOf v

theorem datCols_length : datCols.length = 104 := by decide

/-! ## §2 Literal `.dat` rows for the 12 constraint families

Each row is the `.dat` emitted integer row (`⌊·⌋` coefficients at `10^(2p)`,
rhs `⌈·10^(2p)⌉`), with the model coefficients from `LPRecipeG5Bridge.modelOf`
and the `p = 3` literals verified against the archived certificate. -/

/-- `.dat` p=3 literal row, family `azim_sum_neg`. -/
def datRow3AzimSumNeg (i : Nat) : Row :=
  { terms := (g00.nodeDarts (el g00 i)).map (fun d => (LpVar.azim d, -1000000)),
    rhs := -6283185 }

theorem datRow3AzimSumNeg_spec (i : Nat) :
    datRow3AzimSumNeg i = rowOfDat g00 3 .azim_sum_neg i := by
  unfold datRow3AzimSumNeg rowOfDat emitRowDat modelOf q10
  simp only [List.map_map]
  congr 1
  · apply List.map_congr_left
    intro d _
    norm_num [mulOf]
  · norm_num [mulOf, piM]

/-- `.dat` p=3 literal row, family `azim_sum`. -/
def datRow3AzimSum (i : Nat) : Row :=
  { terms := (g00.nodeDarts (el g00 i)).map (fun d => (LpVar.azim d, 1000000)),
    rhs := 6283186 }

theorem datRow3AzimSum_spec (i : Nat) :
    datRow3AzimSum i = rowOfDat g00 3 .azim_sum i := by
  unfold datRow3AzimSum rowOfDat emitRowDat modelOf q10
  simp only [List.map_map]
  congr 1
  · apply List.map_congr_left
    intro d _
    norm_num [mulOf]
  · norm_num [mulOf, piM]

/-- `.dat` p=3 literal row, family `rhazim_sum`. -/
def datRow3RhazimSum (i : Nat) : Row :=
  { terms := (LpVar.rho (el g00 i), -6284000) ::
      (g00.nodeDarts (el g00 i)).map (fun d => (LpVar.rhazim d, 1000000)),
    rhs := 0 }

theorem datRow3RhazimSum_spec (i : Nat) :
    datRow3RhazimSum i = rowOfDat g00 3 .rhazim_sum i := by
  unfold datRow3RhazimSum rowOfDat emitRowDat modelOf q10
  simp only [List.map_cons, List.map_map]
  congr 1
  · rw [List.cons.injEq]
    constructor
    · norm_num [mulOf, piM]
    · apply List.map_congr_left
      intro d _
      norm_num [mulOf]
  · norm_num [mulOf]

/-- `.dat` p=3 literal row, family `tau_sum4_neg`. -/
def datRow3TauSum4Neg (i : Nat) : Row :=
  { terms := (LpVar.tau i, 1000000) ::
      (pk g00 i).map (fun d => (LpVar.rhazim d, -1000000)),
    rhs := -7385756 }

theorem datRow3TauSum4Neg_spec (i : Nat) :
    datRow3TauSum4Neg i = rowOfDat g00 3 .tau_sum4_neg i := by
  unfold datRow3TauSum4Neg rowOfDat emitRowDat modelOf q10
  simp only [List.map_cons, List.map_map]
  congr 1
  · rw [List.cons.injEq]
    constructor
    · norm_num [mulOf]
    · apply List.map_congr_left
      intro d _
      norm_num [mulOf]
  · norm_num [mulOf, piM, sol0M]

/-- `.dat` p=3 literal row, family `tau_sum5_neg`. -/
def datRow3TauSum5Neg (i : Nat) : Row :=
  { terms := (LpVar.tau i, 1000000) ::
      (pk g00 i).map (fun d => (LpVar.rhazim d, -1000000)),
    rhs := -11078634 }

theorem datRow3TauSum5Neg_spec (i : Nat) :
    datRow3TauSum5Neg i = rowOfDat g00 3 .tau_sum5_neg i := by
  unfold datRow3TauSum5Neg rowOfDat emitRowDat modelOf q10
  simp only [List.map_cons, List.map_map]
  congr 1
  · rw [List.cons.injEq]
    constructor
    · norm_num [mulOf]
    · apply List.map_congr_left
      intro d _
      norm_num [mulOf]
  · norm_num [mulOf, piM, sol0M]

/-- `.dat` p=3 literal row, family `tau_sum3_neg`. -/
def datRow3TauSum3Neg (i : Nat) : Row :=
  { terms := (LpVar.tau i, 1000000) ::
      (pk g00 i).map (fun d => (LpVar.rhazim d, -1000000)),
    rhs := -3692878 }

theorem datRow3TauSum3Neg_spec (i : Nat) :
    datRow3TauSum3Neg i = rowOfDat g00 3 .tau_sum3_neg i := by
  unfold datRow3TauSum3Neg rowOfDat emitRowDat modelOf q10
  simp only [List.map_cons, List.map_map]
  congr 1
  · rw [List.cons.injEq]
    constructor
    · norm_num [mulOf]
    · apply List.map_congr_left
      intro d _
      norm_num [mulOf]
  · norm_num [mulOf, piM, sol0M]

/-- `.dat` p=3 literal row, family `rho_def`. -/
def datRow3RhoDef (i : Nat) : Row :=
  { terms := [(LpVar.rho (el g00 i), 1000000), (LpVar.ln (el g00 i), 175000)],
    rhs := 1175480 }

theorem datRow3RhoDef_spec (i : Nat) :
    datRow3RhoDef i = rowOfDat g00 3 .rho_def i := by
  unfold datRow3RhoDef rowOfDat emitRowDat modelOf q10
  simp only [List.map_cons, List.map_nil]
  congr 1
  · rw [List.cons.injEq]
    constructor
    · norm_num [mulOf]
    · rw [List.cons.injEq]
      constructor
      · norm_num [mulOf, spiM, sol0M, piM]
      · norm_num [spiM, sol0M, piM]
  · norm_num [mulOf, spiM, sol0M, piM]

/-- `.dat` p=3 literal row, family `tau4`. -/
def datRow3Tau4 (i : Nat) : Row :=
  { terms := [(LpVar.tau (g00.faceOf (dk g00 4 i)), -1000000)], rhs := -206000 }

theorem datRow3Tau4_spec (i : Nat) :
    datRow3Tau4 i = rowOfDat g00 3 .tau4 i := by
  unfold datRow3Tau4 rowOfDat emitRowDat modelOf q10
  simp only [List.map_cons, List.map_nil]
  congr 1
  · rw [List.cons.injEq]
    constructor
    · norm_num [mulOf]
    · norm_num
  · norm_num [mulOf]

/-- `.dat` p=3 literal row, family `tau5`. -/
def datRow3Tau5 (i : Nat) : Row :=
  { terms := [(LpVar.tau (g00.faceOf (dk g00 5 i)), -1000000)], rhs := -481900 }

theorem datRow3Tau5_spec (i : Nat) :
    datRow3Tau5 i = rowOfDat g00 3 .tau5 i := by
  unfold datRow3Tau5 rowOfDat emitRowDat modelOf q10
  simp only [List.map_cons, List.map_nil]
  congr 1
  · rw [List.cons.injEq]
    constructor
    · norm_num [mulOf]
    · norm_num
  · norm_num [mulOf]

/-- `.dat` p=3 literal row, family `ineq114`. -/
def datRow3Ineq114 (i : Nat) : Row :=
  { terms := [(LpVar.tau (g00.faceOf (dk g00 3 i)), -1000000),
      (LpVar.azim (dk g00 3 i), 259000)], rhs := 320000 }

theorem datRow3Ineq114_spec (i : Nat) :
    datRow3Ineq114 i = rowOfDat g00 3 .ineq114 i := by
  unfold datRow3Ineq114 rowOfDat emitRowDat modelOf q10
  simp only [List.map_cons, List.map_nil]
  congr 1
  · rw [List.cons.injEq]
    constructor
    · norm_num [mulOf]
    · rw [List.cons.injEq]
      constructor
      · norm_num [mulOf]
      · norm_num
  · norm_num [mulOf]

/-- `.dat` p=3 literal row, family `ineq115`. -/
def datRow3Ineq115 (i : Nat) : Row :=
  { terms := [(LpVar.tau (g00.faceOf (dk g00 3 i)), -1000000),
      (LpVar.azim (dk g00 3 i), -626000)], rhs := -770000 }

theorem datRow3Ineq115_spec (i : Nat) :
    datRow3Ineq115 i = rowOfDat g00 3 .ineq115 i := by
  unfold datRow3Ineq115 rowOfDat emitRowDat modelOf q10
  simp only [List.map_cons, List.map_nil]
  congr 1
  · rw [List.cons.injEq]
    constructor
    · norm_num [mulOf]
    · rw [List.cons.injEq]
      constructor
      · norm_num [mulOf]
      · norm_num
  · norm_num [mulOf]

/-- `.dat` p=3 literal row, family `ineq120`. -/
def datRow3Ineq120 (i : Nat) : Row :=
  { terms := [(LpVar.tau (g00.faceOf (dk g00 4 i)), -1000000),
      (LpVar.azim (dk g00 4 i), -758000)], rhs := -1433000 }

theorem datRow3Ineq120_spec (i : Nat) :
    datRow3Ineq120 i = rowOfDat g00 3 .ineq120 i := by
  unfold datRow3Ineq120 rowOfDat emitRowDat modelOf q10
  simp only [List.map_cons, List.map_nil]
  congr 1
  · rw [List.cons.injEq]
    constructor
    · norm_num [mulOf]
    · rw [List.cons.injEq]
      constructor
      · norm_num [mulOf]
      · norm_num
  · norm_num [mulOf]

/-! ## §3 Per-family row validity (`.dat` rows) -/

theorem rowValidDat3_azim_sum_neg (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .azim_sum_neg i) : rowSat P (datRow3AzimSumNeg i) := by
  rw [datRow3AzimSumNeg_spec]
  exact rowValidOfDat g00 3 .azim_sum_neg i P hP h

theorem rowValidDat3_azim_sum (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .azim_sum i) : rowSat P (datRow3AzimSum i) := by
  rw [datRow3AzimSum_spec]
  exact rowValidOfDat g00 3 .azim_sum i P hP h

theorem rowValidDat3_rhazim_sum (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .rhazim_sum i) : rowSat P (datRow3RhazimSum i) := by
  rw [datRow3RhazimSum_spec]
  exact rowValidOfDat g00 3 .rhazim_sum i P hP h

theorem rowValidDat3_tau_sum4_neg (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .tau_sum4_neg i) : rowSat P (datRow3TauSum4Neg i) := by
  rw [datRow3TauSum4Neg_spec]
  exact rowValidOfDat g00 3 .tau_sum4_neg i P hP h

theorem rowValidDat3_tau_sum5_neg (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .tau_sum5_neg i) : rowSat P (datRow3TauSum5Neg i) := by
  rw [datRow3TauSum5Neg_spec]
  exact rowValidOfDat g00 3 .tau_sum5_neg i P hP h

theorem rowValidDat3_tau_sum3_neg (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .tau_sum3_neg i) : rowSat P (datRow3TauSum3Neg i) := by
  rw [datRow3TauSum3Neg_spec]
  exact rowValidOfDat g00 3 .tau_sum3_neg i P hP h

theorem rowValidDat3_rho_def (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .rho_def i) : rowSat P (datRow3RhoDef i) := by
  rw [datRow3RhoDef_spec]
  exact rowValidOfDat g00 3 .rho_def i P hP h

theorem rowValidDat3_tau4 (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .tau4 i) : rowSat P (datRow3Tau4 i) := by
  rw [datRow3Tau4_spec]
  exact rowValidOfDat g00 3 .tau4 i P hP h

theorem rowValidDat3_tau5 (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .tau5 i) : rowSat P (datRow3Tau5 i) := by
  rw [datRow3Tau5_spec]
  exact rowValidOfDat g00 3 .tau5 i P hP h

theorem rowValidDat3_ineq114 (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .ineq114 i) : rowSat P (datRow3Ineq114 i) := by
  rw [datRow3Ineq114_spec]
  exact rowValidOfDat g00 3 .ineq114 i P hP h

theorem rowValidDat3_ineq115 (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .ineq115 i) : rowSat P (datRow3Ineq115 i) := by
  rw [datRow3Ineq115_spec]
  exact rowValidOfDat g00 3 .ineq115 i P hP h

theorem rowValidDat3_ineq120 (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOf g00 P .ineq120 i) : rowSat P (datRow3Ineq120 i) := by
  rw [datRow3Ineq120_spec]
  exact rowValidOfDat g00 3 .ineq120 i P hP h

/-! ## §4 `.dat` row assembly (recipe order = archived `.dat` order) -/

/-- `.dat` row dispatch: the 12 constraint families get their `.dat` literal
rows; the 5 bound/target families reuse the landed literal rows (the two
rounding conventions coincide at scale class 0). -/
def datSegRow : Fam → Nat → Row
  | .azim_sum_neg, i => datRow3AzimSumNeg i
  | .azim_sum, i => datRow3AzimSum i
  | .rhazim_sum, i => datRow3RhazimSum i
  | .tau_sum4_neg, i => datRow3TauSum4Neg i
  | .tau_sum5_neg, i => datRow3TauSum5Neg i
  | .tau_sum3_neg, i => datRow3TauSum3Neg i
  | .rho_def, i => datRow3RhoDef i
  | .tau4, i => datRow3Tau4 i
  | .tau5, i => datRow3Tau5 i
  | .ineq114, i => datRow3Ineq114 i
  | .ineq115, i => datRow3Ineq115 i
  | .ineq120, i => datRow3Ineq120 i
  | .ln_hi, i => row3LnHi i
  | .azim_hi, i => row3AzimHi i
  | .azim_lo, i => row3AzimLo i
  | .rho_hi, i => row3RhoHi i
  | .tau_lo, i => row3TauLo i
  | _, _ => { terms := [], rhs := 0 }

/-- Emitted `.dat` rows of a recipe segment. -/
def datSegRows (l : List Inst) : List Row :=
  l.flatMap (fun e => e.idxs.map (fun i => datSegRow e.fam i))

/-- `RowsSat` of a mapped `.dat` instance list from per-instance validity. -/
theorem RowsSat.map_datSegRow {f : Fam} {idxs : List Nat} {P : LpVar → ℚ}
    (h : ∀ i ∈ idxs, rowSat P (datSegRow f i)) :
    RowsSat P (idxs.map (fun i => datSegRow f i)) := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  exact h i hi

/-- `.dat` segment rows append. -/
theorem datSegRows_append (l1 l2 : List Inst) :
    datSegRows (l1 ++ l2) = datSegRows l1 ++ datSegRows l2 := by
  simp only [datSegRows, List.flatMap_append]

/-- The `.dat` rows of sample_00: 95 recipe rows + the `lnsum` main row. -/
def datRows : List Row :=
  datSegRows sample00Recipe ++ [row3Main]

/-- `.dat` sparse row terms. -/
def datTerms : List (List (LpVar × Int)) := datRows.map (fun r => r.terms)

/-- `.dat` rhs vector. -/
def datRhs : List Int := datRows.map (fun r => r.rhs)

/-- The literal `.dat` core: `.dat` rows + `.dat` multipliers, 104 columns. -/
def datCore : LpFarkasCoreCol :=
  coreOfRows colOfDat 104 datTerms datRhs sample00Mults

theorem datRows_length : datRows.length = 96 := by decide

theorem datMults_length : sample00Mults.length = 96 := by decide

theorem datLengths : datTerms.length = datRhs.length := by decide

/-! ## §5 Data alignment: the literal core **is** the archived `.dat` core -/

/-- The literal `.dat` core equals the decoded packed `.dat` certificate
(`LpPackedSample00`, the previous lane's direct import of
`easy_4.dat #58 t0000`) component-wise — kernel `decide` on literal Int data. -/
theorem datCore_eq_packed :
    datCore.nvars = (LpSparseCheck.spToDense LpPackedSample00.core).nvars ∧
    datCore.cols = (LpSparseCheck.spToDense LpPackedSample00.core).cols ∧
    datCore.rhs = (LpSparseCheck.spToDense LpPackedSample00.core).rhs ∧
    datCore.mults = (LpSparseCheck.spToDense LpPackedSample00.core).mults := by
  decide

/-- **Checker PASS** on the phase-1 bridged `.dat` core, via the sparse
checker on the archived packed certificate (standard-three soundness). -/
theorem datCore_check : farkasCheckCol datCore = true := by
  have h := LpSparseCheck.farkasCheckSp_toDense LpPackedSample00.core
    (LpPackedSample00.core_check)
  obtain ⟨h1, h2, h3, h4⟩ := datCore_eq_packed
  unfold farkasCheckCol coreShapeCol at h ⊢
  rw [h1, h2, h3, h4]
  exact h

/-- Independent re-check of the literal core with the dense kernel checker. -/
theorem datCore_check_direct : farkasCheckCol datCore = true := by decide

/-! ## §6 Row validity and the terminal soundness -/

theorem datConstr_rowsSat (P : LpVar → ℚ) (h : Sample00Sem P) :
    RowsSat P (datSegRows sample00Constr) := by
  refine RowsSat.flatMap (fun e he => ?_)
  simp only [sample00Constr, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact RowsSat.map_datSegRow (fun i hi => rowValidDat3_azim_sum_neg i P h.nonneg (h.azimSumNeg i hi))
  · exact RowsSat.map_datSegRow (fun i hi => rowValidDat3_azim_sum i P h.nonneg (h.azimSum i hi))
  · exact RowsSat.map_datSegRow (fun i hi => rowValidDat3_rhazim_sum i P h.nonneg (h.rhazimSum i hi))
  · exact RowsSat.map_datSegRow (fun i hi => rowValidDat3_tau_sum4_neg i P h.nonneg (h.tauSum4 i hi))
  · exact RowsSat.map_datSegRow (fun i hi => rowValidDat3_tau_sum5_neg i P h.nonneg (h.tauSum5 i hi))
  · exact RowsSat.map_datSegRow (fun i hi => rowValidDat3_tau_sum3_neg i P h.nonneg (h.tauSum3 i hi))
  · exact RowsSat.map_datSegRow (fun i hi => rowValidDat3_rho_def i P h.nonneg (h.rhoDef i hi))
  · exact RowsSat.map_datSegRow (fun i hi => rowValidDat3_tau4 i P h.nonneg (h.tau4 i hi))
  · exact RowsSat.map_datSegRow (fun i hi => rowValidDat3_tau5 i P h.nonneg (h.tau5 i hi))
  · exact RowsSat.map_datSegRow (fun i hi => rowValidDat3_ineq114 i P h.nonneg (h.ineq114 i hi))
  · exact RowsSat.map_datSegRow (fun i hi => rowValidDat3_ineq115 i P h.nonneg (h.ineq115 i hi))
  · exact RowsSat.map_datSegRow (fun i hi => rowValidDat3_ineq120 i P h.nonneg (h.ineq120 i hi))

theorem datTargets_rowsSat (P : LpVar → ℚ) (h : Sample00Sem P) :
    RowsSat P (datSegRows sample00Targets) := by
  refine RowsSat.flatMap (fun e he => ?_)
  simp only [sample00Targets, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl
  exact RowsSat.map_datSegRow (fun i hi => rowValid3_ln_hi i P h.nonneg (h.lnHi i hi))

theorem datBounds_rowsSat (P : LpVar → ℚ) (h : Sample00Sem P) :
    RowsSat P (datSegRows sample00Bounds) := by
  refine RowsSat.flatMap (fun e he => ?_)
  simp only [sample00Bounds, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact RowsSat.map_datSegRow (fun i hi => rowValid3_azim_hi i P h.nonneg (h.azimHi i hi))
  · exact RowsSat.map_datSegRow (fun i hi => rowValid3_azim_lo i P h.nonneg (h.azimLo i hi))
  · exact RowsSat.map_datSegRow (fun i hi => rowValid3_rho_hi i P h.nonneg (h.rhoHi i hi))
  · exact RowsSat.map_datSegRow (fun i hi => rowValid3_tau_lo i P h.nonneg (h.tauLo i hi))

/-- Every `.dat` row of sample_00 is satisfied at any point satisfying the
landed semantic terminal `Sample00Sem` (evaluated through `colOfDat`). -/
theorem datRows_eq :
    datRows = datSegRows sample00Constr ++ datSegRows sample00Targets ++
      datSegRows sample00Bounds ++ [row3Main] := by
  unfold datRows sample00Recipe
  rw [datSegRows_append, datSegRows_append]

theorem datRowsSat (w : Nat → ℚ) (hsem : Sample00Sem (fun v => w (colOfDat v))) :
    RowsSat (fun v => w (colOfDat v)) datRows := by
  rw [datRows_eq]
  exact RowsSat.append (RowsSat.append (RowsSat.append
    (datConstr_rowsSat _ hsem) (datTargets_rowsSat _ hsem))
    (datBounds_rowsSat _ hsem))
    (RowsSat.singleton (rowValid3_main _ hsem.nonneg hsem.main))

/-- **rowsValid** for the `.dat` core: at every point satisfying the landed
semantic terminal, the dense `.dat` core rows are satisfied. -/
theorem datRowsValid (w : Nat → ℚ) (hsem : Sample00Sem (fun v => w (colOfDat v))) :
    RowsSatisfy datCore w := by
  have hrows := datRowsSat w hsem
  have hsat : ∀ j < datTerms.length,
      sparseSum (fun v => w (colOfDat v)) (datTerms.getD j []) ≤ (datRhs.getD j 0 : ℚ) := by
    intro j hj
    have hjR : j < datRows.length := by
      rw [show datRows.length = datTerms.length from by decide]; exact hj
    have hmem : datRows.getD j row3Main ∈ datRows := getD_mem hjR
    have hrow := hrows (datRows.getD j row3Main) hmem
    rw [rowSat_iff_sparse] at hrow
    unfold datTerms datRhs
    rw [getD_map_of_lt datRows (fun r => r.terms) [] row3Main hjR]
    rw [getD_map_of_lt datRows (fun r => r.rhs) 0 row3Main hjR]
    exact hrow
  exact (rowsSatisfy_iff_sparse colOfDat 104 datTerms datRhs sample00Mults w
    (by decide) datLengths).2 hsat

/-- The `.dat` terminal soundness: the landed semantic terminal premises plus
the contravening condition are contradictory. -/
def sample00DatSound : Prop :=
  ∀ (w : Nat → ℚ), Sample00Sem (fun v => w (colOfDat v)) →
    (12 ≤ ls (fun v => w (colOfDat v)) (g00.elements.map LpVar.ln)) → False

/-- **The bridged `.dat` terminal**: checker PASS on the archived certificate
rows ∧ zero-hypothesis soundness against the landed semantic terminal. -/
theorem sample00Dat_terminal_complete :
    farkasCheckCol datCore = true ∧ sample00DatSound := by
  refine ⟨datCore_check, ?_⟩
  intro w hsem hmain
  have hrows := datRowsValid w hsem
  have hsparse := (rowsSatisfy_iff_sparse colOfDat 104 datTerms datRhs sample00Mults w
    (by decide) datLengths).1 hrows
  exact sparseCheck_sound colOfDat 104 datTerms datRhs sample00Mults (by decide)
    (by decide) datCore_check w hsparse

/-! ## §7 Axiom audit -/

#print axioms datCore_eq_packed
#print axioms datCore_check
#print axioms datConstr_rowsSat
#print axioms datRowsValid
#print axioms sample00Dat_terminal_complete

end Kepler.Text.LP.G5
