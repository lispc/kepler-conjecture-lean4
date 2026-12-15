/-
  LpSemBridgeGi342 — `.dat` certificate → Lean LP terminal semantics for the
  missing-family witness `easy_4.dat #342 t0000` (p = 3), lane
  `lp-semantic-bridge-w1`.

  Object: the archived gi342 terminal, whose recipe needs one family outside
  the landed bridge `Fam` (79 constructors): **`yy10`** (`ye ≤ 2.52`).  The
  lane's Python row check (`gen/model_check.py`, Evidence) proves that
  **407/408 rows of the archived `.dat` core are exactly the `emitRowDat`
  images of the landed `modelOf` model rows at p = 3**; the single exception
  is the `yy10` row.

  This module delivers, kernel-checked:

  * the split-record graph data `g342` and the archived recipe `giRecipeIn`
    (63 in-`Fam` entries) + the `yy10` instances;
  * the **terminal proposition** `SemGi` (variable nonnegativity + every
    archived model-row instance + the contravening condition `12 ≤ Σ ln`);
  * **`giRowsSat`**: `SemGi` ⇒ every computed `.dat`-convention row of the
    recipe is satisfied — one generic proof for all 63 in-`Fam` families
    (via `LpSemKit.rowValidOfDat`), no per-family literalization;
  * **`yy10` as a pure addition** (no DEF-FIX, no change to `Fam`): local
    `semOfYy10` / `modelOfYy10` / `rowOfDatYy10`, its literal `.dat` row
    (coefficient `10^6`, rhs `2,520,000`) and both the equality to
    `rowOfDatYy10` and the semantic validity `semOfYy10 → rowSat`;
  * representative literal `.dat` row specs for the **new index shapes** of
    this terminal (`ln_def` node labels, `y1_def` node-of-dart, `y4_def`
    next-dart, `edge_sym` opposite dart, `sol_sum3` face-sum, `RHA`);
  * the checker side: the archived packed `.dat` core of gi342 passes the
    landed dense checker (`LpPackedGi342.core_check` + scatter bridge).

  Not delivered here (quantified residual, see DELIVERY §5): the literal
  `.dat` row specs for the remaining 57 in-`Fam` families of `giRecipeIn`
  (the exact template is the 12 families proved in `LpSemBridgeSample00`).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no landed
  statement or definition is changed.
-/
import Kepler.LP.LPRecipeG5Sample00
import Kepler.LP.Legacy.LpSemKit
import Kepler.LP.Legacy.LpSparseCheck
import Kepler.LP.Legacy.LpPackedCheck
import LpPackedGi342

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Kepler.Text.LP.G5

open Kepler.Text.LP
open GraphData

/-! ## §1 Graph data and the archived recipe -/

/-- gi342's face cycles (the `.dat` hypermap string of the split record). -/
def giFaces : List (List Nat) := [
  [0, 1, 2, 3, 4],
  [0, 4, 5, 6],
  [5, 4, 7],
  [7, 4, 8],
  [8, 4, 3],
  [1, 0, 9],
  [9, 0, 6, 10],
  [8, 3, 2],
  [8, 2, 11],
  [11, 2, 9],
  [2, 1, 9],
  [10, 6, 12],
  [12, 6, 5],
  [11, 9, 10],
  [12, 5, 7, 8, 11],
  [11, 10, 12]
]

/-- The graph data of gi342 (`easy_4.dat #342 t0000`, p = 3). -/
def g342 : GraphData := { faces := giFaces }

/-- The archived recipe entries whose families are in `Fam` (63 families). -/
def giRecipeIn : List Inst := [
  ⟨.azim_sum_neg, [0, 2, 4, 6, 8, 11], [1, 412, 414, 10, 235, 303]⟩,
  ⟨.azim_sum, [10], [90]⟩,
  ⟨.rhazim_sum, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [908, 907, 888, 907, 885, 907, 917, 907, 907, 907, 907, 907, 907]⟩,
  ⟨.sol_sum3, [4, 7, 10, 11, 13], [4, 190, 189, 182, 102]⟩,
  ⟨.sol_sum3_neg, [8, 9, 12], [222, 473, 189]⟩,
  ⟨.tau_sum4_neg, [1, 6], [907, 907]⟩,
  ⟨.tau_sum5_neg, [0, 14], [907, 907]⟩,
  ⟨.tau_sum3_neg, [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15], [907, 907, 888, 885, 888, 685, 434, 885, 907, 612, 830, 907]⟩,
  ⟨.ln_def, [2, 4], [20, 24]⟩,
  ⟨.ln_def_neg, [0, 5, 6, 10], [1, 1, 11, 63]⟩,
  ⟨.rho_def, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [5707, 5699, 5582, 5699, 5563, 5699, 5763, 5699, 5699, 5699, 5699, 5699, 5699]⟩,
  ⟨.edge_sym, [7, 27, 38, 49], [37, 205, 111, 36]⟩,
  ⟨.edge_sym_neg, [29, 32, 33], [36, 208, 114]⟩,
  ⟨.y1_def_neg, [15, 17, 25, 30, 34, 37, 42, 43, 44, 50], [1, 2, 69, 97, 67, 26, 64, 15, 21, 28]⟩,
  ⟨.y1_def, [26, 29, 31, 35, 40, 45], [111, 10, 48, 113, 30, 62]⟩,
  ⟨.y2_def, [29, 30, 31, 40, 42, 50], [10, 59, 135, 64, 39, 36]⟩,
  ⟨.y2_def_neg, [15, 17, 25, 26, 34, 35, 37, 43, 44, 45], [1, 2, 69, 34, 67, 34, 104, 15, 21, 19]⟩,
  ⟨.y3_def, [29, 30, 31, 40, 42, 50], [10, 59, 135, 64, 39, 36]⟩,
  ⟨.y3_def_neg, [15, 17, 25, 26, 34, 35, 37, 43, 44, 45], [1, 2, 69, 34, 67, 34, 104, 15, 21, 19]⟩,
  ⟨.y4_def_neg, [17, 29, 30, 31, 40, 42, 44], [1, 95, 110, 208, 76, 73, 14]⟩,
  ⟨.y4_def, [15, 25, 26, 34, 35, 37, 43, 45], [1, 34, 171, 34, 174, 111, 33, 96]⟩,
  ⟨.y5_def, [8, 15, 25, 30, 34, 42, 43, 50], [37, 1, 34, 59, 34, 39, 33, 36]⟩,
  ⟨.y5_def_neg, [17, 26, 29, 31, 35, 40, 44, 45], [1, 34, 95, 114, 34, 39, 14, 19]⟩,
  ⟨.y6_def, [15, 25, 30, 31, 34, 42, 43, 50], [1, 34, 59, 36, 34, 39, 33, 36]⟩,
  ⟨.y6_def_neg, [17, 26, 29, 35, 40, 44, 45], [1, 34, 95, 34, 39, 14, 19]⟩,
  ⟨.RHA, [4, 6, 10, 13, 15, 16, 19, 20, 21, 25, 27, 28, 29, 30, 31, 32, 33, 34, 36, 40, 41, 42, 43, 44, 45], [1, 1, 1, 1, 19, 20, 22, 32, 10, 19, 19, 222, 222, 61, 384, 473, 484, 22, 32, 260, 295, 189, 77, 87, 77]⟩,
  ⟨.RHB, [1, 3], [22, 19]⟩,
  ⟨.tau4, [0, 4], [907, 239]⟩,
  ⟨.tau5, [0, 5], [907, 907]⟩,
  ⟨.ineq106, [50], [90]⟩,
  ⟨.ineq107, [17, 18, 27, 29], [161, 90, 36, 106]⟩,
  ⟨.ineq108, [13, 22, 24, 32], [222, 225, 121, 124]⟩,
  ⟨.ineq110, [6, 12, 21, 24, 30], [4, 190, 189, 182, 102]⟩,
  ⟨.ineq111, [16, 18, 27], [222, 473, 189]⟩,
  ⟨.ineq112, [8, 12, 16, 18, 21, 24, 27, 31], [12, 222, 410, 434, 214, 325, 116, 115]⟩,
  ⟨.ineq113, [8, 9, 34], [803, 817, 423]⟩,
  ⟨.ineq114, [2, 3, 17, 34], [907, 907, 275, 340]⟩,
  ⟨.ineq115, [6, 7, 10, 11, 12, 14, 21, 23, 25, 26, 27, 28, 30, 31, 33], [37, 37, 34, 34, 333, 333, 336, 336, 291, 291, 113, 170, 429, 286, 143]⟩,
  ⟨.ineq119, [7], [668]⟩,
  ⟨.ln_hi, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [2275, 2675, 3150, 2675, 2475, 3675, 2475, 2675, 2675, 2675, 65675, 2675, 2675]⟩,
  ⟨.azim_lo, [18, 19, 20, 25, 27, 30, 31, 33, 34, 36, 40, 43, 51], [219, 716, 716, 542, 542, 225, 1000, 1000, 664, 664, 262, 446, 482]⟩,
  ⟨.azim_hi, [1, 3, 11, 12, 15, 16, 17, 24, 38, 39, 41, 44, 48, 52], [439872, 434344, 87, 87, 162, 162, 879, 396, 166, 166, 420, 36, 235000, 479]⟩,
  ⟨.rhazim_hi, [31, 33, 40], [1000, 1000, 1000]⟩,
  ⟨.rho_hi, [1, 3, 5, 7, 8, 9, 10, 11, 12], [588, 588, 588, 588, 588, 588, 588, 588, 588]⟩,
  ⟨.rho_lo, [0, 2, 4, 6], [1128, 1808, 1660, 572]⟩,
  ⟨.tau_lo, [12, 15], [213000, 1000]⟩,
  ⟨.tau_hi, [4, 10], [1000, 1000]⟩,
  ⟨.y1_lo, [17, 31, 34, 35, 40, 43, 50], [160, 380, 59, 500, 660, 402, 350]⟩,
  ⟨.y1_hi, [15, 25, 29, 30, 37, 42, 44], [396, 350, 560, 400, 518, 400, 300]⟩,
  ⟨.y2_lo, [17, 30, 31, 34, 35, 37, 42, 43], [160, 396, 620, 59, 200, 374, 416, 402]⟩,
  ⟨.y2_hi, [15, 25, 26, 29, 40, 44, 45, 50], [396, 350, 256, 560, 44, 300, 152, 180]⟩,
  ⟨.y3_lo, [17, 30, 31, 34, 35, 37, 42, 43], [160, 396, 620, 59, 200, 374, 416, 402]⟩,
  ⟨.y3_hi, [15, 25, 26, 29, 40, 44, 45, 50], [396, 350, 256, 560, 44, 300, 152, 180]⟩,
  ⟨.y4_lo, [17, 25, 30, 31, 35, 40, 44, 45], [500, 190, 285, 608, 75, 204, 375, 148]⟩,
  ⟨.y4_hi, [15, 26, 29, 34, 37, 42, 43], [296, 606, 238, 486, 876, 390, 48]⟩,
  ⟨.y5_lo, [8, 17, 25, 30, 31, 35, 37, 42, 44], [37000, 500, 190, 396, 198, 200, 49, 416, 375]⟩,
  ⟨.y5_hi, [15, 26, 29, 34, 40, 43, 45, 50], [296, 256, 238, 486, 560, 48, 152, 180]⟩,
  ⟨.y6_lo, [17, 25, 30, 31, 35, 37, 42, 44], [500, 190, 396, 150198, 200, 49, 416, 375]⟩,
  ⟨.y6_hi, [15, 26, 29, 34, 40, 43, 45, 50], [296, 256, 238, 486, 560, 48, 152, 180]⟩,
  ⟨.ye_hi, [43], [1000]⟩,
  ⟨.ye_lo, [40], [1000]⟩,
  ⟨.yn_lo, [0, 4, 9, 10], [1076, 152, 1000, 788]⟩,
  ⟨.yn_hi, [2, 5, 6, 12], [540, 924, 164, 1000]⟩
]

/-- The `yy10` instances (`ye ≤ 2.52`; not in the landed `Fam`). -/
def giYy10Idxs : List Nat := [50]
def giYy10Mults : List Nat := [36]


/-! ## §2 `yy10` — the missing family, added as a pure addition (no DEF-FIX) -/

/-- `yy10` semantic instance: `ye(d) ≤ 2.52` (HOL/`gen_farkas` family form). -/
def semOfYy10 (g : GraphData) (P : LpVar → ℚ) (i : Nat) : Prop :=
  P (LpVar.ye (dr g i)) ≤ 2.52

/-- `yy10` model row (`mul` class 1: the `.dat` emitter scales it like a
constraint row because the family name carries no `_hi`/`_lo` suffix). -/
def modelOfYy10 (g : GraphData) (i : Nat) : ModelRow :=
  { lc := [(LpVar.ye (dr g i), 1)], rhs := 2.52 }

/-- `yy10` `.dat`-convention emitted row. -/
def rowOfDatYy10 (g : GraphData) (i : Nat) : Row :=
  emitRowDat 1 3 (modelOfYy10 g i)

/-- `yy10` emitted row equals the archived literal `.dat` row. -/
theorem rowOfDatYy10_spec (g : GraphData) (i : Nat) :
    rowOfDatYy10 g i = { terms := [(LpVar.ye (dr g i), 1000000)], rhs := 2520000 } := by
  unfold rowOfDatYy10 emitRowDat modelOfYy10 q10
  simp only [List.map_cons, List.map_nil]
  congr 1
  · rw [List.cons.injEq]
    constructor
    · norm_num
    · norm_num
  · norm_num

/-- `yy10` row validity from its semantic instance. -/
theorem rowValidOfDatYy10 (g : GraphData) (i : Nat) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : semOfYy10 g P i) : rowSat P (rowOfDatYy10 g i) := by
  rw [rowOfDatYy10_spec]
  unfold semOfYy10 at h
  unfold rowSat
  simp only [lsum, List.map_cons, List.map_nil, zero_add]
  have h2 : ((1000000 : ℤ) : ℚ) * P (LpVar.ye (dr g i)) ≤ ((2520000 : ℤ) : ℚ) := by
    have h3 : ((1000000 : ℤ) : ℚ) = 1000000 := by norm_num
    have h4 : ((2520000 : ℤ) : ℚ) = 1000000 * 2.52 := by norm_num
    rw [h3, h4]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  linarith [h2]

/-! ## §2 The gi342 terminal proposition -/

/-- The gi342 terminal semantics: variable nonnegativity + every archived
in-`Fam` model-row instance + the `yy10` instances + contravening (`12 ≤ Σ ln`). -/
structure SemGi (P : LpVar → ℚ) : Prop where
  /-- LP domain: all variables are nonnegative -/
  nonneg : ∀ v, 0 ≤ P v
  /-- every archived in-`Fam` recipe instance holds as a model row -/
  sem : ∀ e ∈ giRecipeIn, ∀ i ∈ e.idxs, semOf g342 P e.fam i
  /-- the `yy10` instances (`ye ≤ 2.52`) -/
  yy10 : ∀ i ∈ giYy10Idxs, semOfYy10 g342 P i
  /-- contravening: `12 ≤ Σ ln` -/
  main : 12 ≤ ls P (g342.elements.map LpVar.ln)

/-- Every computed `.dat`-convention row of the 63 in-`Fam` recipe entries is
satisfied at any point satisfying `SemGi` (generic per family: `rowValidOfDat`). -/
theorem giRowsSat (P : LpVar → ℚ) (h : SemGi P) :
    RowsSat P (giRecipeIn.flatMap (fun e => e.idxs.map (fun i => rowOfDat g342 3 e.fam i))) := by
  refine RowsSat.flatMap (fun e he => ?_)
  exact rowsSat_map_rowOfDat g342 3 e.fam e.idxs P h.nonneg (fun i hi => h.sem e he i hi)

/-! ## §4 Representative literal `.dat` row specs (new index shapes) -/

/-- `.dat` literal row, family `ln_def` (node-label columns). -/
def datRowGiLnDef (i : Nat) : Row :=
  { terms := [(LpVar.ln (el g342 i), 1000000), (LpVar.yn (el g342 i), 1923000)],
    rhs := 4846154 }

theorem datRowGiLnDef_spec (i : Nat) :
    datRowGiLnDef i = rowOfDat g342 3 .ln_def i := by
  unfold datRowGiLnDef rowOfDat emitRowDat modelOf q10
  simp only [List.map_cons, List.map_nil]
  congr 1
  · rw [List.cons.injEq]
    constructor
    · norm_num [mulOf]
    · rw [List.cons.injEq]
      constructor
      · norm_num [mulOf, inv052M]
      · norm_num
  · norm_num [mulOf, lndefM]

/-- `.dat` literal row, family `ln_def_neg` (independent rounding of the
negated row: coefficient `-1924·10^3`, rhs `-4,846,153`). -/
def datRowGiLnDefNeg (i : Nat) : Row :=
  { terms := [(LpVar.ln (el g342 i), -1000000), (LpVar.yn (el g342 i), -1924000)],
    rhs := -4846153 }

theorem datRowGiLnDefNeg_spec (i : Nat) :
    datRowGiLnDefNeg i = rowOfDat g342 3 .ln_def_neg i := by
  unfold datRowGiLnDefNeg rowOfDat emitRowDat modelOf q10
  simp only [List.map_cons, List.map_nil]
  congr 1
  · rw [List.cons.injEq]
    constructor
    · norm_num [mulOf]
    · rw [List.cons.injEq]
      constructor
      · have hfl : Int.floor (-inv052M * (10 : ℚ) ^ 3) = -1924 := by
          rw [Int.floor_eq_iff]
          constructor <;> norm_num [inv052M]
        rw [hfl]
        norm_num [mulOf]
      · norm_num
  · norm_num [mulOf, lndefM]

/-- `.dat` literal row, family `y1_def` (node-of-dart column). -/
def datRowGiY1Def (i : Nat) : Row :=
  { terms := [(LpVar.y1 (dr g342 i), 1000000), (LpVar.yn (dr g342 i).1, -1000000)],
    rhs := 0 }

theorem datRowGiY1Def_spec (i : Nat) :
    datRowGiY1Def i = rowOfDat g342 3 .y1_def i := by
  unfold datRowGiY1Def rowOfDat emitRowDat modelOf q10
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

/-- `.dat` literal row, family `y4_def` (next-dart column). -/
def datRowGiY4Def (i : Nat) : Row :=
  { terms := [(LpVar.y4 (dr g342 i), 1000000),
      (LpVar.ye (g342.nextDart (dr g342 i)), -1000000)], rhs := 0 }

theorem datRowGiY4Def_spec (i : Nat) :
    datRowGiY4Def i = rowOfDat g342 3 .y4_def i := by
  unfold datRowGiY4Def rowOfDat emitRowDat modelOf q10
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

/-- `.dat` literal row, family `edge_sym` (opposite-dart column). -/
def datRowGiEdgeSym (i : Nat) : Row :=
  { terms := [(LpVar.ye (dr g342 i), 1000000),
      (LpVar.ye (oppDart (dr g342 i)), -1000000)], rhs := 0 }

theorem datRowGiEdgeSym_spec (i : Nat) :
    datRowGiEdgeSym i = rowOfDat g342 3 .edge_sym i := by
  unfold datRowGiEdgeSym rowOfDat emitRowDat modelOf q10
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

/-- `.dat` literal row, family `RHA`. -/
def datRowGiRHA (i : Nat) : Row :=
  { terms := [(LpVar.azim (dr g342 i), 1000000), (LpVar.rhazim (dr g342 i), -1000000)],
    rhs := 0 }

theorem datRowGiRHA_spec (i : Nat) :
    datRowGiRHA i = rowOfDat g342 3 .RHA i := by
  unfold datRowGiRHA rowOfDat emitRowDat modelOf q10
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

/-- `.dat` literal row, family `sol_sum3` (face-sum list column). -/
def datRowGiSolSum3 (i : Nat) : Row :=
  { terms := (LpVar.sol i, -1000000) ::
      (pk g342 i).map (fun d => (LpVar.azim d, 1000000)),
    rhs := 3141593 }

theorem datRowGiSolSum3_spec (i : Nat) :
    datRowGiSolSum3 i = rowOfDat g342 3 .sol_sum3 i := by
  unfold datRowGiSolSum3 rowOfDat emitRowDat modelOf q10
  simp only [List.map_cons, List.map_map]
  congr 1
  · rw [List.cons.injEq]
    constructor
    · norm_num [mulOf]
    · apply List.map_congr_left
      intro d _
      norm_num [mulOf]
  · norm_num [mulOf, piM]

/-! ## §5 Checker side: the archived packed `.dat` core passes -/

/-- The scattered archived `.dat` core of gi342 passes the landed dense
checker (via the sparse checker on `LpPackedGi342.core`). -/
theorem giPacked_dense_check :
    farkasCheckCol (LpSparseCheck.spToDense LpPackedGi342.core) = true :=
  LpSparseCheck.farkasCheckSp_toDense LpPackedGi342.core LpPackedGi342.core_check

/-! ## §6 Axiom audit -/

#print axioms giRowsSat
#print axioms rowOfDatYy10_spec
#print axioms rowValidOfDatYy10
#print axioms datRowGiLnDef_spec
#print axioms datRowGiLnDefNeg_spec
#print axioms datRowGiY1Def_spec
#print axioms datRowGiY4Def_spec
#print axioms datRowGiEdgeSym_spec
#print axioms datRowGiRHA_spec
#print axioms datRowGiSolSum3_spec
#print axioms giPacked_dense_check

end Kepler.Text.LP.G5
