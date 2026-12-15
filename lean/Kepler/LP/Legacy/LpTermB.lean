/-
  LpTermB — the bound-route terminal assembly over the extended row space,
  lane `lp-archivecert-phaseA-w1` (2026-12-07).

  Companion of the landed `LpTermX` (Farkas route) for the **dual-bound**
  route: a terminal's LP is the column-major `LPCM` that the M-05 pin
  (`Kepler.Text.LP.LpTerminalPin.lp`, trust boundary = pin.dual_check)
  stores as decoded packed data.  `TermB.coreOfLit` rebuilds the same
  `LPCM` from the landed per-precision literal rows `litRowP{p}` (proved
  equal to `rowOfDatX` by `litRowP{p}_spec`), the archived instance list
  and the archived column order.  The per-record theorem

      payload : pin.lp = TermB.coreOfLit (record data) := by decide

  is a pure `Int`/`Nat` structural equality (O(nnz·cols) kernel work, no
  rational rounding) — the "pin payload belongs to this record's recipe"
  binding (`LPCert` NEEDS (2)), one kernel `decide` per record.

  Representation (mirrors the M-05 pin layout, `Kepler.LP.M05.PinKit`):
  * objective = 1 exactly on the contiguous `ln` block of `cols`;
  * column `j` = the sparse `(row, coeff)` list of the mapped rows'
    accumulated coefficient at column `j`, ascending in row order;
  * `b` = the instance rhs list (`.dat` multipliers are the pin's dual
    vector `Y`, NOT part of the LP).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.  Everything here
  is definitions + generically proved lemmas; the per-record facts close by
  kernel `decide` in the data modules.  The soundness layer over `\u211d`
  (scatter identity, sparse-column semantics, `TermBound.sound`) lives in
  the companion module `LpTermBBound`.
-/
module

public import Kepler.LP.Legacy.LpCoreX
public import Kepler.LP.Legacy.LpLitP3
public import Kepler.LP.Legacy.LpLitP4
public import Kepler.LP.Legacy.LpLitP5
public import Kepler.LP.Legacy.LpLitP6
public import Kepler.LP.Legacy.LpLitP7
public import Kepler.LP.ColMajor

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Kepler.Text.LP.G5

open Kepler.Text.LP

/-! ## §1 The bound-route terminal -/

/-- A `.dat` bound terminal over the extended family/variable space.
Same data as `TermX` minus the appended `lnsum` main row (the bound route
carries the main row via the LP objective and the `12·D` bound instead). -/
structure TermB where
  /-- the split-adjusted hypermap (face cycles) -/
  g : GraphData
  /-- the archived precision -/
  p : Nat
  /-- the LP columns used (`.dat` quantity order, then element) -/
  cols : List LpVarX
  /-- expanded family instances, in archived order (`main` NOT included) -/
  insts : List (FamX × Nat)
  /-- archived int64 multipliers, one per instance (the pin's dual `Y`) -/
  mults : List Nat

namespace TermB

/-- Number of columns including the always-free padding slot keeps the
column map total and in range (same convention as `TermX`). -/
def ncols (T : TermB) : Nat := T.cols.length + 1

/-- The column map: position in `cols` (the padding slot for absent ones). -/
def colOf (T : TermB) (v : LpVarX) : Nat := T.cols.idxOf v

/-- `idxOf` never leaves the padded range (lane-local copy of
`LpTermX.idxOf_lt_succ`). -/
theorem idxOf_lt_succ' {α : Type} [BEq α] [LawfulBEq α] (l : List α) (a : α) :
    l.idxOf a < l.length + 1 := by
  by_cases h : a ∈ l
  · exact Nat.lt_succ_of_lt (List.idxOf_lt_length_iff.mpr h)
  · rw [List.idxOf_eq_length h]; omega

/-- Every column is in range. -/
theorem colOf_lt (T : TermB) (v : LpVarX) : T.colOf v < T.ncols := idxOf_lt_succ' T.cols v

/-- The `ln` column test. -/
def isLnVar : LpVarX → Bool
  | .inl (.ln _) => true
  | _ => false

/-- Objective = 1 exactly on the `ln` columns of `cols` (the LP is
`max Σ ln` over the padded range). -/
def lnObj (cols : List LpVarX) (j : Nat) : Int :=
  if isLnVar (cols.getD j LpVarX.dummy) then 1 else 0

/-- The literal rows of a terminal from a family-level row provider. -/
def rowsOf (T : TermB) (lit : FamX → GraphData → Nat → RowX) :
    List (List (LpVarX × Int)) :=
  T.insts.map (fun e => (lit e.1 T.g e.2).terms)

/-- The literal right-hand sides. -/
def rhsOf (T : TermB) (lit : FamX → GraphData → Nat → RowX) : List Int :=
  T.insts.map (fun e => (lit e.1 T.g e.2).rhs)

/-! ## §2 Rows mapped to column indices, and the column-major LP builder -/

/-- Map one sparse row to column indices (one `idxOf` walk per term).
Variables outside `cols` land on the padding slot, which no LP column
reads — a drifted row then shows up as a failing `payload` decide. -/
def mapRow (T : TermB) (r : List (LpVarX × Int)) : List (Nat × Int) :=
  r.map (fun t => (T.colOf t.1, t.2))

/-- The mapped rows of a terminal. -/
def mapRows (T : TermB) (lit : FamX → GraphData → Nat → RowX) :
    List (List (Nat × Int)) :=
  (T.rowsOf lit).map (T.mapRow)

/-- Accumulated coefficient of mapped row `m` at column `j`
(duplicates sum; the padding slot may occur and is only read by column
`cols.length`, which is not part of the LP). -/
def denseFoldM (j : Nat) : List (Nat × Int) → Int → Int
  | [], acc => acc
  | t :: ts, acc => denseFoldM j ts (if t.1 == j then acc + t.2 else acc)

/-- Accumulated coefficient of a mapped row at column `j`, from `0`. -/
def denseCoeffM (m : List (Nat × Int)) (j : Nat) : Int := denseFoldM j m 0

/-- Column `j` of the LP: `(row index, coefficient)` pairs of the mapped
rows whose accumulated coefficient at `j` is nonzero, ascending in row
order. -/
def colEntriesM (j : Nat) : Nat → List (List (Nat × Int)) → List (Nat × Int)
  | _, [] => []
  | i, m :: ms =>
    let a := denseCoeffM m j
    let rest := colEntriesM j (i + 1) ms
    if a = 0 then rest else (i, a) :: rest

/-- The column-major LP built from mapped rows: `ncols` columns, objective
`objFn`, dense rhs.  The mapped rows are `let`-bound so the kernel shares
their (once-forced) value across all `ncols` column builds. -/
def cmOfMapped (objFn : Nat → Int) (ncols : Nat)
    (ms : List (List (Nat × Int))) (rhs : List Int) : Kepler.LP.LPCM :=
  let m := ms
  { cs := (List.range ncols).map (fun j => (objFn j, colEntriesM j 0 m)),
    b := rhs }

/-! ## §4 The precision dispatch of the literal rows -/

/-- The landed per-precision literal rows, dispatched on `p`. -/
def litRowB (p : Nat) : FamX → GraphData → Nat → RowX :=
  fun f g i =>
    match p with
    | 3 => litRowP3 f g i
    | 4 => litRowP4 f g i
    | 5 => litRowP5 f g i
    | 6 => litRowP6 f g i
    | _ => litRowP7 f g i

/-- The dispatch is the definitional `.dat` emission at every archived
precision (each branch by the landed `litRowP{p}_spec`). -/
theorem litRowB_spec : ∀ (p : Nat) (f : FamX) (g : GraphData) (i : Nat),
    3 ≤ p → p ≤ 7 → litRowB p f g i = rowOfDatX g p f i := by
  intro p f g i h3 h7
  have hp : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    simp only [litRowB, litRowP3_spec, litRowP4_spec, litRowP5_spec,
      litRowP6_spec, litRowP7_spec] <;> rfl

/-! ## §3 `coreOfLit` / `coreOfData` -/

/-- Objective helper (partial application to `T`'s columns). -/
def lnObjCols (T : TermB) (j : Nat) : Int := lnObj T.cols j

/-- The record's LP rebuilt from a literal row provider (`litRowB T.p`
for the landed literals, `rowOfDatX` for the definition). -/
def coreOfLitW (T : TermB) (lit : FamX → GraphData → Nat → RowX) :
    Kepler.LP.LPCM :=
  let rows := T.mapRows lit
  let rhs := T.rhsOf lit
  cmOfMapped T.lnObjCols T.cols.length rows rhs

/-- **The record's LP** from the landed literal rows (`litRowP{p}` via the
precision dispatch `litRowB`). -/
def coreOfLit (T : TermB) : Kepler.LP.LPCM := T.coreOfLitW (litRowB T.p)

/-- The same LP from the definitional `.dat` emission (`rowOfDatX`). -/
def coreOfData (T : TermB) : Kepler.LP.LPCM :=
  T.coreOfLitW (fun f g i => rowOfDatX g T.p f i)

end TermB

/-! ## §5 Decidable equality for `LPCM` (kernel-evaluable) -/

/-- Field-wise extensionality. -/
theorem LPCM_ext {a b : Kepler.LP.LPCM} (h1 : a.cs = b.cs) (h2 : a.b = b.b) :
    a = b := by
  cases a; cases b
  simp only [Kepler.LP.LPCM.mk.injEq]
  exact ⟨h1, h2⟩

/-- Kernel-evaluable equality of column-major LPs (both fields have
standard `DecidableEq`s). -/
instance LPCMdecEq : DecidableEq Kepler.LP.LPCM := fun a b => by
  by_cases h : a.cs = b.cs ∧ a.b = b.b
  · exact isTrue (LPCM_ext h.1 h.2)
  · refine isFalse (fun he => h ?_)
    rw [he]
    exact ⟨rfl, rfl⟩


end Kepler.Text.LP.G5
