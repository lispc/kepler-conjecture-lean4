/-  LpTermPack -- shared one-`Nat` packing kit for `.dat` LP terminal data leaves
  (lane `lp-data-leaf-pack-w1`, 2026-12-02).

  Shared across terminals; a per-terminal data leaf only carries packed
  `Nat` literals plus decoder applications:

  * `decodeCols` -- packed `List LpVarX` (LSB first: count:16, then
    kind:5 + a + b per item; values are the archived `dr`/`el`/plain
    arguments materialized by the generator, so kernel `idxOf`/`BEq` on
    columns never re-evaluates `dr`/`el`);
  * `decodeInsts` -- packed `List (FamX x Nat)` (count:16, fam:`wf`, idx:`wi`);
  * `decodeMults` -- packed `List Nat` (count:16, then `wm`-bit fields);
  * `decodeRowIdx` -- packed `List (List Nat)` (`rows:16`, then per row
    `len:wl` + `len` positions of `wi`);
  * `getD_map_elim` -- `(l.map f).getD j d` as `Option.elim` of `l[j]?`, so a
    derived list can be exposed as a per-row function with no prefix walk;
  * `LpPackedAlign.alignOkF` + `alignOk_eq_alignOkF` -- the function-based
    mirror of `alignOk` (definitionally the same check).  Kernel probes in
    this lane (`probes/P_z2.lean`, `logs/X_z2`): `getD` into a computed
    691-row list at `j = 690` costs 6.9 s, i.e. kernel reduction has no
    sharing and `alignOk` on derived rows is quadratic.  `alignOkF`
    re-evaluates one row per use instead (measured 5 ms/row).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`; definitions plus
  `rfl`-level lemmas only.
-/
import LpTermPackFam
import LpPackedAlign

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Kepler.Text.LP.G5

open Kepler.Text.LP

/-! ## §2 One-`Nat` decoders (LSB first, 16-bit count header) -/

/-- Decode one column item from its **literal value**: `kind` selects the
    `LpVarX` constructor; `a`/`b` are the dart-pair coordinates, the node
    value, or the face index (precomputed by the generator, so kernel
    `idxOf`/`BEq` on columns never re-evaluates `dr`/`el`). -/
def decodeCol : Nat → Nat → Nat → LpVarX
  | 0, a, b => .inl (.azim (a, b))
  | 1, a, b => .inl (.rhazim (a, b))
  | 2, a, _ => .inl (.rho a)
  | 3, a, _ => .inl (.tau a)
  | 4, a, _ => .inl (.ln a)
  | 5, a, _ => .inl (.yn a)
  | 6, a, b => .inl (.ye (a, b))
  | 7, a, _ => .inl (.sol a)
  | 8, a, b => .inl (.y1 (a, b))
  | 9, a, b => .inl (.y2 (a, b))
  | 10, a, b => .inl (.y3 (a, b))
  | 11, a, b => .inl (.y4 (a, b))
  | 12, a, b => .inl (.y5 (a, b))
  | 13, a, b => .inl (.y6 (a, b))
  | 14, a, b => .azim2 (a, b)
  | 15, a, b => .azim3 (a, b)
  | 16, a, b => .rhazim2 (a, b)
  | 17, a, b => .rhazim3 (a, b)
  | 18, a, b => .y8 (a, b)
  | 19, a, b => .y9 (a, b)
  | _, _, _ => LpVarX.dummy

/-- One-pass column decoder (`k` items). -/
def decodeColsAux (wk wa wb : Nat) : Nat → Nat → List LpVarX × Nat
  | 0, s => ([], s)
  | k + 1, s =>
      let kind := s % wk
      let s1 := s / wk
      let a := s1 % wa
      let s2 := s1 / wa
      let b := s2 % wb
      let s3 := s2 / wb
      let (rest, s4) := decodeColsAux wk wa wb k s3
      (decodeCol kind a b :: rest, s4)

/-- Packed columns: `count:16`, then `count × (kind:5, a, b)` (LSB first);
    `wk = 2^5`, `wa = 2^a-width`, `wb = 2^b-width`.  Values are the archived
    `dr`/`el`/plain arguments materialized by the generator. -/
def decodeCols (wk wa wb : Nat) (s : Nat) : List LpVarX :=
  let n := s % 65536
  let s1 := s / 65536
  (decodeColsAux wk wa wb n s1).1

/-- One-pass instance decoder (`k` items). -/
def decodeInstsAux (wf wi : Nat) : Nat → Nat → List (FamX × Nat) × Nat
  | 0, s => ([], s)
  | k + 1, s =>
      let f := s % wf
      let s1 := s / wf
      let i := s1 % wi
      let s2 := s1 / wi
      let (rest, s3) := decodeInstsAux wf wi k s2
      ((famOfCode f, i) :: rest, s3)

/-- Packed instances: `count:16`, then `count × (fam-code, index)`. -/
def decodeInsts (wf wi : Nat) (s : Nat) : List (FamX × Nat) :=
  let n := s % 65536
  let s1 := s / 65536
  (decodeInstsAux wf wi n s1).1

/-- One-pass multiplier decoder (`k` fields of `wm = 2^width`). -/
def decodeMultsAux (wm : Nat) : Nat → Nat → List Nat × Nat
  | 0, s => ([], s)
  | k + 1, s =>
      let m := s % wm
      let s1 := s / wm
      let (rest, s2) := decodeMultsAux wm k s1
      (m :: rest, s2)

/-- Packed multipliers: `count:16`, then `count` fields of `wm` bits. -/
def decodeMults (wm : Nat) (s : Nat) : List Nat :=
  let n := s % 65536
  let s1 := s / 65536
  (decodeMultsAux wm n s1).1

/-- One-pass row-index-row decoder (`k` positions of `wi`). -/
def decodeRowIdxRow (wi : Nat) : Nat → Nat → List Nat × Nat
  | 0, s => ([], s)
  | k + 1, s =>
      let x := s % wi
      let s1 := s / wi
      let (rest, s2) := decodeRowIdxRow wi k s1
      (x :: rest, s2)

/-- One-pass row-index decoder: `k` rows of `len:wl + len × pos:wi`. -/
def decodeRowIdxAux (wl wi : Nat) : Nat → Nat → List (List Nat) × Nat
  | 0, s => ([], s)
  | k + 1, s =>
      let len := s % wl
      let s1 := s / wl
      let (row, s2) := decodeRowIdxRow wi len s1
      let (rest, s3) := decodeRowIdxAux wl wi k s2
      (row :: rest, s3)

/-- Packed row-major column indices: `rows:16`, then per row
    `len:wl` + `len × pos:wi`. -/
def decodeRowIdx (wl wi : Nat) (s : Nat) : List (List Nat) :=
  let n := s % 65536
  let s1 := s / 65536
  (decodeRowIdxAux wl wi n s1).1

/-! ## §3 `getD` of a map as a `get?` function -/

/-- `List.getD` of a mapped list is `Option.elim` of the source row;
    lets a derived list be exposed as a per-row function without the
    quadratic prefix walk of `getD` (and without a `match` auxiliary,
    which the kernel does not unfold definitionally). -/
theorem getD_map_elim {α β : Type} (l : List α) (f : α → β) (d : β) (j : Nat) :
    (l.map f).getD j d = (l[j]?).elim d f := by
  induction l generalizing j with
  | nil => rfl
  | cons a t ih =>
      cases j with
      | zero => rfl
      | succ j => simpa using ih j

end Kepler.Text.LP.G5

namespace LpPackedAlign

open Kepler.Text.LP
open Kepler.Text.LP.G5
open LpSparseCheck

/-- Function-based mirror of `alignOk`: the row and index of row `j` come
    from `rowAt j` / `idxAt j` instead of `rows.getD j []` / `idxs.getD j []`.
    Definitionally the same check for `rowAt := fun j => rows.getD j []`
    (`alignOk_eq_alignOkF`); a terminal instantiates `rowAt` with a
    single-row computation, so the kernel re-evaluates one row per use
    instead of re-walking a `List.getD` prefix. -/
def alignOkF (cols : List LpVarX) (rows : List (List (LpVarX × Int)))
    (idxs : List (List Nat)) (rowAt : Nat → List (LpVarX × Int))
    (idxAt : Nat → List Nat) (sp : LpFarkasCoreSp) : Bool :=
  match sp with
  | ⟨colsSp, rhsSp, multsSp⟩ =>
    decide (colsSp.length = cols.length) &&
    decide (idxs.length = rows.length) &&
    (List.range rows.length).all (fun j =>
      decide ((idxAt j).length = (rowAt j).length) &&
      (List.range (rowAt j).length).all (fun k =>
        decide ((idxAt j).getD k 0 < colsSp.length) &&
        (cols.getD ((idxAt j).getD k 0) LpVarX.dummy
          == ((rowAt j).getD k rowDefX).1) &&
        (spLookup (colsSp.getD ((idxAt j).getD k 0) []) j
          == ((rowAt j).getD k rowDefX).2))) &&
    (List.range colsSp.length).all (fun i =>
      (colsSp.getD i []).all (fun p =>
        decide (p.1 < rows.length) &&
        (termCoefAt (rowAt p.1) (idxAt p.1) i == p.2)))

/-- `alignOk` is the `getD` instance of `alignOkF` (definitional). -/
theorem alignOk_eq_alignOkF (cols : List LpVarX)
    (rows : List (List (LpVarX × Int))) (idxs : List (List Nat))
    (sp : LpFarkasCoreSp) :
    alignOk cols rows idxs sp
      = alignOkF cols rows idxs (fun j => rows.getD j [])
          (fun j => idxs.getD j []) sp :=
  rfl

end LpPackedAlign
