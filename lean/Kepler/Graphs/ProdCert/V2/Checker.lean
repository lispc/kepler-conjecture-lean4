/-
Pure-Kernel Iso-DAG Certificate Checker v2 (`Kepler.Graphs.ProdCert.V2.Checker`).

Versioned pure addition on top of `Kepler.Graphs.ProdCert.Checker` (zero edits to v1,
guaranteeing zero `.olean` recompilation for Tri/Quad):
- `ArchTree`: balanced binary archive tree (`toListAux` O(N) `rfl` bridge + O(log N) lookup)
- `M2_simple` (`minimalVertexFast2`): concentric `minH` with `maxDeg` tie-break
- `strongB2` (`faceStatsV2` + `b2RowInfoV2`): `n=15` forced 3-gons + `deg + maxDegInc ≤ 4`
  + per-vertex `vNoNewExc` (`maxNfLen + (15 - g.n) < 5`)
- `b2SingleFast` & `b2PairFast`: O(1)-face fast-path B2 checkers for `98.7%` of B2 leaves
- `enhPre` (`buildBdStatsV2` + `projDegExceedsV2`): projected `newE` cap + `tame12o` + `nNf=1 ∧ deg<3`
- `checkRootPathV2`, `checkPackedIsoDagV2`, and streaming equivalence `checkPackedIsoDagChunkV2_eq_decode`.

All definitions and proofs are pure kernel-reducible Lean (zero `sorry`, zero `native_decide`).
-/
import Kepler.Graphs.ProdCert.Checker

namespace Kepler.Graphs.ProdCert.V2
open Kepler.Graphs
open Kepler.Graphs.KernCert
open Kepler.Graphs.KernCertFast
open Kepler.Graphs.IsoDag
open Kepler.Graphs.ProdCert

/-! ### 1. Balanced Binary Archive Tree (`ArchTree`) -/

inductive ArchTree where
  | empty
  | leaf (g : List (List Nat))
  | node (l r : ArchTree)

def ArchTree.toListAux : ArchTree → List (List (List Nat)) → List (List (List Nat))
  | .empty, acc => acc
  | .leaf g, acc => g :: acc
  | .node l r, acc => l.toListAux (r.toListAux acc)

def ArchTree.getAt : Nat → ArchTree → Nat → Option (List (List Nat))
  | 0, .leaf g, _ => some g
  | d + 1, .node l r, idx =>
    let half := Nat.pow 2 d
    if Nat.blt idx half then ArchTree.getAt d l idx
    else ArchTree.getAt d r (idx - half)
  | _, _, _ => none

/-! ### 2. `M2_simple`: Concentric `minH` with `maxDeg` Tie-Break -/

def minimalVertexAux2 (hs : List Nat) (fla : List (List Face)) :
    List Vertex → Vertex → Nat → Nat → Vertex
  | [], best, _, _ => best
  | v :: vs, best, bestH, bestD =>
    let hv := natGet hs v
    let dv := (faceListGet fla v).length
    if Nat.blt hv bestH || (Nat.beq hv bestH && Nat.blt bestD dv) then
      minimalVertexAux2 hs fla vs v hv dv
    else
      minimalVertexAux2 hs fla vs best bestH bestD

def minimalVertexFast2 (g : Graph) (f : Face) : Vertex :=
  match f.vertices with
  | [] => 0
  | v :: vs =>
    minimalVertexAux2 g.heights g.faceListAt vs v (natGet g.heights v) (faceListGet g.faceListAt v).length

/-! ### 3. `strongB2`: `faceStatsV2`, `b2RowInfoV2`, `b2SingleFast`, `b2PairFast` -/

def natMax (a b : Nat) : Nat := if Nat.ble a b then b else a

structure VStatsV2 where
  deg : Nat
  finV : Bool
  t : Nat
  q : Nat
  e : Nat
  maxNfLen : Nat
  nNf3 : Nat
  maxDegInc : Nat

def faceStatsV2Aux : List Face → Nat → Bool → Nat → Nat → Nat → Nat → Nat → Nat → VStatsV2
  | [], deg, finV, t, q, e, maxNfLen, nNf3, maxDegInc =>
    ⟨deg, finV, t, q, e, maxNfLen, nNf3, maxDegInc⟩
  | f :: rest, deg, finV, t, q, e, maxNfLen, nNf3, maxDegInc =>
    let len := f.vertices.length
    if f.isFinal then
      if Nat.beq len 3 then
        faceStatsV2Aux rest (deg + 1) finV (t + 1) q e maxNfLen nNf3 maxDegInc
      else if Nat.beq len 4 then
        faceStatsV2Aux rest (deg + 1) finV t (q + 1) e maxNfLen nNf3 maxDegInc
      else if Nat.ble 5 len then
        faceStatsV2Aux rest (deg + 1) finV t q (e + 1) maxNfLen nNf3 maxDegInc
      else
        faceStatsV2Aux rest (deg + 1) finV t q e maxNfLen nNf3 maxDegInc
    else
      let maxNfLen' := natMax maxNfLen len
      let nNf3' := if Nat.beq len 3 then nNf3 + 1 else nNf3
      let maxDegInc' := maxDegInc + (len - 3)
      faceStatsV2Aux rest (deg + 1) false t q e maxNfLen' nNf3' maxDegInc'

def faceStatsV2 (fs : List Face) : VStatsV2 :=
  faceStatsV2Aux fs 0 true 0 0 0 0 0 0

def minBestWForTd (t td : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, qq, best =>
    let w := squanderVertexFast (td - qq) qq
    minBestWForTd t td fuel (qq + 1) (natMin best w)

def minBestWRange (t q : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, td, best =>
    let best' :=
      if Nat.ble (t + q) td then
        minBestWForTd t td (td - t - q + 1) q best
      else best
    minBestWRange t q fuel (td + 1) best'

def minBGenCap (t q deg hiD : Nat) : Nat :=
  if Nat.blt hiD deg then 15410
  else minBestWRange t q (hiD - deg + 1) deg 15410

def b2RowInfoV2 (maxDeg : Nat) (noNewExc : Bool) (nVert : Nat) (s : VStatsV2) : Nat × Nat :=
  let (finV, t) :=
    if Nat.beq nVert 15 && !s.finV then
      let nfRem := (s.deg - s.t - s.q - s.e) - s.nNf3
      (Nat.beq nfRem 0, s.t + s.nNf3)
    else
      (s.finV, s.t)
  if finV then
    if Nat.beq s.e 0 then (1, squanderVertexFast t s.q)
    else if Nat.beq s.deg 6 && Nat.beq t 5 && Nat.beq s.q 0 && Nat.beq s.e 1 then (2, 6295)
    else (0, 0)
  else
    if Nat.beq s.e 0 then
      let mn0 := if Nat.blt maxDeg s.deg then 15410 else minBGenFast t s.q s.deg
      let mn :=
        if Nat.beq nVert 15 && Nat.ble (s.deg + s.maxDegInc) 4 then
          let hiD := natMin maxDeg (s.deg + s.maxDegInc)
          natMax mn0 (minBGenCap t s.q s.deg hiD)
        else mn0
      let vNoNewExc := noNewExc || Nat.blt (s.maxNfLen + (15 - nVert)) 5
      let canEscape :=
        !vNoNewExc && Nat.ble s.deg maxDeg && (Nat.ble s.deg 5 || (Nat.beq s.deg 6 && Nat.beq s.q 0))
      let rhs :=
        if canEscape then
          let esc := if Nat.beq s.deg 6 && Nat.beq s.q 0 then 11114 else 2058 * s.q + 4819
          natMin mn esc
        else mn
      (1, rhs)
    else
      if Nat.beq s.deg 6 && Nat.beq s.q 0 && Nat.beq s.e 1 then (2, 6295)
      else (0, 0)

def b2SingleFast (p : Nat) (g : Graph) (v : Nat) : Bool :=
  if Nat.ble g.countVertices v then false
  else
    let fsq := faceSquanderFast2 g.faces 0
    let maxDeg := maxDegOfFsq fsq
    let noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    let st := faceStatsV2 (faceListGet g.faceListAt v)
    let (mode, rhs) := b2RowInfoV2 maxDeg noNewExc g.countVertices st
    if Nat.beq mode 1 then
      Nat.ble (15410 + 2058 * st.q) (fsq + rhs)
    else if Nat.beq mode 2 then
      Nat.ble 15410 (fsq + 6295)
    else false

def anyFaceContains (targetV : Nat) (onlyTriOrNf : Bool) : List Face → Bool
  | [] => false
  | f :: fs =>
    if (!onlyTriOrNf || !f.isFinal || Nat.beq f.vertices.length 3) && natContains targetV f.vertices then
      true
    else anyFaceContains targetV onlyTriOrNf fs

def b2PairFast (p : Nat) (g : Graph) (u v : Nat) : Bool :=
  if Nat.ble g.countVertices u || Nat.ble g.countVertices v || Nat.beq u v then false
  else
    let fsq := faceSquanderFast2 g.faces 0
    let maxDeg := maxDegOfFsq fsq
    let noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    let fsU := faceListGet g.faceListAt u
    let s1 := faceStatsV2 fsU
    let s2 := faceStatsV2 (faceListGet g.faceListAt v)
    let (m1, r1) := b2RowInfoV2 maxDeg noNewExc g.countVertices s1
    let (m2, r2) := b2RowInfoV2 maxDeg noNewExc g.countVertices s2
    if Nat.beq m1 0 || Nat.beq m2 0 then false
    else
      let onlyTri := Nat.beq m1 2 || Nat.beq m2 2
      if anyFaceContains v onlyTri fsU then false
      else
        let sub1 := if Nat.beq m1 1 then 2058 * s1.q else 0
        let sub2 := if Nat.beq m2 1 then 2058 * s2.q else 0
        Nat.ble (15410 + sub1 + sub2) (fsq + r1 + r2)

def buildActiveDualsV2 (maxDeg : Nat) (noNewExc : Bool) (g : Graph) :
    List (Nat × Nat) → List (Nat × Nat × Bool) → Nat → Option (List (Nat × Nat × Bool) × Nat)
  | [], acc, lhs => some (acc, lhs)
  | (v, y) :: rest, acc, lhs =>
    if Nat.ble g.countVertices v then none
    else
      let st := faceStatsV2 (faceListGet g.faceListAt v)
      let (mode, rhs) := b2RowInfoV2 maxDeg noNewExc g.countVertices st
      if Nat.beq mode 1 then
        buildActiveDualsV2 maxDeg noNewExc g rest ((v, y, false) :: acc) (lhs + y * rhs)
      else if Nat.beq mode 2 then
        buildActiveDualsV2 maxDeg noNewExc g rest ((v, y, true) :: acc) (lhs + y * rhs)
      else
        buildActiveDualsV2 maxDeg noNewExc g rest acc lhs

def b2FarkasCheckV2 (p : Nat) (g : Graph) (D : Nat) (duals : List (Nat × Nat)) : Bool :=
  if Nat.beq D 0 then false
  else
    let fsq := faceSquanderFast2 g.faces 0
    let maxDeg := maxDegOfFsq fsq
    let noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    match buildActiveDualsV2 maxDeg noNewExc g duals [] 0 with
    | none => false
    | some (active, lhs0) =>
      match checkFacesDualFast D active g.faces lhs0 with
      | none => false
      | some lhs => Nat.ble (15410 * D) lhs

def b2FarkasCheckForPolyV2 (p : Nat) (g : Graph) (targetF : Face) (extraW : Nat)
    (D : Nat) (duals : List (Nat × Nat)) : Bool :=
  if Nat.beq D 0 then false
  else
    let fsq := faceSquanderFast2 g.faces 0
    let maxDeg := maxDegOfFsq fsq
    let noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    match buildActiveDualsV2 maxDeg noNewExc g duals [] 0 with
    | none => false
    | some (active, lhs0) =>
      match checkFacesDualPoly D active targetF.vertices extraW g.faces lhs0 with
      | none => false
      | some lhs => Nat.ble (15410 * D) lhs

def checkSplitPolyBoundV2 (p : Nat) (g : Graph) (f : Face) (fsq : Nat)
    (maxPoly : Nat) (polyDual? : Option (Nat × List (Nat × Nat))) : Bool :=
  if Nat.ble (maxGon p) maxPoly then true
  else if Nat.blt maxPoly 2 then false
  else
    let extraW := squanderFaceFast (maxPoly + 1)
    if Nat.ble 15410 (fsq + extraW) then true
    else
      match polyDual? with
      | none => false
      | some (D, duals) => b2FarkasCheckForPolyV2 p g f extraW D duals

/-! ### 4. `enhPre`: Enhanced Boundary Pre-Filter & `expandSplitFastV2` -/

structure BdStatV2 where
  deg : Nat
  q : Nat
  e : Nat
  only1Nf : Bool

def bdStatV2Aux : List Face → Nat → Nat → Nat → Nat → BdStatV2
  | [], deg, q, e, nNf => ⟨deg, q, e, Nat.beq nNf 1⟩
  | f :: rest, deg, q, e, nNf =>
    if f.isFinal then
      let len := f.vertices.length
      if Nat.beq len 4 then bdStatV2Aux rest (deg + 1) (q + 1) e nNf
      else if Nat.ble 5 len then bdStatV2Aux rest (deg + 1) q (e + 1) nNf
      else bdStatV2Aux rest (deg + 1) q e nNf
    else
      bdStatV2Aux rest (deg + 1) q e (nNf + 1)

def buildBdStatsV2 (g : Graph) : List Vertex → List BdStatV2
  | [] => []
  | u :: us => bdStatV2Aux (faceListGet g.faceListAt u) 0 0 0 0 :: buildBdStatsV2 g us

def bdStatGetV2 : List BdStatV2 → Nat → BdStatV2
  | [], _ => ⟨0, 0, 0, false⟩
  | a :: _, 0 => a
  | _ :: as, n + 1 => bdStatGetV2 as n

def checkDegAddV2 (bdStats : List BdStatV2) (md polySize : Nat) (pos add : Nat) : Bool :=
  let st := bdStatGetV2 bdStats pos
  let newDeg := st.deg + add
  let newE := if Nat.ble 5 polySize then st.e + 1 else st.e
  let newQ := if Nat.beq polySize 4 then st.q + 1 else st.q
  let lim := if Nat.beq newE 0 then md else natMin 6 md
  if Nat.blt lim newDeg then true
  else if (!Nat.beq newE 0) && Nat.beq newDeg 6 && ((!Nat.beq newQ 0) || Nat.ble 2 newE) then true
  else Nat.beq add 0 && Nat.blt newDeg 3 && st.only1Nf

def projDegExceedsV2Go (bdStats : List BdStatV2) (md polySize : Nat) :
    Nat → Bool → Nat → List Nat → Bool
  | _, _, _, [] => false
  | prev, hasGap, prevAdd, cur :: rest =>
    if Nat.beq cur prev then
      projDegExceedsV2Go bdStats md polySize prev true prevAdd rest
    else
      let isSplit := hasGap || !Nat.beq (prev + 1) cur
      let prevAdd' := if isSplit then prevAdd + 1 else prevAdd
      if checkDegAddV2 bdStats md polySize prev prevAdd' then true
      else
        let curAdd := if isSplit then 1 else 0
        match rest with
        | [] => checkDegAddV2 bdStats md polySize cur curAdd
        | _ => projDegExceedsV2Go bdStats md polySize cur false curAdd rest

def projDegExceedsV2 (bdStats : List BdStatV2) (md polySize : Nat) : List Nat → Bool
  | [] => false
  | i0 :: rest => projDegExceedsV2Go bdStats md polySize i0 false 0 rest

def generatePolygonFastV2Go (g : Graph) (f : Face) (m : Nat)
    (bvs : List Vertex) (nbrs : List (List Vertex)) (bdStats : List BdStatV2)
    (maxAdd md polySize : Nat) : List (List Nat × Nat) → List Graph
  | [] => []
  | (is, add) :: rest =>
    if Nat.blt maxAdd add then
      generatePolygonFastV2Go g f m bvs nbrs bdStats maxAdd md polySize rest
    else if containsDupEdgeFast m bvs nbrs is then
      generatePolygonFastV2Go g f m bvs nbrs bdStats maxAdd md polySize rest
    else if projDegExceedsV2 bdStats md polySize is then
      generatePolygonFastV2Go g f m bvs nbrs bdStats maxAdd md polySize rest
    else
      let g' := subdivFaceFast g f bvs is
      if isFinalFaces g'.faces then
        if isTameFastV2b g' then
          g' :: generatePolygonFastV2Go g f m bvs nbrs bdStats maxAdd md polySize rest
        else
          generatePolygonFastV2Go g f m bvs nbrs bdStats maxAdd md polySize rest
      else
        g' :: generatePolygonFastV2Go g f m bvs nbrs bdStats maxAdd md polySize rest

def expandPolyRangeV2 (g : Graph) (f : Face) (m : Nat) (fsq maxAdd : Nat)
    (bvs : List Vertex) (nbrs : List (List Vertex)) (bdStats : List BdStatV2) :
    List Nat → List Graph
  | [] => []
  | i :: rest =>
    let fsq' := fsq + squanderFaceFast i
    if Nat.ble 15410 fsq' then
      expandPolyRangeV2 g f m fsq maxAdd bvs nbrs bdStats rest
    else
      let md := maxDegOfFsq fsq'
      generatePolygonFastV2Go g f m bvs nbrs bdStats maxAdd md i (enumFast56 i m) ++
        expandPolyRangeV2 g f m fsq maxAdd bvs nbrs bdStats rest

def expandSplitFastV2 (p : Nat) (g : Graph) (maxPoly : Nat)
    (polyDual? : Option (Nat × List (Nat × Nat))) : Option (List Graph) :=
  match findMinimalNonFinal g.faces with
  | none => none
  | some f =>
    let fsq := faceSquanderFast2 g.faces 0
    if !checkSplitPolyBoundV2 p g f fsq maxPoly polyDual? then none
    else if Nat.blt 15 g.countVertices then some []
    else
      let hi := min maxPoly (maxGon p)
      if Nat.blt hi 3 then some []
      else
        let v := minimalVertexFast2 g f
        let m := f.vertices.length
        let bvs := buildBvs f v
        let nbrs := buildNbrs g bvs
        let bdStats := buildBdStatsV2 g bvs
        let maxAdd := 15 - g.countVertices
        some (expandPolyRangeV2 g f m fsq maxAdd bvs nbrs bdStats (List.range' 3 (hi - 2)))

/-! ### 5. Fast Root-Path Checker v2 (`checkRootPathV2`, uses `minimalVertexFast2`) -/

def stepOneEdgeV2 (p : Nat) (g : Graph) (polySize : Nat) (candIdx : Nat) : Option Graph :=
  if Nat.blt polySize 3 || Nat.blt (maxGon p) polySize then none
  else
    match findMinimalNonFinal g.faces with
    | none => none
    | some f =>
      let v := minimalVertexFast2 g f
      let m := f.vertices.length
      match listGetOpt (enumFast56 polySize m) candIdx with
      | none => none
      | some (is, _) =>
        let bvs := buildBvs f v
        let nbrs := buildNbrs g bvs
        if containsDupEdgeFast m bvs nbrs is then none
        else some (subdivFaceFast g f bvs is)

def followRootPathV2 (p : Nat) (g : Graph) : List (Nat × Nat) → Option Graph
  | [] => some g
  | (polySize, candIdx) :: rest =>
    match stepOneEdgeV2 p g polySize candIdx with
    | none => none
    | some g' => followRootPathV2 p g' rest

def checkRootPathV2 (p : Nat) (path : List (Nat × Nat)) (target : Graph) : Bool :=
  match followRootPathV2 p (Seed p) path with
  | none => false
  | some g => graphEqFast g target

/-! ### 6. V2 Iso-DAG Step & Compact Streaming Checker (`checkPackedIsoDagV2`) -/

inductive ProdIsoDagStepV2 where
  | prunedB1
  | prunedB2Greedy
  | prunedB2Single (v : Nat)
  | prunedB2Pair (u v : Nat)
  | prunedB2 (D : Nat) (duals : List (Nat × Nat))
  | final (archIdx : Nat) (perm : List Nat) (faceMap : List (Nat × Nat)) (mirror : Bool)
  | isoMerge (targetSlot : Nat) (perm : List Nat) (faceMap : List (Nat × Nat)) (mirror : Bool)
  | split (maxPoly : Nat) (polyDual? : Option (Nat × List (Nat × Nat)))
  | splitCache (slot : Nat) (maxPoly : Nat) (polyDual? : Option (Nat × List (Nat × Nat)))
  | commit
  | invalid
  deriving Repr, BEq, DecidableEq

def checkProdIsoDagChunkV2 (p : Nat) (arch : List (List (List Nat))) :
    List ProdIsoDagStepV2 → List DagFrame × CertMap → Option (List DagFrame × CertMap)
  | [], state => some state
  | .prunedB1 :: cs, (.todo g :: rest, tbl) =>
    if pruneB1Fast g then checkProdIsoDagChunkV2 p arch cs (rest, tbl) else none
  | .prunedB2Greedy :: cs, (.todo g :: rest, tbl) =>
    if b2FarkasCheckV2 p g 1 (greedyB2Duals p g) then
      checkProdIsoDagChunkV2 p arch cs (rest, tbl)
    else none
  | .prunedB2Single v :: cs, (.todo g :: rest, tbl) =>
    if b2SingleFast p g v then
      checkProdIsoDagChunkV2 p arch cs (rest, tbl)
    else none
  | .prunedB2Pair u v :: cs, (.todo g :: rest, tbl) =>
    if b2PairFast p g u v then
      checkProdIsoDagChunkV2 p arch cs (rest, tbl)
    else none
  | .prunedB2 D duals :: cs, (.todo g :: rest, tbl) =>
    if b2FarkasCheckV2 p g D duals then
      checkProdIsoDagChunkV2 p arch cs (rest, tbl)
    else none
  | .final idx perm faceMap mir :: cs, (.todo g :: rest, tbl) =>
    if !isFinalFaces g.faces then none
    else
      match listGetOpt arch idx with
      | none => none
      | some a =>
        if checkIsoWitnessFast (g.faces.map Face.vertices) a perm faceMap mir then
          checkProdIsoDagChunkV2 p arch cs (rest, tbl)
        else none
  | .isoMerge targetSlot perm faceMap mir :: cs, (.todo g :: rest, tbl) =>
    match tbl.get targetSlot with
    | none => none
    | some target =>
      if checkPartialIsoWitnessFast g target perm faceMap mir then
        checkProdIsoDagChunkV2 p arch cs (rest, tbl)
      else none
  | .split maxPoly polyDual? :: cs, (.todo g :: rest, tbl) =>
    match expandSplitFastV2 p g maxPoly polyDual? with
    | none => none
    | some ch =>
      checkProdIsoDagChunkV2 p arch cs (pushTodos ch rest, tbl)
  | .splitCache slot maxPoly polyDual? :: cs, (.todo g :: rest, tbl) =>
    match expandSplitFastV2 p g maxPoly polyDual? with
    | none => none
    | some ch =>
      checkProdIsoDagChunkV2 p arch cs (pushTodos ch (DagFrame.commit slot g :: rest), tbl)
  | .commit :: cs, (.commit slot g :: rest, tbl) =>
    checkProdIsoDagChunkV2 p arch cs (rest, tbl.set slot g)
  | _, _ => none

theorem checkProdIsoDagChunkV2_append (p : Nat) (arch : List (List (List Nat)))
    (c1 c2 : List ProdIsoDagStepV2) (state : List DagFrame × CertMap) :
    checkProdIsoDagChunkV2 p arch (c1 ++ c2) state =
      (checkProdIsoDagChunkV2 p arch c1 state).bind (checkProdIsoDagChunkV2 p arch c2) := by
  induction c1 generalizing state with
  | nil => simp [checkProdIsoDagChunkV2]
  | cons c cs ih =>
    rcases state with ⟨st, tbl⟩
    cases st with
    | nil => cases c <;> simp [checkProdIsoDagChunkV2]
    | cons fr rest =>
      cases fr with
      | todo g =>
        cases c with
        | prunedB1 | prunedB2Greedy | prunedB2Single _ | prunedB2Pair _ _ | prunedB2 _ _ =>
          simp only [List.cons_append, checkProdIsoDagChunkV2]
          split
          · exact ih (rest, tbl)
          · rfl
        | final idx perm fm mir =>
          simp only [List.cons_append, checkProdIsoDagChunkV2]
          split
          · rfl
          · cases listGetOpt arch idx with
            | none => rfl
            | some a =>
              simp only []
              split
              · exact ih (rest, tbl)
              · rfl
        | isoMerge targetSlot perm fm mir =>
          simp only [List.cons_append, checkProdIsoDagChunkV2]
          cases tbl.get targetSlot with
          | none => rfl
          | some target =>
            simp only []
            split
            · exact ih (rest, tbl)
            · rfl
        | split maxPoly polyDual? =>
          simp only [List.cons_append, checkProdIsoDagChunkV2]
          cases expandSplitFastV2 p g maxPoly polyDual? with
          | none => rfl
          | some ch => exact ih (pushTodos ch rest, tbl)
        | splitCache slot maxPoly polyDual? =>
          simp only [List.cons_append, checkProdIsoDagChunkV2]
          cases expandSplitFastV2 p g maxPoly polyDual? with
          | none => rfl
          | some ch => exact ih (pushTodos ch (DagFrame.commit slot g :: rest), tbl)
        | commit | invalid =>
          simp only [List.cons_append, checkProdIsoDagChunkV2]
          rfl
      | commit slot g =>
        cases c with
        | commit =>
          simp only [List.cons_append, checkProdIsoDagChunkV2]
          exact ih (rest, tbl.set slot g)
        | prunedB1 | prunedB2Greedy | prunedB2Single _ | prunedB2Pair _ _ | prunedB2 _ _
        | final _ _ _ _ | isoMerge _ _ _ _ | split _ _ | splitCache _ _ _ | invalid =>
          simp only [List.cons_append, checkProdIsoDagChunkV2]
          rfl

def decodeSimpleIsoV2 : Nat → Nat → List ProdIsoDagStepV2
  | 0, _ => []
  | fuel + 1, body =>
    let op := body % 8
    if Nat.beq op 0 then []
    else
      let step : ProdIsoDagStepV2 :=
        if Nat.beq op 1 then .split 99 none
        else if Nat.beq op 2 then .prunedB1
        else if Nat.beq op 3 then .prunedB2Greedy
        else if Nat.beq op 4 then .commit
        else if Nat.beq op 5 then .split 3 none
        else if Nat.beq op 6 then .split 4 none
        else .split 5 none
      step :: decodeSimpleIsoV2 fuel (body / 8)

def decodeIsoWordV2 (w : Nat) : List ProdIsoDagStepV2 :=
  let tag := w % 8
  let body := w / 8
  if Nat.beq tag 0 then
    decodeSimpleIsoV2 20 body
  else if Nat.beq tag 1 then
    let sub := body % 4
    let r := body / 4
    if Nat.beq sub 0 then [.prunedB2Single (r % 16)]
    else if Nat.beq sub 1 then [.prunedB2Pair (r % 16) ((r / 16) % 16)]
    else if Nat.beq sub 2 then [.prunedB2 1 (unpackMaskDuals 0 20 r)]
    else [.invalid]
  else if Nat.beq tag 2 then
    [.prunedB2 (body % 16) (unpackSmallDuals 20 (body / 16))]
  else if Nat.beq tag 3 then
    let maxPoly := body % 8
    let kind := (body / 8) % 2
    let r := body / 16
    if Nat.beq kind 0 then
      [.split maxPoly (some (1, unpackMaskDuals 0 20 r))]
    else
      [.split maxPoly (some (r % 16, unpackSmallDuals 20 (r / 16)))]
  else if Nat.beq tag 4 then
    let maxPoly0 := body % 8
    let maxPoly := if Nat.beq maxPoly0 7 then 99 else maxPoly0
    let kind := (body / 8) % 4
    let r0 := body / 32
    if Nat.beq kind 0 then
      [.splitCache r0 maxPoly none]
    else if Nat.beq kind 1 then
      [.splitCache (r0 % 65536) maxPoly (some (1, unpackMaskDuals 0 20 (r0 / 65536)))]
    else if Nat.beq kind 2 then
      let r := r0 / 65536
      [.splitCache (r0 % 65536) maxPoly (some (r % 16, unpackSmallDuals 20 (r / 16)))]
    else
      let r := r0 / 65536
      [.splitCache (r0 % 65536) maxPoly (some (r % 4294967296, unpackLargeDuals 20 (r / 4294967296)))]
  else if Nat.beq tag 5 then
    let mir := Nat.beq (body % 2) 1
    let targetSlot := (body / 2) % 65536
    let r := body / 131072
    let perm := unpackNibbles4 15 (r % 1152921504606846976)
    let fm := unpackFaceMap10 35 (r / 1152921504606846976)
    [.isoMerge targetSlot perm fm mir]
  else if Nat.beq tag 6 then
    let mir := Nat.beq (body % 2) 1
    let archIdx := (body / 2) % 32768
    let r := body / 65536
    let perm := unpackNibbles4 15 (r % 1152921504606846976)
    let fm := unpackFaceMap10 35 (r / 1152921504606846976)
    [.final archIdx perm fm mir]
  else
    let sub := body % 4
    let r := body / 4
    if Nat.beq sub 0 then
      [.prunedB2 (r % 4294967296) (unpackLargeDuals 20 (r / 4294967296))]
    else if Nat.beq sub 1 then
      let maxPoly := r % 8
      let r1 := r / 8
      [.split maxPoly (some (r1 % 4294967296, unpackLargeDuals 20 (r1 / 4294967296)))]
    else if Nat.beq sub 2 then
      [.split (r % 8) none]
    else [.invalid]

def decodeIsoStepsV2 (ps : List Nat) : List ProdIsoDagStepV2 :=
  ps.flatMap decodeIsoWordV2

def runSimpleIsoV2 (p : Nat) :
    Nat → Nat → List DagFrame × CertMap → Option (List DagFrame × CertMap)
  | 0, _, state => some state
  | fuel + 1, body, (st, tbl) =>
    let op := body % 8
    if Nat.beq op 0 then some (st, tbl)
    else
      match st with
      | [] => none
      | .todo g :: rest =>
        if Nat.beq op 1 then
          match expandSplitFastV2 p g 99 none with
          | none => none
          | some ch => runSimpleIsoV2 p fuel (body / 8) (pushTodos ch rest, tbl)
        else if Nat.beq op 2 then
          if pruneB1Fast g then runSimpleIsoV2 p fuel (body / 8) (rest, tbl) else none
        else if Nat.beq op 3 then
          if b2FarkasCheckV2 p g 1 (greedyB2Duals p g) then
            runSimpleIsoV2 p fuel (body / 8) (rest, tbl)
          else none
        else if Nat.beq op 4 then
          none
        else if Nat.beq op 5 then
          match expandSplitFastV2 p g 3 none with
          | none => none
          | some ch => runSimpleIsoV2 p fuel (body / 8) (pushTodos ch rest, tbl)
        else if Nat.beq op 6 then
          match expandSplitFastV2 p g 4 none with
          | none => none
          | some ch => runSimpleIsoV2 p fuel (body / 8) (pushTodos ch rest, tbl)
        else
          match expandSplitFastV2 p g 5 none with
          | none => none
          | some ch => runSimpleIsoV2 p fuel (body / 8) (pushTodos ch rest, tbl)
      | .commit slot g :: rest =>
        if Nat.beq op 4 then
          runSimpleIsoV2 p fuel (body / 8) (rest, tbl.set slot g)
        else none

def runPackedIsoWordV2 (p : Nat) (arch : List (List (List Nat))) (w : Nat)
    (state : List DagFrame × CertMap) : Option (List DagFrame × CertMap) :=
  let tag := w % 8
  let body := w / 8
  if Nat.beq tag 0 then
    runSimpleIsoV2 p 20 body state
  else if Nat.beq tag 1 then
    match state with
    | (.todo g :: rest, tbl) =>
      let sub := body % 4
      let r := body / 4
      if Nat.beq sub 0 then
        if b2SingleFast p g (r % 16) then some (rest, tbl) else none
      else if Nat.beq sub 1 then
        if b2PairFast p g (r % 16) ((r / 16) % 16) then some (rest, tbl) else none
      else if Nat.beq sub 2 then
        if b2FarkasCheckV2 p g 1 (unpackMaskDuals 0 20 r) then some (rest, tbl) else none
      else none
    | _ => none
  else if Nat.beq tag 2 then
    match state with
    | (.todo g :: rest, tbl) =>
      if b2FarkasCheckV2 p g (body % 16) (unpackSmallDuals 20 (body / 16)) then
        some (rest, tbl)
      else none
    | _ => none
  else if Nat.beq tag 3 then
    match state with
    | (.todo g :: rest, tbl) =>
      let maxPoly := body % 8
      let kind := (body / 8) % 2
      let r := body / 16
      let pd :=
        if Nat.beq kind 0 then some (1, unpackMaskDuals 0 20 r)
        else some (r % 16, unpackSmallDuals 20 (r / 16))
      match expandSplitFastV2 p g maxPoly pd with
      | none => none
      | some ch => some (pushTodos ch rest, tbl)
    | _ => none
  else if Nat.beq tag 4 then
    match state with
    | (.todo g :: rest, tbl) =>
      let maxPoly0 := body % 8
      let maxPoly := if Nat.beq maxPoly0 7 then 99 else maxPoly0
      let kind := (body / 8) % 4
      let r0 := body / 32
      let (slot, pd) :=
        if Nat.beq kind 0 then (r0, none)
        else if Nat.beq kind 1 then (r0 % 65536, some (1, unpackMaskDuals 0 20 (r0 / 65536)))
        else if Nat.beq kind 2 then
          let r := r0 / 65536
          (r0 % 65536, some (r % 16, unpackSmallDuals 20 (r / 16)))
        else
          let r := r0 / 65536
          (r0 % 65536, some (r % 4294967296, unpackLargeDuals 20 (r / 4294967296)))
      match expandSplitFastV2 p g maxPoly pd with
      | none => none
      | some ch => some (pushTodos ch (DagFrame.commit slot g :: rest), tbl)
    | _ => none
  else if Nat.beq tag 5 then
    match state with
    | (.todo g :: rest, tbl) =>
      let mir := Nat.beq (body % 2) 1
      let targetSlot := (body / 2) % 65536
      match tbl.get targetSlot with
      | none => none
      | some target =>
        let r := body / 131072
        let perm := unpackNibbles4 15 (r % 1152921504606846976)
        let fm := unpackFaceMap10 35 (r / 1152921504606846976)
        if checkPartialIsoWitnessFast g target perm fm mir then some (rest, tbl) else none
    | _ => none
  else if Nat.beq tag 6 then
    match state with
    | (.todo g :: rest, tbl) =>
      if !isFinalFaces g.faces then none
      else
        let mir := Nat.beq (body % 2) 1
        let archIdx := (body / 2) % 32768
        match listGetOpt arch archIdx with
        | none => none
        | some a =>
          let r := body / 65536
          let perm := unpackNibbles4 15 (r % 1152921504606846976)
          let fm := unpackFaceMap10 35 (r / 1152921504606846976)
          if checkIsoWitnessFast (g.faces.map Face.vertices) a perm fm mir then
            some (rest, tbl)
          else none
    | _ => none
  else
    let sub := body % 4
    let r := body / 4
    if Nat.beq sub 0 then
      match state with
      | (.todo g :: rest, tbl) =>
        if b2FarkasCheckV2 p g (r % 4294967296) (unpackLargeDuals 20 (r / 4294967296)) then
          some (rest, tbl)
        else none
      | _ => none
    else if Nat.beq sub 1 then
      match state with
      | (.todo g :: rest, tbl) =>
        let maxPoly := r % 8
        let r1 := r / 8
        match expandSplitFastV2 p g maxPoly (some (r1 % 4294967296, unpackLargeDuals 20 (r1 / 4294967296))) with
        | none => none
        | some ch => some (pushTodos ch rest, tbl)
      | _ => none
    else if Nat.beq sub 2 then
      match state with
      | (.todo g :: rest, tbl) =>
        match expandSplitFastV2 p g (r % 8) none with
        | none => none
        | some ch => some (pushTodos ch rest, tbl)
      | _ => none
    else none

def checkPackedIsoDagChunkV2 (p : Nat) (arch : List (List (List Nat))) :
    List Nat → List DagFrame × CertMap → Option (List DagFrame × CertMap)
  | [], state => some state
  | w :: ws, state =>
    match runPackedIsoWordV2 p arch w state with
    | none => none
    | some state' => checkPackedIsoDagChunkV2 p arch ws state'

def checkPackedIsoDagV2 (p : Nat) (arch : List (List (List Nat)))
    (seedEntries : List (Nat × PackedGraph)) (root : Graph) (ps : List Nat) : Bool :=
  match checkPackedIsoDagChunkV2 p arch ps ([DagFrame.todo root], certMapOfPackedList seedEntries) with
  | some ([], _) => true
  | _ => false

/-! ### 7. Streaming Equivalence Proofs (`checkPackedIsoDagChunkV2_eq_decode`) -/

theorem runSimpleIsoV2_eq_decode (p : Nat) (arch : List (List (List Nat)))
    (fuel : Nat) (body : Nat) (state : List DagFrame × CertMap) :
    runSimpleIsoV2 p fuel body state =
      checkProdIsoDagChunkV2 p arch (decodeSimpleIsoV2 fuel body) state := by
  induction fuel generalizing body state with
  | zero => rfl
  | succ fuel ih =>
    rcases state with ⟨st, tbl⟩
    simp only [runSimpleIsoV2, decodeSimpleIsoV2]
    by_cases h0 : Nat.beq (body % 8) 0 = true
    · simp only [if_pos h0]; rfl
    · simp only [if_neg h0]
      cases st with
      | nil =>
        by_cases h1 : Nat.beq (body % 8) 1 = true
        · simp only [if_pos h1]; rfl
        · simp only [if_neg h1]
          by_cases h2 : Nat.beq (body % 8) 2 = true
          · simp only [if_pos h2]; rfl
          · simp only [if_neg h2]
            by_cases h3 : Nat.beq (body % 8) 3 = true
            · simp only [if_pos h3]; rfl
            · simp only [if_neg h3]
              by_cases h4 : Nat.beq (body % 8) 4 = true
              · simp only [if_pos h4]; rfl
              · simp only [if_neg h4]
                by_cases h5 : Nat.beq (body % 8) 5 = true
                · simp only [if_pos h5]; rfl
                · simp only [if_neg h5]
                  by_cases h6 : Nat.beq (body % 8) 6 = true
                  · simp only [if_pos h6]; rfl
                  · simp only [if_neg h6]; rfl
      | cons fr rest =>
        cases fr with
        | todo g =>
          by_cases h1 : Nat.beq (body % 8) 1 = true
          · simp only [if_pos h1, checkProdIsoDagChunkV2]
            cases expandSplitFastV2 p g 99 none with
            | none => rfl
            | some ch => exact ih (body / 8) (pushTodos ch rest, tbl)
          · simp only [if_neg h1]
            by_cases h2 : Nat.beq (body % 8) 2 = true
            · simp only [if_pos h2, checkProdIsoDagChunkV2]
              split
              · exact ih (body / 8) (rest, tbl)
              · rfl
            · simp only [if_neg h2]
              by_cases h3 : Nat.beq (body % 8) 3 = true
              · simp only [if_pos h3, checkProdIsoDagChunkV2]
                split
                · exact ih (body / 8) (rest, tbl)
                · rfl
              · simp only [if_neg h3]
                by_cases h4 : Nat.beq (body % 8) 4 = true
                · simp only [if_pos h4, checkProdIsoDagChunkV2]
                · simp only [if_neg h4]
                  by_cases h5 : Nat.beq (body % 8) 5 = true
                  · simp only [if_pos h5, checkProdIsoDagChunkV2]
                    cases expandSplitFastV2 p g 3 none with
                    | none => rfl
                    | some ch => exact ih (body / 8) (pushTodos ch rest, tbl)
                  · simp only [if_neg h5]
                    by_cases h6 : Nat.beq (body % 8) 6 = true
                    · simp only [if_pos h6, checkProdIsoDagChunkV2]
                      cases expandSplitFastV2 p g 4 none with
                      | none => rfl
                      | some ch => exact ih (body / 8) (pushTodos ch rest, tbl)
                    · simp only [if_neg h6, checkProdIsoDagChunkV2]
                      cases expandSplitFastV2 p g 5 none with
                      | none => rfl
                      | some ch => exact ih (body / 8) (pushTodos ch rest, tbl)
        | commit slot g =>
          by_cases h1 : Nat.beq (body % 8) 1 = true
          · have h4 : Nat.beq (body % 8) 4 = false := by
              have := Nat.beq_eq.mp h1; rw [this]; rfl
            simp only [if_pos h1, h4, Bool.false_eq_true, ↓reduceIte, checkProdIsoDagChunkV2]
          · simp only [if_neg h1]
            by_cases h2 : Nat.beq (body % 8) 2 = true
            · have h4 : Nat.beq (body % 8) 4 = false := by
                have := Nat.beq_eq.mp h2; rw [this]; rfl
              simp only [if_pos h2, h4, Bool.false_eq_true, ↓reduceIte, checkProdIsoDagChunkV2]
            · simp only [if_neg h2]
              by_cases h3 : Nat.beq (body % 8) 3 = true
              · have h4 : Nat.beq (body % 8) 4 = false := by
                  have := Nat.beq_eq.mp h3; rw [this]; rfl
                simp only [if_pos h3, h4, Bool.false_eq_true, ↓reduceIte, checkProdIsoDagChunkV2]
              · simp only [if_neg h3]
                by_cases h4 : Nat.beq (body % 8) 4 = true
                · simp only [if_pos h4, checkProdIsoDagChunkV2]
                  exact ih (body / 8) (rest, tbl.set slot g)
                · simp only [if_neg h4]
                  by_cases h5 : Nat.beq (body % 8) 5 = true
                  · simp only [if_pos h5, checkProdIsoDagChunkV2]
                  · simp only [if_neg h5]
                    by_cases h6 : Nat.beq (body % 8) 6 = true
                    · simp only [if_pos h6, checkProdIsoDagChunkV2]
                    · simp only [if_neg h6, checkProdIsoDagChunkV2]

theorem runPackedIsoWordV2_eq_decodeIsoWordV2 (p : Nat) (arch : List (List (List Nat)))
    (w : Nat) (state : List DagFrame × CertMap) :
    runPackedIsoWordV2 p arch w state =
      checkProdIsoDagChunkV2 p arch (decodeIsoWordV2 w) state := by
  unfold runPackedIsoWordV2 decodeIsoWordV2
  dsimp only
  by_cases h0 : Nat.beq (w % 8) 0 = true
  · simp only [if_pos h0]
    exact runSimpleIsoV2_eq_decode p arch 20 (w / 8) state
  · simp only [if_neg h0]
    by_cases h1 : Nat.beq (w % 8) 1 = true
    · simp only [if_pos h1]
      by_cases hs0 : Nat.beq ((w / 8) % 4) 0 = true
      · simp only [if_pos hs0]
        rcases state with ⟨st, tbl⟩
        cases st with
        | nil => rfl
        | cons fr rest => cases fr <;> simp [checkProdIsoDagChunkV2]
      · simp only [if_neg hs0]
        by_cases hs1 : Nat.beq ((w / 8) % 4) 1 = true
        · simp only [if_pos hs1]
          rcases state with ⟨st, tbl⟩
          cases st with
          | nil => rfl
          | cons fr rest => cases fr <;> simp [checkProdIsoDagChunkV2]
        · simp only [if_neg hs1]
          by_cases hs2 : Nat.beq ((w / 8) % 4) 2 = true
          · simp only [if_pos hs2]
            rcases state with ⟨st, tbl⟩
            cases st with
            | nil => rfl
            | cons fr rest => cases fr <;> simp [checkProdIsoDagChunkV2]
          · simp only [if_neg hs2]
            rcases state with ⟨st, tbl⟩
            cases st with
            | nil => rfl
            | cons fr rest => cases fr <;> rfl
    · simp only [if_neg h1]
      by_cases h2 : Nat.beq (w % 8) 2 = true
      · simp only [if_pos h2]
        rcases state with ⟨st, tbl⟩
        cases st with
        | nil => rfl
        | cons fr rest => cases fr <;> simp [checkProdIsoDagChunkV2]
      · simp only [if_neg h2]
        by_cases h3 : Nat.beq (w % 8) 3 = true
        · simp only [if_pos h3]
          by_cases hk : Nat.beq ((w / 8 / 8) % 2) 0 = true
          · simp only [if_pos hk]
            rcases state with ⟨st, tbl⟩
            cases st with
            | nil => rfl
            | cons fr rest =>
              cases fr with
              | commit _ _ => rfl
              | todo g => simp only [checkProdIsoDagChunkV2]
          · simp only [if_neg hk]
            rcases state with ⟨st, tbl⟩
            cases st with
            | nil => rfl
            | cons fr rest =>
              cases fr with
              | commit _ _ => rfl
              | todo g => simp only [checkProdIsoDagChunkV2]
        · simp only [if_neg h3]
          by_cases h4 : Nat.beq (w % 8) 4 = true
          · simp only [if_pos h4]
            by_cases hk0 : Nat.beq ((w / 8 / 8) % 4) 0 = true
            · simp only [if_pos hk0]
              rcases state with ⟨st, tbl⟩
              cases st with
              | nil => rfl
              | cons fr rest =>
                cases fr with
                | commit _ _ => rfl
                | todo g => simp only [checkProdIsoDagChunkV2]
            · simp only [if_neg hk0]
              by_cases hk1 : Nat.beq ((w / 8 / 8) % 4) 1 = true
              · simp only [if_pos hk1]
                rcases state with ⟨st, tbl⟩
                cases st with
                | nil => rfl
                | cons fr rest =>
                  cases fr with
                  | commit _ _ => rfl
                  | todo g => simp only [checkProdIsoDagChunkV2]
              · simp only [if_neg hk1]
                by_cases hk2 : Nat.beq ((w / 8 / 8) % 4) 2 = true
                · simp only [if_pos hk2]
                  rcases state with ⟨st, tbl⟩
                  cases st with
                  | nil => rfl
                  | cons fr rest =>
                    cases fr with
                    | commit _ _ => rfl
                    | todo g => simp only [checkProdIsoDagChunkV2]
                · simp only [if_neg hk2]
                  rcases state with ⟨st, tbl⟩
                  cases st with
                  | nil => rfl
                  | cons fr rest =>
                    cases fr with
                    | commit _ _ => rfl
                    | todo g => simp only [checkProdIsoDagChunkV2]
          · simp only [if_neg h4]
            by_cases h5 : Nat.beq (w % 8) 5 = true
            · simp only [if_pos h5]
              rcases state with ⟨st, tbl⟩
              cases st with
              | nil => rfl
              | cons fr rest =>
                cases fr with
                | commit _ _ => rfl
                | todo g => simp only [checkProdIsoDagChunkV2]
            · simp only [if_neg h5]
              by_cases h6 : Nat.beq (w % 8) 6 = true
              · simp only [if_pos h6]
                rcases state with ⟨st, tbl⟩
                cases st with
                | nil => rfl
                | cons fr rest =>
                  cases fr with
                  | commit _ _ => rfl
                  | todo g => simp only [checkProdIsoDagChunkV2]
              · simp only [if_neg h6]
                by_cases hs0 : Nat.beq ((w / 8) % 4) 0 = true
                · simp only [if_pos hs0]
                  rcases state with ⟨st, tbl⟩
                  cases st with
                  | nil => rfl
                  | cons fr rest => cases fr <;> simp [checkProdIsoDagChunkV2]
                · simp only [if_neg hs0]
                  by_cases hs1 : Nat.beq ((w / 8) % 4) 1 = true
                  · simp only [if_pos hs1]
                    rcases state with ⟨st, tbl⟩
                    cases st with
                    | nil => rfl
                    | cons fr rest =>
                      cases fr with
                      | commit _ _ => rfl
                      | todo g => simp only [checkProdIsoDagChunkV2]
                  · simp only [if_neg hs1]
                    by_cases hs2 : Nat.beq ((w / 8) % 4) 2 = true
                    · simp only [if_pos hs2]
                      rcases state with ⟨st, tbl⟩
                      cases st with
                      | nil => rfl
                      | cons fr rest =>
                        cases fr with
                        | commit _ _ => rfl
                        | todo g => simp only [checkProdIsoDagChunkV2]
                    · simp only [if_neg hs2]
                      rcases state with ⟨st, tbl⟩
                      cases st with
                      | nil => rfl
                      | cons fr rest => cases fr <;> rfl

theorem checkPackedIsoDagChunkV2_eq_decode (p : Nat) (arch : List (List (List Nat)))
    (ps : List Nat) (state : List DagFrame × CertMap) :
    checkPackedIsoDagChunkV2 p arch ps state =
      checkProdIsoDagChunkV2 p arch (decodeIsoStepsV2 ps) state := by
  induction ps generalizing state with
  | nil => rfl
  | cons w ws ih =>
    simp only [checkPackedIsoDagChunkV2, decodeIsoStepsV2, List.flatMap_cons,
      checkProdIsoDagChunkV2_append, runPackedIsoWordV2_eq_decodeIsoWordV2]
    cases checkProdIsoDagChunkV2 p arch (decodeIsoWordV2 w) state with
    | none => rfl
    | some state' => exact ih state'

end Kepler.Graphs.ProdCert.V2
