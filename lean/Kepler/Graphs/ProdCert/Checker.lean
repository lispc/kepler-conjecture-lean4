/-
Unified 3-in-1 Production Pure-Kernel Iso-DAG Certificate Checker (`Kepler.Graphs.ProdCert.Checker`).

Integrates:
- Track 1 (`KernCertCompact`): `Prod`-free fixnum `PackedGraph` + self-contained `Nat` word stream
- Track 2 (`KernCertFast`): `expandSplitFast` (both V2b and V2c poly-bound duals), `pruneB1Fast`,
  `b2FarkasCheckFast`, `checkIsoWitnessFast`, inline depth-4 `NatTree` + depth-5 `GraphFaceTree`,
  GMP bitmask bijectivity
- Track 3 (`IsoDagChecker`): unrestricted `PartialIso` (oriented + mirrored), `CertMap`,
  `DagFrame`, Two-Phase Topological Sub-DAG sharding (`certMapOfPackedList`), and fast
  `checkRootPath` reachability witness for shared sub-DAG roots.

All definitions and proofs are pure kernel-reducible Lean (zero `sorry`, zero `native_decide`).
-/
import Kepler.Graphs.KernCertCompact
import Kepler.Graphs.KernCertFast
import Kepler.Graphs.IsoDagChecker

namespace Kepler.Graphs.ProdCert
open Kepler.Graphs
open Kepler.Graphs.KernCert
open Kepler.Graphs.KernCertFast
open Kepler.Graphs.IsoDag

/-! ### 1. Fast Partial-Graph Isomorphism Witness Verifier (`checkPartialIsoWitnessFast`) -/

inductive GraphFaceTree where
  | empty
  | leaf (f : Face)
  | node (l r : GraphFaceTree)

def buildGraphFaceTree : Nat → List Face → GraphFaceTree × List Face
  | 0, [] => (.empty, [])
  | 0, f :: fs => (.leaf f, fs)
  | d + 1, fs =>
    let (l, fs1) := buildGraphFaceTree d fs
    match fs1 with
    | [] => (.node l .empty, [])
    | _ =>
      let (r, fs2) := buildGraphFaceTree d fs1
      (.node l r, fs2)

def getGraphFaceTree5 (t : GraphFaceTree) (idx : Nat) : Option Face :=
  match t with
  | .node l r =>
    let (t1, i1) := if Nat.blt idx 16 then (l, idx) else (r, idx - 16)
    match t1 with
    | .node l r =>
      let (t2, i2) := if Nat.blt i1 8 then (l, i1) else (r, i1 - 8)
      match t2 with
      | .node l r =>
        let (t3, i3) := if Nat.blt i2 4 then (l, i2) else (r, i2 - 4)
        match t3 with
        | .node l r =>
          let (t4, i4) := if Nat.blt i3 2 then (l, i3) else (r, i3 - 2)
          match t4 with
          | .node l r =>
            match (if Nat.beq i4 0 then l else r) with
            | .leaf f => some f
            | _ => none
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

/-- Single-pass GMP bitmask check that every `x ∈ xs` satisfies `x < bound` and `xs.Nodup`. -/
def natNodupMaskLt (bound mask : Nat) : List Nat → Bool
  | [] => true
  | x :: xs =>
    if Nat.ble bound x then false
    else
      let b := Nat.pow 2 x
      if Nat.beq (Nat.mod (Nat.div mask b) 2) 1 then false
      else natNodupMaskLt bound (mask + b) xs

def checkPartialFaceMapTree (n m : Nat) (pt : NatTree) (ft : GraphFaceTree) (mirror : Bool) :
    List Face → List (Nat × Nat) → Nat → Bool
  | [], [], mask => Nat.beq mask (Nat.pow 2 m - 1)
  | f₁ :: fs₁, (idx, rot) :: fm, mask =>
    if Nat.ble m idx then false
    else
      let b := Nat.pow 2 idx
      if Nat.beq (Nat.mod (Nat.div mask b) 2) 1 then false
      else
        match getGraphFaceTree5 ft idx with
        | none => false
        | some f₂ =>
          if f₁.isFinal != f₂.isFinal then false
          else
            let vs₂0 := if mirror then revFast f₂.vertices else f₂.vertices
            let vs₂rot := rotFast rot vs₂0
            if checkMappedEqTree n pt f₁.vertices vs₂rot then
              checkPartialFaceMapTree n m pt ft mirror fs₁ fm (mask + b)
            else false
  | _, _, _ => false

/-- Fast O(sum |f|) explicit witness checker for `PartialIso H₁ H₂` using inline depth-4 `NatTree`,
depth-5 `GraphFaceTree`, GMP bitmask bijectivity, and `revFast`/`rotFast`.
Uses the same `(j, rot)` convention as `checkIsoWitnessFast`:
`f₁.vertices.map perm = rotFast rot (if mirror then revFast f₂.vertices else f₂.vertices)`. -/
def checkPartialIsoWitnessFast (H₁ H₂ : Graph) (perm : List Nat)
    (faceMap : List (Nat × Nat)) (mirror : Bool) : Bool :=
  let n := H₁.countVertices
  let m := H₁.faces.length
  if Nat.beq n H₂.countVertices && Nat.beq perm.length n && Nat.beq m H₂.faces.length then
    if Nat.ble n 16 && Nat.ble m 32 then
      natNodupMaskLt n 0 perm &&
      checkPartialFaceMapTree n m (buildNatTree 4 perm).1 (buildGraphFaceTree 5 H₂.faces).1
        mirror H₁.faces faceMap 0
    else
      checkPartialIsoWitness H₁ H₂ perm faceMap mirror
  else false

/-! ### 2. Fast Root-Path Reachability Checker (`checkRootPath`) -/

def faceEqFast (f₁ f₂ : Face) : Bool :=
  (f₁.isFinal == f₂.isFinal) && listNatEqFast f₁.vertices f₂.vertices

def faceListEqFast : List Face → List Face → Bool
  | [], [] => true
  | f₁ :: fs₁, f₂ :: fs₂ => faceEqFast f₁ f₂ && faceListEqFast fs₁ fs₂
  | _, _ => false

def faceListListEqFast : List (List Face) → List (List Face) → Bool
  | [], [] => true
  | a :: as, b :: bs => faceListEqFast a b && faceListListEqFast as bs
  | _, _ => false

def graphEqFast (g₁ g₂ : Graph) : Bool :=
  Nat.beq g₁.countVertices g₂.countVertices &&
  listNatEqFast g₁.heights g₂.heights &&
  faceListEqFast g₁.faces g₂.faces &&
  faceListListEqFast g₁.faceListAt g₂.faceListAt

/-- Follow a single `(polySize, candIdx)` subdivision step on `(minimalFace, minimalVertex)`
without generating sibling children. -/
def stepOneEdge (p : Nat) (g : Graph) (polySize : Nat) (candIdx : Nat) : Option Graph :=
  if Nat.blt polySize 3 || Nat.blt (maxGon p) polySize then none
  else
    match findMinimalNonFinal g.faces with
    | none => none
    | some f =>
      let v := minimalVertexFast g f
      let m := f.vertices.length
      match listGetOpt (enumFast56 polySize m) candIdx with
      | none => none
      | some (is, _) =>
        let bvs := buildBvs f v
        let nbrs := buildNbrs g bvs
        if containsDupEdgeFast m bvs nbrs is then none
        else some (subdivFaceFast g f bvs is)

def followRootPath (p : Nat) (g : Graph) : List (Nat × Nat) → Option Graph
  | [] => some g
  | (polySize, candIdx) :: rest =>
    match stepOneEdge p g polySize candIdx with
    | none => none
    | some g' => followRootPath p g' rest

/-- Verify that `target` is reachable from `Seed p` via `next_plane0 p` along `path`. -/
def checkRootPath (p : Nat) (path : List (Nat × Nat)) (target : Graph) : Bool :=
  match followRootPath p (Seed p) path with
  | none => false
  | some g => graphEqFast g target

/-! ### 3. Unified Fast Iso-DAG Step & Unpacked Checker (`ProdIsoDagStep`) -/

inductive ProdIsoDagStep where
  | prunedB1
  | prunedB2Greedy
  | prunedB2 (D : Nat) (duals : List (Nat × Nat))
  | final (archIdx : Nat) (perm : List Nat) (faceMap : List (Nat × Nat)) (mirror : Bool)
  | isoMerge (targetSlot : Nat) (perm : List Nat) (faceMap : List (Nat × Nat)) (mirror : Bool)
  | split (maxPoly : Nat) (polyDual? : Option (Nat × List (Nat × Nat)))
  | splitCache (slot : Nat) (maxPoly : Nat) (polyDual? : Option (Nat × List (Nat × Nat)))
  | commit
  deriving Repr, BEq, DecidableEq

/-- Push children in reverse (LIFO) order as `DagFrame.todo` onto the stack (tail-recursive,
matches `probe_b2pp` LIFO Iso-DAG order for minimum split count!). -/
def pushTodos : List Graph → List DagFrame → List DagFrame
  | [], acc => acc
  | g :: gs, acc => pushTodos gs (.todo g :: acc)

theorem pushTodos_eq (gs : List Graph) (acc : List DagFrame) :
    pushTodos gs acc = gs.reverse.map DagFrame.todo ++ acc := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [pushTodos, ih, List.reverse_cons, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append]

def checkProdIsoDagChunk (p : Nat) (arch : List (List (List Nat))) :
    List ProdIsoDagStep → List DagFrame × CertMap → Option (List DagFrame × CertMap)
  | [], state => some state
  | .prunedB1 :: cs, (.todo g :: rest, tbl) =>
    if pruneB1Fast g then checkProdIsoDagChunk p arch cs (rest, tbl) else none
  | .prunedB2Greedy :: cs, (.todo g :: rest, tbl) =>
    if b2FarkasCheckFast p g 1 (greedyB2Duals p g) then
      checkProdIsoDagChunk p arch cs (rest, tbl)
    else none
  | .prunedB2 D duals :: cs, (.todo g :: rest, tbl) =>
    if b2FarkasCheckFast p g D duals then
      checkProdIsoDagChunk p arch cs (rest, tbl)
    else none
  | .final idx perm faceMap mir :: cs, (.todo g :: rest, tbl) =>
    if !isFinalFaces g.faces then none
    else
      match listGetOpt arch idx with
      | none => none
      | some a =>
        if checkIsoWitnessFast (g.faces.map Face.vertices) a perm faceMap mir then
          checkProdIsoDagChunk p arch cs (rest, tbl)
        else none
  | .isoMerge targetSlot perm faceMap mir :: cs, (.todo g :: rest, tbl) =>
    match tbl.get targetSlot with
    | none => none
    | some target =>
      if checkPartialIsoWitnessFast g target perm faceMap mir then
        checkProdIsoDagChunk p arch cs (rest, tbl)
      else none
  | .split maxPoly polyDual? :: cs, (.todo g :: rest, tbl) =>
    match expandSplitFast p g maxPoly polyDual? with
    | none => none
    | some ch =>
      checkProdIsoDagChunk p arch cs (pushTodos ch rest, tbl)
  | .splitCache slot maxPoly polyDual? :: cs, (.todo g :: rest, tbl) =>
    match expandSplitFast p g maxPoly polyDual? with
    | none => none
    | some ch =>
      checkProdIsoDagChunk p arch cs (pushTodos ch (DagFrame.commit slot g :: rest), tbl)
  | .commit :: cs, (.commit slot g :: rest, tbl) =>
    checkProdIsoDagChunk p arch cs (rest, tbl.set slot g)
  | _, _ => none

theorem checkProdIsoDagChunk_append (p : Nat) (arch : List (List (List Nat)))
    (c1 c2 : List ProdIsoDagStep) (state : List DagFrame × CertMap) :
    checkProdIsoDagChunk p arch (c1 ++ c2) state =
      (checkProdIsoDagChunk p arch c1 state).bind (checkProdIsoDagChunk p arch c2) := by
  induction c1 generalizing state with
  | nil => simp [checkProdIsoDagChunk]
  | cons c cs ih =>
    rcases state with ⟨st, tbl⟩
    cases st with
    | nil => cases c <;> simp [checkProdIsoDagChunk]
    | cons fr rest =>
      cases fr with
      | todo g =>
        cases c with
        | prunedB1 =>
          simp only [List.cons_append, checkProdIsoDagChunk]
          split
          · exact ih (rest, tbl)
          · rfl
        | prunedB2Greedy =>
          simp only [List.cons_append, checkProdIsoDagChunk]
          split
          · exact ih (rest, tbl)
          · rfl
        | prunedB2 D duals =>
          simp only [List.cons_append, checkProdIsoDagChunk]
          split
          · exact ih (rest, tbl)
          · rfl
        | final idx perm fm mir =>
          simp only [List.cons_append, checkProdIsoDagChunk]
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
          simp only [List.cons_append, checkProdIsoDagChunk]
          cases tbl.get targetSlot with
          | none => rfl
          | some target =>
            simp only []
            split
            · exact ih (rest, tbl)
            · rfl
        | split maxPoly polyDual? =>
          simp only [List.cons_append, checkProdIsoDagChunk]
          cases expandSplitFast p g maxPoly polyDual? with
          | none => rfl
          | some ch => exact ih (pushTodos ch rest, tbl)
        | splitCache slot maxPoly polyDual? =>
          simp only [List.cons_append, checkProdIsoDagChunk]
          cases expandSplitFast p g maxPoly polyDual? with
          | none => rfl
          | some ch => exact ih (pushTodos ch (DagFrame.commit slot g :: rest), tbl)
        | commit =>
          simp only [List.cons_append, checkProdIsoDagChunk]
          rfl
      | commit slot g =>
        cases c with
        | commit =>
          simp only [List.cons_append, checkProdIsoDagChunk]
          exact ih (rest, tbl.set slot g)
        | prunedB1 | prunedB2Greedy | prunedB2 _ _ | final _ _ _ _
        | isoMerge _ _ _ _ | split _ _ | splitCache _ _ _ =>
          simp only [List.cons_append, checkProdIsoDagChunk]
          rfl

/-! ### 4. Compact Bit-Packed Stream (`PackedIsoSteps := List Nat`) & Streaming Checker -/

/-- Unpack 0-terminated 10-bit `(idx+1) + 64 * rot` faceMap pairs (`idx ∈ 0..62, rot ∈ 0..15`). -/
def unpackFaceMap10 : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, r =>
    let pair := r % 1024
    if Nat.beq pair 0 then []
    else (pair % 64 - 1, pair / 64) :: unpackFaceMap10 fuel (r / 1024)

/-- Decode up to 19 packed 3-bit simple Iso-DAG steps from a single 60-bit fixnum `Nat`.
- `0`: stop
- `1`: `.split 99 none` (full V2b range `3 .. maxGon p`)
- `2`: `.prunedB1`
- `3`: `.prunedB2Greedy`
- `4`: `.commit`
- `5`: `.split 3 none`
- `6`: `.split 4 none`
- `7`: `.split 5 none` -/
def decodeSimpleIso : Nat → Nat → List ProdIsoDagStep
  | 0, _ => []
  | fuel + 1, body =>
    let op := body % 8
    if Nat.beq op 0 then []
    else
      let step : ProdIsoDagStep :=
        if Nat.beq op 1 then .split 99 none
        else if Nat.beq op 2 then .prunedB1
        else if Nat.beq op 3 then .prunedB2Greedy
        else if Nat.beq op 4 then .commit
        else if Nat.beq op 5 then .split 3 none
        else if Nat.beq op 6 then .split 4 none
        else .split 5 none
      step :: decodeSimpleIso fuel (body / 8)

/-- Decode a single self-contained packed word `w : Nat` into `1..19` `ProdIsoDagStep`s. -/
def decodeIsoWord (w : Nat) : List ProdIsoDagStep :=
  let tag := w % 8
  let body := w / 8
  if Nat.beq tag 0 then
    decodeSimpleIso 20 body
  else if Nat.beq tag 1 then
    [.prunedB2 1 (unpackMaskDuals 0 20 body)]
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
    else []

def decodeIsoSteps (ps : List Nat) : List ProdIsoDagStep :=
  ps.flatMap decodeIsoWord

/-- Direct streaming execution of a packed 3-bit simple step batch. -/
def runSimpleIso (p : Nat) :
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
          match expandSplitFast p g 99 none with
          | none => none
          | some ch => runSimpleIso p fuel (body / 8) (pushTodos ch rest, tbl)
        else if Nat.beq op 2 then
          if pruneB1Fast g then runSimpleIso p fuel (body / 8) (rest, tbl) else none
        else if Nat.beq op 3 then
          if b2FarkasCheckFast p g 1 (greedyB2Duals p g) then
            runSimpleIso p fuel (body / 8) (rest, tbl)
          else none
        else if Nat.beq op 4 then
          none
        else if Nat.beq op 5 then
          match expandSplitFast p g 3 none with
          | none => none
          | some ch => runSimpleIso p fuel (body / 8) (pushTodos ch rest, tbl)
        else if Nat.beq op 6 then
          match expandSplitFast p g 4 none with
          | none => none
          | some ch => runSimpleIso p fuel (body / 8) (pushTodos ch rest, tbl)
        else
          match expandSplitFast p g 5 none with
          | none => none
          | some ch => runSimpleIso p fuel (body / 8) (pushTodos ch rest, tbl)
      | .commit slot g :: rest =>
        if Nat.beq op 4 then
          runSimpleIso p fuel (body / 8) (rest, tbl.set slot g)
        else none

/-- Direct streaming execution of a single packed word `w : Nat`. -/
def runPackedIsoWord (p : Nat) (arch : List (List (List Nat))) (w : Nat)
    (state : List DagFrame × CertMap) : Option (List DagFrame × CertMap) :=
  let tag := w % 8
  let body := w / 8
  if Nat.beq tag 0 then
    runSimpleIso p 20 body state
  else if Nat.beq tag 1 then
    match state with
    | (.todo g :: rest, tbl) =>
      if b2FarkasCheckFast p g 1 (unpackMaskDuals 0 20 body) then some (rest, tbl) else none
    | _ => none
  else if Nat.beq tag 2 then
    match state with
    | (.todo g :: rest, tbl) =>
      if b2FarkasCheckFast p g (body % 16) (unpackSmallDuals 20 (body / 16)) then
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
      match expandSplitFast p g maxPoly pd with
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
      match expandSplitFast p g maxPoly pd with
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
        if b2FarkasCheckFast p g (r % 4294967296) (unpackLargeDuals 20 (r / 4294967296)) then
          some (rest, tbl)
        else none
      | _ => none
    else if Nat.beq sub 1 then
      match state with
      | (.todo g :: rest, tbl) =>
        let maxPoly := r % 8
        let r1 := r / 8
        match expandSplitFast p g maxPoly (some (r1 % 4294967296, unpackLargeDuals 20 (r1 / 4294967296))) with
        | none => none
        | some ch => some (pushTodos ch rest, tbl)
      | _ => none
    else if Nat.beq sub 2 then
      match state with
      | (.todo g :: rest, tbl) =>
        match expandSplitFast p g (r % 8) none with
        | none => none
        | some ch => some (pushTodos ch rest, tbl)
      | _ => none
    else
      some state

/-- Streaming packed Iso-DAG chunk checker (`List Nat`). -/
def checkPackedIsoDagChunk (p : Nat) (arch : List (List (List Nat))) :
    List Nat → List DagFrame × CertMap → Option (List DagFrame × CertMap)
  | [], state => some state
  | w :: ws, state =>
    match runPackedIsoWord p arch w state with
    | none => none
    | some state' => checkPackedIsoDagChunk p arch ws state'

/-- Build a `CertMap` from compact `PackedGraph` entries (for Two-Phase Topological Sub-DAG shards). -/
def certMapOfPackedList : List (Nat × PackedGraph) → CertMap
  | [] => .empty
  | (k, pg) :: rest => (certMapOfPackedList rest).set k (unpackGraph pg)

/-- Top-level single-shot packed Iso-DAG verifier (pure `Bool`, `by decide`). -/
def checkPackedIsoDag (p : Nat) (arch : List (List (List Nat)))
    (seedEntries : List (Nat × PackedGraph)) (root : Graph) (ps : List Nat) : Bool :=
  match checkPackedIsoDagChunk p arch ps ([DagFrame.todo root], certMapOfPackedList seedEntries) with
  | some ([], _) => true
  | _ => false

/-! ### 5. Streaming Equivalence Proofs (`checkPackedIsoDagChunk_eq_decode`) -/

theorem runSimpleIso_eq_decode (p : Nat) (arch : List (List (List Nat)))
    (fuel : Nat) (body : Nat) (state : List DagFrame × CertMap) :
    runSimpleIso p fuel body state =
      checkProdIsoDagChunk p arch (decodeSimpleIso fuel body) state := by
  induction fuel generalizing body state with
  | zero => rfl
  | succ fuel ih =>
    rcases state with ⟨st, tbl⟩
    simp only [runSimpleIso, decodeSimpleIso]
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
          · simp only [if_pos h1, checkProdIsoDagChunk]
            cases expandSplitFast p g 99 none with
            | none => rfl
            | some ch => exact ih (body / 8) (pushTodos ch rest, tbl)
          · simp only [if_neg h1]
            by_cases h2 : Nat.beq (body % 8) 2 = true
            · simp only [if_pos h2, checkProdIsoDagChunk]
              split
              · exact ih (body / 8) (rest, tbl)
              · rfl
            · simp only [if_neg h2]
              by_cases h3 : Nat.beq (body % 8) 3 = true
              · simp only [if_pos h3, checkProdIsoDagChunk]
                split
                · exact ih (body / 8) (rest, tbl)
                · rfl
              · simp only [if_neg h3]
                by_cases h4 : Nat.beq (body % 8) 4 = true
                · simp only [if_pos h4, checkProdIsoDagChunk]
                · simp only [if_neg h4]
                  by_cases h5 : Nat.beq (body % 8) 5 = true
                  · simp only [if_pos h5, checkProdIsoDagChunk]
                    cases expandSplitFast p g 3 none with
                    | none => rfl
                    | some ch => exact ih (body / 8) (pushTodos ch rest, tbl)
                  · simp only [if_neg h5]
                    by_cases h6 : Nat.beq (body % 8) 6 = true
                    · simp only [if_pos h6, checkProdIsoDagChunk]
                      cases expandSplitFast p g 4 none with
                      | none => rfl
                      | some ch => exact ih (body / 8) (pushTodos ch rest, tbl)
                    · simp only [if_neg h6, checkProdIsoDagChunk]
                      cases expandSplitFast p g 5 none with
                      | none => rfl
                      | some ch => exact ih (body / 8) (pushTodos ch rest, tbl)
        | commit slot g =>
          by_cases h1 : Nat.beq (body % 8) 1 = true
          · have h4 : Nat.beq (body % 8) 4 = false := by
              have := Nat.beq_eq.mp h1; rw [this]; rfl
            simp only [if_pos h1, h4, Bool.false_eq_true, ↓reduceIte, checkProdIsoDagChunk]
          · simp only [if_neg h1]
            by_cases h2 : Nat.beq (body % 8) 2 = true
            · have h4 : Nat.beq (body % 8) 4 = false := by
                have := Nat.beq_eq.mp h2; rw [this]; rfl
              simp only [if_pos h2, h4, Bool.false_eq_true, ↓reduceIte, checkProdIsoDagChunk]
            · simp only [if_neg h2]
              by_cases h3 : Nat.beq (body % 8) 3 = true
              · have h4 : Nat.beq (body % 8) 4 = false := by
                  have := Nat.beq_eq.mp h3; rw [this]; rfl
                simp only [if_pos h3, h4, Bool.false_eq_true, ↓reduceIte, checkProdIsoDagChunk]
              · simp only [if_neg h3]
                by_cases h4 : Nat.beq (body % 8) 4 = true
                · simp only [if_pos h4, checkProdIsoDagChunk]
                  exact ih (body / 8) (rest, tbl.set slot g)
                · simp only [if_neg h4]
                  by_cases h5 : Nat.beq (body % 8) 5 = true
                  · simp only [if_pos h5, checkProdIsoDagChunk]
                  · simp only [if_neg h5]
                    by_cases h6 : Nat.beq (body % 8) 6 = true
                    · simp only [if_pos h6, checkProdIsoDagChunk]
                    · simp only [if_neg h6, checkProdIsoDagChunk]

theorem runPackedIsoWord_eq_decodeIsoWord (p : Nat) (arch : List (List (List Nat)))
    (w : Nat) (state : List DagFrame × CertMap) :
    runPackedIsoWord p arch w state =
      checkProdIsoDagChunk p arch (decodeIsoWord w) state := by
  unfold runPackedIsoWord decodeIsoWord
  dsimp only
  by_cases h0 : Nat.beq (w % 8) 0 = true
  · simp only [if_pos h0]
    exact runSimpleIso_eq_decode p arch 20 (w / 8) state
  · simp only [if_neg h0]
    by_cases h1 : Nat.beq (w % 8) 1 = true
    · simp only [if_pos h1]
      rcases state with ⟨st, tbl⟩
      cases st with
      | nil => rfl
      | cons fr rest => cases fr <;> simp [checkProdIsoDagChunk]
    · simp only [if_neg h1]
      by_cases h2 : Nat.beq (w % 8) 2 = true
      · simp only [if_pos h2]
        rcases state with ⟨st, tbl⟩
        cases st with
        | nil => rfl
        | cons fr rest => cases fr <;> simp [checkProdIsoDagChunk]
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
              | todo g => simp only [checkProdIsoDagChunk]
          · simp only [if_neg hk]
            rcases state with ⟨st, tbl⟩
            cases st with
            | nil => rfl
            | cons fr rest =>
              cases fr with
              | commit _ _ => rfl
              | todo g => simp only [checkProdIsoDagChunk]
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
                | todo g => simp only [checkProdIsoDagChunk]
            · simp only [if_neg hk0]
              by_cases hk1 : Nat.beq ((w / 8 / 8) % 4) 1 = true
              · simp only [if_pos hk1]
                rcases state with ⟨st, tbl⟩
                cases st with
                | nil => rfl
                | cons fr rest =>
                  cases fr with
                  | commit _ _ => rfl
                  | todo g => simp only [checkProdIsoDagChunk]
              · simp only [if_neg hk1]
                by_cases hk2 : Nat.beq ((w / 8 / 8) % 4) 2 = true
                · simp only [if_pos hk2]
                  rcases state with ⟨st, tbl⟩
                  cases st with
                  | nil => rfl
                  | cons fr rest =>
                    cases fr with
                    | commit _ _ => rfl
                    | todo g => simp only [checkProdIsoDagChunk]
                · simp only [if_neg hk2]
                  rcases state with ⟨st, tbl⟩
                  cases st with
                  | nil => rfl
                  | cons fr rest =>
                    cases fr with
                    | commit _ _ => rfl
                    | todo g => simp only [checkProdIsoDagChunk]
          · simp only [if_neg h4]
            by_cases h5 : Nat.beq (w % 8) 5 = true
            · simp only [if_pos h5]
              rcases state with ⟨st, tbl⟩
              cases st with
              | nil => rfl
              | cons fr rest =>
                cases fr with
                | commit _ _ => rfl
                | todo g => simp only [checkProdIsoDagChunk]
            · simp only [if_neg h5]
              by_cases h6 : Nat.beq (w % 8) 6 = true
              · simp only [if_pos h6]
                rcases state with ⟨st, tbl⟩
                cases st with
                | nil => rfl
                | cons fr rest =>
                  cases fr with
                  | commit _ _ => rfl
                  | todo g => simp only [checkProdIsoDagChunk]
              · simp only [if_neg h6]
                by_cases hs0 : Nat.beq ((w / 8) % 4) 0 = true
                · simp only [if_pos hs0]
                  rcases state with ⟨st, tbl⟩
                  cases st with
                  | nil => rfl
                  | cons fr rest => cases fr <;> simp [checkProdIsoDagChunk]
                · simp only [if_neg hs0]
                  by_cases hs1 : Nat.beq ((w / 8) % 4) 1 = true
                  · simp only [if_pos hs1]
                    rcases state with ⟨st, tbl⟩
                    cases st with
                    | nil => rfl
                    | cons fr rest =>
                      cases fr with
                      | commit _ _ => rfl
                      | todo g => simp only [checkProdIsoDagChunk]
                  · simp only [if_neg hs1]
                    by_cases hs2 : Nat.beq ((w / 8) % 4) 2 = true
                    · simp only [if_pos hs2]
                      rcases state with ⟨st, tbl⟩
                      cases st with
                      | nil => rfl
                      | cons fr rest =>
                        cases fr with
                        | commit _ _ => rfl
                        | todo g => simp only [checkProdIsoDagChunk]
                    · simp only [if_neg hs2, checkProdIsoDagChunk]

theorem checkPackedIsoDagChunk_eq_decode (p : Nat) (arch : List (List (List Nat)))
    (ps : List Nat) (state : List DagFrame × CertMap) :
    checkPackedIsoDagChunk p arch ps state =
      checkProdIsoDagChunk p arch (decodeIsoSteps ps) state := by
  induction ps generalizing state with
  | nil => rfl
  | cons w ws ih =>
    simp only [checkPackedIsoDagChunk, decodeIsoSteps, List.flatMap_cons,
      checkProdIsoDagChunk_append, runPackedIsoWord_eq_decodeIsoWord]
    cases checkProdIsoDagChunk p arch (decodeIsoWord w) state with
    | none => rfl
    | some state' => exact ih state'

/-! ### 6. Kernel Sanity Checks -/

theorem checkPartialIsoWitnessFast_seed0_refl :
    checkPartialIsoWitnessFast (Seed 0) (Seed 0) [0, 1, 2] [(0, 0), (1, 0)] false = true := by
  decide

theorem checkPartialIsoWitnessFast_seed0_mirror :
    checkPartialIsoWitnessFast (Seed 0) (Seed 0) [0, 2, 1] [(0, 2), (1, 1)] true = true := by
  decide

theorem checkRootPath_seed0_empty :
    checkRootPath 0 [] (Seed 0) = true := by decide

theorem decodeIsoWord_sanity_simple :
    decodeIsoWord ((1 + 8 * (2 + 8 * (3 + 8 * (4 + 8 * 5)))) * 8 + 0) =
      [.split 99 none, .prunedB1, .prunedB2Greedy, .commit, .split 3 none] := by decide

end Kepler.Graphs.ProdCert
