/-
Fast pure-kernel tree certificate checker (`KernCertFast`) for `Kepler.Graphs.tame_classification`.

Implements 4 kernel-verified optimizations (all zero-sorry sound in `KernCertFastSound.lean`):
- Opt A (`checkIsoWitnessFast`): O(sum |f|) explicit `(faceMap : List (Nat × Nat))` isomorphism verifier
  using tuple-free binary lookup trees (`NatTree`/`FaceTree`), GMP `Nat.pow` bitmask bijectivity,
  `revFast`/`rotFast`, and unrolled `checkMappedEqTree` (eliminates `rotate_min` and O(|F|^2) search).
- Opt B (`containsDupEdgeFast` + `projDegExceeds` + `enumFast56`): precomputes boundary vertices `bvs`,
  neighbor lists `nbrs`, and boundary `(deg, hasExc)` table ONCE per `.split`; checks duplicate edges in
  O(1) arithmetic (`i + 2 ≤ j ∧ j + 2 ≤ i + m`) without `between`/`splitAt`/`nextVertices`; pre-filters
  projected vertex degrees against `min (if e == 0 then 7 else 6) (maxDegOfFsq (fsq + squanderFace i))`
  BEFORE `subdivFace`; adds `enumFastPent`/`enumFastHex` tables.
- Opt C (`b2FarkasCheckForPoly` / `V2c` dual-assisted `polysizes`): eliminates exponential `ExcessNotAtRec`
  on Quad/Pent/Hex via 1 fast integer Farkas dual check adding `(D - c_f) * squanderFace (maxPoly + 1)`
  on the split face `f`.
- Opt D (`subdivFaceFast` / `splitFaceFast` / `makeFaceFinalFast`): eliminates `mapAt` (`List.length` +
  `Decidable` + `List.getElem` + `List.set`), uses GMP bitmasks in `updateFaceListAtMask` (O(1) per vertex),
  checks `Face.isFinal` first in `replaceNfFace`, computes `(vs₁, vs₂)` in a single pass `splitBetweenFast`,
  fuses the last `splitFace` with `makeFaceFinal` (`finF2 = true`), fuses `indexToVertexList` into
  `subdivFaceFastGo` (with `prevIdx + 1 == k` adjacency check), specializes `nNew = 0, 1, 2`, skips
  redundant `notameFast`, and uses zero-typeclass `Nat.beq` in `b2FarkasCheckFast`/`pruneB1Fast`.

All definitions are pure kernel-reducible Lean (zero `sorry`, zero `native_decide`).
-/
import Kepler.Graphs.KernCertChecker

namespace Kepler.Graphs.KernCertFast
open Kepler.Graphs Kepler.Graphs.KernCert

/-! ### Zero-Typeclass Primitive Helpers -/

def natGet : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, n + 1 => natGet as n

def natListGet : List (List Nat) → Nat → List Nat
  | [], _ => []
  | a :: _, 0 => a
  | _ :: as, n + 1 => natListGet as n

def faceListGet : List (List Face) → Nat → List Face
  | [], _ => []
  | a :: _, 0 => a
  | _ :: as, n + 1 => faceListGet as n

def natContains (v : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => if Nat.beq x v then true else natContains v xs

def natNodup : List Nat → Bool
  | [] => true
  | x :: xs => !natContains x xs && natNodup xs

def listNatEqFast : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && listNatEqFast xs ys
  | _, _ => false

def nextNat : List Nat → Nat → Nat → Nat
  | [], b, _ => b
  | a :: as, b, x =>
    if Nat.beq x a then (match as with | [] => b | a' :: _ => a')
    else nextNat as b x

def isFinalFaces : List Face → Bool
  | [] => true
  | f :: fs => f.isFinal && isFinalFaces fs

def minimalNonFinalAux : List Face → Face → Nat → Face
  | [], best, _ => best
  | f :: fs, best, bestLen =>
    if f.isFinal then minimalNonFinalAux fs best bestLen
    else
      let len := f.vertices.length
      if Nat.blt len bestLen then minimalNonFinalAux fs f len
      else minimalNonFinalAux fs best bestLen

def findMinimalNonFinal : List Face → Option Face
  | [] => none
  | f :: fs =>
    if f.isFinal then findMinimalNonFinal fs
    else some (minimalNonFinalAux fs f f.vertices.length)

def minimalVertexAux (hs : List Nat) : List Vertex → Vertex → Nat → Vertex
  | [], best, _ => best
  | v :: vs, best, bestH =>
    let hv := natGet hs v
    if Nat.blt hv bestH then minimalVertexAux hs vs v hv
    else minimalVertexAux hs vs best bestH

def minimalVertexFast (g : Graph) (f : Face) : Vertex :=
  match f.vertices with
  | [] => 0
  | v :: vs => minimalVertexAux g.heights vs v (natGet g.heights v)

/-- Bitmask of a `Nodup` list of small vertex indices (`∑_{v ∈ vs} 2^v`). -/
def maskOfList : List Nat → Nat → Nat
  | [], acc => acc
  | v :: vs, acc => maskOfList vs (acc + Nat.pow 2 v)

/-! ### Zero-Typeclass Fast `faceStats`, `pruneB1Fast`, `b2FarkasCheckFast` -/

def faceStatsFastAux : List Face → Nat → Bool → Nat → Nat → Nat → Nat × Bool × Nat × Nat × Nat
  | [], deg, fin, t, q, e => (deg, fin, t, q, e)
  | f :: rest, deg, fin, t, q, e =>
    if f.isFinal then
      let len := f.vertices.length
      if Nat.beq len 3 then faceStatsFastAux rest (deg + 1) fin (t + 1) q e
      else if Nat.beq len 4 then faceStatsFastAux rest (deg + 1) fin t (q + 1) e
      else if Nat.ble 5 len then faceStatsFastAux rest (deg + 1) fin t q (e + 1)
      else faceStatsFastAux rest (deg + 1) fin t q e
    else
      faceStatsFastAux rest (deg + 1) false t q e

def faceStatsFast (fs : List Face) : Nat × Bool × Nat × Nat × Nat :=
  faceStatsFastAux fs 0 true 0 0 0

/-- Zero-`Decidable` `squanderFace`. -/
def squanderFaceFast (n : Nat) : Nat :=
  if Nat.beq n 3 then 0
  else if Nat.beq n 4 then 2058
  else if Nat.beq n 5 then 4819
  else if Nat.beq n 6 then 7120
  else 15410

/-- Zero-`Decidable` `squanderVertex`. -/
def squanderVertexFast (p q : Nat) : Nat :=
  if Nat.beq q 0 then
    if Nat.beq p 5 then 395
    else if Nat.beq p 4 then 3466
    else if Nat.beq p 6 then 6854
    else if Nat.beq p 7 then 14493
    else 15410
  else if Nat.beq q 1 then
    if Nat.beq p 3 then 3106
    else if Nat.beq p 4 then 3655
    else if Nat.beq p 2 then 7967
    else if Nat.beq p 5 then 11354
    else 15410
  else if Nat.beq q 2 then
    if Nat.beq p 2 then 4116
    else if Nat.beq p 1 then 6557
    else if Nat.beq p 3 then 8165
    else 15410
  else if Nat.beq q 3 then
    if Nat.beq p 1 then 6176
    else if Nat.beq p 0 then 6177
    else if Nat.beq p 2 then 12846
    else 15410
  else if Nat.beq q 4 && Nat.beq p 0 then 9696
  else 15410

def faceSquanderFast2 : List Face → Nat → Nat
  | [], acc => acc
  | f :: fs, acc =>
    let acc' := if f.isFinal then acc + squanderFaceFast f.vertices.length else acc
    faceSquanderFast2 fs acc'

def minBTriFast (t d : Nat) : Nat :=
  if Nat.ble t 5 && Nat.ble d 5 then 395
  else if Nat.ble t 6 && Nat.ble d 6 then 6854
  else if Nat.ble t 7 && Nat.ble d 7 then 14493
  else 15410

def minBGenFast (t q d : Nat) : Nat :=
  if Nat.beq q 0 then minBTriFast t d
  else if Nat.beq q 1 then
    if Nat.ble t 3 && Nat.ble d 4 then 3106
    else if Nat.ble t 4 && Nat.ble d 5 then 3655
    else if Nat.ble t 5 && Nat.ble d 6 then 11354
    else 15410
  else if Nat.beq q 2 then
    if Nat.ble t 2 && Nat.ble d 4 then 4116
    else if Nat.ble t 3 && Nat.ble d 5 then 8165
    else 15410
  else if Nat.beq q 3 then
    if Nat.ble t 1 && Nat.ble d 4 then 6176
    else if Nat.ble t 2 && Nat.ble d 5 then 12846
    else 15410
  else if Nat.beq q 4 then
    if Nat.beq t 0 && Nat.ble d 4 then 9696
    else 15410
  else 15410

def natMin (a b : Nat) : Nat := if Nat.ble a b then a else b

def b2RowInfoFast (maxDeg : Nat) (noNewExc : Bool) (deg : Nat) (finV : Bool) (t q e : Nat) :
    Nat × Nat :=
  if finV then
    if Nat.beq e 0 then (1, squanderVertexFast t q)
    else if Nat.beq deg 6 && Nat.beq t 5 && Nat.beq q 0 && Nat.beq e 1 then (2, 6295)
    else (0, 0)
  else
    if Nat.beq e 0 then
      let mn := if Nat.blt maxDeg deg then 15410 else minBGenFast t q deg
      let canEscape :=
        !noNewExc && Nat.ble deg maxDeg && (Nat.ble deg 5 || (Nat.beq deg 6 && Nat.beq q 0))
      let rhs :=
        if canEscape then
          let esc := if Nat.beq deg 6 && Nat.beq q 0 then 11114 else 2058 * q + 4819
          natMin mn esc
        else mn
      (1, rhs)
    else
      if Nat.beq deg 6 && Nat.beq q 0 && Nat.beq e 1 then (2, 6295)
      else (0, 0)

def pruneB1VertsFast (maxDegGlobal : Nat) : List (List Face) → Bool
  | [] => false
  | fs :: rest =>
    let (deg, finV, t, q, e) := faceStatsFast fs
    let lim := if Nat.beq e 0 then maxDegGlobal else natMin 6 maxDegGlobal
    if Nat.blt lim deg then true
    else if (!Nat.beq e 0) && Nat.beq deg 6 && ((!Nat.beq q 0) || Nat.ble 2 e) then true
    else if finV && (Nat.blt deg 3 ||
        (Nat.beq e 0 && Nat.ble 15410 (squanderVertexFast t q)) ||
        ((!Nat.beq e 0) && Nat.beq deg 6 && !(Nat.beq t 5 && Nat.beq q 0 && Nat.beq e 1))) then true
    else pruneB1VertsFast maxDegGlobal rest

def pruneB1Fast (g : Graph) : Bool :=
  if Nat.blt 15 g.countVertices then true
  else
    let fsq := faceSquanderFast2 g.faces 0
    if Nat.ble 15410 fsq then true
    else pruneB1VertsFast (maxDegOfFsq fsq) g.faceListAt

def buildActiveDualsFast (maxDeg : Nat) (noNewExc : Bool) (g : Graph) :
    List (Nat × Nat) → List (Nat × Nat × Bool) → Nat → Option (List (Nat × Nat × Bool) × Nat)
  | [], acc, lhs => some (acc, lhs)
  | (v, y) :: rest, acc, lhs =>
    if Nat.ble g.countVertices v then none
    else
      let (deg, finV, t, q, e) := faceStatsFast (faceListGet g.faceListAt v)
      let (mode, rhs) := b2RowInfoFast maxDeg noNewExc deg finV t q e
      if Nat.beq mode 1 then
        buildActiveDualsFast maxDeg noNewExc g rest ((v, y, false) :: acc) (lhs + y * rhs)
      else if Nat.beq mode 2 then
        buildActiveDualsFast maxDeg noNewExc g rest ((v, y, true) :: acc) (lhs + y * rhs)
      else
        buildActiveDualsFast maxDeg noNewExc g rest acc lhs

def faceDualSumFast (vs : List Nat) (triOrNf : Bool) : List (Nat × Nat × Bool) → Nat → Nat
  | [], acc => acc
  | (v, y, isTriOnly) :: rest, acc =>
    let add := if (!isTriOnly || triOrNf) && natContains v vs then y else 0
    faceDualSumFast vs triOrNf rest (acc + add)

def checkFacesDualFast (D : Nat) (active : List (Nat × Nat × Bool)) : List Face → Nat → Option Nat
  | [], lhs => some lhs
  | f :: fs, lhs =>
    let len := f.vertices.length
    let triOrNf := !f.isFinal || Nat.beq len 3
    let cf := faceDualSumFast f.vertices triOrNf active 0
    if Nat.blt D cf then none
    else
      let lhs' := if f.isFinal then lhs + (D - cf) * squanderFaceFast len else lhs
      checkFacesDualFast D active fs lhs'

def b2FarkasCheckFast (p : Nat) (g : Graph) (D : Nat) (duals : List (Nat × Nat)) : Bool :=
  if Nat.beq D 0 then false
  else
    let fsq := faceSquanderFast2 g.faces 0
    let maxDeg := maxDegOfFsq fsq
    let noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    match buildActiveDualsFast maxDeg noNewExc g duals [] 0 with
    | none => false
    | some (active, lhs0) =>
      match checkFacesDualFast D active g.faces lhs0 with
      | none => false
      | some lhs => Nat.ble (15410 * D) lhs

/-! ### Opt A: Explicit-FaceMap O(sum |f|) Isomorphism Verifier -/

def revFast : List Nat → List Nat
  | [a, b, c] => [c, b, a]
  | [a, b, c, d] => [d, c, b, a]
  | [a, b, c, d, e] => [e, d, c, b, a]
  | [a, b, c, d, e, f] => [f, e, d, c, b, a]
  | xs => xs.reverse

def rotList : Nat → List Nat → List Nat
  | 0, xs => xs
  | _, [] => []
  | k + 1, x :: xs => rotList k (xs ++ [x])

def rotFast (rot : Nat) (xs : List Nat) : List Nat :=
  match rot, xs with
  | 0, xs => xs
  | 1, [a, b, c] => [b, c, a]
  | 2, [a, b, c] => [c, a, b]
  | 1, [a, b, c, d] => [b, c, d, a]
  | 2, [a, b, c, d] => [c, d, a, b]
  | 3, [a, b, c, d] => [d, a, b, c]
  | 1, [a, b, c, d, e] => [b, c, d, e, a]
  | 2, [a, b, c, d, e] => [c, d, e, a, b]
  | 3, [a, b, c, d, e] => [d, e, a, b, c]
  | 4, [a, b, c, d, e] => [e, a, b, c, d]
  | 1, [a, b, c, d, e, f] => [b, c, d, e, f, a]
  | 2, [a, b, c, d, e, f] => [c, d, e, f, a, b]
  | 3, [a, b, c, d, e, f] => [d, e, f, a, b, c]
  | 4, [a, b, c, d, e, f] => [e, f, a, b, c, d]
  | 5, [a, b, c, d, e, f] => [f, a, b, c, d, e]
  | k, xs => rotList k xs

inductive NatTree where
  | leaf (v : Nat)
  | node (l r : NatTree)

inductive FaceTree where
  | empty
  | leaf (f : List Nat)
  | node (l r : FaceTree)

def buildNatTree : Nat → List Nat → NatTree × List Nat
  | 0, [] => (.leaf 0, [])
  | 0, a :: as => (.leaf a, as)
  | d + 1, as =>
    let (l, as1) := buildNatTree d as
    let (r, as2) := buildNatTree d as1
    (.node l r, as2)

/-- Inline depth-4 binary tree lookup (zero helper delta steps, zero `Prod`, zero `Nat.sub`). -/
def getNatTree4 (t : NatTree) (i : Nat) : Nat :=
  match t with
  | .node l r =>
    if Nat.blt i 8 then
      match l with
      | .node l2 r2 =>
        if Nat.blt i 4 then
          match l2 with
          | .node l3 r3 =>
            if Nat.blt i 2 then
              match l3 with
              | .node (.leaf a) (.leaf b) => if Nat.beq i 0 then a else b
              | _ => 0
            else
              match r3 with
              | .node (.leaf a) (.leaf b) => if Nat.beq i 2 then a else b
              | _ => 0
          | _ => 0
        else
          match r2 with
          | .node l3 r3 =>
            if Nat.blt i 6 then
              match l3 with
              | .node (.leaf a) (.leaf b) => if Nat.beq i 4 then a else b
              | _ => 0
            else
              match r3 with
              | .node (.leaf a) (.leaf b) => if Nat.beq i 6 then a else b
              | _ => 0
          | _ => 0
      | _ => 0
    else
      match r with
      | .node l2 r2 =>
        if Nat.blt i 12 then
          match l2 with
          | .node l3 r3 =>
            if Nat.blt i 10 then
              match l3 with
              | .node (.leaf a) (.leaf b) => if Nat.beq i 8 then a else b
              | _ => 0
            else
              match r3 with
              | .node (.leaf a) (.leaf b) => if Nat.beq i 10 then a else b
              | _ => 0
          | _ => 0
        else
          match r2 with
          | .node l3 r3 =>
            if Nat.blt i 14 then
              match l3 with
              | .node (.leaf a) (.leaf b) => if Nat.beq i 12 then a else b
              | _ => 0
            else
              match r3 with
              | .node (.leaf a) (.leaf b) => if Nat.beq i 14 then a else b
              | _ => 0
          | _ => 0
      | _ => 0
  | _ => 0

def buildFaceTree : Nat → List (List Nat) → FaceTree × List (List Nat)
  | 0, [] => (.empty, [])
  | 0, f :: fs => (.leaf f, fs)
  | d + 1, fs =>
    let (l, fs1) := buildFaceTree d fs
    match fs1 with
    | [] => (.node l .empty, [])
    | _ =>
      let (r, fs2) := buildFaceTree d fs1
      (.node l r, fs2)

def getFaceTree5 (t : FaceTree) (idx : Nat) : Option (List Nat) :=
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

def natNodupMask (mask : Nat) : List Nat → Bool
  | [] => true
  | x :: xs =>
    let b := Nat.pow 2 x
    if Nat.beq (Nat.mod (Nat.div mask b) 2) 1 then false
    else natNodupMask (mask + b) xs

def checkMappedEqTree (n : Nat) (pt : NatTree) : List Nat → List Nat → Bool
  | [], [] => true
  | v :: vs, w :: ws =>
    Nat.blt v n && Nat.beq (getNatTree4 pt v) w && checkMappedEqTree n pt vs ws
  | _, _ => false

def checkFaceMapTree (n m : Nat) (pt : NatTree) (ft : FaceTree) (mirror : Bool) :
    List (List Nat) → List (Nat × Nat) → Nat → Bool
  | [], [], mask => Nat.beq mask (Nat.pow 2 m - 1)
  | F :: Fs, (idx, rot) :: fm, mask =>
    if Nat.ble m idx then false
    else
      let b := Nat.pow 2 idx
      if Nat.beq (Nat.mod (Nat.div mask b) 2) 1 then false
      else
        match getFaceTree5 ft idx with
        | none => false
        | some G =>
          let G0 := if mirror then revFast G else G
          let Grot := rotFast rot G0
          if checkMappedEqTree n pt F Grot then
            checkFaceMapTree n m pt ft mirror Fs fm (mask + b)
          else false
  | _, _, _ => false

def checkMappedEq (n : Nat) (perm : List Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | v :: vs, w :: ws =>
    Nat.blt v n && Nat.beq (natGet perm v) w && checkMappedEq n perm vs ws
  | _, _ => false

def checkFaceMapAux (n m : Nat) (perm : List Nat) (arch : List (List Nat)) (mirror : Bool) :
    List (List Nat) → List (Nat × Nat) → List Nat → Bool
  | [], [], _ => true
  | F :: Fs, (idx, rot) :: fm, seen =>
    if Nat.ble m idx || natContains idx seen then false
    else
      match listGetOpt arch idx with
      | none => false
      | some G =>
        let G0 := if mirror then revFast G else G
        let Grot := rotFast rot G0
        if checkMappedEq n perm F Grot then
          checkFaceMapAux n m perm arch mirror Fs fm (idx :: seen)
        else false
  | _, _, _ => false

def checkIsoWitnessFast (fg arch : List (List Nat)) (perm : List Nat)
    (faceMap : List (Nat × Nat)) (mirror : Bool) : Bool :=
  let m := arch.length
  let n := perm.length
  if Nat.beq fg.length m then
    if Nat.ble n 16 && Nat.ble m 32 then
      natNodupMask 0 perm &&
      checkFaceMapTree n m (buildNatTree 4 perm).1 (buildFaceTree 5 arch).1 mirror fg faceMap 0
    else
      natNodup perm &&
      checkFaceMapAux n m perm arch mirror fg faceMap []
  else false

/-! ### Opt B: Precomputed Boundary/Neighbor/Degree Tables + `enumFast56` -/

def enumFastPent (outer : Nat) : List (List Nat × Nat) :=
  match outer with
  | 3 => [([0, 0, 0, 0, 2], 3), ([0, 0, 0, 1, 2], 2), ([0, 0, 1, 1, 2], 2), ([0, 1, 1, 1, 2], 2)]
  | 4 => [([0, 0, 0, 0, 3], 3), ([0, 0, 0, 1, 3], 2), ([0, 0, 0, 2, 3], 2), ([0, 0, 1, 1, 3], 2), ([0, 0, 1, 2, 3], 1), ([0, 0, 2, 2, 3], 2), ([0, 1, 1, 1, 3], 2), ([0, 1, 1, 2, 3], 1), ([0, 1, 2, 2, 3], 1), ([0, 2, 2, 2, 3], 2)]
  | 5 => [([0, 0, 0, 0, 4], 3), ([0, 0, 0, 1, 4], 2), ([0, 0, 0, 2, 4], 2), ([0, 0, 0, 3, 4], 2), ([0, 0, 1, 1, 4], 2), ([0, 0, 1, 2, 4], 1), ([0, 0, 1, 3, 4], 1), ([0, 0, 2, 2, 4], 2), ([0, 0, 2, 3, 4], 1), ([0, 0, 3, 3, 4], 2), ([0, 1, 1, 1, 4], 2), ([0, 1, 1, 2, 4], 1), ([0, 1, 1, 3, 4], 1), ([0, 1, 2, 2, 4], 1), ([0, 1, 2, 3, 4], 0), ([0, 1, 3, 3, 4], 1), ([0, 2, 2, 2, 4], 2), ([0, 2, 2, 3, 4], 1), ([0, 2, 3, 3, 4], 1), ([0, 3, 3, 3, 4], 2)]
  | 6 => [([0, 0, 0, 0, 5], 3), ([0, 0, 0, 1, 5], 2), ([0, 0, 0, 2, 5], 2), ([0, 0, 0, 3, 5], 2), ([0, 0, 0, 4, 5], 2), ([0, 0, 1, 1, 5], 2), ([0, 0, 1, 2, 5], 1), ([0, 0, 1, 3, 5], 1), ([0, 0, 1, 4, 5], 1), ([0, 0, 2, 2, 5], 2), ([0, 0, 2, 3, 5], 1), ([0, 0, 2, 4, 5], 1), ([0, 0, 3, 3, 5], 2), ([0, 0, 3, 4, 5], 1), ([0, 0, 4, 4, 5], 2), ([0, 1, 1, 1, 5], 2), ([0, 1, 1, 2, 5], 1), ([0, 1, 1, 3, 5], 1), ([0, 1, 1, 4, 5], 1), ([0, 1, 2, 2, 5], 1), ([0, 1, 2, 3, 5], 0), ([0, 1, 2, 4, 5], 0), ([0, 1, 3, 3, 5], 1), ([0, 1, 3, 4, 5], 0), ([0, 1, 4, 4, 5], 1), ([0, 2, 2, 2, 5], 2), ([0, 2, 2, 3, 5], 1), ([0, 2, 2, 4, 5], 1), ([0, 2, 3, 3, 5], 1), ([0, 2, 3, 4, 5], 0), ([0, 2, 4, 4, 5], 1), ([0, 3, 3, 3, 5], 2), ([0, 3, 3, 4, 5], 1), ([0, 3, 4, 4, 5], 1), ([0, 4, 4, 4, 5], 2)]
  | 7 => [([0, 0, 0, 0, 6], 3), ([0, 0, 0, 1, 6], 2), ([0, 0, 0, 2, 6], 2), ([0, 0, 0, 3, 6], 2), ([0, 0, 0, 4, 6], 2), ([0, 0, 0, 5, 6], 2), ([0, 0, 1, 1, 6], 2), ([0, 0, 1, 2, 6], 1), ([0, 0, 1, 3, 6], 1), ([0, 0, 1, 4, 6], 1), ([0, 0, 1, 5, 6], 1), ([0, 0, 2, 2, 6], 2), ([0, 0, 2, 3, 6], 1), ([0, 0, 2, 4, 6], 1), ([0, 0, 2, 5, 6], 1), ([0, 0, 3, 3, 6], 2), ([0, 0, 3, 4, 6], 1), ([0, 0, 3, 5, 6], 1), ([0, 0, 4, 4, 6], 2), ([0, 0, 4, 5, 6], 1), ([0, 0, 5, 5, 6], 2), ([0, 1, 1, 1, 6], 2), ([0, 1, 1, 2, 6], 1), ([0, 1, 1, 3, 6], 1), ([0, 1, 1, 4, 6], 1), ([0, 1, 1, 5, 6], 1), ([0, 1, 2, 2, 6], 1), ([0, 1, 2, 3, 6], 0), ([0, 1, 2, 4, 6], 0), ([0, 1, 2, 5, 6], 0), ([0, 1, 3, 3, 6], 1), ([0, 1, 3, 4, 6], 0), ([0, 1, 3, 5, 6], 0), ([0, 1, 4, 4, 6], 1), ([0, 1, 4, 5, 6], 0), ([0, 1, 5, 5, 6], 1), ([0, 2, 2, 2, 6], 2), ([0, 2, 2, 3, 6], 1), ([0, 2, 2, 4, 6], 1), ([0, 2, 2, 5, 6], 1), ([0, 2, 3, 3, 6], 1), ([0, 2, 3, 4, 6], 0), ([0, 2, 3, 5, 6], 0), ([0, 2, 4, 4, 6], 1), ([0, 2, 4, 5, 6], 0), ([0, 2, 5, 5, 6], 1), ([0, 3, 3, 3, 6], 2), ([0, 3, 3, 4, 6], 1), ([0, 3, 3, 5, 6], 1), ([0, 3, 4, 4, 6], 1), ([0, 3, 4, 5, 6], 0), ([0, 3, 5, 5, 6], 1), ([0, 4, 4, 4, 6], 2), ([0, 4, 4, 5, 6], 1), ([0, 4, 5, 5, 6], 1), ([0, 5, 5, 5, 6], 2)]
  | _ => (enumerator 5 outer).map (fun is => (is, countAdjDups is))

def enumFastHex (outer : Nat) : List (List Nat × Nat) :=
  match outer with
  | 3 => [([0, 0, 0, 0, 0, 2], 4), ([0, 0, 0, 0, 1, 2], 3), ([0, 0, 0, 1, 1, 2], 3), ([0, 0, 1, 1, 1, 2], 3), ([0, 1, 1, 1, 1, 2], 3)]
  | 4 => [([0, 0, 0, 0, 0, 3], 4), ([0, 0, 0, 0, 1, 3], 3), ([0, 0, 0, 0, 2, 3], 3), ([0, 0, 0, 1, 1, 3], 3), ([0, 0, 0, 1, 2, 3], 2), ([0, 0, 0, 2, 2, 3], 3), ([0, 0, 1, 1, 1, 3], 3), ([0, 0, 1, 1, 2, 3], 2), ([0, 0, 1, 2, 2, 3], 2), ([0, 0, 2, 2, 2, 3], 3), ([0, 1, 1, 1, 1, 3], 3), ([0, 1, 1, 1, 2, 3], 2), ([0, 1, 1, 2, 2, 3], 2), ([0, 1, 2, 2, 2, 3], 2), ([0, 2, 2, 2, 2, 3], 3)]
  | 5 => [([0, 0, 0, 0, 0, 4], 4), ([0, 0, 0, 0, 1, 4], 3), ([0, 0, 0, 0, 2, 4], 3), ([0, 0, 0, 0, 3, 4], 3), ([0, 0, 0, 1, 1, 4], 3), ([0, 0, 0, 1, 2, 4], 2), ([0, 0, 0, 1, 3, 4], 2), ([0, 0, 0, 2, 2, 4], 3), ([0, 0, 0, 2, 3, 4], 2), ([0, 0, 0, 3, 3, 4], 3), ([0, 0, 1, 1, 1, 4], 3), ([0, 0, 1, 1, 2, 4], 2), ([0, 0, 1, 1, 3, 4], 2), ([0, 0, 1, 2, 2, 4], 2), ([0, 0, 1, 2, 3, 4], 1), ([0, 0, 1, 3, 3, 4], 2), ([0, 0, 2, 2, 2, 4], 3), ([0, 0, 2, 2, 3, 4], 2), ([0, 0, 2, 3, 3, 4], 2), ([0, 0, 3, 3, 3, 4], 3), ([0, 1, 1, 1, 1, 4], 3), ([0, 1, 1, 1, 2, 4], 2), ([0, 1, 1, 1, 3, 4], 2), ([0, 1, 1, 2, 2, 4], 2), ([0, 1, 1, 2, 3, 4], 1), ([0, 1, 1, 3, 3, 4], 2), ([0, 1, 2, 2, 2, 4], 2), ([0, 1, 2, 2, 3, 4], 1), ([0, 1, 2, 3, 3, 4], 1), ([0, 1, 3, 3, 3, 4], 2), ([0, 2, 2, 2, 2, 4], 3), ([0, 2, 2, 2, 3, 4], 2), ([0, 2, 2, 3, 3, 4], 2), ([0, 2, 3, 3, 3, 4], 2), ([0, 3, 3, 3, 3, 4], 3)]
  | 6 => [([0, 0, 0, 0, 0, 5], 4), ([0, 0, 0, 0, 1, 5], 3), ([0, 0, 0, 0, 2, 5], 3), ([0, 0, 0, 0, 3, 5], 3), ([0, 0, 0, 0, 4, 5], 3), ([0, 0, 0, 1, 1, 5], 3), ([0, 0, 0, 1, 2, 5], 2), ([0, 0, 0, 1, 3, 5], 2), ([0, 0, 0, 1, 4, 5], 2), ([0, 0, 0, 2, 2, 5], 3), ([0, 0, 0, 2, 3, 5], 2), ([0, 0, 0, 2, 4, 5], 2), ([0, 0, 0, 3, 3, 5], 3), ([0, 0, 0, 3, 4, 5], 2), ([0, 0, 0, 4, 4, 5], 3), ([0, 0, 1, 1, 1, 5], 3), ([0, 0, 1, 1, 2, 5], 2), ([0, 0, 1, 1, 3, 5], 2), ([0, 0, 1, 1, 4, 5], 2), ([0, 0, 1, 2, 2, 5], 2), ([0, 0, 1, 2, 3, 5], 1), ([0, 0, 1, 2, 4, 5], 1), ([0, 0, 1, 3, 3, 5], 2), ([0, 0, 1, 3, 4, 5], 1), ([0, 0, 1, 4, 4, 5], 2), ([0, 0, 2, 2, 2, 5], 3), ([0, 0, 2, 2, 3, 5], 2), ([0, 0, 2, 2, 4, 5], 2), ([0, 0, 2, 3, 3, 5], 2), ([0, 0, 2, 3, 4, 5], 1), ([0, 0, 2, 4, 4, 5], 2), ([0, 0, 3, 3, 3, 5], 3), ([0, 0, 3, 3, 4, 5], 2), ([0, 0, 3, 4, 4, 5], 2), ([0, 0, 4, 4, 4, 5], 3), ([0, 1, 1, 1, 1, 5], 3), ([0, 1, 1, 1, 2, 5], 2), ([0, 1, 1, 1, 3, 5], 2), ([0, 1, 1, 1, 4, 5], 2), ([0, 1, 1, 2, 2, 5], 2), ([0, 1, 1, 2, 3, 5], 1), ([0, 1, 1, 2, 4, 5], 1), ([0, 1, 1, 3, 3, 5], 2), ([0, 1, 1, 3, 4, 5], 1), ([0, 1, 1, 4, 4, 5], 2), ([0, 1, 2, 2, 2, 5], 2), ([0, 1, 2, 2, 3, 5], 1), ([0, 1, 2, 2, 4, 5], 1), ([0, 1, 2, 3, 3, 5], 1), ([0, 1, 2, 3, 4, 5], 0), ([0, 1, 2, 4, 4, 5], 1), ([0, 1, 3, 3, 3, 5], 2), ([0, 1, 3, 3, 4, 5], 1), ([0, 1, 3, 4, 4, 5], 1), ([0, 1, 4, 4, 4, 5], 2), ([0, 2, 2, 2, 2, 5], 3), ([0, 2, 2, 2, 3, 5], 2), ([0, 2, 2, 2, 4, 5], 2), ([0, 2, 2, 3, 3, 5], 2), ([0, 2, 2, 3, 4, 5], 1), ([0, 2, 2, 4, 4, 5], 2), ([0, 2, 3, 3, 3, 5], 2), ([0, 2, 3, 3, 4, 5], 1), ([0, 2, 3, 4, 4, 5], 1), ([0, 2, 4, 4, 4, 5], 2), ([0, 3, 3, 3, 3, 5], 3), ([0, 3, 3, 3, 4, 5], 2), ([0, 3, 3, 4, 4, 5], 2), ([0, 3, 4, 4, 4, 5], 2), ([0, 4, 4, 4, 4, 5], 3)]
  | _ => (enumerator 6 outer).map (fun is => (is, countAdjDups is))

def enumFast56 (inner outer : Nat) : List (List Nat × Nat) :=
  if Nat.beq inner 3 then enumFastTri outer
  else if Nat.beq inner 4 then enumFastQuad outer
  else if Nat.beq inner 5 then enumFastPent outer
  else if Nat.beq inner 6 then enumFastHex outer
  else (enumerator inner outer).map (fun is => (is, countAdjDups is))

def splitAtFastAux (c : Nat) (acc : List Nat) : List Nat → List Nat × List Nat
  | [] => (acc.reverse, [])
  | a :: as => if Nat.beq a c then (acc.reverse, as) else splitAtFastAux c (a :: acc) as

/-- O(|f|) boundary vertices rotated to start at `v` (equal to `rotate_to f.vertices v`). -/
def buildBvs (f : Face) (v : Vertex) : List Vertex :=
  let (pre, post) := splitAtFastAux v [] f.vertices
  v :: post ++ pre

def neighborsFastAux (v : Vertex) : List Face → List Vertex
  | [] => []
  | f :: fs => nextNat f.vertices f.vertices.head! v :: neighborsFastAux v fs

def buildNbrs (g : Graph) : List Vertex → List (List Vertex)
  | [] => []
  | u :: us => neighborsFastAux u (faceListGet g.faceListAt u) :: buildNbrs g us

def dupEdgeFast (m : Nat) (bvs : List Vertex) (nbrs : List (List Vertex)) (i j : Nat) : Bool :=
  Nat.ble (i + 2) j && Nat.ble (j + 2) (i + m) &&
  natContains (natGet bvs j) (natListGet nbrs i)

def containsDupEdgeSndFast (m : Nat) (bvs : List Vertex) (nbrs : List (List Vertex))
    (v : Nat) : List Nat → Bool
  | [] => false
  | w :: ws =>
    match ws with
    | [] => false
    | w' :: _ =>
      if Nat.blt v w && Nat.blt w w' && dupEdgeFast m bvs nbrs w w' then true
      else containsDupEdgeSndFast m bvs nbrs w ws

def containsDupEdgeFast (m : Nat) (bvs : List Vertex) (nbrs : List (List Vertex)) :
    List Nat → Bool
  | [] => false
  | v :: vs =>
    match vs with
    | [] => false
    | w :: _ =>
      if Nat.blt v w && dupEdgeFast m bvs nbrs v w then true
      else containsDupEdgeSndFast m bvs nbrs v vs

/-- Single-pass `(deg, hasExcept)` for a vertex's face list. -/
def degHasExcAux : List Face → Nat → Bool → Nat × Bool
  | [], deg, exc => (deg, exc)
  | f :: rest, deg, exc =>
    if f.isFinal && Nat.ble 5 f.vertices.length then degHasExcAux rest (deg + 1) true
    else degHasExcAux rest (deg + 1) exc

def buildBdDegs (g : Graph) : List Vertex → List (Nat × Bool)
  | [] => []
  | u :: us => degHasExcAux (faceListGet g.faceListAt u) 0 false :: buildBdDegs g us

def degExcGet : List (Nat × Bool) → Nat → Nat × Bool
  | [], _ => (0, false)
  | a :: _, 0 => a
  | _ :: as, n + 1 => degExcGet as n

def checkDegAdd (bdDegs : List (Nat × Bool)) (md : Nat) (pos add : Nat) : Bool :=
  let (deg, hasExc) := degExcGet bdDegs pos
  let lim := if hasExc then min 6 md else md
  Nat.blt lim (deg + add)

def projDegExceedsGo (bdDegs : List (Nat × Bool)) (md : Nat) :
    Nat → Bool → Nat → List Nat → Bool
  | _, _, _, [] => false
  | prev, hasGap, prevAdd, cur :: rest =>
    if Nat.beq cur prev then
      projDegExceedsGo bdDegs md prev true prevAdd rest
    else
      let isSplit := hasGap || !Nat.beq (prev + 1) cur
      let prevAdd' := if isSplit then prevAdd + 1 else prevAdd
      if checkDegAdd bdDegs md prev prevAdd' then true
      else
        let curAdd := if isSplit then 1 else 0
        match rest with
        | [] => checkDegAdd bdDegs md cur curAdd
        | _ => projDegExceedsGo bdDegs md cur false curAdd rest

def projDegExceeds (bdDegs : List (Nat × Bool)) (md : Nat) : List Nat → Bool
  | [] => false
  | i0 :: rest => projDegExceedsGo bdDegs md i0 false 0 rest

/-! ### Opt C: `V2c` Dual-Assisted `polysizes` (`b2FarkasCheckForPoly`) -/

def checkFacesDualPoly (D : Nat) (active : List (Nat × Nat × Bool))
    (targetVs : List Nat) (extraW : Nat) : List Face → Nat → Option Nat
  | [], lhs => some lhs
  | f :: fs, lhs =>
    let len := f.vertices.length
    let triOrNf := !f.isFinal || Nat.beq len 3
    let cf := faceDualSumFast f.vertices triOrNf active 0
    if Nat.blt D cf then none
    else
      let lhs' :=
        if f.isFinal then lhs + (D - cf) * squanderFaceFast len
        else if listNatEqFast f.vertices targetVs then lhs + (D - cf) * extraW
        else lhs
      checkFacesDualPoly D active targetVs extraW fs lhs'

def b2FarkasCheckForPoly (p : Nat) (g : Graph) (targetF : Face) (extraW : Nat)
    (D : Nat) (duals : List (Nat × Nat)) : Bool :=
  if Nat.beq D 0 then false
  else
    let fsq := faceSquanderFast2 g.faces 0
    let maxDeg := maxDegOfFsq fsq
    let noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    match buildActiveDualsFast maxDeg noNewExc g duals [] 0 with
    | none => false
    | some (active, lhs0) =>
      match checkFacesDualPoly D active targetF.vertices extraW g.faces lhs0 with
      | none => false
      | some lhs => Nat.ble (15410 * D) lhs

def checkSplitPolyBound (p : Nat) (g : Graph) (f : Face) (fsq : Nat)
    (maxPoly : Nat) (polyDual? : Option (Nat × List (Nat × Nat))) : Bool :=
  if Nat.ble (maxGon p) maxPoly then true
  else if Nat.blt maxPoly 2 then false
  else
    let extraW := squanderFaceFast (maxPoly + 1)
    if Nat.ble 15410 (fsq + extraW) then true
    else
      match polyDual? with
      | none => false
      | some (D, duals) => b2FarkasCheckForPoly p g f extraW D duals

/-! ### Opt D: Fast Bit-for-Bit `subdivFaceFast` / `splitFaceFast` / `makeFaceFinalFast` -/

/-- Replace the first non-final face with vertices `oldVs` by `ys`.
Checks `z.isFinal` first to skip all final faces in O(1). -/
def replaceNfFace (oldVs : List Nat) (ys : List Face) : List Face → List Face
  | [] => []
  | z :: zs =>
    if z.isFinal then z :: replaceNfFace oldVs ys zs
    else if listNatEqFast z.vertices oldVs then ys ++ zs
    else z :: replaceNfFace oldVs ys zs

def splitAtOpt (c : Nat) (acc : List Nat) : List Nat → Option (List Nat × List Nat)
  | [] => none
  | a :: as => if Nat.beq a c then some (acc.reverse, as) else splitAtOpt c (a :: acc) as

/-- Single-pass `(between vs ram₁ ram₂, between vs ram₂ ram₁)` for distinct `ram₁, ram₂ ∈ vs`. -/
def splitBetweenFast (vs : List Nat) (ram₁ ram₂ : Nat) : List Nat × List Nat :=
  let (pre₁, post₁) := splitAtFastAux ram₁ [] vs
  match splitAtOpt ram₂ [] post₁ with
  | some (mid, tail) => (mid, tail ++ pre₁)
  | none =>
    let (head, mid) := splitAtFastAux ram₂ [] pre₁
    (post₁ ++ head, mid)

/-- Single-pass GMP-bitmask update of `g.faceListAt` replacing all 4 `replacefacesAt` calls. -/
def updateFaceListAtMask (oldVs : List Nat) (f₁ f₂ : Face) (ram₁ ram₂ : Vertex) :
    Nat → Nat → Nat → List (List Face) → List (List Face)
  | _, _, _, [] => []
  | v, m1, m2, fs :: rest =>
    if Nat.beq m1 0 && Nat.beq m2 0 && Nat.blt ram₁ v && Nat.blt ram₂ v then
      fs :: rest
    else
      let fs' :=
        if Nat.beq v ram₁ then replaceNfFace oldVs [f₂, f₁] fs
        else if Nat.beq v ram₂ then replaceNfFace oldVs [f₁, f₂] fs
        else if Nat.beq (Nat.mod m1 2) 1 then replaceNfFace oldVs [f₁] fs
        else if Nat.beq (Nat.mod m2 2) 1 then replaceNfFace oldVs [f₂] fs
        else fs
      fs' :: updateFaceListAtMask oldVs f₁ f₂ ram₁ ram₂ (v + 1) (Nat.div m1 2) (Nat.div m2 2) rest

/-- Fast `splitFace` with specialized `nNew = 0, 1, 2`, GMP-bitmask `faceListAt` update,
and optional fusion with `makeFaceFinal` (`finF2 = true`). -/
def splitFaceFast (g : Graph) (ram₁ ram₂ : Vertex) (oldF : Face)
    (nNew : Nat) (finF2 : Bool) : Face × Graph :=
  let oldVs := oldF.vertices
  let (vs₁, vs₂) := splitBetweenFast oldVs ram₁ ram₂
  let m1 := maskOfList vs₁ 0
  let m2 := maskOfList vs₂ 0
  let n := g.countVertices
  match nNew with
  | 0 =>
    let f₁ := Face.mk (ram₁ :: vs₁ ++ [ram₂]) false
    let f₂ := Face.mk (ram₂ :: vs₂ ++ [ram₁]) finF2
    let Fs := updateFaceListAtMask oldVs f₁ f₂ ram₁ ram₂ 0 m1 m2 g.faceListAt
    (f₂, ⟨replaceNfFace oldVs [f₂] g.faces ++ [f₁], n, Fs, g.heights⟩)
  | 1 =>
    let f₁ := Face.mk (n :: ram₁ :: vs₁ ++ [ram₂]) false
    let f₂ := Face.mk (ram₂ :: vs₂ ++ [ram₁, n]) finF2
    let Fs := updateFaceListAtMask oldVs f₁ f₂ ram₁ ram₂ 0 m1 m2 g.faceListAt ++ [[f₁, f₂]]
    let h₁ := natGet g.heights ram₁
    let h₂ := natGet g.heights ram₂
    let hNew := min (h₁ + 1) (h₂ + 1)
    (f₂, ⟨replaceNfFace oldVs [f₂] g.faces ++ [f₁], n + 1, Fs, g.heights ++ [hNew]⟩)
  | 2 =>
    let n1 := n + 1
    let f₁ := Face.mk (n1 :: n :: ram₁ :: vs₁ ++ [ram₂]) false
    let f₂ := Face.mk (ram₂ :: vs₂ ++ [ram₁, n, n1]) finF2
    let Fs := updateFaceListAtMask oldVs f₁ f₂ ram₁ ram₂ 0 m1 m2 g.faceListAt ++ [[f₁, f₂], [f₁, f₂]]
    let h₁ := natGet g.heights ram₁
    let h₂ := natGet g.heights ram₂
    let ha := min (h₁ + 1) (h₂ + 2)
    let hb := min (h₁ + 2) (h₂ + 1)
    (f₂, ⟨replaceNfFace oldVs [f₂] g.faces ++ [f₁], n + 2, Fs, g.heights ++ [ha, hb]⟩)
  | _ =>
    let newVs := List.range' n nNew
    let f₁ := Face.mk (newVs.reverse ++ (ram₁ :: vs₁ ++ [ram₂])) false
    let f₂ := Face.mk ((ram₂ :: vs₂ ++ [ram₁]) ++ newVs) finF2
    let Fs := updateFaceListAtMask oldVs f₁ f₂ ram₁ ram₂ 0 m1 m2 g.faceListAt ++ List.replicate nNew [f₁, f₂]
    let h₁ := natGet g.heights ram₁
    let h₂ := natGet g.heights ram₂
    (f₂, ⟨replaceNfFace oldVs [f₂] g.faces ++ [f₁], n + nNew, Fs,
          g.heights ++ heightsNewVertices h₁ h₂ nNew⟩)

def makeFaceFinalAtMask (oldVs : List Nat) (finF : Face) :
    Nat → List (List Face) → List (List Face)
  | _, [] => []
  | mask, fs :: rest =>
    if Nat.beq mask 0 then fs :: rest
    else
      let fs' := if Nat.beq (Nat.mod mask 2) 1 then replaceNfFace oldVs [finF] fs else fs
      fs' :: makeFaceFinalAtMask oldVs finF (Nat.div mask 2) rest

def makeFaceFinalFast (f : Face) (g : Graph) : Graph :=
  let finF := setFinal f
  let mask := maskOfList f.vertices 0
  ⟨replaceNfFace f.vertices [finF] g.faces,
   g.countVertices,
   makeFaceFinalAtMask f.vertices finF mask g.faceListAt,
   g.heights⟩

/-- Fused `indexToVertexList` + `subdivFace'` + final-step `makeFaceFinal` fusion
+ O(1) `prevIdx + 1 == k` adjacency check. -/
def subdivFaceFastGo (bvs : List Vertex) (g : Graph) (f : Face)
    (u : Vertex) (prevIdx : Nat) (n : Nat) : List Nat → Graph
  | [] => makeFaceFinalFast f g
  | k :: ks =>
    if Nat.beq k prevIdx then
      subdivFaceFastGo bvs g f u prevIdx (n + 1) ks
    else
      let w := natGet bvs k
      if Nat.beq n 0 && Nat.beq (prevIdx + 1) k then
        subdivFaceFastGo bvs g f w k 0 ks
      else
        match ks with
        | [] => (splitFaceFast g u w f n true).2
        | _ =>
          let (f₂, g') := splitFaceFast g u w f n false
          subdivFaceFastGo bvs g' f₂ w k 0 ks

def subdivFaceFast (g : Graph) (f : Face) (bvs : List Vertex) : List Nat → Graph
  | [] => g
  | i0 :: rest => subdivFaceFastGo bvs g f (natGet bvs i0) i0 0 rest

/-! ### Fast Expansion `next_tame_fast` (Opt B + Opt C + Opt D) -/

def generatePolygonFastGo (g : Graph) (f : Face) (m : Nat)
    (bvs : List Vertex) (nbrs : List (List Vertex)) (bdDegs : List (Nat × Bool))
    (maxAdd md : Nat) : List (List Nat × Nat) → List Graph
  | [] => []
  | (is, add) :: rest =>
    if Nat.blt maxAdd add then
      generatePolygonFastGo g f m bvs nbrs bdDegs maxAdd md rest
    else if containsDupEdgeFast m bvs nbrs is then
      generatePolygonFastGo g f m bvs nbrs bdDegs maxAdd md rest
    else if projDegExceeds bdDegs md is then
      generatePolygonFastGo g f m bvs nbrs bdDegs maxAdd md rest
    else
      let g' := subdivFaceFast g f bvs is
      if isFinalFaces g'.faces then
        if isTameFastV2b g' then
          g' :: generatePolygonFastGo g f m bvs nbrs bdDegs maxAdd md rest
        else
          generatePolygonFastGo g f m bvs nbrs bdDegs maxAdd md rest
      else
        g' :: generatePolygonFastGo g f m bvs nbrs bdDegs maxAdd md rest

def expandPolyRange (g : Graph) (f : Face) (m : Nat) (fsq maxAdd : Nat)
    (bvs : List Vertex) (nbrs : List (List Vertex)) (bdDegs : List (Nat × Bool)) :
    List Nat → List Graph
  | [] => []
  | i :: rest =>
    let fsq' := fsq + squanderFaceFast i
    if Nat.ble 15410 fsq' then
      expandPolyRange g f m fsq maxAdd bvs nbrs bdDegs rest
    else
      let md := maxDegOfFsq fsq'
      generatePolygonFastGo g f m bvs nbrs bdDegs maxAdd md (enumFast56 i m) ++
        expandPolyRange g f m fsq maxAdd bvs nbrs bdDegs rest

/-- Expand `g` for polygon sizes `3 .. min maxPoly (maxGon p)` using Opt B + Opt D.
Returns `none` if `g` is final or if `checkSplitPolyBound` fails. -/
def expandSplitFast (p : Nat) (g : Graph) (maxPoly : Nat)
    (polyDual? : Option (Nat × List (Nat × Nat))) : Option (List Graph) :=
  match findMinimalNonFinal g.faces with
  | none => none
  | some f =>
    let fsq := faceSquanderFast2 g.faces 0
    if !checkSplitPolyBound p g f fsq maxPoly polyDual? then none
    else if Nat.blt 15 g.countVertices then some []
    else
      let hi := min maxPoly (maxGon p)
      if Nat.blt hi 3 then some []
      else
        let v := minimalVertexFast g f
        let m := f.vertices.length
        let bvs := buildBvs f v
        let nbrs := buildNbrs g bvs
        let bdDegs := buildBdDegs g bvs
        let maxAdd := 15 - g.countVertices
        some (expandPolyRange g f m fsq maxAdd bvs nbrs bdDegs (List.range' 3 (hi - 2)))

/-! ### Fast Flat Stack-Machine Checker (`CertStepFast`) -/

inductive CertStepFast where
  | prunedB1
  | prunedB2Greedy
  | prunedB2 (D : Nat) (duals : List (Nat × Nat))
  | final (archIdx : Nat) (perm : List Nat) (faceMap : List (Nat × Nat)) (mirror : Bool)
  | split (maxPoly : Nat) (polyDual? : Option (Nat × List (Nat × Nat)))
  deriving Repr, BEq, DecidableEq

def runCertFast (p : Nat) (arch : List (List (List Nat))) :
    List CertStepFast → List Graph → Bool
  | [], [] => true
  | .prunedB1 :: cs, g :: gs =>
    if pruneB1Fast g then runCertFast p arch cs gs else false
  | .prunedB2Greedy :: cs, g :: gs =>
    if b2FarkasCheckFast p g 1 (greedyB2Duals p g) then runCertFast p arch cs gs else false
  | .prunedB2 D duals :: cs, g :: gs =>
    if b2FarkasCheckFast p g D duals then runCertFast p arch cs gs else false
  | .final idx perm faceMap mir :: cs, g :: gs =>
    if !isFinalFaces g.faces then false
    else
      match listGetOpt arch idx with
      | none => false
      | some a =>
        if checkIsoWitnessFast (g.faces.map Face.vertices) a perm faceMap mir then
          runCertFast p arch cs gs
        else false
  | .split maxPoly polyDual? :: cs, g :: gs =>
    match expandSplitFast p g maxPoly polyDual? with
    | none => false
    | some ch => runCertFast p arch cs (ch ++ gs)
  | _, _ => false

def runCertFastChunk (p : Nat) (arch : List (List (List Nat))) :
    List CertStepFast → List Graph → Option (List Graph)
  | [], gs => some gs
  | .prunedB1 :: cs, g :: gs =>
    if pruneB1Fast g then runCertFastChunk p arch cs gs else none
  | .prunedB2Greedy :: cs, g :: gs =>
    if b2FarkasCheckFast p g 1 (greedyB2Duals p g) then runCertFastChunk p arch cs gs else none
  | .prunedB2 D duals :: cs, g :: gs =>
    if b2FarkasCheckFast p g D duals then runCertFastChunk p arch cs gs else none
  | .final idx perm faceMap mir :: cs, g :: gs =>
    if !isFinalFaces g.faces then none
    else
      match listGetOpt arch idx with
      | none => none
      | some a =>
        if checkIsoWitnessFast (g.faces.map Face.vertices) a perm faceMap mir then
          runCertFastChunk p arch cs gs
        else none
  | .split maxPoly polyDual? :: cs, g :: gs =>
    match expandSplitFast p g maxPoly polyDual? with
    | none => none
    | some ch => runCertFastChunk p arch cs (ch ++ gs)
  | _, _ => none

end Kepler.Graphs.KernCertFast
