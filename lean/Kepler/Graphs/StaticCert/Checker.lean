/-
  Stage M3.4: Pure-Kernel Zero-Mathlib `StaticPeel` Iso-DAG Certificate Checker
  (`Kepler.Graphs.StaticCert.Checker`).
  Imports ONLY `Kepler.Graphs.StaticCert.Defs` and `Kepler.Graphs.ArchiveData.{Tri,Quad}`.
  ZERO Mathlib, ZERO `PlaneGraphs`, ZERO `Graph`, ZERO `sorry`, ZERO `native_decide`.
  Every hot path uses raw primitive recursion, `Nat.beq`/`Nat.ble`/`Nat.blt`, and
  zero `Option`/tuple allocation in the main streaming loop for maximum kernel WHNF speed.
-/
module

public import Kepler.Graphs.StaticCert.Defs
public import Kepler.Graphs.ArchiveData.Tri
public import Kepler.Graphs.ArchiveData.Quad

@[expose] public section

namespace Kepler.Graphs.StaticCert

/-! ## §1 Balanced Binary Archive Tree (`ArchTree`) & O(log N) `StaticCertMap` -/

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

def buildArchTreeAux : Nat → List (List (List Nat)) → ArchTree × List (List (List Nat))
  | 0, [] => (.empty, [])
  | 0, g :: rest => (.leaf g, rest)
  | d + 1, xs =>
    let (l, xs1) := buildArchTreeAux d xs
    match xs1 with
    | [] => (.node l .empty, [])
    | _ =>
      let (r, xs2) := buildArchTreeAux d xs1
      (.node l r, xs2)

def buildArchTree (d : Nat) (xs : List (List (List Nat))) : ArchTree :=
  (buildArchTreeAux d xs).1

def triArchDepth : Nat := 4
def quadArchDepth : Nat := 11

def triArchTree : ArchTree := buildArchTree triArchDepth Kepler.Graphs.TriData
def quadArchTree : ArchTree := buildArchTree quadArchDepth Kepler.Graphs.QuadData

/-- O(log N) persistent binary trie mapping `slot : Nat` → `PeelState`. -/
inductive StaticCertMap where
  | empty
  | node (val : Option PeelState) (left right : StaticCertMap)

def staticCertMapFuel : Nat := 20

def StaticCertMap.getAux : Nat → StaticCertMap → Nat → Option PeelState
  | 0, _, _ => none
  | _, .empty, _ => none
  | fuel + 1, .node v l r, k =>
    if Nat.beq k 0 then v
    else
      let k' := Nat.div (k - 1) 2
      if Nat.beq (Nat.mod k 2) 1 then l.getAux fuel k' else r.getAux fuel k'

def StaticCertMap.setAux : Nat → StaticCertMap → Nat → PeelState → StaticCertMap
  | 0, m, _, _ => m
  | fuel + 1, .empty, k, P =>
    if Nat.beq k 0 then .node (some P) .empty .empty
    else
      let k' := Nat.div (k - 1) 2
      if Nat.beq (Nat.mod k 2) 1 then .node none (StaticCertMap.setAux fuel .empty k' P) .empty
      else .node none .empty (StaticCertMap.setAux fuel .empty k' P)
  | fuel + 1, .node v l r, k, P =>
    if Nat.beq k 0 then .node (some P) l r
    else
      let k' := Nat.div (k - 1) 2
      if Nat.beq (Nat.mod k 2) 1 then .node v (l.setAux fuel k' P) r
      else .node v l (r.setAux fuel k' P)

def StaticCertMap.get (m : StaticCertMap) (k : Nat) : Option PeelState :=
  m.getAux staticCertMapFuel k

def StaticCertMap.set (m : StaticCertMap) (k : Nat) (P : PeelState) : StaticCertMap :=
  m.setAux staticCertMapFuel k P

def StaticCertMap.ofList : List (Nat × PeelState) → StaticCertMap
  | [] => .empty
  | (k, P) :: rest => (StaticCertMap.ofList rest).set k P

/-! ## §2 Fast Kernel-Friendly List & `StaticPeel` Primitives -/

def natGet : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => natGet xs n

def natContains (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if Nat.beq x y then true else natContains x ys

def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGetOpt xs n

def natMin (a b : Nat) : Nat := if Nat.ble a b then a else b

def listEqNat : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => if Nat.beq x y then listEqNat xs ys else false
  | _, _ => false

def listLenAux {α : Type} : List α → Nat → Nat
  | [], acc => acc
  | _ :: xs, acc => listLenAux xs (acc + 1)

def revAcc {α : Type} : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => revAcc xs (x :: acc)

def revFast : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | [a, b] => [b, a]
  | [a, b, c] => [c, b, a]
  | [a, b, c, d] => [d, c, b, a]
  | [a, b, c, d, e] => [e, d, c, b, a]
  | [a, b, c, d, e, f] => [f, e, d, c, b, a]
  | xs => revAcc xs []

def dropFast {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _, [] => []
  | n + 1, _ :: xs => dropFast n xs

def takeFast {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _, [] => []
  | n + 1, x :: xs => x :: takeFast n xs

def appendFast {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: appendFast xs ys

def eraseIdxFast {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, n + 1 => x :: eraseIdxFast xs n

def rotateFast (l : List Nat) (r : Nat) : List Nat :=
  match l with
  | [] => []
  | _ =>
    let m := listLenAux l 0
    let k := Nat.mod r m
    if Nat.beq k 0 then l
    else appendFast (dropFast k l) (takeFast k l)

/-- Fast undirected edge scan on a single face `f`, zero `zip` / `drop` / `take` allocation! -/
def faceHasEdgeAux (first u v : Nat) : List Nat → Bool
  | [] => false
  | [a] => (Nat.beq a u && Nat.beq first v) || (Nat.beq a v && Nat.beq first u)
  | a :: b :: rest =>
    if (Nat.beq a u && Nat.beq b v) || (Nat.beq a v && Nat.beq b u) then true
    else faceHasEdgeAux first u v (b :: rest)

def faceHasEdgeFast (f : List Nat) (u v : Nat) : Bool :=
  match f with
  | [a, b, c] =>
    (Nat.beq a u && (Nat.beq b v || Nat.beq c v)) ||
    (Nat.beq b u && (Nat.beq a v || Nat.beq c v)) ||
    (Nat.beq c u && (Nat.beq a v || Nat.beq b v))
  | [a, b, c, d] =>
    (Nat.beq a u && (Nat.beq b v || Nat.beq d v)) ||
    (Nat.beq b u && (Nat.beq a v || Nat.beq c v)) ||
    (Nat.beq c u && (Nat.beq b v || Nat.beq d v)) ||
    (Nat.beq d u && (Nat.beq c v || Nat.beq a v))
  | [] => false
  | a :: _ => faceHasEdgeAux a u v f

def hasEdgeFastAux (u v : Nat) : List (List Nat) → Bool
  | [] => false
  | f :: fs => if faceHasEdgeFast f u v then true else hasEdgeFastAux u v fs

def hasEdgeFast (P : PeelState) (u v : Nat) : Bool :=
  hasEdgeFastAux u v P.finals

def arcSliceFast (C : List Nat) (iStart iEnd : Nat) : List Nat :=
  let ext := match C with | [] => [] | a :: _ => appendFast C [a]
  takeFast (iEnd - iStart + 1) (dropFast iStart ext)

def freshRangeFastAux (start : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => start :: freshRangeFastAux (start + 1) n

def freshRangeRevAux (start : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => freshRangeRevAux (start + 1) n (start :: acc)

/-- Direct kernel-fast `applyPeelSpec` matching `Defs.applyPeelSpec` element-for-element! -/
def applyContactsFast (C : List Nat) :
    List (Nat × Nat) → Nat → Nat → List Nat → List (List Nat) →
    (Nat × Nat × List Nat × List (List Nat))
  | [], lastCi, nextV, faceAcc, holesAcc => (lastCi, nextV, faceAcc, holesAcc)
  | (nextCi, p) :: rest, lastCi, nextV, faceAcc, holesAcc =>
    let fresh := freshRangeFastAux nextV p
    let faceAcc' := appendFast (appendFast faceAcc fresh) [natGet C nextCi]
    let holesAcc' :=
      if Nat.beq p 0 && Nat.beq nextCi (lastCi + 1) then holesAcc
      else appendFast holesAcc [appendFast (arcSliceFast C lastCi nextCi) (freshRangeRevAux nextV p [])]
    applyContactsFast C rest nextCi (nextV + p) faceAcc' holesAcc'

def applyPeelSpecFastC (P : PeelState) (C : List Nat) (m : Nat) (holesRest : List (List Nat))
    (c0 c1 : Nat) (sp : PeelSpec) : PeelState :=
  let (lastCi, nextV, faceAcc, holesAcc) :=
    applyContactsFast C sp.contacts 1 P.nv [c0, c1] []
  let freshClose := freshRangeFastAux nextV sp.pClose
  let newFace := appendFast faceAcc freshClose
  let subHoles :=
    if Nat.beq sp.pClose 0 && Nat.beq m (lastCi + 1) then holesAcc
    else appendFast holesAcc [appendFast (arcSliceFast C lastCi m) (freshRangeRevAux nextV sp.pClose [])]
  { nv := nextV + sp.pClose
    finals := newFace :: P.finals
    holes := appendFast holesRest subHoles }

def applyPeelSpecFast (P : PeelState) (holeIdx rot : Nat) (sp : PeelSpec) : PeelState :=
  let h0 := match listGetOpt P.holes holeIdx with | some h => h | none => []
  let C := rotateFast h0 rot
  let m := listLenAux C 0
  let holesRest := eraseIdxFast P.holes holeIdx
  applyPeelSpecFastC P C m holesRest (natGet C 0) (natGet C 1) sp

/-- Direct kernel-fast `validPeelSpecsAux` producing the EXACT same list as `Defs.validPeelSpecsAux`! -/
def closeLoopFast (P : PeelState) (C : List Nat) (m lastCi : Nat) :
    Nat → Nat → List PeelSpec → List PeelSpec
  | 0, _, acc => acc
  | count + 1, p, acc =>
    let tail := closeLoopFast P C m lastCi count (p + 1) acc
    if Nat.beq p 0 && Nat.blt (lastCi + 1) m && hasEdgeFast P (natGet C lastCi) (natGet C 0) then
      tail
    else
      ⟨[], p⟩ :: tail

def prependContact (c : Nat × Nat) : List PeelSpec → List PeelSpec → List PeelSpec
  | [], tail => tail
  | sp :: sps, tail => ⟨c :: sp.contacts, sp.pClose⟩ :: prependContact c sps tail

def contPLoopFast (P : PeelState) (C : List Nat) (lastCi nextCi curLen curFresh : Nat)
    (rec : Nat → Nat → Nat → List PeelSpec → List PeelSpec) :
    Nat → Nat → List PeelSpec → List PeelSpec
  | 0, _, tail => tail
  | count + 1, p, tail =>
    let tail1 := contPLoopFast P C lastCi nextCi curLen curFresh rec count (p + 1) tail
    if Nat.beq p 0 && Nat.blt (lastCi + 1) nextCi && hasEdgeFast P (natGet C lastCi) (natGet C nextCi) then
      tail1
    else
      let subs := rec nextCi (curLen + p + 1) (curFresh + p) []
      prependContact (nextCi, p) subs tail1

def contCiLoopFast (P : PeelState) (C : List Nat) (lastCi curLen curFresh maxP2 : Nat)
    (rec : Nat → Nat → Nat → List PeelSpec → List PeelSpec) :
    Nat → Nat → List PeelSpec → List PeelSpec
  | 0, _, tail => tail
  | count + 1, nextCi, tail =>
    let tail1 := contCiLoopFast P C lastCi curLen curFresh maxP2 rec count (nextCi + 1) tail
    contPLoopFast P C lastCi nextCi curLen curFresh rec (maxP2 + 1) 0 tail1

def validPeelSpecsFast (maxFace maxVerts : Nat) (P : PeelState) (C : List Nat) (m : Nat) :
    Nat → Nat → Nat → Nat → List PeelSpec → List PeelSpec
  | 0, _, _, _, tail => tail
  | fuel + 1, lastCi, curLen, curFresh, tail =>
    let tail1 :=
      if Nat.ble (curLen + 1) maxFace && Nat.ble (P.nv + curFresh) maxVerts && Nat.blt (lastCi + 1) m then
        let remF2 := maxFace - (curLen + 1)
        let remV2 := maxVerts - (P.nv + curFresh)
        let maxP2 := natMin remF2 remV2
        contCiLoopFast P C lastCi curLen curFresh maxP2
          (validPeelSpecsFast maxFace maxVerts P C m fuel)
          (m - (lastCi + 1)) (lastCi + 1) tail
      else tail
    if Nat.ble curLen maxFace && Nat.ble (P.nv + curFresh) maxVerts then
      let minP := if Nat.blt curLen 3 then 3 - curLen else 0
      let remF := maxFace - curLen
      let remV := maxVerts - (P.nv + curFresh)
      let maxP := natMin remF remV
      if Nat.ble minP maxP then
        closeLoopFast P C m lastCi (maxP - minP + 1) minP tail1
      else tail1
    else tail1

def mapApplyPeelFastC (P : PeelState) (C : List Nat) (m : Nat) (holesRest : List (List Nat))
    (c0 c1 : Nat) : List PeelSpec → List PeelState
  | [] => []
  | sp :: sps => applyPeelSpecFastC P C m holesRest c0 c1 sp :: mapApplyPeelFastC P C m holesRest c0 c1 sps

def staticPeelSuccsFast (maxFace maxVerts : Nat) (P : PeelState) (holeIdx rot : Nat) : List PeelState :=
  let h0 := match listGetOpt P.holes holeIdx with | some h => h | none => []
  let C := rotateFast h0 rot
  let m := listLenAux C 0
  let holesRest := eraseIdxFast P.holes holeIdx
  let specs := validPeelSpecsFast maxFace maxVerts P C m maxFace 1 2 0 []
  mapApplyPeelFastC P C m holesRest (natGet C 0) (natGet C 1) specs

/-! ## §3 Fast Permutation, Rotation & Isomorphism Checkers -/

/-- Single-pass GMP bitmask check: every `x ∈ xs` satisfies `x < bound` and `xs.Nodup`. -/
def natNodupMaskLt (bound mask : Nat) : List Nat → Bool
  | [] => true
  | x :: xs =>
    if Nat.ble bound x then false
    else
      let b := Nat.pow 2 x
      if Nat.beq (Nat.mod (Nat.div mask b) 2) 1 then false
      else natNodupMaskLt bound (mask + b) xs

def isPermOfRange (xs : List Nat) (n : Nat) : Bool :=
  Nat.beq (listLenAux xs 0) n && natNodupMaskLt n 0 xs

def listNodupNat : List Nat → Bool
  | [] => true
  | x :: xs => if natContains x xs then false else listNodupNat xs

def rotListFast : Nat → List Nat → List Nat
  | 0, xs => xs
  | _, [] => []
  | k + 1, x :: xs => rotListFast k (appendFast xs [x])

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
  | k, xs => rotListFast k xs

def isRotEqAux (a b : List Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if listEqNat a (rotFast fuel b) then true
    else isRotEqAux a b fuel

/-- True iff `a` is a cyclic rotation of `b`. -/
def isRotEq (a b : List Nat) : Bool :=
  let la := listLenAux a 0
  if Nat.beq la (listLenAux b 0) then
    if Nat.beq la 0 then true else isRotEqAux a b la
  else false

def mapNatGet (perm : List Nat) : List Nat → List Nat
  | [] => []
  | v :: vs => natGet perm v :: mapNatGet perm vs

def checkFacesMap (perm : List Nat) (fs₂ : List (List Nat)) (mir : Bool) :
    List (List Nat) → List Nat → Bool
  | [], [] => true
  | f₁ :: rest₁, idx :: restIdx =>
    match listGetOpt fs₂ idx with
    | none => false
    | some f₂ =>
      let target := if mir then revFast f₂ else f₂
      if isRotEq (mapNatGet perm f₁) target then
        checkFacesMap perm fs₂ mir rest₁ restIdx
      else false
  | _, _ => false

def checkPeelIso (P₁ P₂ : PeelState) (perm fmF fmH : List Nat) (mir : Bool) : Bool :=
  let nf := listLenAux P₁.finals 0
  let nh := listLenAux P₁.holes 0
  Nat.beq P₁.nv P₂.nv &&
  isPermOfRange perm P₁.nv &&
  Nat.beq nf (listLenAux P₂.finals 0) &&
  isPermOfRange fmF nf &&
  Nat.beq nh (listLenAux P₂.holes 0) &&
  isPermOfRange fmH nh &&
  checkFacesMap perm P₂.finals mir P₁.finals fmF &&
  checkFacesMap perm P₂.holes mir P₁.holes fmH

def checkArchLeaf (arch : ArchTree) (archDepth : Nat) (P : PeelState)
    (archIdx : Nat) (perm fmF : List Nat) (mir : Bool) : Bool :=
  match P.holes with
  | _ :: _ => false
  | [] =>
    match arch.getAt archDepth archIdx with
    | none => false
    | some a =>
      let nf := listLenAux P.finals 0
      Nat.beq (listLenAux perm 0) P.nv &&
      listNodupNat perm &&
      Nat.beq nf (listLenAux a 0) &&
      isPermOfRange fmF nf &&
      checkFacesMap perm a mir P.finals fmF

/-! ## §4 Fast Unified `S7` Vertex & Farkas LP Pruning Checkers on `PeelState` -/

def squanderFaceFast : Nat → Nat
  | 3 => 0
  | 4 => 2058
  | 5 => 4819
  | 6 => 7120
  | _ => 15410

def squanderVertexFast : Nat → Nat → Nat
  | 0, 3 => 6177
  | 0, 4 => 9696
  | 1, 2 => 6557
  | 1, 3 => 6176
  | 2, 1 => 7967
  | 2, 2 => 4116
  | 2, 3 => 12846
  | 3, 1 => 3106
  | 3, 2 => 8165
  | 4, 0 => 3466
  | 4, 1 => 3655
  | 5, 0 => 395
  | 5, 1 => 11354
  | 6, 0 => 6854
  | 7, 0 => 14493
  | _, _ => 15410

def squanderVertexS7Fast (t q r5 r6 : Nat) : Nat :=
  match r5, r6 with
  | 0, 0 => squanderVertexFast t q
  | 1, 0 =>
    match t, q with
    | 2, 0 => 6553
    | 4, 0 => 5354
    | 5, 0 => 11119
    | 3, 1 => 7983
    | 2, 2 => 12486
    | _, _ => 2058 * q + 4819
  | 0, 1 =>
    match t, q with
    | 2, 0 => 8854
    | 4, 0 => 7655
    | 5, 0 => 13420
    | 3, 1 => 10284
    | 2, 2 => 14787
    | _, _ => 2058 * q + 7120
  | 2, 0 =>
    if Nat.beq t 2 && Nat.beq q 1 then 12302 else 2058 * q + 9638
  | 1, 1 =>
    if Nat.beq t 2 && Nat.beq q 1 then 14603 else 2058 * q + 11939
  | 0, 2 =>
    if Nat.beq t 2 && Nat.beq q 1 then 15410 else 2058 * q + 14240
  | _, _ => 2058 * q + 4819 * r5 + 7120 * r6

def faceSqSumAux : List (List Nat) → Nat → Nat
  | [], acc => acc
  | [_, _, _] :: fs, acc => faceSqSumAux fs acc
  | [_, _, _, _] :: fs, acc => faceSqSumAux fs (acc + 2058)
  | f :: fs, acc => faceSqSumAux fs (acc + squanderFaceFast (listLenAux f 0))

def faceSqSum (fs : List (List Nat)) : Nat := faceSqSumAux fs 0

structure VCountP where
  t : Nat
  q : Nat
  r5 : Nat
  r6 : Nat

def vCountFinalsAux (v : Nat) : List (List Nat) → Nat → Nat → Nat → Nat → VCountP
  | [], t, q, r5, r6 => ⟨t, q, r5, r6⟩
  | f :: fs, t, q, r5, r6 =>
    if natContains v f then
      match listLenAux f 0 with
      | 3 => vCountFinalsAux v fs (t + 1) q r5 r6
      | 4 => vCountFinalsAux v fs t (q + 1) r5 r6
      | 5 => vCountFinalsAux v fs t q (r5 + 1) r6
      | 6 => vCountFinalsAux v fs t q r5 (r6 + 1)
      | _ => vCountFinalsAux v fs t q r5 r6
    else vCountFinalsAux v fs t q r5 r6

def vCountFinals (P : PeelState) (v : Nat) : VCountP :=
  vCountFinalsAux v P.finals 0 0 0 0

def vCountHolesAux (v : Nat) : List (List Nat) → Nat → Nat
  | [], acc => acc
  | h :: hs, acc =>
    if natContains v h then vCountHolesAux v hs (acc + 1)
    else vCountHolesAux v hs acc

def vCountHoles (P : PeelState) (v : Nat) : Nat :=
  vCountHolesAux v P.holes 0

def placedFaceSq (c : VCountP) : Nat :=
  2058 * c.q + 4819 * c.r5 + 7120 * c.r6

/-- Fast 1D loop over `t'` when `r5' = r6' = 0` (`maxFace ≤ 4`). -/
def minVWeightTQ_T (q' minDeg : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, t', best =>
    let d := t' + q'
    let best' :=
      if Nat.ble 3 d && Nat.ble d 7 && Nat.ble minDeg d then
        natMin best (squanderVertexFast t' q')
      else best
    minVWeightTQ_T q' minDeg fuel (t' + 1) best'

def minVWeightTQ_Q (t minDeg : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, q', best =>
    let used := t + q'
    let best' :=
      if Nat.ble used 7 then
        minVWeightTQ_T q' minDeg (8 - used) t best
      else best
    minVWeightTQ_Q t minDeg fuel (q' + 1) best'

def minVWeightLoopT (q' r5' r6' minDeg : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, t', best =>
    let d := t' + q' + r5' + r6'
    let best' :=
      if Nat.ble 3 d && Nat.ble d 7 && Nat.ble minDeg d then
        natMin best (squanderVertexS7Fast t' q' r5' r6')
      else best
    minVWeightLoopT q' r5' r6' minDeg fuel (t' + 1) best'

def minVWeightLoopQ (t r5' r6' minDeg : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, q', best =>
    let used := t + q' + r5' + r6'
    let best' :=
      if Nat.ble used 7 then
        minVWeightLoopT q' r5' r6' minDeg (8 - used) t best
      else best
    minVWeightLoopQ t r5' r6' minDeg fuel (q' + 1) best'

def minVWeightLoopR5 (t q r6' minDeg qMax : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, r5', best =>
    let used := t + q + r5' + r6'
    let best' :=
      if Nat.ble used 7 && Nat.ble q qMax then
        minVWeightLoopQ t r5' r6' minDeg (natMin (7 - used) (qMax - q) + 1) q best
      else best
    minVWeightLoopR5 t q r6' minDeg qMax fuel (r5' + 1) best'

def minVWeightLoopR6 (t q r5 minDeg qMax r5Max : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, r6', best =>
    let used := t + q + r5 + r6'
    let best' :=
      if Nat.ble used 7 && Nat.ble r5 r5Max then
        minVWeightLoopR5 t q r6' minDeg qMax (natMin (7 - used) (r5Max - r5) + 1) r5 best
      else best
    minVWeightLoopR6 t q r5 minDeg qMax r5Max fuel (r6' + 1) best'

def minVertexWeight (maxFace : Nat) (c : VCountP) (hOcc : Nat) (noMoreQuads : Bool) : Nat :=
  let deg0 := c.t + c.q + c.r5 + c.r6
  if Nat.blt 7 (deg0 + hOcc) then squanderTarget
  else if Nat.beq hOcc 0 then
    squanderVertexS7Fast c.t c.q c.r5 c.r6
  else if Nat.ble maxFace 4 && Nat.beq c.r5 0 && Nat.beq c.r6 0 then
    let minDeg := deg0 + hOcc
    if noMoreQuads || Nat.blt maxFace 4 then
      minVWeightTQ_T c.q minDeg (8 - deg0) c.t squanderTarget
    else
      minVWeightTQ_Q c.t minDeg (8 - deg0) c.q squanderTarget
  else if noMoreQuads then
    let minDeg := deg0 + hOcc
    minVWeightLoopT c.q c.r5 c.r6 minDeg (8 - deg0) c.t squanderTarget
  else
    let minDeg := deg0 + hOcc
    let qMax := if Nat.ble 4 maxFace then 7 else c.q
    let r5Max := if Nat.ble 5 maxFace then 3 else c.r5
    let r6Max := if Nat.ble 6 maxFace then 2 else c.r6
    if Nat.blt r6Max c.r6 then squanderTarget
    else minVWeightLoopR6 c.t c.q c.r5 minDeg qMax r5Max (natMin (7 - deg0) (r6Max - c.r6) + 1) c.r6 squanderTarget

/-- Single-pass accumulation of `(fsq, t, q, r5, r6)` for `pruneSingleV`! -/
def singleVScanFinals (v : Nat) : List (List Nat) → Nat → Nat → Nat → Nat → Nat → Nat × VCountP
  | [], fsq, t, q, r5, r6 => (fsq, ⟨t, q, r5, r6⟩)
  | [a, b, c] :: fs, fsq, t, q, r5, r6 =>
    if Nat.beq v a || Nat.beq v b || Nat.beq v c then
      singleVScanFinals v fs fsq (t + 1) q r5 r6
    else singleVScanFinals v fs fsq t q r5 r6
  | [a, b, c, d] :: fs, fsq, t, q, r5, r6 =>
    if Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d then
      singleVScanFinals v fs (fsq + 2058) t (q + 1) r5 r6
    else singleVScanFinals v fs (fsq + 2058) t q r5 r6
  | f :: fs, fsq, t, q, r5, r6 =>
    let k := listLenAux f 0
    let fsq' := fsq + squanderFaceFast k
    if natContains v f then
      match k with
      | 3 => singleVScanFinals v fs fsq' (t + 1) q r5 r6
      | 4 => singleVScanFinals v fs fsq' t (q + 1) r5 r6
      | 5 => singleVScanFinals v fs fsq' t q (r5 + 1) r6
      | 6 => singleVScanFinals v fs fsq' t q r5 (r6 + 1)
      | _ => singleVScanFinals v fs fsq' t q r5 r6
    else singleVScanFinals v fs fsq' t q r5 r6

def pruneSingleV (maxFace : Nat) (P : PeelState) (v : Nat) : Bool :=
  if Nat.ble P.nv v then false
  else
    let (fsq, c) := singleVScanFinals v P.finals 0 0 0 0 0
    let noMoreQuads := Nat.ble squanderTarget (fsq + 2058)
    let hOcc := vCountHoles P v
    let minW := minVertexWeight maxFace c hOcc noMoreQuads
    Nat.ble (squanderTarget + placedFaceSq c) (fsq + minW)

def anyListContainsBoth (u v : Nat) : List (List Nat) → Bool
  | [] => false
  | l :: ls =>
    if natContains u l && natContains v l then true
    else anyListContainsBoth u v ls

/-- Single-pass scan of `P.finals` for `prunePairV`: rejects if any face contains both `u` and `v`,
otherwise accumulates `(fsq, cu, cv)` in ONE traversal! -/
def pairVScanFinals (u v : Nat) :
    List (List Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Option (Nat × VCountP × VCountP)
  | [], fsq, tu, qu, r5u, r6u, tv, qv, r5v, r6v =>
    some (fsq, ⟨tu, qu, r5u, r6u⟩, ⟨tv, qv, r5v, r6v⟩)
  | [a, b, c] :: fs, fsq, tu, qu, r5u, r6u, tv, qv, r5v, r6v =>
    let hu := Nat.beq u a || Nat.beq u b || Nat.beq u c
    let hv := Nat.beq v a || Nat.beq v b || Nat.beq v c
    if hu && hv then none
    else if hu then pairVScanFinals u v fs fsq (tu + 1) qu r5u r6u tv qv r5v r6v
    else if hv then pairVScanFinals u v fs fsq tu qu r5u r6u (tv + 1) qv r5v r6v
    else pairVScanFinals u v fs fsq tu qu r5u r6u tv qv r5v r6v
  | [a, b, c, d] :: fs, fsq, tu, qu, r5u, r6u, tv, qv, r5v, r6v =>
    let hu := Nat.beq u a || Nat.beq u b || Nat.beq u c || Nat.beq u d
    let hv := Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d
    if hu && hv then none
    else if hu then pairVScanFinals u v fs (fsq + 2058) tu (qu + 1) r5u r6u tv qv r5v r6v
    else if hv then pairVScanFinals u v fs (fsq + 2058) tu qu r5u r6u tv (qv + 1) r5v r6v
    else pairVScanFinals u v fs (fsq + 2058) tu qu r5u r6u tv qv r5v r6v
  | f :: fs, fsq, tu, qu, r5u, r6u, tv, qv, r5v, r6v =>
    let hu := natContains u f
    let hv := natContains v f
    if hu && hv then none
    else
      let k := listLenAux f 0
      let fsq' := fsq + squanderFaceFast k
      if hu then
        match k with
        | 3 => pairVScanFinals u v fs fsq' (tu + 1) qu r5u r6u tv qv r5v r6v
        | 4 => pairVScanFinals u v fs fsq' tu (qu + 1) r5u r6u tv qv r5v r6v
        | 5 => pairVScanFinals u v fs fsq' tu qu (r5u + 1) r6u tv qv r5v r6v
        | 6 => pairVScanFinals u v fs fsq' tu qu r5u (r6u + 1) tv qv r5v r6v
        | _ => pairVScanFinals u v fs fsq' tu qu r5u r6u tv qv r5v r6v
      else if hv then
        match k with
        | 3 => pairVScanFinals u v fs fsq' tu qu r5u r6u (tv + 1) qv r5v r6v
        | 4 => pairVScanFinals u v fs fsq' tu qu r5u r6u tv (qv + 1) r5v r6v
        | 5 => pairVScanFinals u v fs fsq' tu qu r5u r6u tv qv (r5v + 1) r6v
        | 6 => pairVScanFinals u v fs fsq' tu qu r5u r6u tv qv r5v (r6v + 1)
        | _ => pairVScanFinals u v fs fsq' tu qu r5u r6u tv qv r5v r6v
      else
        pairVScanFinals u v fs fsq' tu qu r5u r6u tv qv r5v r6v

/-- Single-pass scan of `P.holes` for `prunePairV`: rejects if any hole contains both `u` and `v`,
otherwise accumulates `(hu, hv)` in ONE traversal! -/
def pairVScanHoles (u v : Nat) : List (List Nat) → Nat → Nat → Option (Nat × Nat)
  | [], hu, hv => some (hu, hv)
  | h :: hs, hu, hv =>
    let bu := natContains u h
    let bv := natContains v h
    if bu && bv then none
    else if bu then pairVScanHoles u v hs (hu + 1) hv
    else if bv then pairVScanHoles u v hs hu (hv + 1)
    else pairVScanHoles u v hs hu hv

def prunePairV (maxFace : Nat) (P : PeelState) (u v : Nat) : Bool :=
  if Nat.ble P.nv u || Nat.ble P.nv v || Nat.beq u v then false
  else
    match pairVScanHoles u v P.holes 0 0 with
    | none => false
    | some (hu, hv) =>
      match pairVScanFinals u v P.finals 0 0 0 0 0 0 0 0 0 with
      | none => false
      | some (fsq, cu, cv) =>
        let noMoreQuads := Nat.ble squanderTarget (fsq + 2058)
        let wu := minVertexWeight maxFace cu hu noMoreQuads
        let wv := minVertexWeight maxFace cv hv noMoreQuads
        Nat.ble (squanderTarget + placedFaceSq cu + placedFaceSq cv) (fsq + wu + wv)

def dualSumOnList (l : List Nat) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (v, y) :: rest, acc =>
    if natContains v l then dualSumOnList l rest (acc + y)
    else dualSumOnList l rest acc

def checkFinalsDual (D : Nat) (duals : List (Nat × Nat)) : List (List Nat) → Nat → Option Nat
  | [], acc => some acc
  | f :: fs, acc =>
    let cs := dualSumOnList f duals 0
    if Nat.blt D cs then none
    else checkFinalsDual D duals fs (acc + (D - cs) * squanderFaceFast (listLenAux f 0))

def checkHolesDual (D : Nat) (duals : List (Nat × Nat)) : List (List Nat) → Bool
  | [] => true
  | h :: hs =>
    let cs := dualSumOnList h duals 0
    if Nat.blt D cs then false
    else checkHolesDual D duals hs

def sumDualRhs (maxFace : Nat) (P : PeelState) (noMoreQuads : Bool) :
    List (Nat × Nat) → Nat → Option Nat
  | [], acc => some acc
  | (v, y) :: rest, acc =>
    if Nat.ble P.nv v then none
    else
      let wv := minVertexWeight maxFace (vCountFinals P v) (vCountHoles P v) noMoreQuads
      sumDualRhs maxFace P noMoreQuads rest (acc + y * wv)

def pruneFarkas (maxFace : Nat) (P : PeelState) (D : Nat) (duals : List (Nat × Nat)) : Bool :=
  if Nat.beq D 0 then false
  else
    let fsq := faceSqSum P.finals
    let noMoreQuads := Nat.ble squanderTarget (fsq + 2058)
    match sumDualRhs maxFace P noMoreQuads duals 0 with
    | none => false
    | some rhs0 =>
      match checkFinalsDual D duals P.finals rhs0 with
      | none => false
      | some rhs =>
        if checkHolesDual D duals P.holes then
          Nat.ble (squanderTarget * D) rhs
        else false

/-! ## §5 Packed Instruction Stream & Zero-Allocation Tail-Recursive Stack Machine -/

inductive StaticDagFrame where
  | todo (P : PeelState)
  | commit (slot : Nat) (P : PeelState)

def pushTodos : List PeelState → List StaticDagFrame → List StaticDagFrame
  | [], st => st
  | P :: Ps, st => StaticDagFrame.todo P :: pushTodos Ps st

def drainCommits : List StaticDagFrame → StaticCertMap → List StaticDagFrame × StaticCertMap
  | .commit slot P :: rest, tbl => drainCommits rest (tbl.set slot P)
  | st, tbl => (st, tbl)

def unpackMaskDuals (v : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, mask =>
    if Nat.beq mask 0 then []
    else if Nat.beq (Nat.mod mask 2) 1 then
      (v, 1) :: unpackMaskDuals (v + 1) fuel (Nat.div mask 2)
    else
      unpackMaskDuals (v + 1) fuel (Nat.div mask 2)

def unpackSmallDuals : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, code =>
    if Nat.beq code 0 then []
    else
      let e := Nat.mod code 4096
      (Nat.mod e 16, Nat.div e 16) :: unpackSmallDuals fuel (Nat.div code 4096)

def unpackLargeDuals : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, code =>
    if Nat.beq code 0 then []
    else
      let e := Nat.mod code 68719476736
      (Nat.mod e 16, Nat.div e 16) :: unpackLargeDuals fuel (Nat.div code 68719476736)

def unpackNibbles4 : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, code => Nat.mod code 16 :: unpackNibbles4 n (Nat.div code 16)

def unpackBits5 : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, code => Nat.mod code 32 :: unpackBits5 n (Nat.div code 32)

def effSplitMaxFace (maxFace : Nat) (P : PeelState) : Nat :=
  if Nat.ble 4 maxFace && Nat.ble squanderTarget (faceSqSum P.finals + 2058) then 3
  else maxFace

def runPackedStaticWord (maxFace : Nat) (arch : ArchTree) (archDepth : Nat)
    (w : Nat) (state : List StaticDagFrame × StaticCertMap) :
    Option (List StaticDagFrame × StaticCertMap) :=
  let (st, tbl) := drainCommits state.1 state.2
  let tag := Nat.mod w 8
  let body := Nat.div w 8
  match st with
  | .todo P :: rest =>
    if Nat.beq tag 0 then
      let holeIdx := Nat.mod body 16
      let rot := Nat.div body 16
      if Nat.blt holeIdx (listLenAux P.holes 0) then
        some (pushTodos (staticPeelSuccsFast (effSplitMaxFace maxFace P) 15 P holeIdx rot) rest, tbl)
      else none
    else if Nat.beq tag 1 then
      let holeIdx := Nat.mod body 16
      let rot := Nat.mod (Nat.div body 16) 16
      let slot := Nat.div body 256
      if Nat.blt holeIdx (listLenAux P.holes 0) then
        some (pushTodos (staticPeelSuccsFast (effSplitMaxFace maxFace P) 15 P holeIdx rot) (.commit slot P :: rest), tbl)
      else none
    else if Nat.beq tag 2 then
      let sub := Nat.mod body 4
      let r := Nat.div body 4
      if Nat.beq sub 0 then
        if Nat.ble squanderTarget (faceSqSum P.finals) then some (rest, tbl) else none
      else if Nat.beq sub 1 then
        match P.holes with
        | [] => if Nat.blt P.nv 13 || Nat.blt 15 P.nv then some (rest, tbl) else none
        | _ => none
      else if Nat.beq sub 2 then
        if pruneSingleV maxFace P (Nat.mod r 16) then some (rest, tbl) else none
      else
        if prunePairV maxFace P (Nat.mod r 16) (Nat.mod (Nat.div r 16) 16) then some (rest, tbl) else none
    else if Nat.beq tag 3 then
      if pruneFarkas maxFace P 1 (unpackMaskDuals 0 16 body) then some (rest, tbl) else none
    else if Nat.beq tag 4 then
      if pruneFarkas maxFace P (Nat.mod body 64) (unpackSmallDuals 16 (Nat.div body 64)) then some (rest, tbl) else none
    else if Nat.beq tag 5 then
      if pruneFarkas maxFace P (Nat.mod body 4294967296) (unpackLargeDuals 16 (Nat.div body 4294967296)) then
        some (rest, tbl)
      else none
    else if Nat.beq tag 6 then
      let mir := Nat.beq (Nat.mod body 2) 1
      let slot := Nat.mod (Nat.div body 2) 1048576
      match tbl.get slot with
      | none => none
      | some target =>
        let r0 := Nat.div body 2097152
        let powPerm := Nat.pow 16 P.nv
        let perm := unpackNibbles4 P.nv (Nat.mod r0 powPerm)
        let r1 := Nat.div r0 powPerm
        let nh := listLenAux P.holes 0
        let powH := Nat.pow 16 nh
        let fmH := unpackNibbles4 nh (Nat.mod r1 powH)
        let r2 := Nat.div r1 powH
        let fmF := unpackBits5 (listLenAux P.finals 0) r2
        if checkPeelIso P target perm fmF fmH mir then some (rest, tbl) else none
    else
      let mir := Nat.beq (Nat.mod body 2) 1
      let archIdx := Nat.mod (Nat.div body 2) 4096
      let r0 := Nat.div body 8192
      let powPerm := Nat.pow 16 P.nv
      let perm := unpackNibbles4 P.nv (Nat.mod r0 powPerm)
      let r1 := Nat.div r0 powPerm
      let fmF := unpackBits5 (listLenAux P.finals 0) r1
      if checkArchLeaf arch archDepth P archIdx perm fmF mir then some (rest, tbl) else none
  | _ => none

def checkPackedStaticChunk (maxFace : Nat) (arch : ArchTree) (archDepth : Nat) :
    List Nat → List StaticDagFrame × StaticCertMap → Option (List StaticDagFrame × StaticCertMap)
  | [], state => some (drainCommits state.1 state.2)
  | w :: ws, state =>
    match runPackedStaticWord maxFace arch archDepth w state with
    | none => none
    | some state' => checkPackedStaticChunk maxFace arch archDepth ws state'

def checkPackedStaticStep (maxFace : Nat) (arch : ArchTree) (archDepth : Nat)
    (w : Nat) (P : PeelState) (rest : List StaticDagFrame) (tbl : StaticCertMap)
    (cont : List StaticDagFrame → StaticCertMap → Bool) : Bool :=
  let tag := Nat.mod w 8
  let body := Nat.div w 8
  if Nat.beq tag 0 then
    let holeIdx := Nat.mod body 16
    let rot := Nat.div body 16
    if Nat.blt holeIdx (listLenAux P.holes 0) then
      cont (pushTodos (staticPeelSuccsFast (effSplitMaxFace maxFace P) 15 P holeIdx rot) rest) tbl
    else false
  else if Nat.beq tag 1 then
    let holeIdx := Nat.mod body 16
    let rot := Nat.mod (Nat.div body 16) 16
    let slot := Nat.div body 256
    if Nat.blt holeIdx (listLenAux P.holes 0) then
      cont (pushTodos (staticPeelSuccsFast (effSplitMaxFace maxFace P) 15 P holeIdx rot) (.commit slot P :: rest)) tbl
    else false
  else if Nat.beq tag 2 then
    let sub := Nat.mod body 4
    let r := Nat.div body 4
    if Nat.beq sub 0 then
      if Nat.ble squanderTarget (faceSqSum P.finals) then cont rest tbl else false
    else if Nat.beq sub 1 then
      match P.holes with
      | [] => if Nat.blt P.nv 13 || Nat.blt 15 P.nv then cont rest tbl else false
      | _ => false
    else if Nat.beq sub 2 then
      if pruneSingleV maxFace P (Nat.mod r 16) then cont rest tbl else false
    else
      if prunePairV maxFace P (Nat.mod r 16) (Nat.mod (Nat.div r 16) 16) then cont rest tbl else false
  else if Nat.beq tag 3 then
    if pruneFarkas maxFace P 1 (unpackMaskDuals 0 16 body) then cont rest tbl else false
  else if Nat.beq tag 4 then
    if pruneFarkas maxFace P (Nat.mod body 64) (unpackSmallDuals 16 (Nat.div body 64)) then cont rest tbl else false
  else if Nat.beq tag 5 then
    if pruneFarkas maxFace P (Nat.mod body 4294967296) (unpackLargeDuals 16 (Nat.div body 4294967296)) then
      cont rest tbl
    else false
  else if Nat.beq tag 6 then
    let mir := Nat.beq (Nat.mod body 2) 1
    let slot := Nat.mod (Nat.div body 2) 1048576
    match tbl.get slot with
    | none => false
    | some target =>
      let r0 := Nat.div body 2097152
      let powPerm := Nat.pow 16 P.nv
      let perm := unpackNibbles4 P.nv (Nat.mod r0 powPerm)
      let r1 := Nat.div r0 powPerm
      let nh := listLenAux P.holes 0
      let powH := Nat.pow 16 nh
      let fmH := unpackNibbles4 nh (Nat.mod r1 powH)
      let r2 := Nat.div r1 powH
      let fmF := unpackBits5 (listLenAux P.finals 0) r2
      if checkPeelIso P target perm fmF fmH mir then cont rest tbl else false
  else
    let mir := Nat.beq (Nat.mod body 2) 1
    let archIdx := Nat.mod (Nat.div body 2) 4096
    let r0 := Nat.div body 8192
    let powPerm := Nat.pow 16 P.nv
    let perm := unpackNibbles4 P.nv (Nat.mod r0 powPerm)
    let r1 := Nat.div r0 powPerm
    let fmF := unpackBits5 (listLenAux P.finals 0) r1
    if checkArchLeaf arch archDepth P archIdx perm fmF mir then cont rest tbl else false

def checkPackedStaticLoop (maxFace : Nat) (arch : ArchTree) (archDepth : Nat) :
    List Nat → List StaticDagFrame → StaticCertMap → Bool
  | [], st, tbl =>
    match drainCommits st tbl with
    | ([], _) => true
    | _ => false
  | w :: ws, .todo P :: rest, tbl =>
    checkPackedStaticStep maxFace arch archDepth w P rest tbl
      (checkPackedStaticLoop maxFace arch archDepth ws)
  | w :: ws, .commit slot P :: rest, tbl =>
    let (st, tbl') := drainCommits rest (tbl.set slot P)
    match st with
    | .todo Q :: rest' =>
      checkPackedStaticStep maxFace arch archDepth w Q rest' tbl'
        (checkPackedStaticLoop maxFace arch archDepth ws)
    | _ => false
  | _ :: _, [], _ => false

def checkPackedStaticDag (maxFace : Nat) (arch : ArchTree) (archDepth : Nat)
    (seedEntries : List (Nat × PeelState)) (root : PeelState) (ps : List Nat) : Bool :=
  checkPackedStaticLoop maxFace arch archDepth ps [.todo root] (StaticCertMap.ofList seedEntries)

def listListEqNat : List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | a :: as, b :: bs => if listEqNat a b then listListEqNat as bs else false
  | _, _ => false

def eqTodoFrames : List StaticDagFrame → List StaticDagFrame → Bool
  | [], [] => true
  | .todo P₁ :: r₁, .todo P₂ :: r₂ =>
    Nat.beq P₁.nv P₂.nv &&
    listListEqNat P₁.finals P₂.finals &&
    listListEqNat P₁.holes P₂.holes &&
    eqTodoFrames r₁ r₂
  | _, _ => false

def checkStaticFrontier (maxFace : Nat) (arch : ArchTree) (archDepth : Nat)
    (root : PeelState) (prefixWords : List Nat) (frontier : List PeelState) : Bool :=
  match checkPackedStaticChunk maxFace arch archDepth prefixWords ([.todo root], .empty) with
  | some (st, _) => eqTodoFrames st (pushTodos frontier [])
  | none => false

end Kepler.Graphs.StaticCert
