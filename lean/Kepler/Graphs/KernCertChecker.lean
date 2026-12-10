/-
Pure-kernel tree certificate checker for `Kepler.Graphs.tame_classification`.

Implements:
- Flat pre-order `CertStep` stream (`prunedB1`, `prunedB2Greedy`, `prunedB2`, `final`, `split`)
- `pruneB1` with B1++ global degree cap (`fsq >= 9115 -> 5`, `fsq >= 917 -> 6`, else `7`)
- `b2FarkasCheck` with exact integer Farkas dual verification, `maxDegGlobal`,
  Upgrade 3 (`deg == 6 && q == 0 && e == 0 => esc = 11114`), and Upgrade 4a (`fsq >= 10591 => noNewExc`)
- `greedyB2Duals` (0-byte `D = 1` greedy duals matching `probe_b2pp.cc` Shortcuts 1 & 3)
- `checkIsoWitness` (explicit O(|V|+|F|) bijection & mirror witness verifier)
- `next_tame_v2b` (`enumFast` + `countVertices` pre-filter + `faceSquanderLowerBound`)
- `runCertChunk` with `runCertChunk_append` for chunked pure-kernel `by decide` certificates.

All definitions are pure kernel-reducible Lean (zero `sorry`, zero `native_decide`).
-/
import Kepler.Graphs.TameEnum

namespace Kepler.Graphs.KernCert
open Kepler.Graphs

/-! ### Flat Pre-Order Certificate Stream -/

inductive CertStep where
  | prunedB1
  | prunedB2Greedy
  | prunedB2 (D : Nat) (duals : List (Nat × Nat))
  | final (archIdx : Nat) (perm : List Nat) (mirror : Bool)
  | split
  deriving Repr, BEq, DecidableEq

/-! ### Single-Pass Vertex Face Statistics & Face Squander -/

/-- Compute `(deg, allFinal, tri, quad, except)` for a vertex's face list in one pass. -/
def faceStatsAux : List Face → Nat → Bool → Nat → Nat → Nat → Nat × Bool × Nat × Nat × Nat
  | [], deg, fin, t, q, e => (deg, fin, t, q, e)
  | f :: rest, deg, fin, t, q, e =>
    if f.isFinal then
      let len := f.vertices.length
      if len == 3 then faceStatsAux rest (deg + 1) fin (t + 1) q e
      else if len == 4 then faceStatsAux rest (deg + 1) fin t (q + 1) e
      else if Nat.ble 5 len then faceStatsAux rest (deg + 1) fin t q (e + 1)
      else faceStatsAux rest (deg + 1) fin t q e
    else
      faceStatsAux rest (deg + 1) false t q e

def faceStats (fs : List Face) : Nat × Bool × Nat × Nat × Nat :=
  faceStatsAux fs 0 true 0 0 0

/-- Accumulating single-pass `faceSquanderLowerBound`. -/
def faceSquanderFast : List Face → Nat → Nat
  | [], acc => acc
  | f :: fs, acc =>
    let acc' := if f.isFinal then acc + squanderFace f.vertices.length else acc
    faceSquanderFast fs acc'

/-- Global vertex degree cap implied by `faceSquanderLowerBound g` on any tame completion. -/
def maxDegOfFsq (fsq : Nat) : Nat :=
  if Nat.ble 9115 fsq then 5
  else if Nat.ble 917 fsq then 6
  else 7

/-! ### Fast Local Pruning (B1 / B1++) -/

def pruneB1Verts (maxDegGlobal : Nat) : List (List Face) → Bool
  | [] => false
  | fs :: rest =>
    let (deg, finV, t, q, e) := faceStats fs
    let lim := min (if e == 0 then 7 else 6) maxDegGlobal
    if Nat.blt lim deg then true
    else if (e != 0) && (deg == 6) && ((q != 0) || Nat.ble 2 e) then true
    else if finV && (Nat.blt deg 3 ||
        (e == 0 && Nat.ble squanderTarget (squanderVertex t q)) ||
        (e != 0 && deg == 6 && !(t == 5 && q == 0 && e == 1))) then true
    else pruneB1Verts maxDegGlobal rest

def pruneB1 (g : Graph) : Bool :=
  if Nat.blt 15 g.countVertices then true
  else
    let fsq := faceSquanderFast g.faces 0
    if Nat.ble squanderTarget fsq then true
    else pruneB1Verts (maxDegOfFsq fsq) g.faceListAt

/-! ### Exact Integer Farkas Dual Checker (B2 / B2++) -/

/-- Closed-form minimum of `squanderVertex t' 0` over `t ≤ t'`, `max 3 d ≤ t'`. -/
def minBTri (t d : Nat) : Nat :=
  if Nat.ble t 5 && Nat.ble d 5 then 395
  else if Nat.ble t 6 && Nat.ble d 6 then 6854
  else if Nat.ble t 7 && Nat.ble d 7 then 14493
  else squanderTarget

/-- Closed-form minimum of `squanderVertex t' q'` over `t ≤ t'`, `q ≤ q'`, `max 3 d ≤ t' + q'`. -/
def minBGen (t q d : Nat) : Nat :=
  if q == 0 then minBTri t d
  else if q == 1 then
    if Nat.ble t 3 && Nat.ble d 4 then 3106
    else if Nat.ble t 4 && Nat.ble d 5 then 3655
    else if Nat.ble t 5 && Nat.ble d 6 then 11354
    else squanderTarget
  else if q == 2 then
    if Nat.ble t 2 && Nat.ble d 4 then 4116
    else if Nat.ble t 3 && Nat.ble d 5 then 8165
    else squanderTarget
  else if q == 3 then
    if Nat.ble t 1 && Nat.ble d 4 then 6176
    else if Nat.ble t 2 && Nat.ble d 5 then 12846
    else squanderTarget
  else if q == 4 then
    if t == 0 && Nat.ble d 4 then 9696
    else squanderTarget
  else squanderTarget

/-- Mode: `0` = no row, `1` = all incident faces,
`2` = triangles or non-final faces (`admissible₃`). -/
def b2RowInfo (maxDeg : Nat) (noNewExc : Bool) (deg : Nat) (finV : Bool) (t q e : Nat) :
    Nat × Nat :=
  if finV then
    if e == 0 then (1, squanderVertex t q)
    else if deg == 6 && t == 5 && q == 0 && e == 1 then (2, excessTCount)
    else (0, 0)
  else
    if e == 0 then
      let mn := if Nat.blt maxDeg deg then squanderTarget else minBGen t q deg
      let canEscape :=
        !noNewExc && Nat.ble deg maxDeg && (Nat.ble deg 5 || (deg == 6 && q == 0))
      let rhs :=
        if canEscape then
          let esc := if deg == 6 && q == 0 then excessTCount + 4819 else 2058 * q + 4819
          min mn esc
        else mn
      (1, rhs)
    else
      if deg == 6 && q == 0 && e == 1 then (2, excessTCount)
      else (0, 0)

def containsNat (v : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => if x == v then true else containsNat v xs

/-- Indicator for whether a face belongs to mode-2 rows (triangle or non-final). -/
def isTriOrNf (f : Face) : Bool :=
  !f.isFinal || f.vertices.length == 3

def buildActiveDuals (maxDeg : Nat) (noNewExc : Bool) (g : Graph) :
    List (Nat × Nat) → List (Nat × Nat × Bool) → Nat → Option (List (Nat × Nat × Bool) × Nat)
  | [], acc, lhs => some (acc, lhs)
  | (v, y) :: rest, acc, lhs =>
    if Nat.ble g.countVertices v then none
    else
      let (deg, finV, t, q, e) := faceStats (g.faceListAt.getD v [])
      let (mode, rhs) := b2RowInfo maxDeg noNewExc deg finV t q e
      if mode == 1 then
        buildActiveDuals maxDeg noNewExc g rest ((v, y, false) :: acc) (lhs + y * rhs)
      else if mode == 2 then
        buildActiveDuals maxDeg noNewExc g rest ((v, y, true) :: acc) (lhs + y * rhs)
      else
        buildActiveDuals maxDeg noNewExc g rest acc lhs

def faceDualSum (vs : List Nat) (triOrNf : Bool) : List (Nat × Nat × Bool) → Nat → Nat
  | [], acc => acc
  | (v, y, isTriOnly) :: rest, acc =>
    let add := if (!isTriOnly || triOrNf) && containsNat v vs then y else 0
    faceDualSum vs triOrNf rest (acc + add)

def checkFacesDual (D : Nat) (active : List (Nat × Nat × Bool)) : List Face → Nat → Option Nat
  | [], lhs => some lhs
  | f :: fs, lhs =>
    let len := f.vertices.length
    let triOrNf := !f.isFinal || len == 3
    let cf := faceDualSum f.vertices triOrNf active 0
    if Nat.blt D cf then none
    else
      let lhs' := if f.isFinal then lhs + (D - cf) * squanderFace len else lhs
      checkFacesDual D active fs lhs'

def b2FarkasCheck (p : Nat) (g : Graph) (D : Nat) (duals : List (Nat × Nat)) : Bool :=
  if D == 0 then false
  else
    let fsq := faceSquanderFast g.faces 0
    let maxDeg := maxDegOfFsq fsq
    let noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    match buildActiveDuals maxDeg noNewExc g duals [] 0 with
    | none => false
    | some (active, lhs0) =>
      match checkFacesDual D active g.faces lhs0 with
      | none => false
      | some lhs => Nat.ble (squanderTarget * D) lhs

/-! ### Zero-Payload Greedy D=1 Dual Generator (`prunedB2Greedy`) -/

def insertCandDesc (c : Nat × Nat × Bool × List Face) :
    List (Nat × Nat × Bool × List Face) → List (Nat × Nat × Bool × List Face)
  | [] => [c]
  | x :: xs =>
    if Nat.blt x.2.1 c.2.1 then c :: x :: xs
    else x :: insertCandDesc c xs

def collectGreedyCands (maxDeg : Nat) (noNewExc : Bool) (v : Nat) :
    List (List Face) → List (Nat × Nat × Bool × List Face) → List (Nat × Nat × Bool × List Face)
  | [], acc => acc
  | fs :: rest, acc =>
    let (deg, finV, t, q, e) := faceStats fs
    let (mode, rhs) := b2RowInfo maxDeg noNewExc deg finV t q e
    let acc' :=
      if mode == 1 then
        let eff := rhs - 2058 * q
        if Nat.blt 0 eff then insertCandDesc (v, eff, false, fs) acc else acc
      else if mode == 2 then
        if Nat.blt 0 rhs then
          let rowFs := fs.filter isTriOrNf
          insertCandDesc (v, rhs, true, rowFs) acc
        else acc
      else acc
    collectGreedyCands maxDeg noNewExc (v + 1) rest acc'

def faceMemBEq (f : Face) : List Face → Bool
  | [] => false
  | x :: xs => if x == f then true else faceMemBEq f xs

def facesDisjoint (used : List Face) : List Face → Bool
  | [] => true
  | f :: fs => if faceMemBEq f used then false else facesDisjoint used fs

def pickGreedyDuals (used : List Face) :
    List (Nat × Nat × Bool × List Face) → List (Nat × Nat)
  | [] => []
  | (v, _, _, rowFs) :: rest =>
    if facesDisjoint used rowFs then
      (v, 1) :: pickGreedyDuals (rowFs ++ used) rest
    else
      pickGreedyDuals used rest

/-- Compute a fast face-disjoint `D = 1` dual list (matching `probe_b2pp.cc` Shortcuts 1 & 3).
Untrusted heuristic: soundness comes 100% from `b2FarkasCheck`. -/
def greedyB2Duals (p : Nat) (g : Graph) : List (Nat × Nat) :=
  let fsq := faceSquanderFast g.faces 0
  let maxDeg := maxDegOfFsq fsq
  let noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
  let cands := collectGreedyCands maxDeg noNewExc 0 g.faceListAt []
  pickGreedyDuals [] cands

/-! ### Explicit O(|V|+|F|) Isomorphism Witness Checker -/

def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !containsNat x xs && nodupNat xs

def listNatEq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => x == y && listNatEq xs ys
  | _, _ => false

def containsFace (f : List Nat) : List (List Nat) → Bool
  | [] => false
  | x :: xs => if listNatEq x f then true else containsFace f xs

def allContainedIn (target : List (List Nat)) : List (List Nat) → Bool
  | [] => true
  | f :: fs => containsFace f target && allContainedIn target fs

def mapFacePerm (n : Nat) (perm : List Nat) : List Nat → Option (List Nat)
  | [] => some []
  | v :: vs =>
    if Nat.ble n v then none
    else
      match mapFacePerm n perm vs with
      | none => none
      | some ws => some (perm.getD v 0 :: ws)

def mapFgraphPerm (n : Nat) (perm : List Nat) : List (List Nat) → Option (List (List Nat))
  | [] => some []
  | F :: Fs =>
    if F.isEmpty then none
    else
      match mapFacePerm n perm F with
      | none => none
      | some F' =>
        match mapFgraphPerm n perm Fs with
        | none => none
        | some Fs' => some (rotate_min F' :: Fs')

def checkIsoWitness (fg arch : List (List Nat)) (perm : List Nat) (mirror : Bool) : Bool :=
  let n := perm.length
  nodupNat perm &&
  fg.length == arch.length &&
  arch.all (fun F => !F.isEmpty) &&
  match mapFgraphPerm n perm fg with
  | none => false
  | some mapped =>
    let target := (if mirror then arch.map List.reverse else arch).map rotate_min
    allContainedIn target mapped && allContainedIn mapped target

/-! ### Generic Flat Stack-Machine Checker & Chunked Runner -/

def listGetOpt {α : Type _} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGetOpt xs n

def runCert (step : Nat → Graph → List Graph) (p : Nat) (arch : List (List (List Nat))) :
    List CertStep → List Graph → Bool
  | [], [] => true
  | .prunedB1 :: cs, g :: gs =>
    if pruneB1 g then runCert step p arch cs gs else false
  | .prunedB2Greedy :: cs, g :: gs =>
    if b2FarkasCheck p g 1 (greedyB2Duals p g) then runCert step p arch cs gs else false
  | .prunedB2 D duals :: cs, g :: gs =>
    if b2FarkasCheck p g D duals then runCert step p arch cs gs else false
  | .final idx perm mir :: cs, g :: gs =>
    if !g.final then false
    else
      match listGetOpt arch idx with
      | none => false
      | some a =>
        if checkIsoWitness (g.faces.map Face.vertices) a perm mir then
          runCert step p arch cs gs
        else false
  | .split :: cs, g :: gs =>
    if g.final then false else runCert step p arch cs (step p g ++ gs)
  | _, _ => false

def runCertChunk (step : Nat → Graph → List Graph) (p : Nat) (arch : List (List (List Nat))) :
    List CertStep → List Graph → Option (List Graph)
  | [], gs => some gs
  | .prunedB1 :: cs, g :: gs =>
    if pruneB1 g then runCertChunk step p arch cs gs else none
  | .prunedB2Greedy :: cs, g :: gs =>
    if b2FarkasCheck p g 1 (greedyB2Duals p g) then runCertChunk step p arch cs gs else none
  | .prunedB2 D duals :: cs, g :: gs =>
    if b2FarkasCheck p g D duals then runCertChunk step p arch cs gs else none
  | .final idx perm mir :: cs, g :: gs =>
    if !g.final then none
    else
      match listGetOpt arch idx with
      | none => none
      | some a =>
        if checkIsoWitness (g.faces.map Face.vertices) a perm mir then
          runCertChunk step p arch cs gs
        else none
  | .split :: cs, g :: gs =>
    if g.final then none else runCertChunk step p arch cs (step p g ++ gs)
  | _, _ => none

theorem runCertChunk_append (step : Nat → Graph → List Graph) (p : Nat)
    (arch : List (List (List Nat))) (c1 c2 : List CertStep) (gs : List Graph) :
    runCertChunk step p arch (c1 ++ c2) gs =
      (runCertChunk step p arch c1 gs).bind (runCertChunk step p arch c2) := by
  induction c1 generalizing gs with
  | nil => simp [runCertChunk]
  | cons c cs ih =>
    cases gs with
    | nil => cases c <;> simp [runCertChunk]
    | cons g gs =>
      cases c with
      | prunedB1 =>
        simp only [List.cons_append, runCertChunk]
        split
        · exact ih gs
        · rfl
      | prunedB2Greedy =>
        simp only [List.cons_append, runCertChunk]
        split
        · exact ih gs
        · rfl
      | prunedB2 D duals =>
        simp only [List.cons_append, runCertChunk]
        split
        · exact ih gs
        · rfl
      | final idx perm mir =>
        simp only [List.cons_append, runCertChunk]
        split
        · rfl
        · cases listGetOpt arch idx with
          | none => rfl
          | some a =>
            simp only []
            split
            · exact ih gs
            · rfl
      | split =>
        simp only [List.cons_append, runCertChunk]
        split
        · rfl
        · exact ih (step p g ++ gs)

/-- O(1) name-level chaining of two chunk certificates (avoids unfolding intermediate stack literals). -/
theorem runCertChunk_chain {step : Nat → Graph → List Graph} {p : Nat}
    {arch : List (List (List Nat))} {c1 c2 : List CertStep} {gs0 gs1 gs2 : List Graph}
    (h1 : runCertChunk step p arch c1 gs0 = some gs1)
    (h2 : runCertChunk step p arch c2 gs1 = some gs2) :
    runCertChunk step p arch (c1 ++ c2) gs0 = some gs2 := by
  rw [runCertChunk_append, h1]
  exact h2

theorem runCert_of_runCertChunk (step : Nat → Graph → List Graph) (p : Nat)
    (arch : List (List (List Nat))) (cs : List CertStep) (gs : List Graph)
    (h : runCertChunk step p arch cs gs = some []) :
    runCert step p arch cs gs = true := by
  induction cs generalizing gs with
  | nil =>
    cases gs with
    | nil => rfl
    | cons _ _ => simp [runCertChunk] at h
  | cons c cs ih =>
    cases gs with
    | nil => cases c <;> simp [runCertChunk] at h
    | cons g gs =>
      cases c with
      | prunedB1 =>
        simp only [runCertChunk] at h; simp only [runCert]
        cases hb : pruneB1 g <;> simp [hb] at h ⊢
        exact ih gs h
      | prunedB2Greedy =>
        simp only [runCertChunk] at h; simp only [runCert]
        cases hb : b2FarkasCheck p g 1 (greedyB2Duals p g) <;> simp [hb] at h ⊢
        exact ih gs h
      | prunedB2 D duals =>
        simp only [runCertChunk] at h; simp only [runCert]
        cases hb : b2FarkasCheck p g D duals <;> simp [hb] at h ⊢
        exact ih gs h
      | final idx perm mir =>
        simp only [runCertChunk] at h; simp only [runCert]
        cases hxf : g.final <;> simp [hxf] at h ⊢
        cases hget : listGetOpt arch idx with
        | none => rw [hget] at h; simp at h
        | some a =>
          rw [hget] at h
          simp only [] at h ⊢
          cases hi : checkIsoWitness (g.faces.map Face.vertices) a perm mir <;> simp [hi] at h ⊢
          exact ih gs h
      | split =>
        simp only [runCertChunk] at h; simp only [runCert]
        cases hxf : g.final <;> simp [hxf] at h ⊢
        exact ih (step p g ++ gs) h

/-! ### Fast Step Function `next_tame_v2b` (Superset of `next_tame`) -/

def countAdjDupsAux : Nat → List Nat → Nat
  | _, [] => 0
  | prev, x :: xs => (if prev == x then 1 else 0) + countAdjDupsAux x xs

def countAdjDups : List Nat → Nat
  | [] => 0
  | x :: xs => countAdjDupsAux x xs

def enumFastTri (outer : Nat) : List (List Nat × Nat) :=
  match outer with
  | 3 => [([0, 0, 2], 1), ([0, 1, 2], 0)]
  | 4 => [([0, 0, 3], 1), ([0, 1, 3], 0), ([0, 2, 3], 0)]
  | 5 => [([0, 0, 4], 1), ([0, 1, 4], 0), ([0, 2, 4], 0), ([0, 3, 4], 0)]
  | 6 => [([0, 0, 5], 1), ([0, 1, 5], 0), ([0, 2, 5], 0), ([0, 3, 5], 0), ([0, 4, 5], 0)]
  | 7 => [([0, 0, 6], 1), ([0, 1, 6], 0), ([0, 2, 6], 0), ([0, 3, 6], 0), ([0, 4, 6], 0), ([0, 5, 6], 0)]
  | 8 => [([0, 0, 7], 1), ([0, 1, 7], 0), ([0, 2, 7], 0), ([0, 3, 7], 0), ([0, 4, 7], 0), ([0, 5, 7], 0), ([0, 6, 7], 0)]
  | 9 => [([0, 0, 8], 1), ([0, 1, 8], 0), ([0, 2, 8], 0), ([0, 3, 8], 0), ([0, 4, 8], 0), ([0, 5, 8], 0), ([0, 6, 8], 0), ([0, 7, 8], 0)]
  | 10 => [([0, 0, 9], 1), ([0, 1, 9], 0), ([0, 2, 9], 0), ([0, 3, 9], 0), ([0, 4, 9], 0), ([0, 5, 9], 0), ([0, 6, 9], 0), ([0, 7, 9], 0), ([0, 8, 9], 0)]
  | 11 => [([0, 0, 10], 1), ([0, 1, 10], 0), ([0, 2, 10], 0), ([0, 3, 10], 0), ([0, 4, 10], 0), ([0, 5, 10], 0), ([0, 6, 10], 0), ([0, 7, 10], 0), ([0, 8, 10], 0), ([0, 9, 10], 0)]
  | 12 => [([0, 0, 11], 1), ([0, 1, 11], 0), ([0, 2, 11], 0), ([0, 3, 11], 0), ([0, 4, 11], 0), ([0, 5, 11], 0), ([0, 6, 11], 0), ([0, 7, 11], 0), ([0, 8, 11], 0), ([0, 9, 11], 0), ([0, 10, 11], 0)]
  | 13 => [([0, 0, 12], 1), ([0, 1, 12], 0), ([0, 2, 12], 0), ([0, 3, 12], 0), ([0, 4, 12], 0), ([0, 5, 12], 0), ([0, 6, 12], 0), ([0, 7, 12], 0), ([0, 8, 12], 0), ([0, 9, 12], 0), ([0, 10, 12], 0), ([0, 11, 12], 0)]
  | 14 => [([0, 0, 13], 1), ([0, 1, 13], 0), ([0, 2, 13], 0), ([0, 3, 13], 0), ([0, 4, 13], 0), ([0, 5, 13], 0), ([0, 6, 13], 0), ([0, 7, 13], 0), ([0, 8, 13], 0), ([0, 9, 13], 0), ([0, 10, 13], 0), ([0, 11, 13], 0), ([0, 12, 13], 0)]
  | 15 => [([0, 0, 14], 1), ([0, 1, 14], 0), ([0, 2, 14], 0), ([0, 3, 14], 0), ([0, 4, 14], 0), ([0, 5, 14], 0), ([0, 6, 14], 0), ([0, 7, 14], 0), ([0, 8, 14], 0), ([0, 9, 14], 0), ([0, 10, 14], 0), ([0, 11, 14], 0), ([0, 12, 14], 0), ([0, 13, 14], 0)]
  | _ => (enumerator 3 outer).map (fun is => (is, countAdjDups is))

def enumFastQuad (outer : Nat) : List (List Nat × Nat) :=
  match outer with
  | 3 => [([0, 0, 0, 2], 2), ([0, 0, 1, 2], 1), ([0, 1, 1, 2], 1)]
  | 4 => [([0, 0, 0, 3], 2), ([0, 0, 1, 3], 1), ([0, 0, 2, 3], 1), ([0, 1, 1, 3], 1), ([0, 1, 2, 3], 0), ([0, 2, 2, 3], 1)]
  | 5 => [([0, 0, 0, 4], 2), ([0, 0, 1, 4], 1), ([0, 0, 2, 4], 1), ([0, 0, 3, 4], 1), ([0, 1, 1, 4], 1), ([0, 1, 2, 4], 0), ([0, 1, 3, 4], 0), ([0, 2, 2, 4], 1), ([0, 2, 3, 4], 0), ([0, 3, 3, 4], 1)]
  | 6 => [([0, 0, 0, 5], 2), ([0, 0, 1, 5], 1), ([0, 0, 2, 5], 1), ([0, 0, 3, 5], 1), ([0, 0, 4, 5], 1), ([0, 1, 1, 5], 1), ([0, 1, 2, 5], 0), ([0, 1, 3, 5], 0), ([0, 1, 4, 5], 0), ([0, 2, 2, 5], 1), ([0, 2, 3, 5], 0), ([0, 2, 4, 5], 0), ([0, 3, 3, 5], 1), ([0, 3, 4, 5], 0), ([0, 4, 4, 5], 1)]
  | 7 => [([0, 0, 0, 6], 2), ([0, 0, 1, 6], 1), ([0, 0, 2, 6], 1), ([0, 0, 3, 6], 1), ([0, 0, 4, 6], 1), ([0, 0, 5, 6], 1), ([0, 1, 1, 6], 1), ([0, 1, 2, 6], 0), ([0, 1, 3, 6], 0), ([0, 1, 4, 6], 0), ([0, 1, 5, 6], 0), ([0, 2, 2, 6], 1), ([0, 2, 3, 6], 0), ([0, 2, 4, 6], 0), ([0, 2, 5, 6], 0), ([0, 3, 3, 6], 1), ([0, 3, 4, 6], 0), ([0, 3, 5, 6], 0), ([0, 4, 4, 6], 1), ([0, 4, 5, 6], 0), ([0, 5, 5, 6], 1)]
  | 8 => [([0, 0, 0, 7], 2), ([0, 0, 1, 7], 1), ([0, 0, 2, 7], 1), ([0, 0, 3, 7], 1), ([0, 0, 4, 7], 1), ([0, 0, 5, 7], 1), ([0, 0, 6, 7], 1), ([0, 1, 1, 7], 1), ([0, 1, 2, 7], 0), ([0, 1, 3, 7], 0), ([0, 1, 4, 7], 0), ([0, 1, 5, 7], 0), ([0, 1, 6, 7], 0), ([0, 2, 2, 7], 1), ([0, 2, 3, 7], 0), ([0, 2, 4, 7], 0), ([0, 2, 5, 7], 0), ([0, 2, 6, 7], 0), ([0, 3, 3, 7], 1), ([0, 3, 4, 7], 0), ([0, 3, 5, 7], 0), ([0, 3, 6, 7], 0), ([0, 4, 4, 7], 1), ([0, 4, 5, 7], 0), ([0, 4, 6, 7], 0), ([0, 5, 5, 7], 1), ([0, 5, 6, 7], 0), ([0, 6, 6, 7], 1)]
  | 9 => [([0, 0, 0, 8], 2), ([0, 0, 1, 8], 1), ([0, 0, 2, 8], 1), ([0, 0, 3, 8], 1), ([0, 0, 4, 8], 1), ([0, 0, 5, 8], 1), ([0, 0, 6, 8], 1), ([0, 0, 7, 8], 1), ([0, 1, 1, 8], 1), ([0, 1, 2, 8], 0), ([0, 1, 3, 8], 0), ([0, 1, 4, 8], 0), ([0, 1, 5, 8], 0), ([0, 1, 6, 8], 0), ([0, 1, 7, 8], 0), ([0, 2, 2, 8], 1), ([0, 2, 3, 8], 0), ([0, 2, 4, 8], 0), ([0, 2, 5, 8], 0), ([0, 2, 6, 8], 0), ([0, 2, 7, 8], 0), ([0, 3, 3, 8], 1), ([0, 3, 4, 8], 0), ([0, 3, 5, 8], 0), ([0, 3, 6, 8], 0), ([0, 3, 7, 8], 0), ([0, 4, 4, 8], 1), ([0, 4, 5, 8], 0), ([0, 4, 6, 8], 0), ([0, 4, 7, 8], 0), ([0, 5, 5, 8], 1), ([0, 5, 6, 8], 0), ([0, 5, 7, 8], 0), ([0, 6, 6, 8], 1), ([0, 6, 7, 8], 0), ([0, 7, 7, 8], 1)]
  | 10 => [([0, 0, 0, 9], 2), ([0, 0, 1, 9], 1), ([0, 0, 2, 9], 1), ([0, 0, 3, 9], 1), ([0, 0, 4, 9], 1), ([0, 0, 5, 9], 1), ([0, 0, 6, 9], 1), ([0, 0, 7, 9], 1), ([0, 0, 8, 9], 1), ([0, 1, 1, 9], 1), ([0, 1, 2, 9], 0), ([0, 1, 3, 9], 0), ([0, 1, 4, 9], 0), ([0, 1, 5, 9], 0), ([0, 1, 6, 9], 0), ([0, 1, 7, 9], 0), ([0, 1, 8, 9], 0), ([0, 2, 2, 9], 1), ([0, 2, 3, 9], 0), ([0, 2, 4, 9], 0), ([0, 2, 5, 9], 0), ([0, 2, 6, 9], 0), ([0, 2, 7, 9], 0), ([0, 2, 8, 9], 0), ([0, 3, 3, 9], 1), ([0, 3, 4, 9], 0), ([0, 3, 5, 9], 0), ([0, 3, 6, 9], 0), ([0, 3, 7, 9], 0), ([0, 3, 8, 9], 0), ([0, 4, 4, 9], 1), ([0, 4, 5, 9], 0), ([0, 4, 6, 9], 0), ([0, 4, 7, 9], 0), ([0, 4, 8, 9], 0), ([0, 5, 5, 9], 1), ([0, 5, 6, 9], 0), ([0, 5, 7, 9], 0), ([0, 5, 8, 9], 0), ([0, 6, 6, 9], 1), ([0, 6, 7, 9], 0), ([0, 6, 8, 9], 0), ([0, 7, 7, 9], 1), ([0, 7, 8, 9], 0), ([0, 8, 8, 9], 1)]
  | _ => (enumerator 4 outer).map (fun is => (is, countAdjDups is))

def enumFast (inner outer : Nat) : List (List Nat × Nat) :=
  if inner == 3 then enumFastTri outer
  else if inner == 4 then enumFastQuad outer
  else (enumerator inner outer).map (fun is => (is, countAdjDups is))

def tame11bFastAux : List (List Face) → Bool
  | [] => true
  | fs :: rest =>
    let (deg, _, _, _, e) := faceStats fs
    let lim := if e == 0 then 7 else 6
    if Nat.blt lim deg then false else tame11bFastAux rest

def notameFast (g : Graph) : Bool :=
  Nat.blt 15 g.countVertices || !tame11bFastAux g.faceListAt

def tame11a12oFastAux : List (List Face) → Bool
  | [] => true
  | fs :: rest =>
    let (deg, _, t, q, e) := faceStats fs
    if Nat.blt deg 3 then false
    else if e != 0 && deg == 6 && !(t == 5 && q == 0 && e == 1) then false
    else tame11a12oFastAux rest

def isTameFastV2b (g : Graph) : Bool :=
  Nat.ble 13 g.countVertices && Nat.ble g.countVertices 15 &&
  tame11a12oFastAux g.faceListAt

def generatePolygonTameFastGo (v : Vertex) (f : Face) (g : Graph) (maxAdd : Nat) :
    List (List Nat × Nat) → List Graph
  | [] => []
  | (is, add) :: rest =>
    if Nat.blt maxAdd add then generatePolygonTameFastGo v f g maxAdd rest
    else if containsDuplicateEdge g f v is then generatePolygonTameFastGo v f g maxAdd rest
    else
      let g' := subdivFace g f (indexToVertexList f v is)
      if notameFast g' then generatePolygonTameFastGo v f g maxAdd rest
      else g' :: generatePolygonTameFastGo v f g maxAdd rest

def generatePolygonTameFast (n : Nat) (v : Vertex) (f : Face) (g : Graph) : List Graph :=
  if Nat.blt 15 g.countVertices then []
  else generatePolygonTameFastGo v f g (15 - g.countVertices) (enumFast n f.vertices.length)

def polysizesFastV2b (p : Nat) (g : Graph) : List Nat :=
  let lb := faceSquanderFast g.faces 0
  (List.range' 3 (maxGon p - 2)).filter (fun n => Nat.blt (lb + squanderFace n) squanderTarget)

def next_tame_v2b (p : Nat) (g : Graph) : List Graph :=
  let fs := nonFinals g
  if fs.isEmpty then []
  else
    let f := minimalFace fs
    let v := minimalVertex g f
    let raw := (polysizesFastV2b p g).flatMap (fun i => generatePolygonTameFast i v f g)
    raw.filter (fun g' => !g'.final || isTameFastV2b g')

def checkTreeV1 (p : Nat) (arch : List (List (List Nat))) (g : Graph) (cs : List CertStep) : Bool :=
  runCert next_tame p arch cs [g]

def checkTreeV2b (p : Nat) (arch : List (List (List Nat))) (g : Graph) (cs : List CertStep) : Bool :=
  runCert next_tame_v2b p arch cs [g]

/-! ### Kernel Sanity Checks -/

theorem enumFastTri_eq (outer : Nat) :
    enumFastTri outer = (enumerator 3 outer).map (fun is => (is, countAdjDups is)) := by
  unfold enumFastTri
  split <;> rfl

theorem enumFastQuad_eq (outer : Nat) :
    enumFastQuad outer = (enumerator 4 outer).map (fun is => (is, countAdjDups is)) := by
  unfold enumFastQuad
  split <;> rfl

theorem enumFast_eq (inner outer : Nat) :
    enumFast inner outer = (enumerator inner outer).map (fun is => (is, countAdjDups is)) := by
  unfold enumFast
  by_cases h3 : inner = 3
  · subst h3; simp [enumFastTri_eq]
  · by_cases h4 : inner = 4
    · subst h4; simp [enumFastQuad_eq]
    · have hb3 : (inner == 3) = false := beq_eq_false_iff_ne.mpr h3
      have hb4 : (inner == 4) = false := beq_eq_false_iff_ne.mpr h4
      simp [hb3, hb4]

theorem runCert_kernel_sanity :
    checkTreeV2b 0 [] (Seed 0) [.split] = false := by decide

end Kepler.Graphs.KernCert
