/-
Pure-kernel Iso-DAG certificate checker for `Kepler.Graphs.tame_classification`.

Implements:
- `checkPartialIsoWitness`: fast O(sum |f|) explicit vertex-permutation + face-index +
  rotation-offset + mirror witness verifier for `PartialIso H₁ H₂`
- `CertMap`: O(log N) kernel-reducible binary-indexed table of certified graphs
- `IsoDagStep` & `DagFrame`: flat stack-machine with `.splitCache` / `.commit` / `.isoMerge`
  (guaranteeing acyclicity by construction: a graph enters `CertMap` only after all its
  children are certified)
- `checkIsoDagChunk`, `checkIsoDagChunk_append`, `checkIsoDagChunk_chain` for chunked
  and cross-module pure-kernel `by decide` Iso-DAG certificates.

All definitions are pure kernel-reducible Lean (zero `sorry`, zero `native_decide`).
-/
import Kepler.Graphs.KernCertChecker

namespace Kepler.Graphs.IsoDag
open Kepler.Graphs
open Kepler.Graphs.KernCert

/-! ### Partial-Graph Isomorphism Witness Verifier -/

/-- Check that every element of `xs` is strictly less than `bound`. -/
def allLt (bound : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => Nat.blt x bound && allLt bound xs

/-- Pure-core cyclic rotation (equal to Mathlib's `List.rotate`). -/
def rotateList {α : Type _} (xs : List α) (n : Nat) : List α :=
  if xs.isEmpty then []
  else
    let k := n % xs.length
    xs.drop k ++ xs.take k

/-- Check a parallel list of `(faceIdx, rotOffset)` witnesses against `fs₁` and `fs₂`. -/
def checkFaceMapAux (n₁ : Nat) (perm : List Nat) (mirror : Bool) (fs₂ : List Face) :
    List Face → List (Nat × Nat) → Bool
  | [], [] => true
  | f₁ :: rest₁, (j, rot) :: restMap =>
    match listGetOpt fs₂ j with
    | none => false
    | some f₂ =>
      if f₁.isFinal != f₂.isFinal then false
      else
        match mapFacePerm n₁ perm f₁.vertices with
        | none => false
        | some mapped =>
          let rotated := rotateList (if mirror then mapped.reverse else mapped) rot
          if listNatEq rotated f₂.vertices then
            checkFaceMapAux n₁ perm mirror fs₂ rest₁ restMap
          else false
  | _, _ => false

/-- Fast explicit witness checker for `PartialIso H₁ H₂`.
- `perm`: vertex bijection `[0 ..< H₁.countVertices] -> [0 ..< H₂.countVertices]`
- `faceMap`: parallel to `H₁.faces`, each `(j, rot)` maps `H₁.faces[i]` to `H₂.faces[j]`
  via rotation `rot` (after reversing if `mirror = true`). -/
def checkPartialIsoWitness (H₁ H₂ : Graph) (perm : List Nat)
    (faceMap : List (Nat × Nat)) (mirror : Bool) : Bool :=
  let n₁ := H₁.countVertices
  let n₂ := H₂.countVertices
  let m₁ := H₁.faces.length
  let m₂ := H₂.faces.length
  n₁ == n₂ &&
  perm.length == n₁ &&
  nodupNat perm &&
  allLt n₂ perm &&
  m₁ == m₂ &&
  faceMap.length == m₁ &&
  let faceIdxs := faceMap.map Prod.fst
  nodupNat faceIdxs &&
  allLt m₂ faceIdxs &&
  checkFaceMapAux n₁ perm mirror H₂.faces H₁.faces faceMap

/-! ### O(log N) Kernel-Reducible Certified Graph Table -/

/-- Binary-indexed persistent table of certified graphs (O(log N) kernel lookup & insert). -/
inductive CertMap where
  | empty
  | node (val : Option Graph) (left right : CertMap)
  deriving Repr

/-- Default depth fuel for `CertMap` (supports up to `2^24 - 1 = 16,777,215` slots). -/
def certMapFuel : Nat := 24

def CertMap.getAux : Nat → CertMap → Nat → Option Graph
  | 0, _, _ => none
  | _, .empty, _ => none
  | fuel + 1, .node v l r, k =>
    if k == 0 then v
    else
      let k' := (k - 1) / 2
      if k % 2 == 1 then l.getAux fuel k' else r.getAux fuel k'

def CertMap.setAux : Nat → CertMap → Nat → Graph → CertMap
  | 0, m, _, _ => m
  | fuel + 1, .empty, k, g =>
    if k == 0 then .node (some g) .empty .empty
    else
      let k' := (k - 1) / 2
      if k % 2 == 1 then .node none (CertMap.setAux fuel .empty k' g) .empty
      else .node none .empty (CertMap.setAux fuel .empty k' g)
  | fuel + 1, .node v l r, k, g =>
    if k == 0 then .node (some g) l r
    else
      let k' := (k - 1) / 2
      if k % 2 == 1 then .node v (l.setAux fuel k' g) r
      else .node v l (r.setAux fuel k' g)

def CertMap.get (m : CertMap) (k : Nat) : Option Graph :=
  m.getAux certMapFuel k

def CertMap.set (m : CertMap) (k : Nat) (g : Graph) : CertMap :=
  m.setAux certMapFuel k g

/-- Build a `CertMap` from a list of `(slot, graph)` pairs (for cross-module seeding). -/
def CertMap.ofList : List (Nat × Graph) → CertMap
  | [] => .empty
  | (k, g) :: rest => (CertMap.ofList rest).set k g

/-! ### Iso-DAG Stack Machine & Chunked Runner -/

inductive DagFrame where
  | todo (g : Graph)
  | commit (slot : Nat) (g : Graph)
  deriving Repr, BEq, DecidableEq

inductive IsoDagStep where
  | prunedB1
  | prunedB2Greedy
  | prunedB2 (D : Nat) (duals : List (Nat × Nat))
  | final (archIdx : Nat) (perm : List Nat) (mirror : Bool)
  | isoMerge (targetSlot : Nat) (perm : List Nat) (faceMap : List (Nat × Nat)) (mirror : Bool)
  | split
  | splitCache (slot : Nat)
  | commit
  deriving Repr, BEq, DecidableEq

/-- Chunked Iso-DAG certificate checker.
Processes `cs` starting from `(st, tbl)` and returns `some (st', tbl')` on success. -/
def checkIsoDagChunk (step : Nat → Graph → List Graph) (p : Nat)
    (arch : List (List (List Nat))) :
    List IsoDagStep → List DagFrame × CertMap → Option (List DagFrame × CertMap)
  | [], state => some state
  | .prunedB1 :: cs, (.todo g :: rest, tbl) =>
    if pruneB1 g then checkIsoDagChunk step p arch cs (rest, tbl) else none
  | .prunedB2Greedy :: cs, (.todo g :: rest, tbl) =>
    if b2FarkasCheck p g 1 (greedyB2Duals p g) then
      checkIsoDagChunk step p arch cs (rest, tbl)
    else none
  | .prunedB2 D duals :: cs, (.todo g :: rest, tbl) =>
    if b2FarkasCheck p g D duals then
      checkIsoDagChunk step p arch cs (rest, tbl)
    else none
  | .final idx perm mir :: cs, (.todo g :: rest, tbl) =>
    if !g.final then none
    else
      match listGetOpt arch idx with
      | none => none
      | some a =>
        if checkIsoWitness (g.faces.map Face.vertices) a perm mir then
          checkIsoDagChunk step p arch cs (rest, tbl)
        else none
  | .isoMerge targetSlot perm faceMap mir :: cs, (.todo g :: rest, tbl) =>
    match tbl.get targetSlot with
    | none => none
    | some target =>
      if checkPartialIsoWitness g target perm faceMap mir then
        checkIsoDagChunk step p arch cs (rest, tbl)
      else none
  | .split :: cs, (.todo g :: rest, tbl) =>
    if g.final then none
    else
      checkIsoDagChunk step p arch cs ((step p g).map DagFrame.todo ++ rest, tbl)
  | .splitCache slot :: cs, (.todo g :: rest, tbl) =>
    if g.final then none
    else
      checkIsoDagChunk step p arch cs
        ((step p g).map DagFrame.todo ++ (DagFrame.commit slot g :: rest), tbl)
  | .commit :: cs, (.commit slot g :: rest, tbl) =>
    checkIsoDagChunk step p arch cs (rest, tbl.set slot g)
  | _, _ => none

/-- Top-level single-shot Iso-DAG checker for a root graph `g` with optional pre-seeded `tbl`. -/
def checkIsoDag (step : Nat → Graph → List Graph) (p : Nat)
    (arch : List (List (List Nat))) (tbl : CertMap) (g : Graph)
    (cs : List IsoDagStep) : Bool :=
  match checkIsoDagChunk step p arch cs ([DagFrame.todo g], tbl) with
  | some ([], _) => true
  | _ => false

theorem checkIsoDagChunk_append (step : Nat → Graph → List Graph) (p : Nat)
    (arch : List (List (List Nat))) (c1 c2 : List IsoDagStep)
    (state : List DagFrame × CertMap) :
    checkIsoDagChunk step p arch (c1 ++ c2) state =
      (checkIsoDagChunk step p arch c1 state).bind (checkIsoDagChunk step p arch c2) := by
  induction c1 generalizing state with
  | nil => simp [checkIsoDagChunk]
  | cons c cs ih =>
    rcases state with ⟨st, tbl⟩
    cases st with
    | nil => cases c <;> simp [checkIsoDagChunk]
    | cons fr rest =>
      cases fr with
      | todo g =>
        cases c with
        | prunedB1 =>
          simp only [List.cons_append, checkIsoDagChunk]
          split
          · exact ih (rest, tbl)
          · rfl
        | prunedB2Greedy =>
          simp only [List.cons_append, checkIsoDagChunk]
          split
          · exact ih (rest, tbl)
          · rfl
        | prunedB2 D duals =>
          simp only [List.cons_append, checkIsoDagChunk]
          split
          · exact ih (rest, tbl)
          · rfl
        | final idx perm mir =>
          simp only [List.cons_append, checkIsoDagChunk]
          split
          · rfl
          · cases listGetOpt arch idx with
            | none => rfl
            | some a =>
              simp only []
              split
              · exact ih (rest, tbl)
              · rfl
        | isoMerge targetSlot perm faceMap mir =>
          simp only [List.cons_append, checkIsoDagChunk]
          cases tbl.get targetSlot with
          | none => rfl
          | some target =>
            simp only []
            split
            · exact ih (rest, tbl)
            · rfl
        | split =>
          simp only [List.cons_append, checkIsoDagChunk]
          split
          · rfl
          · exact ih ((step p g).map DagFrame.todo ++ rest, tbl)
        | splitCache slot =>
          simp only [List.cons_append, checkIsoDagChunk]
          split
          · rfl
          · exact ih ((step p g).map DagFrame.todo ++ (DagFrame.commit slot g :: rest), tbl)
        | commit =>
          simp only [List.cons_append, checkIsoDagChunk]
          rfl
      | commit slot g =>
        cases c with
        | commit =>
          simp only [List.cons_append, checkIsoDagChunk]
          exact ih (rest, tbl.set slot g)
        | prunedB1 | prunedB2Greedy | prunedB2 _ _ | final _ _ _
        | isoMerge _ _ _ _ | split | splitCache _ =>
          simp only [List.cons_append, checkIsoDagChunk]
          rfl

/-- O(1) name-level chaining of two Iso-DAG chunk certificates. -/
theorem checkIsoDagChunk_chain {step : Nat → Graph → List Graph} {p : Nat}
    {arch : List (List (List Nat))} {c1 c2 : List IsoDagStep}
    {s0 s1 s2 : List DagFrame × CertMap}
    (h1 : checkIsoDagChunk step p arch c1 s0 = some s1)
    (h2 : checkIsoDagChunk step p arch c2 s1 = some s2) :
    checkIsoDagChunk step p arch (c1 ++ c2) s0 = some s2 := by
  rw [checkIsoDagChunk_append, h1]
  exact h2

/-! ### Kernel Sanity Checks -/

theorem checkPartialIsoWitness_seed0_refl :
    checkPartialIsoWitness (Seed 0) (Seed 0) [0, 1, 2] [(0, 0), (1, 0)] false = true := by
  decide

theorem checkPartialIsoWitness_seed0_mirror :
    checkPartialIsoWitness (Seed 0) (Seed 0) [0, 2, 1] [(0, 2), (1, 1)] true = true := by
  decide

theorem checkIsoDag_kernel_sanity :
    checkIsoDag next_tame_v2b 0 [] .empty (Seed 0) [.split] = false := by
  decide

end Kepler.Graphs.IsoDag
