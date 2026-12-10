/-
Compact bit-packed certificate stream and compact boundary-stack encoding for
`Kepler.Graphs.KernCertChecker`.

Design:
- `PackedGraph := Nat × List Nat × List Nat` (`heightsW, faceWs, atWs`):
  - `heightsW : Nat`: 0-terminated 4-bit nibbles `(h_v + 1)` (fits in one 60-bit fixnum)
  - `faceWs : List Nat`: one fixnum `Nat` per face (bit 0 = `isFinal`, bits 1.. = 0-terminated
    4-bit vertex nibbles `(v + 1)`)
  - `atWs : List Nat`: one fixnum `Nat` per vertex (0-terminated 6-bit face indices `(idx + 1)`
    into `g.faces`, up to 63 faces, <= 42 bits per vertex)
  - Every `Nat` fits in an unboxed 63-bit fixnum with zero sequential `Prod` thunk chaining,
    reconstructing the bit-for-bit identical `Graph` (`faces`, `countVertices`, `faceListAt`, `heights`).
- `PackedSteps := List Nat`: self-contained `Nat` words:
  - `tag 0`: batch of up to 29 simple steps (`split`, `prunedB1`, `prunedB2Greedy`) at 2 bits/step
  - `tag 1`: `prunedB2 1 duals` with all `y = 1` as a 15-bit vertex bitmask (1 `Nat`)
  - `tag 2`: `prunedB2 D duals` with `D, y <= 15` as 4-bit `D` + 8-bit `(v, y)` pairs (1 `Nat`)
  - `tag 3, sub 0`: `final archIdx perm mirror` as 1-bit mirror + 15-bit archIdx + 4-bit perm (1 `Nat`)
  - `tag 3, sub 1`: arbitrary `prunedB2 D duals` with 32-bit `D` + 36-bit `(v, y)` pairs (1 `Nat`)
- `runPackedChunk`: direct streaming verifier executing `PackedSteps` without allocating
  an intermediate `List CertStep`.
- Zero-sorry equivalence theorem `runPackedChunk_eq_decode` lifting directly to
  `runCertChunk` and `KernCertSound.runCertChunk_sound`.

All definitions and proofs are pure kernel Lean (zero `sorry`, zero `native_decide`).
-/
import Kepler.Graphs.KernCertChecker

namespace Kepler.Graphs.KernCert
open Kepler.Graphs

/-! ### 1. Compact Graph Encoding (`PackedGraph := Nat × List Nat × List Nat`) -/

abbrev PackedGraph := Nat × List Nat × List Nat

/-- Unpack a 0-terminated sequence of 4-bit nibbles `(x + 1)` from a fixnum `Nat`. -/
def unpackNibbles4 : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, w =>
    let d := w % 16
    if d == 0 then []
    else (d - 1) :: unpackNibbles4 fuel (w / 16)

/-- Unpack a single `Nat`-encoded `Face` (bit 0 = `isFinal`, bits 1.. = 4-bit vertex nibbles). -/
def unpackFace (w : Nat) : Face :=
  Face.mk (unpackNibbles4 20 (w / 2)) (w % 2 == 1)

/-- Direct structural face lookup (avoids `Option` / `getElem?` overhead in kernel). -/
def faceGetD : List Face → Nat → Face
  | [], _ => default
  | f :: _, 0 => f
  | _ :: fs, i + 1 => faceGetD fs i

/-- Unpack a 0-terminated list of 6-bit face indices `(idx + 1)` and resolve against `faces`. -/
def unpackFaceIdxList (faces : List Face) : Nat → Nat → List Face
  | 0, _ => []
  | fuel + 1, w =>
    let d := w % 64
    if d == 0 then []
    else faceGetD faces (d - 1) :: unpackFaceIdxList faces fuel (w / 64)

/-- Decode a `PackedGraph` bit-for-bit identically to the original `Graph`. -/
def unpackGraph (pg : PackedGraph) : Graph :=
  let (heightsW, faceWs, atWs) := pg
  let heights := unpackNibbles4 20 heightsW
  let faces := faceWs.map unpackFace
  let faceListAt := atWs.map (unpackFaceIdxList faces 20)
  Graph.mk faces heights.length faceListAt heights

/-- Decode a packed boundary stack (`List PackedGraph`) into `List Graph`. -/
def unpackStack (pgs : List PackedGraph) : List Graph :=
  pgs.map unpackGraph

/-! ### 2. Compact Certificate Stream (`PackedSteps := List Nat`) -/

/-- Decode a batch of simple steps (`1 = split`, `2 = prunedB1`, `3 = prunedB2Greedy`, `0 = stop`). -/
def decodeSimple : Nat → Nat → List CertStep
  | 0, _ => []
  | fuel + 1, body =>
    let op := body % 4
    if op == 0 then []
    else if op == 1 then .split :: decodeSimple fuel (body / 4)
    else if op == 2 then .prunedB1 :: decodeSimple fuel (body / 4)
    else .prunedB2Greedy :: decodeSimple fuel (body / 4)

/-- Decode a vertex bitmask into `D = 1, y = 1` dual pairs `(v, 1)`. -/
def unpackMaskDuals (v : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, mask =>
    if mask == 0 then []
    else if mask % 2 == 1 then (v, 1) :: unpackMaskDuals (v + 1) fuel (mask / 2)
    else unpackMaskDuals (v + 1) fuel (mask / 2)

/-- Decode 0-terminated 8-bit dual pairs `(v : 4 bits, y : 4 bits)` for `D, y <= 15`. -/
def unpackSmallDuals : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, r =>
    if r == 0 then []
    else
      let pair := r % 256
      (pair % 16, pair / 16) :: unpackSmallDuals fuel (r / 256)

/-- Decode 0-terminated 36-bit dual pairs `(v : 4 bits, y : 32 bits)` for `D, y < 2^32`. -/
def unpackLargeDuals : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, r =>
    if r == 0 then []
    else
      let pair := r % 68719476736
      (pair % 16, pair / 16) :: unpackLargeDuals fuel (r / 68719476736)

/-- Decode a single self-contained packed word `w : Nat` into 1..29 `CertStep`s. -/
def decodeWord (w : Nat) : List CertStep :=
  let tag := w % 4
  let body := w / 4
  if tag == 0 then
    decodeSimple 30 body
  else if tag == 1 then
    [.prunedB2 1 (unpackMaskDuals 0 20 body)]
  else if tag == 2 then
    [.prunedB2 (body % 16) (unpackSmallDuals 20 (body / 16))]
  else
    let sub := body % 4
    let r := body / 4
    if sub == 0 then
      let mir := (r % 2) == 1
      let r1 := r / 2
      let archIdx := r1 % 32768
      let perm := unpackNibbles4 20 (r1 / 32768)
      [.final archIdx perm mir]
    else
      let D := r % 4294967296
      let duals := unpackLargeDuals 20 (r / 4294967296)
      [.prunedB2 D duals]

/-- Decode a packed word stream into a flat `List CertStep`. -/
def decodeSteps (ps : List Nat) : List CertStep :=
  ps.flatMap decodeWord

/-! ### 3. Direct Streaming Verifier (`runPackedChunk`) -/

/-- Stream-execute a batch of simple steps directly from a packed `Nat`. -/
def runSimple (step : Nat → Graph → List Graph) (p : Nat) :
    Nat → Nat → List Graph → Option (List Graph)
  | 0, _, gs => some gs
  | fuel + 1, body, gs =>
    let op := body % 4
    if op == 0 then some gs
    else
      match gs with
      | [] => none
      | g :: rest =>
        if op == 1 then
          if g.final then none else runSimple step p fuel (body / 4) (step p g ++ rest)
        else if op == 2 then
          if pruneB1 g then runSimple step p fuel (body / 4) rest else none
        else
          if b2FarkasCheck p g 1 (greedyB2Duals p g) then runSimple step p fuel (body / 4) rest else none

/-- Stream-execute one packed word `w : Nat` directly on the graph stack `gs`. -/
def runPackedWord (step : Nat → Graph → List Graph) (p : Nat) (arch : List (List (List Nat)))
    (w : Nat) (gs : List Graph) : Option (List Graph) :=
  let tag := w % 4
  let body := w / 4
  if tag == 0 then
    runSimple step p 30 body gs
  else
    match gs with
    | [] => none
    | g :: rest =>
      if tag == 1 then
        if b2FarkasCheck p g 1 (unpackMaskDuals 0 20 body) then some rest else none
      else if tag == 2 then
        if b2FarkasCheck p g (body % 16) (unpackSmallDuals 20 (body / 16)) then some rest else none
      else
        let sub := body % 4
        let r := body / 4
        if sub == 0 then
          if !g.final then none
          else
            let mir := (r % 2) == 1
            let r1 := r / 2
            let archIdx := r1 % 32768
            let perm := unpackNibbles4 20 (r1 / 32768)
            match listGetOpt arch archIdx with
            | none => none
            | some a =>
              if checkIsoWitness (g.faces.map Face.vertices) a perm mir then some rest else none
        else
          let D := r % 4294967296
          let duals := unpackLargeDuals 20 (r / 4294967296)
          if b2FarkasCheck p g D duals then some rest else none

/-- Stream-execute a packed certificate chunk (`List Nat`) directly on `gs`. -/
def runPackedChunk (step : Nat → Graph → List Graph) (p : Nat) (arch : List (List (List Nat))) :
    List Nat → List Graph → Option (List Graph)
  | [], gs => some gs
  | w :: ws, gs =>
    match runPackedWord step p arch w gs with
    | none => none
    | some gs' => runPackedChunk step p arch ws gs'

/-! ### 4. Zero-Sorry Equivalence & Chaining Lemmas -/

theorem runSimple_eq_decode (step : Nat → Graph → List Graph) (p : Nat)
    (arch : List (List (List Nat))) (fuel : Nat) (body : Nat) (gs : List Graph) :
    runSimple step p fuel body gs = runCertChunk step p arch (decodeSimple fuel body) gs := by
  induction fuel generalizing body gs with
  | zero => rfl
  | succ fuel ih =>
    simp only [runSimple, decodeSimple]
    by_cases h0 : (body % 4 == 0) = true
    · simp only [if_pos h0]; rfl
    · simp only [if_neg h0]
      cases gs with
      | nil =>
        by_cases h1 : (body % 4 == 1) = true
        · simp only [if_pos h1]; rfl
        · simp only [if_neg h1]
          by_cases h2 : (body % 4 == 2) = true
          · simp only [if_pos h2]; rfl
          · simp only [if_neg h2]; rfl
      | cons g rest =>
        by_cases h1 : (body % 4 == 1) = true
        · simp only [if_pos h1, runCertChunk]
          by_cases hf : g.final = true
          · simp only [if_pos hf]
          · simp only [if_neg hf]; exact ih (body / 4) (step p g ++ rest)
        · simp only [if_neg h1]
          by_cases h2 : (body % 4 == 2) = true
          · simp only [if_pos h2, runCertChunk]
            by_cases hb : pruneB1 g = true
            · simp only [if_pos hb]; exact ih (body / 4) rest
            · simp only [if_neg hb]
          · simp only [if_neg h2, runCertChunk]
            by_cases hb : b2FarkasCheck p g 1 (greedyB2Duals p g) = true
            · simp only [if_pos hb]; exact ih (body / 4) rest
            · simp only [if_neg hb]

theorem runPackedWord_eq_decodeWord (step : Nat → Graph → List Graph) (p : Nat)
    (arch : List (List (List Nat))) (w : Nat) (gs : List Graph) :
    runPackedWord step p arch w gs = runCertChunk step p arch (decodeWord w) gs := by
  unfold runPackedWord decodeWord
  dsimp only
  by_cases h0 : (w % 4 == 0) = true
  · simp only [if_pos h0]
    exact runSimple_eq_decode step p arch 30 (w / 4) gs
  · simp only [if_neg h0]
    cases gs with
    | nil =>
      by_cases h1 : (w % 4 == 1) = true
      · simp only [if_pos h1]; rfl
      · simp only [if_neg h1]
        by_cases h2 : (w % 4 == 2) = true
        · simp only [if_pos h2]; rfl
        · simp only [if_neg h2]
          by_cases hs : (w / 4 % 4 == 0) = true
          · simp only [if_pos hs]; rfl
          · simp only [if_neg hs]; rfl
    | cons g rest =>
      by_cases h1 : (w % 4 == 1) = true
      · simp only [if_pos h1, runCertChunk]
      · simp only [if_neg h1]
        by_cases h2 : (w % 4 == 2) = true
        · simp only [if_pos h2, runCertChunk]
        · simp only [if_neg h2]
          by_cases hs : (w / 4 % 4 == 0) = true
          · simp only [if_pos hs, runCertChunk]; rfl
          · simp only [if_neg hs, runCertChunk]

theorem runPackedChunk_eq_decode (step : Nat → Graph → List Graph) (p : Nat)
    (arch : List (List (List Nat))) (ps : List Nat) (gs : List Graph) :
    runPackedChunk step p arch ps gs = runCertChunk step p arch (decodeSteps ps) gs := by
  induction ps generalizing gs with
  | nil => rfl
  | cons w ws ih =>
    simp only [runPackedChunk, decodeSteps, List.flatMap_cons, runCertChunk_append,
      runPackedWord_eq_decodeWord]
    cases runCertChunk step p arch (decodeWord w) gs with
    | none => rfl
    | some gs' => exact ih gs'

theorem runPackedChunk_append (step : Nat → Graph → List Graph) (p : Nat)
    (arch : List (List (List Nat))) (p1 p2 : List Nat) (gs : List Graph) :
    runPackedChunk step p arch (p1 ++ p2) gs =
      (runPackedChunk step p arch p1 gs).bind (runPackedChunk step p arch p2) := by
  rw [runPackedChunk_eq_decode, runPackedChunk_eq_decode]
  simp only [decodeSteps, List.flatMap_append, runCertChunk_append]
  cases runCertChunk step p arch (p1.flatMap decodeWord) gs with
  | none => rfl
  | some gs' => exact (runPackedChunk_eq_decode step p arch p2 gs').symm

theorem runPackedChunk_chain {step : Nat → Graph → List Graph} {p : Nat}
    {arch : List (List (List Nat))} {p1 p2 : List Nat} {gs0 gs1 gs2 : List Graph}
    (h1 : runPackedChunk step p arch p1 gs0 = some gs1)
    (h2 : runPackedChunk step p arch p2 gs1 = some gs2) :
    runPackedChunk step p arch (p1 ++ p2) gs0 = some gs2 := by
  rw [runPackedChunk_append, h1]
  exact h2

theorem exists_runCertChunk_of_packed {step : Nat → Graph → List Graph} {p : Nat}
    {arch : List (List (List Nat))} {ps : List Nat} {gs0 gs1 : List Graph}
    (h : runPackedChunk step p arch ps gs0 = some gs1) :
    ∃ cs, runCertChunk step p arch cs gs0 = some gs1 :=
  ⟨decodeSteps ps, (runPackedChunk_eq_decode step p arch ps gs0).symm.trans h⟩

theorem exists_runCertChunk_of_packed_chain {step : Nat → Graph → List Graph} {p : Nat}
    {arch : List (List (List Nat))} {ps : List Nat} {gs0 gs1 gs2 : List Graph}
    (h1 : ∃ cs, runCertChunk step p arch cs gs0 = some gs1)
    (h2 : runPackedChunk step p arch ps gs1 = some gs2) :
    ∃ cs, runCertChunk step p arch cs gs0 = some gs2 :=
  h1.elim fun c1 hc1 =>
    ⟨c1 ++ decodeSteps ps, runCertChunk_chain hc1 ((runPackedChunk_eq_decode step p arch ps gs1).symm.trans h2)⟩

/-! ### 5. Kernel Sanity Checks -/

theorem runPacked_kernel_sanity :
    runPackedChunk next_tame_v2b 0 [] [8] [Seed 0] = none := by decide

theorem runPacked_kernel_sanity_split :
    (runPackedChunk next_tame_v2b 0 [] [4] [Seed 0]).isSome = true := by decide

theorem decodeWord_sanity_simple :
    decodeWord ((1 + 4 * (2 + 4 * 3)) * 4 + 0) = [.split, .prunedB1, .prunedB2Greedy] := by decide

theorem decodeWord_sanity_mask :
    decodeWord ((2 + 8 + 32) * 4 + 1) = [.prunedB2 1 [(1, 1), (3, 1), (5, 1)]] := by decide

theorem decodeWord_sanity_small :
    decodeWord ((( (1 + 16 * 3) + 256 * (4 + 16 * 2) ) * 16 + 5) * 4 + 2) =
      [.prunedB2 5 [(1, 3), (4, 2)]] := by decide

theorem decodeWord_sanity_final :
    decodeWord ((((1 + 16 * (3 + 16 * 2)) * 32768 + 7) * 2 + 1) * 16 + 3) =
      [.final 7 [0, 2, 1] true] := by decide

end Kepler.Graphs.KernCert
