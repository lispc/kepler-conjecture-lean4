/-
Pure-Kernel `S7` Tightened-Tame Iso-DAG Certificate Checker
(`Kepler.Graphs.TameTight.CheckerS7`).

Pure additive extension on top of `Kepler.Graphs.ProdCert.V2.Checker`:
- `faceStatsS7`: tracks `(t, q, r5, r6, e, maxNfLen, nNf3, maxDegInc)` in 1 pass
- `squanderVertexS7Fast` + `minBS7Loop` (bounded exact minimum over reachable `(t',q',r5',r6')`)
- `b2RowInfoS7`: full `S7` final + non-final B2 rows (`mode ∈ {1, 2, 3}`: all / tri / tri+quad)
- `b2SingleFastS7`, `b2PairFastS7`, `b2FarkasCheckS7`, `b2FarkasCheckForPolyS7`
- `pruneB1S7`, `isTameFastS7`, `expandSplitFastS7`
- `checkProdIsoDagChunkS7`, `checkPackedIsoDagS7` + streaming equivalence
  `checkPackedIsoDagChunkS7_eq_decode` (reusing `ProdIsoDagStepV2` and `decodeIsoWordV2` verbatim!).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/
import Kepler.Graphs.ProdCert.V2.Checker
import Kepler.Graphs.TameTight.Defs

namespace Kepler.Graphs.TameTight
open Kepler.Graphs
open Kepler.Graphs.KernCert
open Kepler.Graphs.KernCertFast
open Kepler.Graphs.IsoDag
open Kepler.Graphs.ProdCert
open Kepler.Graphs.ProdCert.V2

/-! ### 1. Fast `S7` Vertex-Squander Table & `faceStatsS7` -/

def squanderVertexS7Fast (t q r5 r6 : Nat) : Nat :=
  let r := r5 + r6
  let deg := t + q + r
  if Nat.beq r 0 then squanderVertexFast t q
  else if Nat.blt deg 3 || Nat.blt 6 deg then 15410
  else if Nat.beq deg 6 && !(Nat.beq t 5 && Nat.beq q 0 && Nat.beq r 1) then 15410
  else if Nat.beq t 5 && Nat.beq q 0 && Nat.beq r5 1 && Nat.beq r6 0 then 12160
  else if Nat.beq t 5 && Nat.beq q 0 && Nat.beq r5 0 && Nat.beq r6 1 then 13415
  else if Nat.beq t 2 && Nat.beq q 0 && Nat.beq r5 1 && Nat.beq r6 0 then 6553
  else if Nat.beq t 2 && Nat.beq q 0 && Nat.beq r5 0 && Nat.beq r6 1 then 8854
  else if Nat.beq t 3 && Nat.beq q 1 && Nat.beq r5 1 && Nat.beq r6 0 then 8963
  else if Nat.beq t 3 && Nat.beq q 1 && Nat.beq r5 0 && Nat.beq r6 1 then 10284
  else if Nat.beq t 2 && Nat.beq q 2 && Nat.beq r5 1 && Nat.beq r6 0 then 13466
  else if Nat.beq t 2 && Nat.beq q 2 && Nat.beq r5 0 && Nat.beq r6 1 then 14787
  else if Nat.beq t 2 && Nat.beq q 1 && Nat.beq r5 2 && Nat.beq r6 0 then 14392
  else if Nat.beq t 2 && Nat.beq q 1 && Nat.beq r5 1 && Nat.beq r6 1 then 15410
  else if Nat.beq t 2 && Nat.beq q 1 && Nat.beq r5 0 && Nat.beq r6 2 then 15410
  else if Nat.beq t 1 && Nat.beq q 3 && Nat.beq r 1 then 15410
  else if Nat.beq t 4 && Nat.beq q 0 && Nat.beq r5 1 && Nat.beq r6 0 then 5915
  else if Nat.beq t 4 && Nat.beq q 0 && Nat.beq r5 0 && Nat.beq r6 1 then 7655
  else if Nat.beq t 3 && Nat.beq q 0 && Nat.beq r5 2 && Nat.beq r6 0 then 11819
  else if Nat.beq t 2 && Nat.beq q 0 && Nat.beq r5 2 && Nat.beq r6 0 then 9916
  else if Nat.beq t 2 && Nat.beq q 0 && Nat.beq r5 3 && Nat.beq r6 0 then 15410
  else if Nat.beq t 3 && Nat.beq q 0 && Nat.beq r5 1 && Nat.beq r6 1 then 12714
  else if Nat.beq t 0 && Nat.beq q 3 && Nat.beq r5 1 && Nat.beq r6 0 then 11555
  else 2058 * q + 4819 * r5 + 7120 * r6

structure VStatsS7 where
  deg : Nat
  finV : Bool
  t : Nat
  q : Nat
  r5 : Nat
  r6 : Nat
  e : Nat
  maxNfLen : Nat
  nNf3 : Nat
  maxDegInc : Nat

def faceStatsS7Aux : List Face → Nat → Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → VStatsS7
  | [], deg, finV, t, q, r5, r6, e, maxNfLen, nNf3, maxDegInc =>
    ⟨deg, finV, t, q, r5, r6, e, maxNfLen, nNf3, maxDegInc⟩
  | f :: rest, deg, finV, t, q, r5, r6, e, maxNfLen, nNf3, maxDegInc =>
    let len := f.vertices.length
    if f.isFinal then
      if Nat.beq len 3 then
        faceStatsS7Aux rest (deg + 1) finV (t + 1) q r5 r6 e maxNfLen nNf3 maxDegInc
      else if Nat.beq len 4 then
        faceStatsS7Aux rest (deg + 1) finV t (q + 1) r5 r6 e maxNfLen nNf3 maxDegInc
      else if Nat.beq len 5 then
        faceStatsS7Aux rest (deg + 1) finV t q (r5 + 1) r6 (e + 1) maxNfLen nNf3 maxDegInc
      else if Nat.beq len 6 then
        faceStatsS7Aux rest (deg + 1) finV t q r5 (r6 + 1) (e + 1) maxNfLen nNf3 maxDegInc
      else if Nat.ble 7 len then
        faceStatsS7Aux rest (deg + 1) finV t q r5 r6 (e + 1) maxNfLen nNf3 maxDegInc
      else
        faceStatsS7Aux rest (deg + 1) finV t q r5 r6 e maxNfLen nNf3 maxDegInc
    else
      let maxNfLen' := natMax maxNfLen len
      let nNf3' := if Nat.beq len 3 then nNf3 + 1 else nNf3
      let maxDegInc' := maxDegInc + (len - 3)
      faceStatsS7Aux rest (deg + 1) false t q r5 r6 e maxNfLen' nNf3' maxDegInc'

def faceStatsS7 (fs : List Face) : VStatsS7 :=
  faceStatsS7Aux fs 0 true 0 0 0 0 0 0 0 0

/-! ### 2. Exact Reachable Non-Final Lower Bound (`minBS7`) -/

def minBS7R6 (t2 q2 r5_2 loD hiD : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, r6_2, best =>
    let d2 := t2 + q2 + r5_2 + r6_2
    let best' :=
      if Nat.ble loD d2 && Nat.ble d2 hiD then
        natMin best (squanderVertexS7Fast t2 q2 r5_2 r6_2)
      else best
    minBS7R6 t2 q2 r5_2 loD hiD fuel (r6_2 + 1) best'

def minBS7R5 (t2 q2 r6 loD hiD : Nat) (allow6 : Bool) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, r5_2, best =>
    let best' :=
      if Nat.ble (t2 + q2 + r5_2 + r6) hiD then
        let r6Span := if allow6 then hiD - (t2 + q2 + r5_2) - r6 + 1 else 1
        minBS7R6 t2 q2 r5_2 loD hiD r6Span r6 best
      else best
    minBS7R5 t2 q2 r6 loD hiD allow6 fuel (r5_2 + 1) best'

def minBS7Q (t2 r5 r6 loD hiD : Nat) (allow5 allow6 : Bool) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, q2, best =>
    let best' :=
      if Nat.ble (t2 + q2 + r5 + r6) hiD then
        let r5Span := if allow5 then hiD - (t2 + q2) - r5 + 1 else 1
        minBS7R5 t2 q2 r6 loD hiD allow6 r5Span r5 best
      else best
    minBS7Q t2 r5 r6 loD hiD allow5 allow6 fuel (q2 + 1) best'

def minBS7T (q r5 r6 loD hiD : Nat) (allow5 allow6 : Bool) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, t2, best =>
    let best' :=
      if Nat.ble (t2 + q + r5 + r6) hiD then
        let qSpan := hiD - t2 - q + 1
        minBS7Q t2 r5 r6 loD hiD allow5 allow6 qSpan q best
      else best
    minBS7T q r5 r6 loD hiD allow5 allow6 fuel (t2 + 1) best'

/-- Exact minimum of `squanderVertexS7Fast t2 q2 r5_2 r6_2` over all tame-reachable
final descendants `(t2, q2, r5_2, r6_2)` with `t2 ≥ t`, `q2 ≥ q`, `r5_2 ≥ r5`, `r6_2 ≥ r6`,
`max 3 deg ≤ t2+q2+r5_2+r6_2 ≤ hiDeg`, respecting `allow5`/`allow6` caps. -/
def minBS7 (p t q r5 r6 deg hiDeg : Nat) (vNoNewExc : Bool) : Nat :=
  let loD := natMax 3 deg
  if Nat.blt hiDeg loD || Nat.blt hiDeg (t + q + r5 + r6) then 15410
  else
    let allow5 := !vNoNewExc && Nat.ble 2 p
    let allow6 := !vNoNewExc && Nat.ble 3 p
    let tSpan := hiDeg - t + 1
    minBS7T q r5 r6 loD hiDeg allow5 allow6 tSpan t 15410

/-! ### 3. `S7` B1 Pruning, `b2RowInfoS7`, and Fast/General B2 Checkers -/

def pruneB1S7Verts (maxDeg : Nat) (g : Graph) : Nat → Bool
  | 0 => false
  | v + 1 =>
    let st := faceStatsS7 (faceListGet g.faceListAt v)
    let lim := if Nat.beq st.e 0 then maxDeg else natMin 6 maxDeg
    if Nat.blt lim st.deg then true
    else if (!Nat.beq st.e 0) && Nat.beq st.deg 6 && ((!Nat.beq st.q 0) || Nat.ble 2 st.e) then true
    else if st.finV &&
      (Nat.blt st.deg 3 ||
       (Nat.beq st.e 0 && Nat.ble 15410 (squanderVertexFast st.t st.q)) ||
       (!Nat.beq st.e 0 && Nat.beq st.deg 6 && !(Nat.beq st.t 5 && Nat.beq st.q 0 && Nat.beq st.e 1)) ||
       (!Nat.beq st.e 0 && Nat.beq (st.r5 + st.r6) st.e &&
        Nat.ble 15410 (squanderVertexS7Fast st.t st.q st.r5 st.r6))) then true
    else pruneB1S7Verts maxDeg g v

def pruneB1S7 (g : Graph) : Bool :=
  if Nat.blt 15 g.countVertices then true
  else
    let fsq := faceSquanderFast2 g.faces 0
    if Nat.ble 15410 fsq then true
    else pruneB1S7Verts (maxDegOfFsq fsq) g g.countVertices

def isTameFastS7Verts (g : Graph) : Nat → Bool
  | 0 => true
  | v + 1 =>
    let st := faceStatsS7 (faceListGet g.faceListAt v)
    if Nat.blt st.deg 3 then false
    else if !Nat.beq st.e 0 && Nat.beq st.deg 6 && ((!Nat.beq st.q 0) || Nat.ble 2 st.e) then false
    else if !Nat.beq st.e 0 && Nat.beq (st.r5 + st.r6) st.e &&
        Nat.ble 15410 (squanderVertexS7Fast st.t st.q st.r5 st.r6) then false
    else isTameFastS7Verts g v

def isTameFastS7 (g : Graph) : Bool :=
  Nat.ble 13 g.countVertices && Nat.ble g.countVertices 15 && isTameFastS7Verts g g.countVertices

/-- `S7` B2 row info: returns `(mode, rhs)` where
- `mode = 0`: inactive
- `mode = 1`: all faces meeting `v` (`rhs ≤ ∑_{f ∋ v} w f`)
- `mode = 2`: triangles (or non-final) meeting `v` (`rhs ≤ ∑_{f ∋ v, tri∨nf} w f`)
- `mode = 3`: tri+quad (`|f| ≤ 4`, or non-final) meeting `v` (`rhs ≤ ∑_{f ∋ v, |f|≤4∨nf} w f`). -/
def b2RowInfoS7 (p maxDeg : Nat) (noNewExc : Bool) (nVert : Nat) (s : VStatsS7) : Nat × Nat :=
  let (finV, t) :=
    if Nat.beq nVert 15 && !s.finV then
      let nfRem := (s.deg - s.t - s.q - s.e) - s.nNf3
      (Nat.beq nfRem 0, s.t + s.nNf3)
    else
      (s.finV, s.t)
  if finV then
    if Nat.beq s.e 0 then (1, squanderVertexFast t s.q)
    else if Nat.beq s.deg 6 && Nat.beq t 5 && Nat.beq s.q 0 && Nat.beq s.e 1 then
      if Nat.beq s.r5 1 && Nat.beq s.r6 0 then (1, 12160)
      else (2, 6295)
    else if Nat.beq t 2 && Nat.beq s.q 0 && Nat.beq s.e 1 then (2, 1734)
    else if Nat.beq t 3 && Nat.beq s.q 1 && Nat.beq s.e 1 then
      if Nat.beq s.r5 1 && Nat.beq s.r6 0 then (1, 8963)
      else (3, 3164)
    else if Nat.beq t 2 && Nat.beq s.q 2 && Nat.beq s.e 1 then
      if Nat.beq s.r5 1 && Nat.beq s.r6 0 then (1, 13466)
      else (3, 7667)
    else if Nat.beq t 2 && Nat.beq s.q 1 && Nat.beq s.e 2 then
      if Nat.beq s.r5 2 && Nat.beq s.r6 0 then (1, 14392)
      else (3, 2664)
    else if Nat.beq t 4 && Nat.beq s.q 0 && Nat.beq s.e 1 then
      if Nat.beq s.r5 1 && Nat.beq s.r6 0 then (1, 5915)
      else (2, 535)
    else if Nat.beq (s.r5 + s.r6) s.e then
      let totW := squanderVertexS7Fast t s.q s.r5 s.r6
      let base := 2058 * s.q + 4819 * s.r5 + 7120 * s.r6
      if Nat.blt base totW then (1, totW) else (0, 0)
    else (0, 0)
  else
    if Nat.beq s.deg 6 && Nat.beq s.q 0 && Nat.beq s.e 1 then (2, 6295)
    else if Nat.beq (s.r5 + s.r6) s.e then
      let vNoNewExc := noNewExc || Nat.blt (s.maxNfLen + (15 - nVert)) 5
      let hiDeg :=
        if Nat.beq nVert 15 && Nat.blt (s.deg + s.maxDegInc) maxDeg then
          s.deg + s.maxDegInc
        else maxDeg
      let rhs := minBS7 p t s.q s.r5 s.r6 s.deg hiDeg vNoNewExc
      let base := 2058 * s.q + 4819 * s.r5 + 7120 * s.r6
      if Nat.blt base rhs then (1, rhs) else (0, 0)
    else (0, 0)

def rowFaceSubS7 (mode : Nat) (s : VStatsS7) : Nat :=
  if Nat.beq mode 1 then 2058 * s.q + 4819 * s.r5 + 7120 * s.r6
  else if Nat.beq mode 3 then 2058 * s.q
  else 0

def countsFaceS7 (mode : Nat) (f : Face) : Bool :=
  if !f.isFinal then true
  else if Nat.beq mode 1 then true
  else if Nat.beq mode 2 then Nat.beq f.vertices.length 3
  else Nat.ble f.vertices.length 4

def b2SingleFastS7 (p : Nat) (g : Graph) (v : Nat) : Bool :=
  if Nat.ble g.countVertices v then false
  else
    let fsq := faceSquanderFast2 g.faces 0
    let maxDeg := maxDegOfFsq fsq
    let noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    let st := faceStatsS7 (faceListGet g.faceListAt v)
    let (mode, rhs) := b2RowInfoS7 p maxDeg noNewExc g.countVertices st
    if Nat.beq mode 0 then false
    else Nat.ble (15410 + rowFaceSubS7 mode st) (fsq + rhs)

def anyFaceContainsS7 (targetV : Nat) (m1 m2 : Nat) : List Face → Bool
  | [] => false
  | f :: fs =>
    if countsFaceS7 m1 f && countsFaceS7 m2 f && natContains targetV f.vertices then true
    else anyFaceContainsS7 targetV m1 m2 fs

def b2PairFastS7 (p : Nat) (g : Graph) (u v : Nat) : Bool :=
  if Nat.ble g.countVertices u || Nat.ble g.countVertices v || Nat.beq u v then false
  else
    let fsq := faceSquanderFast2 g.faces 0
    let maxDeg := maxDegOfFsq fsq
    let noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    let fsU := faceListGet g.faceListAt u
    let s1 := faceStatsS7 fsU
    let s2 := faceStatsS7 (faceListGet g.faceListAt v)
    let (m1, r1) := b2RowInfoS7 p maxDeg noNewExc g.countVertices s1
    let (m2, r2) := b2RowInfoS7 p maxDeg noNewExc g.countVertices s2
    if Nat.beq m1 0 || Nat.beq m2 0 then false
    else if anyFaceContainsS7 v m1 m2 fsU then false
    else Nat.ble (15410 + rowFaceSubS7 m1 s1 + rowFaceSubS7 m2 s2) (fsq + r1 + r2)

def faceDualSumS7 (f : Face) : List (Nat × Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (v, y, mode) :: rest, acc =>
    let acc' := if countsFaceS7 mode f && natContains v f.vertices then acc + y else acc
    faceDualSumS7 f rest acc'

def checkFacesDualS7 (D : Nat) (active : List (Nat × Nat × Nat)) : List Face → Nat → Option Nat
  | [], lhs => some lhs
  | f :: rest, lhs =>
    let cf := faceDualSumS7 f active 0
    if Nat.blt D cf then none
    else
      let lhs' := if f.isFinal then lhs + (D - cf) * squanderFaceFast f.vertices.length else lhs
      checkFacesDualS7 D active rest lhs'

def checkFacesDualPolyS7 (D : Nat) (active : List (Nat × Nat × Nat))
    (targetVs : List Vertex) (extraW : Nat) : List Face → Nat → Option Nat
  | [], lhs => some lhs
  | f :: rest, lhs =>
    let cf := faceDualSumS7 f active 0
    if Nat.blt D cf then none
    else
      let lhs' :=
        if f.isFinal then lhs + (D - cf) * squanderFaceFast f.vertices.length
        else if listNatEqFast f.vertices targetVs then lhs + (D - cf) * extraW
        else lhs
      checkFacesDualPolyS7 D active targetVs extraW rest lhs'

def buildActiveDualsS7 (p maxDeg : Nat) (noNewExc : Bool) (g : Graph) :
    List (Nat × Nat) → List (Nat × Nat × Nat) → Nat → Option (List (Nat × Nat × Nat) × Nat)
  | [], acc, lhs => some (acc, lhs)
  | (v, y) :: rest, acc, lhs =>
    if Nat.ble g.countVertices v then none
    else
      let st := faceStatsS7 (faceListGet g.faceListAt v)
      let (mode, rhs) := b2RowInfoS7 p maxDeg noNewExc g.countVertices st
      if Nat.beq mode 0 then
        buildActiveDualsS7 p maxDeg noNewExc g rest acc lhs
      else
        buildActiveDualsS7 p maxDeg noNewExc g rest ((v, y, mode) :: acc) (lhs + y * rhs)

def b2FarkasCheckS7 (p : Nat) (g : Graph) (D : Nat) (duals : List (Nat × Nat)) : Bool :=
  if Nat.beq D 0 then false
  else
    let fsq := faceSquanderFast2 g.faces 0
    let maxDeg := maxDegOfFsq fsq
    let noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    match buildActiveDualsS7 p maxDeg noNewExc g duals [] 0 with
    | none => false
    | some (active, lhs0) =>
      match checkFacesDualS7 D active g.faces lhs0 with
      | none => false
      | some lhs => Nat.ble (15410 * D) lhs

def b2FarkasCheckForPolyS7 (p : Nat) (g : Graph) (targetF : Face) (extraW : Nat)
    (D : Nat) (duals : List (Nat × Nat)) : Bool :=
  if Nat.beq D 0 then false
  else
    let fsq := faceSquanderFast2 g.faces 0
    let maxDeg := maxDegOfFsq fsq
    let noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    match buildActiveDualsS7 p maxDeg noNewExc g duals [] 0 with
    | none => false
    | some (active, lhs0) =>
      match checkFacesDualPolyS7 D active targetF.vertices extraW g.faces lhs0 with
      | none => false
      | some lhs => Nat.ble (15410 * D) lhs

def checkSplitPolyBoundS7 (p : Nat) (g : Graph) (f : Face) (fsq : Nat)
    (maxPoly : Nat) (polyDual? : Option (Nat × List (Nat × Nat))) : Bool :=
  if Nat.ble (maxGon p) maxPoly then true
  else if Nat.blt maxPoly 2 then false
  else
    let extraW := squanderFaceFast (maxPoly + 1)
    if Nat.ble 15410 (fsq + extraW) then true
    else
      match polyDual? with
      | none => false
      | some (D, duals) => b2FarkasCheckForPolyS7 p g f extraW D duals

/-! ### 4. `S7` Split Expansion (`expandSplitFastS7`) & Streaming Checker (`checkPackedIsoDagS7`) -/

def generatePolygonFastS7Go (g : Graph) (f : Face) (m : Nat)
    (bvs : List Vertex) (nbrs : List (List Vertex)) (bdStats : List BdStatV2)
    (maxAdd md polySize : Nat) : List (List Nat × Nat) → List Graph
  | [] => []
  | (is, add) :: rest =>
    if Nat.blt maxAdd add then
      generatePolygonFastS7Go g f m bvs nbrs bdStats maxAdd md polySize rest
    else if containsDupEdgeFast m bvs nbrs is then
      generatePolygonFastS7Go g f m bvs nbrs bdStats maxAdd md polySize rest
    else if projDegExceedsV2 bdStats md polySize is then
      generatePolygonFastS7Go g f m bvs nbrs bdStats maxAdd md polySize rest
    else
      let g' := subdivFaceFast g f bvs is
      if isFinalFaces g'.faces then
        if isTameFastS7 g' then
          g' :: generatePolygonFastS7Go g f m bvs nbrs bdStats maxAdd md polySize rest
        else
          generatePolygonFastS7Go g f m bvs nbrs bdStats maxAdd md polySize rest
      else
        g' :: generatePolygonFastS7Go g f m bvs nbrs bdStats maxAdd md polySize rest

def expandPolyRangeS7 (g : Graph) (f : Face) (m : Nat) (fsq maxAdd : Nat)
    (bvs : List Vertex) (nbrs : List (List Vertex)) (bdStats : List BdStatV2) :
    List Nat → List Graph
  | [] => []
  | i :: rest =>
    let fsq' := fsq + squanderFaceFast i
    if Nat.ble 15410 fsq' then
      expandPolyRangeS7 g f m fsq maxAdd bvs nbrs bdStats rest
    else
      let md := maxDegOfFsq fsq'
      generatePolygonFastS7Go g f m bvs nbrs bdStats maxAdd md i (enumFast56 i m) ++
        expandPolyRangeS7 g f m fsq maxAdd bvs nbrs bdStats rest

def expandSplitFastS7 (p : Nat) (g : Graph) (maxPoly : Nat)
    (polyDual? : Option (Nat × List (Nat × Nat))) : Option (List Graph) :=
  match findMinimalNonFinal g.faces with
  | none => none
  | some f =>
    let fsq := faceSquanderFast2 g.faces 0
    if !checkSplitPolyBoundS7 p g f fsq maxPoly polyDual? then none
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
        some (expandPolyRangeS7 g f m fsq maxAdd bvs nbrs bdStats (List.range' 3 (hi - 2)))

def checkProdIsoDagChunkS7 (p : Nat) (arch : List (List (List Nat))) :
    List ProdIsoDagStepV2 → List DagFrame × CertMap → Option (List DagFrame × CertMap)
  | [], state => some state
  | .prunedB1 :: cs, (.todo g :: rest, tbl) =>
    if pruneB1S7 g then checkProdIsoDagChunkS7 p arch cs (rest, tbl) else none
  | .prunedB2Greedy :: cs, (.todo g :: rest, tbl) =>
    if b2FarkasCheckS7 p g 1 (greedyB2Duals p g) then
      checkProdIsoDagChunkS7 p arch cs (rest, tbl)
    else none
  | .prunedB2Single v :: cs, (.todo g :: rest, tbl) =>
    if b2SingleFastS7 p g v then
      checkProdIsoDagChunkS7 p arch cs (rest, tbl)
    else none
  | .prunedB2Pair u v :: cs, (.todo g :: rest, tbl) =>
    if b2PairFastS7 p g u v then
      checkProdIsoDagChunkS7 p arch cs (rest, tbl)
    else none
  | .prunedB2 D duals :: cs, (.todo g :: rest, tbl) =>
    if b2FarkasCheckS7 p g D duals then
      checkProdIsoDagChunkS7 p arch cs (rest, tbl)
    else none
  | .final idx perm faceMap mir :: cs, (.todo g :: rest, tbl) =>
    if !isFinalFaces g.faces then none
    else
      match listGetOpt arch idx with
      | none => none
      | some a =>
        if checkIsoWitnessFast (g.faces.map Face.vertices) a perm faceMap mir then
          checkProdIsoDagChunkS7 p arch cs (rest, tbl)
        else none
  | .isoMerge targetSlot perm faceMap mir :: cs, (.todo g :: rest, tbl) =>
    match tbl.get targetSlot with
    | none => none
    | some target =>
      if checkPartialIsoWitnessFast g target perm faceMap mir then
        checkProdIsoDagChunkS7 p arch cs (rest, tbl)
      else none
  | .split maxPoly polyDual? :: cs, (.todo g :: rest, tbl) =>
    match expandSplitFastS7 p g maxPoly polyDual? with
    | none => none
    | some ch =>
      checkProdIsoDagChunkS7 p arch cs (pushTodos ch rest, tbl)
  | .splitCache slot maxPoly polyDual? :: cs, (.todo g :: rest, tbl) =>
    match expandSplitFastS7 p g maxPoly polyDual? with
    | none => none
    | some ch =>
      checkProdIsoDagChunkS7 p arch cs (pushTodos ch (DagFrame.commit slot g :: rest), tbl)
  | .commit :: cs, (.commit slot g :: rest, tbl) =>
    checkProdIsoDagChunkS7 p arch cs (rest, tbl.set slot g)
  | _, _ => none

theorem checkProdIsoDagChunkS7_append (p : Nat) (arch : List (List (List Nat)))
    (c1 c2 : List ProdIsoDagStepV2) (state : List DagFrame × CertMap) :
    checkProdIsoDagChunkS7 p arch (c1 ++ c2) state =
      (checkProdIsoDagChunkS7 p arch c1 state).bind (checkProdIsoDagChunkS7 p arch c2) := by
  induction c1 generalizing state with
  | nil => simp [checkProdIsoDagChunkS7]
  | cons c cs ih =>
    rcases state with ⟨st, tbl⟩
    cases st with
    | nil => cases c <;> simp [checkProdIsoDagChunkS7]
    | cons fr rest =>
      cases fr with
      | todo g =>
        cases c with
        | prunedB1 | prunedB2Greedy | prunedB2Single _ | prunedB2Pair _ _ | prunedB2 _ _ =>
          simp only [List.cons_append, checkProdIsoDagChunkS7]
          split
          · exact ih (rest, tbl)
          · rfl
        | final idx perm fm mir =>
          simp only [List.cons_append, checkProdIsoDagChunkS7]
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
          simp only [List.cons_append, checkProdIsoDagChunkS7]
          cases tbl.get targetSlot with
          | none => rfl
          | some target =>
            simp only []
            split
            · exact ih (rest, tbl)
            · rfl
        | split maxPoly polyDual? =>
          simp only [List.cons_append, checkProdIsoDagChunkS7]
          cases expandSplitFastS7 p g maxPoly polyDual? with
          | none => rfl
          | some ch => exact ih (pushTodos ch rest, tbl)
        | splitCache slot maxPoly polyDual? =>
          simp only [List.cons_append, checkProdIsoDagChunkS7]
          cases expandSplitFastS7 p g maxPoly polyDual? with
          | none => rfl
          | some ch => exact ih (pushTodos ch (DagFrame.commit slot g :: rest), tbl)
        | commit | invalid =>
          simp only [List.cons_append, checkProdIsoDagChunkS7]
          rfl
      | commit slot g =>
        cases c with
        | commit =>
          simp only [List.cons_append, checkProdIsoDagChunkS7]
          exact ih (rest, tbl.set slot g)
        | prunedB1 | prunedB2Greedy | prunedB2Single _ | prunedB2Pair _ _ | prunedB2 _ _
        | final _ _ _ _ | isoMerge _ _ _ _ | split _ _ | splitCache _ _ _ | invalid =>
          simp only [List.cons_append, checkProdIsoDagChunkS7]
          rfl

def runSimpleIsoS7 (p : Nat) :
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
          match expandSplitFastS7 p g 99 none with
          | none => none
          | some ch => runSimpleIsoS7 p fuel (body / 8) (pushTodos ch rest, tbl)
        else if Nat.beq op 2 then
          if pruneB1S7 g then runSimpleIsoS7 p fuel (body / 8) (rest, tbl) else none
        else if Nat.beq op 3 then
          if b2FarkasCheckS7 p g 1 (greedyB2Duals p g) then
            runSimpleIsoS7 p fuel (body / 8) (rest, tbl)
          else none
        else if Nat.beq op 4 then
          none
        else if Nat.beq op 5 then
          match expandSplitFastS7 p g 3 none with
          | none => none
          | some ch => runSimpleIsoS7 p fuel (body / 8) (pushTodos ch rest, tbl)
        else if Nat.beq op 6 then
          match expandSplitFastS7 p g 4 none with
          | none => none
          | some ch => runSimpleIsoS7 p fuel (body / 8) (pushTodos ch rest, tbl)
        else
          match expandSplitFastS7 p g 5 none with
          | none => none
          | some ch => runSimpleIsoS7 p fuel (body / 8) (pushTodos ch rest, tbl)
      | .commit slot g :: rest =>
        if Nat.beq op 4 then
          runSimpleIsoS7 p fuel (body / 8) (rest, tbl.set slot g)
        else none

def runPackedIsoWordS7 (p : Nat) (arch : List (List (List Nat))) (w : Nat)
    (state : List DagFrame × CertMap) : Option (List DagFrame × CertMap) :=
  let tag := w % 8
  let body := w / 8
  if Nat.beq tag 0 then
    runSimpleIsoS7 p 20 body state
  else if Nat.beq tag 1 then
    match state with
    | (.todo g :: rest, tbl) =>
      let sub := body % 4
      let r := body / 4
      if Nat.beq sub 0 then
        if b2SingleFastS7 p g (r % 16) then some (rest, tbl) else none
      else if Nat.beq sub 1 then
        if b2PairFastS7 p g (r % 16) ((r / 16) % 16) then some (rest, tbl) else none
      else if Nat.beq sub 2 then
        if b2FarkasCheckS7 p g 1 (unpackMaskDuals 0 20 r) then some (rest, tbl) else none
      else none
    | _ => none
  else if Nat.beq tag 2 then
    match state with
    | (.todo g :: rest, tbl) =>
      if b2FarkasCheckS7 p g (body % 16) (unpackSmallDuals 20 (body / 16)) then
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
      match expandSplitFastS7 p g maxPoly pd with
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
      match expandSplitFastS7 p g maxPoly pd with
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
        if b2FarkasCheckS7 p g (r % 4294967296) (unpackLargeDuals 20 (r / 4294967296)) then
          some (rest, tbl)
        else none
      | _ => none
    else if Nat.beq sub 1 then
      match state with
      | (.todo g :: rest, tbl) =>
        let maxPoly := r % 8
        let r1 := r / 8
        match expandSplitFastS7 p g maxPoly (some (r1 % 4294967296, unpackLargeDuals 20 (r1 / 4294967296))) with
        | none => none
        | some ch => some (pushTodos ch rest, tbl)
      | _ => none
    else if Nat.beq sub 2 then
      match state with
      | (.todo g :: rest, tbl) =>
        match expandSplitFastS7 p g (r % 8) none with
        | none => none
        | some ch => some (pushTodos ch rest, tbl)
      | _ => none
    else none

def checkPackedIsoDagChunkS7 (p : Nat) (arch : List (List (List Nat))) :
    List Nat → List DagFrame × CertMap → Option (List DagFrame × CertMap)
  | [], state => some state
  | w :: ws, state =>
    match runPackedIsoWordS7 p arch w state with
    | none => none
    | some state' => checkPackedIsoDagChunkS7 p arch ws state'

def checkPackedIsoDagS7 (p : Nat) (arch : List (List (List Nat)))
    (seedEntries : List (Nat × PackedGraph)) (root : Graph) (ps : List Nat) : Bool :=
  match checkPackedIsoDagChunkS7 p arch ps ([DagFrame.todo root], certMapOfPackedList seedEntries) with
  | some ([], _) => true
  | _ => false

theorem runSimpleIsoS7_eq_decode (p : Nat) (arch : List (List (List Nat)))
    (fuel : Nat) (body : Nat) (state : List DagFrame × CertMap) :
    runSimpleIsoS7 p fuel body state =
      checkProdIsoDagChunkS7 p arch (decodeSimpleIsoV2 fuel body) state := by
  induction fuel generalizing body state with
  | zero => rfl
  | succ fuel ih =>
    rcases state with ⟨st, tbl⟩
    simp only [runSimpleIsoS7, decodeSimpleIsoV2]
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
          · simp only [if_pos h1, checkProdIsoDagChunkS7]
            cases expandSplitFastS7 p g 99 none with
            | none => rfl
            | some ch => exact ih (body / 8) (pushTodos ch rest, tbl)
          · simp only [if_neg h1]
            by_cases h2 : Nat.beq (body % 8) 2 = true
            · simp only [if_pos h2, checkProdIsoDagChunkS7]
              split
              · exact ih (body / 8) (rest, tbl)
              · rfl
            · simp only [if_neg h2]
              by_cases h3 : Nat.beq (body % 8) 3 = true
              · simp only [if_pos h3, checkProdIsoDagChunkS7]
                split
                · exact ih (body / 8) (rest, tbl)
                · rfl
              · simp only [if_neg h3]
                by_cases h4 : Nat.beq (body % 8) 4 = true
                · simp only [if_pos h4, checkProdIsoDagChunkS7]
                · simp only [if_neg h4]
                  by_cases h5 : Nat.beq (body % 8) 5 = true
                  · simp only [if_pos h5, checkProdIsoDagChunkS7]
                    cases expandSplitFastS7 p g 3 none with
                    | none => rfl
                    | some ch => exact ih (body / 8) (pushTodos ch rest, tbl)
                  · simp only [if_neg h5]
                    by_cases h6 : Nat.beq (body % 8) 6 = true
                    · simp only [if_pos h6, checkProdIsoDagChunkS7]
                      cases expandSplitFastS7 p g 4 none with
                      | none => rfl
                      | some ch => exact ih (body / 8) (pushTodos ch rest, tbl)
                    · simp only [if_neg h6, checkProdIsoDagChunkS7]
                      cases expandSplitFastS7 p g 5 none with
                      | none => rfl
                      | some ch => exact ih (body / 8) (pushTodos ch rest, tbl)
        | commit slot g =>
          by_cases h1 : Nat.beq (body % 8) 1 = true
          · have h4 : Nat.beq (body % 8) 4 = false := by
              have := Nat.beq_eq.mp h1; rw [this]; rfl
            simp only [if_pos h1, h4, Bool.false_eq_true, ↓reduceIte, checkProdIsoDagChunkS7]
          · simp only [if_neg h1]
            by_cases h2 : Nat.beq (body % 8) 2 = true
            · have h4 : Nat.beq (body % 8) 4 = false := by
                have := Nat.beq_eq.mp h2; rw [this]; rfl
              simp only [if_pos h2, h4, Bool.false_eq_true, ↓reduceIte, checkProdIsoDagChunkS7]
            · simp only [if_neg h2]
              by_cases h3 : Nat.beq (body % 8) 3 = true
              · have h4 : Nat.beq (body % 8) 4 = false := by
                  have := Nat.beq_eq.mp h3; rw [this]; rfl
                simp only [if_pos h3, h4, Bool.false_eq_true, ↓reduceIte, checkProdIsoDagChunkS7]
              · simp only [if_neg h3]
                by_cases h4 : Nat.beq (body % 8) 4 = true
                · simp only [if_pos h4, checkProdIsoDagChunkS7]
                  exact ih (body / 8) (rest, tbl.set slot g)
                · simp only [if_neg h4]
                  by_cases h5 : Nat.beq (body % 8) 5 = true
                  · simp only [if_pos h5, checkProdIsoDagChunkS7]
                  · simp only [if_neg h5]
                    by_cases h6 : Nat.beq (body % 8) 6 = true
                    · simp only [if_pos h6, checkProdIsoDagChunkS7]
                    · simp only [if_neg h6, checkProdIsoDagChunkS7]

theorem runPackedIsoWordS7_eq_decodeIsoWordV2 (p : Nat) (arch : List (List (List Nat)))
    (w : Nat) (state : List DagFrame × CertMap) :
    runPackedIsoWordS7 p arch w state =
      checkProdIsoDagChunkS7 p arch (decodeIsoWordV2 w) state := by
  unfold runPackedIsoWordS7 decodeIsoWordV2
  dsimp only
  by_cases h0 : Nat.beq (w % 8) 0 = true
  · simp only [if_pos h0]
    exact runSimpleIsoS7_eq_decode p arch 20 (w / 8) state
  · simp only [if_neg h0]
    by_cases h1 : Nat.beq (w % 8) 1 = true
    · simp only [if_pos h1]
      by_cases hs0 : Nat.beq ((w / 8) % 4) 0 = true
      · simp only [if_pos hs0]
        rcases state with ⟨st, tbl⟩
        cases st with | nil => rfl | cons fr rest => cases fr <;> simp [checkProdIsoDagChunkS7]
      · simp only [if_neg hs0]
        by_cases hs1 : Nat.beq ((w / 8) % 4) 1 = true
        · simp only [if_pos hs1]
          rcases state with ⟨st, tbl⟩
          cases st with | nil => rfl | cons fr rest => cases fr <;> simp [checkProdIsoDagChunkS7]
        · simp only [if_neg hs1]
          by_cases hs2 : Nat.beq ((w / 8) % 4) 2 = true
          · simp only [if_pos hs2]
            rcases state with ⟨st, tbl⟩
            cases st with | nil => rfl | cons fr rest => cases fr <;> simp [checkProdIsoDagChunkS7]
          · simp only [if_neg hs2]
            rcases state with ⟨st, tbl⟩
            cases st with | nil => rfl | cons fr rest => cases fr <;> rfl
    · simp only [if_neg h1]
      by_cases h2 : Nat.beq (w % 8) 2 = true
      · simp only [if_pos h2]
        rcases state with ⟨st, tbl⟩
        cases st with | nil => rfl | cons fr rest => cases fr <;> simp [checkProdIsoDagChunkS7]
      · simp only [if_neg h2]
        by_cases h3 : Nat.beq (w % 8) 3 = true
        · simp only [if_pos h3]
          by_cases hk : Nat.beq ((w / 8 / 8) % 2) 0 = true
          · simp only [if_pos hk]
            rcases state with ⟨st, tbl⟩
            cases st with | nil => rfl | cons fr rest => cases fr with | commit _ _ => rfl | todo g => simp only [checkProdIsoDagChunkS7]
          · simp only [if_neg hk]
            rcases state with ⟨st, tbl⟩
            cases st with | nil => rfl | cons fr rest => cases fr with | commit _ _ => rfl | todo g => simp only [checkProdIsoDagChunkS7]
        · simp only [if_neg h3]
          by_cases h4 : Nat.beq (w % 8) 4 = true
          · simp only [if_pos h4]
            by_cases hk0 : Nat.beq ((w / 8 / 8) % 4) 0 = true
            · simp only [if_pos hk0]
              rcases state with ⟨st, tbl⟩
              cases st with | nil => rfl | cons fr rest => cases fr with | commit _ _ => rfl | todo g => simp only [checkProdIsoDagChunkS7]
            · simp only [if_neg hk0]
              by_cases hk1 : Nat.beq ((w / 8 / 8) % 4) 1 = true
              · simp only [if_pos hk1]
                rcases state with ⟨st, tbl⟩
                cases st with | nil => rfl | cons fr rest => cases fr with | commit _ _ => rfl | todo g => simp only [checkProdIsoDagChunkS7]
              · simp only [if_neg hk1]
                by_cases hk2 : Nat.beq ((w / 8 / 8) % 4) 2 = true
                · simp only [if_pos hk2]
                  rcases state with ⟨st, tbl⟩
                  cases st with | nil => rfl | cons fr rest => cases fr with | commit _ _ => rfl | todo g => simp only [checkProdIsoDagChunkS7]
                · simp only [if_neg hk2]
                  rcases state with ⟨st, tbl⟩
                  cases st with | nil => rfl | cons fr rest => cases fr with | commit _ _ => rfl | todo g => simp only [checkProdIsoDagChunkS7]
          · simp only [if_neg h4]
            by_cases h5 : Nat.beq (w % 8) 5 = true
            · simp only [if_pos h5]
              rcases state with ⟨st, tbl⟩
              cases st with | nil => rfl | cons fr rest => cases fr with | commit _ _ => rfl | todo g => simp only [checkProdIsoDagChunkS7]
            · simp only [if_neg h5]
              by_cases h6 : Nat.beq (w % 8) 6 = true
              · simp only [if_pos h6]
                rcases state with ⟨st, tbl⟩
                cases st with | nil => rfl | cons fr rest => cases fr with | commit _ _ => rfl | todo g => simp only [checkProdIsoDagChunkS7]
              · simp only [if_neg h6]
                by_cases hs0 : Nat.beq ((w / 8) % 4) 0 = true
                · simp only [if_pos hs0]
                  rcases state with ⟨st, tbl⟩
                  cases st with | nil => rfl | cons fr rest => cases fr <;> simp [checkProdIsoDagChunkS7]
                · simp only [if_neg hs0]
                  by_cases hs1 : Nat.beq ((w / 8) % 4) 1 = true
                  · simp only [if_pos hs1]
                    rcases state with ⟨st, tbl⟩
                    cases st with | nil => rfl | cons fr rest => cases fr with | commit _ _ => rfl | todo g => simp only [checkProdIsoDagChunkS7]
                  · simp only [if_neg hs1]
                    by_cases hs2 : Nat.beq ((w / 8) % 4) 2 = true
                    · simp only [if_pos hs2]
                      rcases state with ⟨st, tbl⟩
                      cases st with | nil => rfl | cons fr rest => cases fr with | commit _ _ => rfl | todo g => simp only [checkProdIsoDagChunkS7]
                    · simp only [if_neg hs2]
                      rcases state with ⟨st, tbl⟩
                      cases st with | nil => rfl | cons fr rest => cases fr <;> rfl

theorem checkPackedIsoDagChunkS7_eq_decode (p : Nat) (arch : List (List (List Nat)))
    (ps : List Nat) (state : List DagFrame × CertMap) :
    checkPackedIsoDagChunkS7 p arch ps state =
      checkProdIsoDagChunkS7 p arch (decodeIsoStepsV2 ps) state := by
  induction ps generalizing state with
  | nil => rfl
  | cons w ws ih =>
    simp only [checkPackedIsoDagChunkS7, decodeIsoStepsV2, List.flatMap_cons,
      checkProdIsoDagChunkS7_append, runPackedIsoWordS7_eq_decodeIsoWordV2]
    cases checkProdIsoDagChunkS7 p arch (decodeIsoWordV2 w) state with
    | none => rfl
    | some state' => exact ih state'

end Kepler.Graphs.TameTight
