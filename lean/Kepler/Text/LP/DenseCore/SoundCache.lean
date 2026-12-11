/-
  Kepler.Text.LP.DenseCore.SoundState — Semantic bridge for `DenseCore.Core`:
  - `toM25PS` zero-overhead equivalence to `M25.Fleet.Sound.PathStateValid`
  - `denseVal`, `DenseCacheValid`, `buildDenseCache_sound` (with all 14 alias equalities)
  - `DenseDynValid` & preservation across all 7 dynamic split types
  - `autoCloseBounds_geo_sound` (full geometric scalar-bound closing in O(nVars))

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/
import Kepler.Text.LP.DenseCore.SoundTree
import Kepler.Text.LP.DenseCore.SplitMixed
import Kepler.Text.LP.M25.Fleet.M25PathStateSound
import Kepler.Text.LP.M25.Fleet.M25CheckSoundM3Geo

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Kepler.Text.LP.DenseCore.Sound

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs listOfDarts findFaceDarts prevEl nextEl fList GoodList)
open Kepler.Graphs (fgraph)
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.RealConst
open Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge
open Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.TreeOKR2F
open Kepler.Text.LP.GeoCore.SplitTauPent
open Kepler.Text.LP.DenseCore.SplitMixed
open Kepler.Text.LP.DenseCore.Core
open Kepler.Text.LP.M25.Fleet.Sound (PathStateValid pathStateValid_root pathStateValid_stepQuad pathStateValid_stepPent
  mSatRX_tau_hi_gen mSatRX_edges_le3_gen)

/-! ## §1 Zero-Overhead `toM25PS` Equivalence to `M25.Fleet.Core.PathState` -/

def toM25PS (fs : DenseFaceState) : Kepler.Text.LP.M25.Fleet.Core.PathState :=
  ⟨fs.faces, fs.oldFlags, fs.flatEdges, fs.supEdges, fs.ge3Pairs, fs.geS8Pairs, fs.quad23s⟩

private theorem rot1_eq_m3 (f : List Nat) : rot1 f = Kepler.Text.LP.M3.Core.rot1 f := by
  cases f <;> rfl

private theorem listPairs_eq_m3 (f : List Nat) :
    Core.listPairs f = Kepler.Text.LP.M3.Core.listPairs f := by
  unfold Core.listPairs Kepler.Text.LP.M3.Core.listPairs; rw [rot1_eq_m3]

private theorem listPairs_eq_gd (f : List Nat) :
    Core.listPairs f = GraphData.listPairs f := by
  unfold Core.listPairs GraphData.listPairs
  cases f <;> rfl

private theorem pairEq_eq_m25 (a b : Nat × Nat) :
    Core.pairEq a b = Kepler.Text.LP.M25.Fleet.Core.pairEq a b := rfl

private theorem uPairEq_eq_m25 (a b : Nat × Nat) :
    Core.uPairEq a b = Kepler.Text.LP.M25.Fleet.Core.upairEq a b := rfl

theorem inPairs_eq_m25 (ps : List (Nat × Nat)) (d : Nat × Nat) :
    Core.inPairs ps d = Kepler.Text.LP.M25.Fleet.Core.inPairs ps d := rfl

private theorem inDarts_eq_m25 (ds : List (Nat × Nat)) (d : Nat × Nat) :
    Core.inDarts ds d = Kepler.Text.LP.M25.Fleet.Core.inDarts ds d := rfl

private theorem idxOfDartAux_eq_m25 (d : Nat × Nat) (i : Nat) (s : List (Nat × Nat)) :
    Core.idxOfDartAux d i s = Kepler.Text.LP.M25.Fleet.Core.idxOfDartAux d i s := by
  induction s generalizing i with
  | nil => rfl
  | cons x xs ih =>
    unfold Core.idxOfDartAux Kepler.Text.LP.M25.Fleet.Core.idxOfDartAux
    rw [pairEq_eq_m25, ih]

private theorem listOfDartsCore_eq_m25 (L : List (List Nat)) :
    Core.listOfDartsCore L = Kepler.Text.LP.M25.Fleet.Core.listOfDartsCore L := by
  unfold Core.listOfDartsCore Kepler.Text.LP.M25.Fleet.Core.listOfDartsCore
  congr 1

private theorem findFaceDartsCore_eq_m25 (L : List (List Nat)) (d : Nat × Nat) :
    Core.findFaceDartsCore L d = Kepler.Text.LP.M25.Fleet.Core.findFaceDartsCore L d := by
  unfold Core.findFaceDartsCore Kepler.Text.LP.M25.Fleet.Core.findFaceDartsCore
  rw [listPairs_eq_m3]
  congr 1

private theorem prevElCore_eq_m25 (s : List (Nat × Nat)) (x : Nat × Nat) :
    Core.prevElCore s x = Kepler.Text.LP.M25.Fleet.Core.prevElCore s x := by
  unfold Core.prevElCore Kepler.Text.LP.M25.Fleet.Core.prevElCore
  rw [inDarts_eq_m25, idxOfDartAux_eq_m25]

private theorem nextElCore_eq_m25 (s : List (Nat × Nat)) (x : Nat × Nat) :
    Core.nextElCore s x = Kepler.Text.LP.M25.Fleet.Core.nextElCore s x := by
  unfold Core.nextElCore Kepler.Text.LP.M25.Fleet.Core.nextElCore
  rw [idxOfDartAux_eq_m25]

private theorem fListCore_eq_m25 (L : List (List Nat)) (d : Nat × Nat) :
    Core.fListCore L d = Kepler.Text.LP.M25.Fleet.Core.fListCore L d := by
  unfold Core.fListCore Kepler.Text.LP.M25.Fleet.Core.fListCore
  rw [findFaceDartsCore_eq_m25, nextElCore_eq_m25]

private theorem u2rotLCore_eq_m25 (l : List Nat) (k : Nat) :
    Core.u2rotLCore l k = Kepler.Text.LP.M25.Fleet.Core.u2rotLCore l k := by
  cases l <;> rfl

private theorem u2splitFacesAtCore_eq_m25 (L : List (List Nat)) (d : Nat × Nat) :
    Core.u2splitFacesAtCore L d = Kepler.Text.LP.M25.Fleet.Core.u2splitFacesAtCore L d := by
  induction L with
  | nil => rfl
  | cons f rest ih =>
    unfold Core.u2splitFacesAtCore Kepler.Text.LP.M25.Fleet.Core.u2splitFacesAtCore
    dsimp only
    rw [listPairs_eq_m3, inDarts_eq_m25, idxOfDartAux_eq_m25, u2rotLCore_eq_m25, ih]

private theorem splitOldFlagsCore_eq_m25 (L : List (List Nat)) (o : List Bool) (d : Nat × Nat) :
    Core.splitOldFlagsCore L o d = Kepler.Text.LP.M25.Fleet.Core.splitOldFlagsCore L o d := by
  induction L generalizing o with
  | nil => rfl
  | cons f rest ih =>
    cases o with
    | nil => rfl
    | cons b bs =>
      unfold Core.splitOldFlagsCore Kepler.Text.LP.M25.Fleet.Core.splitOldFlagsCore
      dsimp only
      rw [listPairs_eq_m3, inDarts_eq_m25, ih]

private theorem isOldFaceAtDart_eq_m25 (fs : DenseFaceState) (d : Nat × Nat) :
    Core.isOldFaceAtDart fs d = Kepler.Text.LP.M25.Fleet.Core.isOldFaceAtDart (toM25PS fs) d := by
  unfold Core.isOldFaceAtDart Kepler.Text.LP.M25.Fleet.Core.isOldFaceAtDart
  change Core.isOldFaceAtDart.go d fs.faces fs.oldFlags =
    Kepler.Text.LP.M25.Fleet.Core.isOldFaceAtDart.go d fs.faces fs.oldFlags
  generalize fs.faces = L; generalize fs.oldFlags = o
  induction L generalizing o with
  | nil => rfl
  | cons f rest ih =>
    cases o with
    | nil => rfl
    | cons b bs =>
      unfold Core.isOldFaceAtDart.go Kepler.Text.LP.M25.Fleet.Core.isOldFaceAtDart.go
      rw [listPairs_eq_m3, inDarts_eq_m25, ih]

theorem edgeClass_eq_m25 (fs : DenseFaceState) (d : Nat × Nat) :
    Core.edgeClass fs d = Kepler.Text.LP.M25.Fleet.Core.edgeClass (toM25PS fs) d := rfl

theorem isQuad23Diag_eq_m25 (fs : DenseFaceState) (d : Nat × Nat) :
    Core.isQuad23Diag fs d = Kepler.Text.LP.M25.Fleet.Core.isQuad23Diag (toM25PS fs) d := rfl

theorem isQuad23Apex_eq_m25 (fs : DenseFaceState) (d nextD : Nat × Nat) :
    Core.isQuad23Apex fs d nextD = Kepler.Text.LP.M25.Fleet.Core.isQuad23Apex (toM25PS fs) d nextD := rfl

theorem isQuad4Face_eq_m25 (fs : DenseFaceState) (f : List Nat) :
    Core.isQuad4Face fs f = Kepler.Text.LP.M25.Fleet.Core.isQuad4Face (toM25PS fs) f := rfl

theorem isPent0Face_eq_m25 (fs : DenseFaceState) (f : List Nat) :
    Core.isPent0Face fs f = Kepler.Text.LP.M25.Fleet.Core.isPent0Face (toM25PS fs) f := rfl

theorem isPent1Face_eq_m25 (fs : DenseFaceState) (d prevD nextD : Nat × Nat) (f : List Nat)
    (di : Kepler.Text.LP.M3.Core.DartInfo) (hp : di.prevD = prevD) (hn : di.nextD = nextD) :
    Core.isPent1Face fs d prevD nextD f =
      Kepler.Text.LP.M25.Fleet.Core.isPent1Face (toM25PS fs) d di f := by
  subst hp; subst hn; rfl

theorem toM25PS_root (faces : List (List Nat)) :
    toM25PS (DenseFaceState.root faces) = Kepler.Text.LP.M25.Fleet.Core.PathState.root faces := rfl

theorem toM25PS_stepQuad (fs : DenseFaceState) (v0 v1 v2 v3 kid : Nat) :
    toM25PS (fs.stepQuad v0 v1 v2 v3 kid) = (toM25PS fs).stepQuad v0 v1 v2 v3 kid := by
  unfold DenseFaceState.stepQuad Kepler.Text.LP.M25.Fleet.Core.PathState.stepQuad toM25PS
  cases kid with
  | zero => simp [u2splitFacesAtCore_eq_m25, splitOldFlagsCore_eq_m25]
  | succ k => cases k with
    | zero => simp [u2splitFacesAtCore_eq_m25, splitOldFlagsCore_eq_m25]
    | succ k => cases k with
      | zero => simp [u2splitFacesAtCore_eq_m25, splitOldFlagsCore_eq_m25]
      | succ k => cases k with
        | zero => simp [u2splitFacesAtCore_eq_m25, splitOldFlagsCore_eq_m25]
        | succ _ => rfl

theorem toM25PS_stepPent (fs : DenseFaceState) (v0 v1 v2 v3 v4 kid : Nat) :
    toM25PS (fs.stepPent v0 v1 v2 v3 v4 kid) = (toM25PS fs).stepPent v0 v1 v2 v3 v4 kid := by
  unfold DenseFaceState.stepPent Kepler.Text.LP.M25.Fleet.Core.PathState.stepPent toM25PS
  match kid with
  | 0 => rfl
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
    simp [u2splitFacesAtCore_eq_m25, splitOldFlagsCore_eq_m25]
  | _ + 10 =>
    simp [u2splitFacesAtCore_eq_m25, splitOldFlagsCore_eq_m25]

theorem checkQuadNode_eq_m25 (fs : DenseFaceState) (v0 v1 v2 v3 : Nat) :
    Core.checkQuadNode fs v0 v1 v2 v3 =
      Kepler.Text.LP.M25.Fleet.Core.checkQuadNode (toM25PS fs) v0 v1 v2 v3 := by
  unfold Core.checkQuadNode Kepler.Text.LP.M25.Fleet.Core.checkQuadNode
  simp only [listOfDartsCore_eq_m25, findFaceDartsCore_eq_m25, inDarts_eq_m25,
    prevElCore_eq_m25, fListCore_eq_m25, isOldFaceAtDart_eq_m25, pairEq_eq_m25, toM25PS]

theorem checkPentCut2_eq_m25 (L : List (List Nat)) (d1 d2 p1 p2 p3 : Nat × Nat) :
    Core.checkPentCut2 L d1 d2 p1 p2 p3 =
      Kepler.Text.LP.M25.Fleet.Core.checkPentCut2 L d1 d2 p1 p2 p3 := by
  unfold Core.checkPentCut2 Kepler.Text.LP.M25.Fleet.Core.checkPentCut2
  simp only [u2splitFacesAtCore_eq_m25, findFaceDartsCore_eq_m25, listOfDartsCore_eq_m25,
    inDarts_eq_m25, prevElCore_eq_m25, pairEq_eq_m25]

theorem checkPentNode_eq_m25 (fs : DenseFaceState) (v0 v1 v2 v3 v4 : Nat) :
    Core.checkPentNode fs v0 v1 v2 v3 v4 =
      Kepler.Text.LP.M25.Fleet.Core.checkPentNode (toM25PS fs) v0 v1 v2 v3 v4 := by
  unfold Core.checkPentNode Kepler.Text.LP.M25.Fleet.Core.checkPentNode
  simp only [listOfDartsCore_eq_m25, findFaceDartsCore_eq_m25, inDarts_eq_m25,
    prevElCore_eq_m25, checkPentCut2_eq_m25, isOldFaceAtDart_eq_m25, pairEq_eq_m25, toM25PS]

/-! ## §2 `denseVal` & 14 Canonical Alias Equalities on `LpGeoState` -/

/-- Semantic valuation of dense variable index `id ∈ [0, dgc.nVars)` on `st`. -/
noncomputable def denseVal (st : LpGeoState) (dgc : DenseGraphCache) (id : Nat) : ℝ :=
  if id < dgc.nE then st.ctx.P (.inl (.yn (dgc.elems.getD id 0)))
  else if id < dgc.baseRho then st.ctx.P (.inl (.ln (dgc.elems.getD (id - dgc.baseLn) 0)))
  else if id < dgc.baseYe then st.ctx.P (.inl (.rho (dgc.elems.getD (id - dgc.baseRho) 0)))
  else if id < dgc.baseSol then
    let e := dgc.edges.getD (id - dgc.baseYe) (0, 0)
    dist (st.ctx.h e.1) (st.ctx.h e.2)
  else if id < dgc.baseTau then st.ctx.P (.inl (.sol (id - dgc.baseSol)))
  else if id < dgc.baseAz then st.ctx.P (.inl (.tau (id - dgc.baseTau)))
  else if id < dgc.baseRh then st.ctx.P (.inl (.azim (dr st.ctx.gdata (id - dgc.baseAz))))
  else if id < dgc.nVars then st.ctx.P (.inl (.rhazim (dr st.ctx.gdata (id - dgc.baseRh))))
  else 0

theorem dart_alias_eqs (st : LpGeoState) {d : Nat × Nat} (hd : d ∈ listOfDarts st.ctx.L) :
    st.ctx.P (.inl (.y1 d)) = st.ctx.P (.inl (.yn d.1)) ∧
    st.ctx.P (.inl (.y2 d)) = st.ctx.P (.inl (.yn d.2)) ∧
    st.ctx.P (.inl (.y3 d)) = st.ctx.P (.inl (.yn (st.ctx.gdata.prevDart d).1)) ∧
    st.ctx.P (.inl (.y4 d)) = dist (st.ctx.h (st.ctx.gdata.nextDart d).1) (st.ctx.h (st.ctx.gdata.nextDart d).2) ∧
    st.ctx.P (.inl (.y5 d)) = dist (st.ctx.h (st.ctx.gdata.prevDart d).1) (st.ctx.h (st.ctx.gdata.prevDart d).2) ∧
    st.ctx.P (.inl (.y6 d)) = dist (st.ctx.h d.1) (st.ctx.h d.2) ∧
    st.ctx.P (.azim2 d) = st.ctx.P (.inl (.azim (st.ctx.gdata.nextDart d))) ∧
    st.ctx.P (.azim3 d) = st.ctx.P (.inl (.azim (st.ctx.gdata.prevDart d))) ∧
    st.ctx.P (.rhazim2 d) = st.ctx.P (.inl (.rhazim (st.ctx.gdata.nextDart d))) ∧
    st.ctx.P (.rhazim3 d) = st.ctx.P (.inl (.rhazim (st.ctx.gdata.prevDart d))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show y1Fan (st.ctx.g d) = lpynFan (st.ctx.h d.1); unfold y1Fan lpynFan; rw [st.ctx.hgdec]
  · show y2Fan (st.ctx.g d) = lpynFan (st.ctx.h d.2); unfold y2Fan lpynFan; rw [st.ctx.hgdec]
  · show y3Fan st.ctx.V st.ctx.E (st.ctx.g d) = lpynFan (st.ctx.h (st.ctx.gdata.prevDart d).1)
    unfold y3Fan lpynFan; rw [← st.ctx.g_prevDart hd, st.ctx.hgdec]
  · show y4Fan st.ctx.V st.ctx.E (st.ctx.g d) = _
    unfold y4Fan; rw [← st.ctx.g_nextDart hd, st.ctx.hgdec]
  · show y5Fan st.ctx.V st.ctx.E (st.ctx.g d) = _
    unfold y5Fan; rw [← st.ctx.g_prevDart hd, st.ctx.hgdec]
  · show y6Fan (st.ctx.g d) = _; unfold y6Fan; rw [st.ctx.hgdec]
  · show lpazim2Fan st.ctx.V st.ctx.E (st.ctx.g d) = azimDart st.ctx.V st.ctx.E (st.ctx.g (st.ctx.gdata.nextDart d))
    unfold lpazim2Fan; rw [← st.ctx.g_nextDart hd]
  · show lpazim3Fan st.ctx.V st.ctx.E (st.ctx.g d) = azimDart st.ctx.V st.ctx.E (st.ctx.g (st.ctx.gdata.prevDart d))
    unfold lpazim3Fan; rw [← st.ctx.g_prevDart hd]
  · show lprhazim2Fan st.ctx.V st.ctx.E (st.ctx.g d) = lprhazimFan st.ctx.V st.ctx.E (st.ctx.g (st.ctx.gdata.nextDart d))
    unfold lprhazim2Fan; rw [← st.ctx.g_nextDart hd]
  · show lprhazim3Fan st.ctx.V st.ctx.E (st.ctx.g d) = lprhazimFan st.ctx.V st.ctx.E (st.ctx.g (st.ctx.gdata.prevDart d))
    unfold lprhazim3Fan; rw [← st.ctx.g_prevDart hd]

theorem dart_next_prev_mem' (st : LpGeoState) {d : Nat × Nat} (hd : d ∈ listOfDarts st.ctx.L) :
    st.ctx.gdata.nextDart d ∈ listOfDarts st.ctx.L ∧
    st.ctx.gdata.prevDart d ∈ listOfDarts st.ctx.L := by
  obtain ⟨ps', hps', hdm⟩ := List.mem_flatten.mp hd
  obtain ⟨fL, hfL, rfl⟩ := List.mem_map.mp hps'
  have hff := Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL hdm
  constructor
  · change ({ faces := st.ctx.L } : GraphData).nextDart d ∈ listOfDarts st.ctx.L
    rw [graphData_nextDart_eq_fList hd]
    exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL, by rw [fList, hff]; exact nextEl_mem_of_mem hdm⟩
  · change ({ faces := st.ctx.L } : GraphData).prevDart d ∈ listOfDarts st.ctx.L
    rw [graphData_prevDart_eq_prevEl hd]
    exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL, by rw [hff]; exact prevEl_mem_of_mem hdm⟩

theorem dart_opp_mem' (st : LpGeoState) {d : Nat × Nat} (hd : d ∈ listOfDarts st.ctx.L) :
    oppDart d ∈ listOfDarts st.ctx.L :=
  st.ctx.hL.2.2 d hd

theorem nextDart_prevDart_eq (g : GraphData) (hnd : g.darts.Nodup) {d : Nat × Nat} (hd : d ∈ g.darts) :
    g.nextDart (g.prevDart d) = d := by
  obtain ⟨ps, hps, hdm⟩ := List.mem_flatten.mp hd
  obtain ⟨fi, hfi, rfl⟩ := List.getElem_of_mem hps
  have hnd_pl : (g.pairLists[fi]).Nodup := (List.nodup_flatten.mp hnd).1 _ (List.getElem_mem hfi)
  obtain ⟨pos, hpos, hdeq⟩ := List.getElem_of_mem hdm
  have hfo : ∀ x ∈ g.pairLists[fi], g.faceOf x = fi := by
    intro x hx
    unfold GraphData.faceOf
    have hfind : g.pairLists.findIdx? (fun f => f.contains x) = some fi := by
      rw [List.findIdx?_eq_some_iff_getElem]
      refine ⟨hfi, List.contains_iff_mem.mpr hx, fun j hj => ?_⟩
      by_contra hne
      have ht : g.pairLists[j].contains x = true := by cases hc : g.pairLists[j].contains x <;> simp_all
      have hpw := (List.nodup_flatten.mp hnd).2
      have hdisj := List.pairwise_iff_getElem.mp hpw j fi (Nat.lt_trans hj hfi) hfi hj
      exact hdisj (List.contains_iff_mem.mp ht) hx
    rw [hfind]; rfl
  have hgetD : g.pairLists.getD fi [] = g.pairLists[fi] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi, Option.getD_some]
  have hlen_pos : 0 < g.pairLists[fi].length := by omega
  have hpos_d : g.posInFace d = pos := by
    unfold GraphData.posInFace; rw [hfo d hdm, hgetD, ← hdeq]
    exact List.Nodup.idxOf_getElem hnd_pl pos hpos
  set prevPos := (pos + g.pairLists[fi].length - 1) % g.pairLists[fi].length
  have hprev_lt : prevPos < g.pairLists[fi].length := Nat.mod_lt _ hlen_pos
  have hprev_eq : g.prevDart d = g.pairLists[fi][prevPos] := by
    unfold GraphData.prevDart; dsimp only; rw [hfo d hdm, hgetD, hpos_d]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hprev_lt, Option.getD_some]
  have hprev_mem : g.prevDart d ∈ g.pairLists[fi] := hprev_eq ▸ List.getElem_mem hprev_lt
  have hpos_prev : g.posInFace (g.prevDart d) = prevPos := by
    unfold GraphData.posInFace; rw [hfo _ hprev_mem, hgetD, hprev_eq]
    exact List.Nodup.idxOf_getElem hnd_pl prevPos hprev_lt
  unfold GraphData.nextDart; dsimp only; rw [hfo _ hprev_mem, hgetD, hpos_prev]
  have hwrap : (prevPos + 1) % g.pairLists[fi].length = pos := by
    show ((pos + g.pairLists[fi].length - 1) % g.pairLists[fi].length + 1) % g.pairLists[fi].length = pos
    rw [Nat.mod_add_mod]
    have : pos + g.pairLists[fi].length - 1 + 1 = pos + g.pairLists[fi].length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hpos]
  rw [hwrap, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some, hdeq]

/-! ## §3 `DenseCacheValid` & `buildDenseCache_sound` -/

structure DenseCacheValid (st : LpGeoState) (fs : DenseFaceState) (dgc : DenseGraphCache) : Prop where
  faces_eq     : st.ctx.L = fs.faces
  nE_eq        : dgc.nE = st.ctx.gdata.elements.length
  nF_eq        : dgc.nF = st.ctx.gdata.faces.length
  nD_eq        : dgc.nD = st.ctx.gdata.darts.length
  nD3_eq       : dgc.nD3 = (st.ctx.gdata.dartsK 3).length
  nD4_eq       : dgc.nD4 = (st.ctx.gdata.dartsK 4).length
  nD5_eq       : dgc.nD5 = (st.ctx.gdata.dartsK 5).length
  nD6_eq       : dgc.nD6 = (st.ctx.gdata.dartsK 6).length
  nE_lt        : dgc.nE ≤ 31
  nEd_lt       : dgc.nEd ≤ 63
  nF_lt        : dgc.nF < 32
  nD_lt        : dgc.nD ≤ 127
  nVars_le     : dgc.nVars ≤ 512
  baseLn_eq    : dgc.baseLn = dgc.nE
  baseRho_eq   : dgc.baseRho = dgc.baseLn + dgc.nE
  baseYe_eq    : dgc.baseYe = dgc.baseRho + dgc.nE
  baseSol_eq   : dgc.baseSol = dgc.baseYe + dgc.nEd
  baseTau_eq   : dgc.baseTau = dgc.baseSol + dgc.nF
  baseAz_eq    : dgc.baseAz = dgc.baseTau + dgc.nF
  baseRh_eq    : dgc.baseRh = dgc.baseAz + dgc.nD
  nVars_eq     : dgc.nVars = dgc.baseRh + dgc.nD
  elems_eq     : dgc.elems = st.ctx.gdata.elements
  elems_lt     : ∀ v ∈ dgc.elems, v < 32
  elemMask_iff : ∀ v : Nat, bitTest dgc.elemMask v = true ↔ v ∈ st.ctx.gdata.elements
  edges_len    : dgc.edges.length = dgc.nEd
  edgeClasses_eq : dgc.edgeClasses = dgc.edges.map (fun e => Core.edgeClass fs e)
  edges_mem    : ∀ ei < dgc.nEd, ∃ d ∈ st.ctx.gdata.darts,
    let e := dgc.edges.getD ei (0, 0)
    (e.1 = d.1 ∧ e.2 = d.2) ∨ (e.1 = d.2 ∧ e.2 = d.1)
  edgeIdx_spec : ∀ {u v : Nat} {ei : Nat}, u < 32 → v < 32 →
    dgc.edgeIdxTree.get? 4 (pairKey u v) = some ei →
    ei < dgc.nEd ∧
    let e := dgc.edges.getD ei (0, 0)
    ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u))
  rawByPair_spec : ∀ {u v : Nat} {rd : RawDart}, u < 32 → v < 32 →
    dgc.rawByPair.get? 4 (pairKey u v) = some rd →
    rd.d = (u, v) ∧ (u, v) ∈ st.ctx.gdata.darts ∧
    rd.fi = st.ctx.gdata.faceOf (u, v) ∧ rd.fi < dgc.nF ∧
    rd.flen = (st.ctx.gdata.faces.getD rd.fi []).length ∧
    rd.nextD = st.ctx.gdata.nextDart (u, v) ∧
    rd.prevD = st.ctx.gdata.prevDart (u, v)
  nodeInfo_spec : ∀ (i : Nat) (hi : i < dgc.nE),
    let ni := dgc.nodeInfoTree.getD 2 i defaultNodeInfo
    let v := el st.ctx.gdata i
    ni.v = v ∧ ni.ynId < dgc.nVars ∧ ni.lnId < dgc.nVars ∧ ni.rhoId < dgc.nVars ∧
    denseVal st dgc ni.ynId = st.ctx.P (.inl (.yn v)) ∧
    denseVal st dgc ni.lnId = st.ctx.P (.inl (.ln v)) ∧
    denseVal st dgc ni.rhoId = st.ctx.P (.inl (.rho v)) ∧
    (∀ k ∈ ni.azimIds, k < dgc.nVars) ∧
    (∀ k ∈ ni.rhazimIds, k < dgc.nVars) ∧
    (ni.azimIds.map (denseVal st dgc)).sum = ((st.ctx.gdata.nodeDarts v).map (fun d => st.ctx.P (.inl (.azim d)))).sum ∧
    (ni.rhazimIds.map (denseVal st dgc)).sum = ((st.ctx.gdata.nodeDarts v).map (fun d => st.ctx.P (.inl (.rhazim d)))).sum
  faceInfo_spec : ∀ (i : Nat) (hi : i < dgc.nF),
    let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
    fi.flen = (st.ctx.gdata.faces.getD i []).length ∧
    fi.isOld = fs.oldFlags.getD i false ∧
    fi.solId < dgc.nVars ∧ fi.tauId < dgc.nVars ∧
    denseVal st dgc fi.solId = st.ctx.P (.inl (.sol i)) ∧
    denseVal st dgc fi.tauId = st.ctx.P (.inl (.tau i)) ∧
    (∀ k ∈ fi.azimIds, k < dgc.nVars) ∧
    (∀ k ∈ fi.rhazimIds, k < dgc.nVars) ∧
    (fi.azimIds.map (denseVal st dgc)).sum = ((pk st.ctx.gdata i).map (fun d => st.ctx.P (.inl (.azim d)))).sum ∧
    (fi.rhazimIds.map (denseVal st dgc)).sum = ((pk st.ctx.gdata i).map (fun d => st.ctx.P (.inl (.rhazim d)))).sum
  dartInfo_spec : ∀ (i : Nat) (hi : i < dgc.nD),
    let di := dgc.dartInfoTree.getD 3 i defaultDartInfo
    let d := dr st.ctx.gdata i
    di.d = d ∧ di.fi = st.ctx.gdata.faceOf d ∧ di.isOld = fs.oldFlags.getD di.fi false ∧
    di.v1 = d.1 ∧ di.v1 < 32 ∧
    di.y1Id < dgc.nVars ∧ di.y2Id < dgc.nVars ∧ di.y3Id < dgc.nVars ∧
    di.y5Id < dgc.nVars ∧ di.y6Id < dgc.nVars ∧ di.azId < dgc.nVars ∧ di.rhId < dgc.nVars ∧
    denseVal st dgc di.y1Id = st.ctx.P (.inl (.y1 d)) ∧
    denseVal st dgc di.y2Id = st.ctx.P (.inl (.y2 d)) ∧
    denseVal st dgc di.y3Id = st.ctx.P (.inl (.y3 d)) ∧
    denseVal st dgc di.y5Id = st.ctx.P (.inl (.y5 d)) ∧
    denseVal st dgc di.y6Id = st.ctx.P (.inl (.y6 d)) ∧
    denseVal st dgc di.azId = st.ctx.P (.inl (.azim d)) ∧
    denseVal st dgc di.rhId = st.ctx.P (.inl (.rhazim d)) ∧
    di.e5Cls = Core.edgeClass fs (st.ctx.gdata.prevDart d) ∧
    di.e6Cls = Core.edgeClass fs d ∧
    di.diagGeS8 = Core.inPairs fs.geS8Pairs (d.2, (st.ctx.gdata.prevDart d).1) ∧
    di.flen = (st.ctx.gdata.faces.getD di.fi []).length
  dk3_spec : ∀ (i : Nat) (hi : i < dgc.nD3),
    let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
    let d := dk st.ctx.gdata 3 i
    let nxt := st.ctx.gdata.nextDart d
    let prv := st.ctx.gdata.prevDart d
    let oppNxt := st.ctx.gdata.nextDart (oppDart d)
    let yapex := st.ctx.gdata.prevDart (oppDart nxt)
    d3.fi = st.ctx.gdata.faceOf d ∧ d3.fi < dgc.nF ∧
    d3.isOld = fs.oldFlags.getD d3.fi false ∧
    d3.v1 = d.1 ∧ d3.v2 = d.2 ∧ d3.v3 = prv.1 ∧
    d3.v1 < 32 ∧ d3.v2 < 32 ∧ d3.v3 < 32 ∧
    d3.e4i < dgc.nEd ∧ d3.e5i < dgc.nEd ∧ d3.e6i < dgc.nEd ∧
    (let e := dgc.edges.getD d3.e4i (0, 0); (e.1 = nxt.1 ∧ e.2 = nxt.2) ∨ (e.1 = nxt.2 ∧ e.2 = nxt.1)) ∧
    (let e := dgc.edges.getD d3.e5i (0, 0); (e.1 = prv.1 ∧ e.2 = prv.2) ∨ (e.1 = prv.2 ∧ e.2 = prv.1)) ∧
    (let e := dgc.edges.getD d3.e6i (0, 0); (e.1 = d.1 ∧ e.2 = d.2) ∨ (e.1 = d.2 ∧ e.2 = d.1)) ∧
    d3.e4Cls = Core.edgeClass fs nxt ∧ d3.e5Cls = Core.edgeClass fs prv ∧ d3.e6Cls = Core.edgeClass fs d ∧
    d3.y1Id < dgc.nVars ∧ d3.y2Id < dgc.nVars ∧ d3.y3Id < dgc.nVars ∧
    d3.y4Id < dgc.nVars ∧ d3.y5Id < dgc.nVars ∧ d3.y6Id < dgc.nVars ∧
    d3.az1Id < dgc.nVars ∧ d3.az2Id < dgc.nVars ∧ d3.az3Id < dgc.nVars ∧
    d3.rh1Id < dgc.nVars ∧ d3.rh2Id < dgc.nVars ∧ d3.rh3Id < dgc.nVars ∧
    d3.solId < dgc.nVars ∧ d3.tauId < dgc.nVars ∧
    d3.oppNextY2Id < dgc.nVars ∧ d3.oppNextY6Id < dgc.nVars ∧ d3.oppNextAzId < dgc.nVars ∧
    d3.yapexY5Id < dgc.nVars ∧ d3.yapexY6Id < dgc.nVars ∧
    denseVal st dgc d3.y1Id = st.ctx.P (.inl (.y1 d)) ∧
    denseVal st dgc d3.y2Id = st.ctx.P (.inl (.y2 d)) ∧
    denseVal st dgc d3.y3Id = st.ctx.P (.inl (.y3 d)) ∧
    denseVal st dgc d3.y4Id = st.ctx.P (.inl (.y4 d)) ∧
    denseVal st dgc d3.y5Id = st.ctx.P (.inl (.y5 d)) ∧
    denseVal st dgc d3.y6Id = st.ctx.P (.inl (.y6 d)) ∧
    denseVal st dgc d3.y6Id = st.ctx.P (.inl (.y4 prv)) ∧
    denseVal st dgc d3.az1Id = st.ctx.P (.inl (.azim d)) ∧
    denseVal st dgc d3.az2Id = st.ctx.P (.azim2 d) ∧
    denseVal st dgc d3.az3Id = st.ctx.P (.azim3 d) ∧
    denseVal st dgc d3.rh1Id = st.ctx.P (.inl (.rhazim d)) ∧
    denseVal st dgc d3.rh2Id = st.ctx.P (.rhazim2 d) ∧
    denseVal st dgc d3.rh3Id = st.ctx.P (.rhazim3 d) ∧
    denseVal st dgc d3.solId = st.ctx.P (.inl (.sol (st.ctx.gdata.faceOf d))) ∧
    denseVal st dgc d3.tauId = st.ctx.P (.inl (.tau (st.ctx.gdata.faceOf d))) ∧
    denseVal st dgc d3.oppNextY2Id = st.ctx.P (.inl (.y2 oppNxt)) ∧
    denseVal st dgc d3.oppNextY6Id = st.ctx.P (.inl (.y6 oppNxt)) ∧
    denseVal st dgc d3.oppNextAzId = st.ctx.P (.inl (.azim oppNxt)) ∧
    denseVal st dgc d3.yapexY5Id = st.ctx.P (.inl (.y5 yapex)) ∧
    denseVal st dgc d3.yapexY6Id = st.ctx.P (.inl (.y6 yapex)) ∧
    d3.isQuad23Diag = Core.isQuad23Diag fs d ∧
    d3.isQuad23Apex = Core.isQuad23Apex fs d nxt
  dk4_spec : ∀ (i : Nat) (hi : i < dgc.nD4),
    let d4 := dgc.dk4Tree.getD 3 i defaultD4Info
    let d := dk st.ctx.gdata 4 i
    let nxt := st.ctx.gdata.nextDart d
    let prv := st.ctx.gdata.prevDart d
    d4.fi = st.ctx.gdata.faceOf d ∧ d4.fi < dgc.nF ∧
    d4.isOld = fs.oldFlags.getD d4.fi false ∧
    d4.y1Id < dgc.nVars ∧ d4.y2Id < dgc.nVars ∧ d4.y3Id < dgc.nVars ∧
    d4.y5Id < dgc.nVars ∧ d4.y6Id < dgc.nVars ∧
    d4.y5PrevId < dgc.nVars ∧ d4.y6PrevId < dgc.nVars ∧
    d4.y5NextId < dgc.nVars ∧ d4.y6NextId < dgc.nVars ∧
    d4.azId < dgc.nVars ∧ d4.tauId < dgc.nVars ∧
    denseVal st dgc d4.y1Id = st.ctx.P (.inl (.y1 d)) ∧
    denseVal st dgc d4.y2Id = st.ctx.P (.inl (.y2 d)) ∧
    denseVal st dgc d4.y3Id = st.ctx.P (.inl (.y3 d)) ∧
    denseVal st dgc d4.y5Id = st.ctx.P (.inl (.y5 d)) ∧
    denseVal st dgc d4.y6Id = st.ctx.P (.inl (.y6 d)) ∧
    denseVal st dgc d4.y5PrevId = st.ctx.P (.inl (.y5 prv)) ∧
    denseVal st dgc d4.y6PrevId = st.ctx.P (.inl (.y6 prv)) ∧
    denseVal st dgc d4.y5NextId = st.ctx.P (.inl (.y5 nxt)) ∧
    denseVal st dgc d4.y6NextId = st.ctx.P (.inl (.y6 nxt)) ∧
    denseVal st dgc d4.azId = st.ctx.P (.inl (.azim d)) ∧
    denseVal st dgc d4.tauId = st.ctx.P (.inl (.tau (st.ctx.gdata.faceOf d))) ∧
    d4.e5Cls = Core.edgeClass fs prv ∧ d4.e6Cls = Core.edgeClass fs d ∧
    d4.diagGe3 = Core.inPairs fs.ge3Pairs (d.2, prv.1) ∧
    d4.diagGeS8 = Core.inPairs fs.geS8Pairs (d.2, prv.1) ∧
    d4.isQuad4 = Core.isQuad4Face fs (st.ctx.gdata.faces.getD d4.fi []) ∧
    d4.isPent1 = Core.isPent1Face fs d prv nxt (st.ctx.gdata.faces.getD d4.fi [])
  dk5_spec : ∀ (i : Nat) (hi : i < dgc.nD5),
    let d5 := dgc.dk5Tree.getD 3 i defaultD5Info
    let d := dk st.ctx.gdata 5 i
    d5.fi = st.ctx.gdata.faceOf d ∧ d5.fi < dgc.nF ∧
    d5.isOld = fs.oldFlags.getD d5.fi false ∧
    d5.tauId < dgc.nVars ∧
    denseVal st dgc d5.tauId = st.ctx.P (.inl (.tau (st.ctx.gdata.faceOf d))) ∧
    d5.isPent0 = Core.isPent0Face fs (st.ctx.gdata.faces.getD d5.fi [])
  dk6_spec : ∀ (i : Nat) (hi : i < dgc.nD6),
    let d6 := dgc.dk6Tree.getD 3 i defaultD6Info
    let d := dk st.ctx.gdata 6 i
    d6.fi = st.ctx.gdata.faceOf d ∧ d6.fi < dgc.nF ∧
    d6.isOld = fs.oldFlags.getD d6.fi false ∧
    d6.tauId < dgc.nVars ∧
    denseVal st dgc d6.tauId = st.ctx.P (.inl (.tau (st.ctx.gdata.faceOf d)))

/-! ## §4 Helpers for `buildDenseCache_sound` -/

private theorem elementsGo_eq (l : List Nat) :
    Core.elementsGo l = GraphData.elements.go l := by
  induction l with
  | nil => rfl
  | cons x t ih => unfold Core.elementsGo GraphData.elements.go; rw [ih]; by_cases h : x ∈ t <;> simp [h]

private theorem elementsOfFaces_eq (faces : List (List Nat)) :
    Core.elementsOfFaces faces = ({ faces := faces } : GraphData).elements := by
  unfold Core.elementsOfFaces GraphData.elements; exact elementsGo_eq _

private theorem buildRawDartsFace_go_length (fi flen : Nat) (first : Nat × Nat) :
    ∀ (l : List (Nat × Nat)) (prev : Nat × Nat) (di : Nat),
      (buildRawDartsFace.go fi flen first prev di l).length = l.length
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | d :: nxt :: rest, prev, di => by
      simp only [buildRawDartsFace.go, List.length_cons]
      exact congrArg (· + 1) (buildRawDartsFace_go_length fi flen first (nxt :: rest) d (Nat.add di 1))

private theorem getLastD_cons_eq {α : Type*} (a : α) (tl : List α) :
    (a :: tl).getLastD a = (a :: tl)[(a :: tl).length - 1]'(by simp) := by
  induction tl generalizing a with
  | nil => rfl
  | cons b rest ih =>
    simpa [List.getLastD, List.getLast] using ih b

private theorem buildRawDartsFace_go_spec (fi flen : Nat) (first : Nat × Nat) (prs : List (Nat × Nat)) :
    ∀ (l : List (Nat × Nat)) (prev : Nat × Nat) (off di : Nat)
      (hlen : off + l.length = prs.length),
      (∀ k (hk : k < l.length), l[k] = prs[off + k]'(by omega)) →
      (∀ (hl : l ≠ []), prev = prs.getD ((off + prs.length - 1) % prs.length) (prs[off]'(by
        have := List.length_pos_of_ne_nil hl; omega))) →
      (∀ (hp : prs ≠ []), first = prs[0]'(List.length_pos_of_ne_nil hp)) →
      (buildRawDartsFace.go fi flen first prev di l).length = l.length ∧
      ∀ (k : Nat) (hk : k < l.length),
        let rd := (buildRawDartsFace.go fi flen first prev di l)[k]'(by
          rw [buildRawDartsFace_go_length]; exact hk)
        rd.d = prs[off + k]'(by omega) ∧ rd.di = di + k ∧ rd.fi = fi ∧ rd.flen = flen ∧
        rd.nextD = prs.getD ((off + k + 1) % prs.length) (prs[off + k]'(by omega)) ∧
        rd.prevD = prs.getD ((off + k + prs.length - 1) % prs.length) (prs[off + k]'(by omega)) := by
  intro l
  induction l with
  | nil => intro _ _ _ _ _ _ _; exact ⟨rfl, fun _ hk => by cases hk⟩
  | cons d tl ih =>
    intro prev off di hlen hget hprev hfirst
    have hprs_ne : prs ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have hprs_pos : 0 < prs.length := List.length_pos_of_ne_nil hprs_ne
    cases tl with
    | nil =>
      refine ⟨rfl, fun k hk => ?_⟩
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      have hd : d = prs[off]'(by simp at hlen; omega) := by simpa using hget 0 (by simp)
      have hpr := hprev (List.cons_ne_nil _ _)
      have hwrap : (off + 0 + 1) % prs.length = 0 := by
        simp at hlen; rw [show off + 0 + 1 = prs.length by omega, Nat.mod_self]
      simp only [buildRawDartsFace.go, List.getElem_cons_zero, Nat.add_zero]
      refine ⟨hd, trivial, trivial, trivial, ?_, ?_⟩
      · rw [hwrap, hfirst hprs_ne, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hprs_pos, Option.getD_some]
      · simpa using hpr
    | cons nxt rest =>
      have hlen' : (off + 1) + (nxt :: rest).length = prs.length := by simp at hlen ⊢; omega
      have hget' : ∀ k (hk : k < (nxt :: rest).length), (nxt :: rest)[k] = prs[(off + 1) + k]'(by omega) := by
        intro k hk
        have h1 := hget (k + 1) (by simp only [List.length_cons] at hk ⊢; omega)
        simp only [List.getElem_cons_succ, show off + (k + 1) = off + 1 + k by omega] at h1
        exact h1
      have hprev' : ∀ (_ : nxt :: rest ≠ []), d = prs.getD (((off + 1) + prs.length - 1) % prs.length) (prs[off + 1]'(by simp at hlen; omega)) := by
        intro _
        have hmod : ((off + 1) + prs.length - 1) % prs.length = off := by
          rw [show off + 1 + prs.length - 1 = off + prs.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by simp at hlen; omega)]
        rw [hmod, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at hlen; omega), Option.getD_some]
        have h0 := hget 0 (by simp)
        simpa only [List.getElem_cons_zero, Nat.add_zero] using h0
      obtain ⟨hlen_tl, hspec_tl⟩ := ih d (off + 1) (Nat.add di 1) hlen' hget' hprev' hfirst
      refine ⟨by simp [buildRawDartsFace.go, hlen_tl], fun k hk => ?_⟩
      cases k with
      | zero =>
        have hd : d = prs[off]'(by simp at hlen; omega) := by
          have h0 := hget 0 (by simp); simpa only [List.getElem_cons_zero, Nat.add_zero] using h0
        have hnxt : nxt = prs[off + 1]'(by simp at hlen; omega) := by
          have h1 := hget 1 (by simp); simpa only [List.getElem_cons_succ, List.getElem_cons_zero] using h1
        have hpr := hprev (List.cons_ne_nil _ _)
        have hmod : (off + 0 + 1) % prs.length = off + 1 := Nat.mod_eq_of_lt (by simp at hlen; omega)
        simp only [buildRawDartsFace.go, List.getElem_cons_zero, Nat.add_zero]
        refine ⟨hd, trivial, trivial, trivial, ?_, ?_⟩
        · rw [hmod, hnxt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at hlen; omega), Option.getD_some]
        · simpa using hpr
      | succ k' =>
        have hk' : k' < (nxt :: rest).length := by simp only [List.length_cons] at hk ⊢; omega
        have hrec := hspec_tl k' hk'
        simp only [buildRawDartsFace.go, List.getElem_cons_succ, nat_add_eq] at hrec ⊢
        refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hrec.1,
                by rw [hrec.2.1]; omega, hrec.2.2.1, hrec.2.2.2.1,
                by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hrec.2.2.2.2.1,
                by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hrec.2.2.2.2.2⟩

private theorem buildRawDartsFace_length (fi flen : Nat) (prs : List (Nat × Nat)) (startIdx : Nat) :
    (buildRawDartsFace fi flen prs startIdx).length = prs.length := by
  cases prs with
  | nil => rfl
  | cons first rest => exact buildRawDartsFace_go_length fi flen first (first :: rest) _ startIdx

private theorem buildRawDartsFace_spec (fi flen : Nat) (prs : List (Nat × Nat)) (startIdx : Nat) :
    (buildRawDartsFace fi flen prs startIdx).length = prs.length ∧
    ∀ (k : Nat) (hk : k < prs.length),
      let rd := (buildRawDartsFace fi flen prs startIdx)[k]'(by
        rw [buildRawDartsFace_length]; exact hk)
      rd.d = prs[k] ∧ rd.di = startIdx + k ∧ rd.fi = fi ∧ rd.flen = flen ∧
      rd.nextD = prs.getD ((k + 1) % prs.length) prs[k] ∧
      rd.prevD = prs.getD ((k + prs.length - 1) % prs.length) prs[k] := by
  cases prs with
  | nil => exact ⟨rfl, fun _ hk => by cases hk⟩
  | cons first rest =>
    set prs' := first :: rest
    have hpos : 0 < prs'.length := by simp [prs']
    have hgo := buildRawDartsFace_go_spec fi flen first prs' prs' (prs'.getLastD first) 0 startIdx
      (by simp) (by intro k hk; simp)
      (fun _ => by
        rw [getLastD_cons_eq first rest]
        simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : prs'.length - 1 < prs'.length)]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some])
      (fun _ => rfl)
    refine ⟨hgo.1, fun k hk => ?_⟩
    simpa [buildRawDartsFace] using hgo.2 k hk

private theorem buildRawDartsAll_length :
    ∀ (fi di : Nat) (fs : List (List Nat)),
      (buildRawDartsAll fi di fs).length = (fs.map Core.listPairs).flatten.length
  | _, _, [] => rfl
  | fi, di, f :: fs => by
      simp only [buildRawDartsAll, List.map_cons, List.flatten_cons, List.length_append, nat_add_eq]
      rw [buildRawDartsFace_length, buildRawDartsAll_length]

private theorem checkNodupDartsAux_sound :
    ∀ (ds : List (Nat × Nat)) (seen : L8 Bool),
      (∀ d ∈ ds, d.1 < 32 ∧ d.2 < 32) →
      checkNodupDartsAux ds seen = true →
      ds.Nodup ∧ ∀ d ∈ ds, seen.get? 4 (pairKey d.1 d.2) ≠ some true := by
  intro ds
  induction ds with
  | nil => intro _ _ _; exact ⟨List.nodup_nil, fun _ h => by cases h⟩
  | cons d rest ih =>
    intro seen hlt hchk
    unfold checkNodupDartsAux at hchk
    dsimp only at hchk
    have hdlt := hlt d (List.mem_cons_self ..)
    have hdk : pairKey d.1 d.2 < 8 ^ 4 := by unfold pairKey; simp only [nat_add_eq, nat_mul_eq]; omega
    cases hs : seen.get? 4 (pairKey d.1 d.2) with
    | some b =>
      cases b with
      | true => rw [hs] at hchk; cases hchk
      | false =>
        rw [hs] at hchk
        have ⟨hnd, hrest⟩ := ih _ (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) hchk
        refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
        · intro hm
          have h1 := hrest d hm
          rw [L8.get?_set 4 _ _ true seen hdk hdk, if_pos rfl] at h1
          exact h1 rfl
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxm
          · rw [hs]; decide
          · have hxlt := hlt x (List.mem_cons_of_mem _ hxm)
            have hxk : pairKey x.1 x.2 < 8 ^ 4 := by unfold pairKey; simp only [nat_add_eq, nat_mul_eq]; omega
            have h1 := hrest x hxm
            rw [L8.get?_set 4 _ _ true seen hdk hxk] at h1
            by_cases he : pairKey x.1 x.2 = pairKey d.1 d.2
            · rw [if_pos he] at h1; exact absurd rfl h1
            · rw [if_neg he] at h1; exact h1
    | none =>
      rw [hs] at hchk
      have ⟨hnd, hrest⟩ := ih _ (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) hchk
      refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
      · intro hm
        have h1 := hrest d hm
        rw [L8.get?_set 4 _ _ true seen hdk hdk, if_pos rfl] at h1
        exact h1 rfl
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxm
        · rw [hs]; decide
        · have hxlt := hlt x (List.mem_cons_of_mem _ hxm)
          have hxk : pairKey x.1 x.2 < 8 ^ 4 := by unfold pairKey; simp only [nat_add_eq, nat_mul_eq]; omega
          have h1 := hrest x hxm
          rw [L8.get?_set 4 _ _ true seen hdk hxk] at h1
          by_cases he : pairKey x.1 x.2 = pairKey d.1 d.2
          · rw [if_pos he] at h1; exact absurd rfl h1
          · rw [if_neg he] at h1; exact h1

private theorem pairKey_inj {a1 b1 a2 b2 : Nat} (ha1 : a1 < 32) (ha2 : a2 < 32)
    (heq : pairKey a1 b1 = pairKey a2 b2) : a1 = a2 ∧ b1 = b2 := by
  unfold pairKey at heq; simp only [nat_add_eq, nat_mul_eq] at heq; omega

private theorem canonPair_spec (d : Nat × Nat) :
    ((canonPair d).1 = d.1 ∧ (canonPair d).2 = d.2) ∨
    ((canonPair d).1 = d.2 ∧ (canonPair d).2 = d.1) := by
  unfold canonPair; split
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private theorem canonPair_bounds {d : Nat × Nat} (hd : d.1 < 32 ∧ d.2 < 32) :
    (canonPair d).1 < 32 ∧ (canonPair d).2 < 32 := by
  rcases canonPair_spec d with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

private theorem buildElemMask_spec (vs : List Nat) (m : Nat) (k : Nat) :
    bitTest (buildElemMask vs m) k = true ↔ bitTest m k = true ∨ k ∈ vs := by
  induction vs generalizing m with
  | nil => simp [buildElemMask]
  | cons v rest ih =>
    unfold buildElemMask
    rw [ih, bitTest_setBit, List.mem_cons]
    tauto

private theorem buildNodeIdxTreeAux_spec :
    ∀ (vs : List Nat) (ni : Nat) (t : L8 Nat),
      vs.Nodup → (∀ v ∈ vs, v < 32) →
      ∀ (v : Nat), v < 32 →
        (buildNodeIdxTreeAux ni vs t).get? 2 v =
          if h : v ∈ vs then some (ni + vs.idxOf v) else t.get? 2 v := by
  intro vs
  induction vs with
  | nil => intro ni t _ _ v _; simp [buildNodeIdxTreeAux]
  | cons a rest ih =>
    intro ni t hnd hlt v hv
    rw [List.nodup_cons] at hnd
    have ha : a < 32 := hlt a (List.mem_cons_self ..)
    unfold buildNodeIdxTreeAux
    rw [ih (ni + 1) (t.set 2 a ni) hnd.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) v hv]
    rw [L8.get?_set 2 a v ni t (by omega) (by omega)]
    by_cases hvr : v ∈ rest
    · rw [dif_pos hvr, dif_pos (List.mem_cons_of_mem _ hvr)]
      have hne : a ≠ v := fun h => hnd.1 (h ▸ hvr)
      rw [List.idxOf_cons_ne _ (by simp [hne])]
      congr 1; omega
    · rw [dif_neg hvr]
      by_cases hva : v = a
      · subst hva; rw [if_pos rfl, dif_pos (List.mem_cons_self ..), List.idxOf_cons_self]; simp
      · rw [if_neg hva, dif_neg (by simp [hva, hvr])]

private theorem not_mem_dedupEdgesAux_of_seen :
    ∀ (ds : List (Nat × Nat)) (s : L8 Bool) (e : Nat × Nat),
      (∀ d ∈ ds, d.1 < 32 ∧ d.2 < 32) →
      e.1 < 32 → e.2 < 32 →
      s.get? 4 (pairKey e.1 e.2) = some true →
      e ∉ dedupEdgesAux ds s := by
  intro ds
  induction ds with
  | nil => intro _ _ _ _ _ _; exact List.not_mem_nil
  | cons y ys ih =>
    intro s e hlt he1 he2 hse hmem
    have hylt := canonPair_bounds (hlt y (List.mem_cons_self ..))
    have hyk : pairKey (canonPair y).1 (canonPair y).2 < 8 ^ 4 := by
      unfold pairKey; simp only [nat_add_eq, nat_mul_eq]; omega
    have hek : pairKey e.1 e.2 < 8 ^ 4 := by
      unfold pairKey; simp only [nat_add_eq, nat_mul_eq]; omega
    unfold dedupEdgesAux at hmem; dsimp only at hmem
    have hstep : ∀ (hnot : s.get? 4 (pairKey (canonPair y).1 (canonPair y).2) ≠ some true),
        e ∈ canonPair y :: dedupEdgesAux ys (s.set 4 (pairKey (canonPair y).1 (canonPair y).2) true) → False := by
      intro hnot hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact hnot hse
      · apply ih (s.set 4 (pairKey (canonPair y).1 (canonPair y).2) true) e
          (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) he1 he2 ?_ hm'
        rw [L8.get?_set 4 _ _ true s hyk hek]
        split <;> [rfl; exact hse]
    cases hsy : s.get? 4 (pairKey (canonPair y).1 (canonPair y).2) with
    | some b =>
      cases b with
      | true => rw [hsy] at hmem; exact ih s e (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) he1 he2 hse hmem
      | false => rw [hsy] at hmem; exact hstep (by rw [hsy]; decide) hmem
    | none => rw [hsy] at hmem; exact hstep (by rw [hsy]; decide) hmem

private theorem dedupEdgesAux_spec :
    ∀ (ds : List (Nat × Nat)) (seen : L8 Bool),
      (∀ d ∈ ds, d.1 < 32 ∧ d.2 < 32) →
      (∀ e ∈ dedupEdgesAux ds seen, (∃ d ∈ ds, e = canonPair d) ∧ e.1 < 32 ∧ e.2 < 32) ∧
      (∀ d ∈ ds, seen.get? 4 (pairKey (canonPair d).1 (canonPair d).2) ≠ some true →
        canonPair d ∈ dedupEdgesAux ds seen) ∧
      (dedupEdgesAux ds seen).Nodup := by
  intro ds
  induction ds with
  | nil => intro seen _; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), List.nodup_nil⟩
  | cons d rest ih =>
    intro seen hlt
    have hdlt := hlt d (List.mem_cons_self ..)
    have hclt := canonPair_bounds hdlt
    have hck : pairKey (canonPair d).1 (canonPair d).2 < 8 ^ 4 := by
      unfold pairKey; simp only [nat_add_eq, nat_mul_eq]; omega
    have hrest_lt : ∀ x ∈ rest, x.1 < 32 ∧ x.2 < 32 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    have hcons_case :
        (∀ e ∈ canonPair d :: dedupEdgesAux rest (seen.set 4 (pairKey (canonPair d).1 (canonPair d).2) true),
          (∃ x ∈ d :: rest, e = canonPair x) ∧ e.1 < 32 ∧ e.2 < 32) ∧
        (∀ x ∈ d :: rest, seen.get? 4 (pairKey (canonPair x).1 (canonPair x).2) ≠ some true →
          canonPair x ∈ canonPair d :: dedupEdgesAux rest (seen.set 4 (pairKey (canonPair d).1 (canonPair d).2) true)) ∧
        (canonPair d :: dedupEdgesAux rest (seen.set 4 (pairKey (canonPair d).1 (canonPair d).2) true)).Nodup := by
      obtain ⟨hm1, hm2, hnd⟩ := ih (seen.set 4 (pairKey (canonPair d).1 (canonPair d).2) true) hrest_lt
      refine ⟨fun e he => ?_, fun x hx hns => ?_, List.nodup_cons.mpr ⟨?_, hnd⟩⟩
      · rcases List.mem_cons.mp he with rfl | her
        · exact ⟨⟨d, List.mem_cons_self .., rfl⟩, hclt⟩
        · obtain ⟨⟨d', hd', rfl⟩, h1, h2⟩ := hm1 e her
          exact ⟨⟨d', List.mem_cons_of_mem _ hd', rfl⟩, h1, h2⟩
      · rcases List.mem_cons.mp hx with rfl | hxr
        · exact List.mem_cons_self ..
        · by_cases heq : canonPair x = canonPair d
          · rw [heq]; exact List.mem_cons_self ..
          · right; apply hm2 x hxr
            have hxclt := canonPair_bounds (hrest_lt x hxr)
            have hxk : pairKey (canonPair x).1 (canonPair x).2 < 8 ^ 4 := by
              unfold pairKey; simp only [nat_add_eq, nat_mul_eq]; omega
            rw [L8.get?_set 4 _ _ true seen hck hxk, if_neg]
            · exact hns
            · intro hk; obtain ⟨h1, h2⟩ := pairKey_inj hxclt.1 hclt.1 hk
              exact heq (Prod.ext h1 h2)
      · exact not_mem_dedupEdgesAux_of_seen rest _ (canonPair d) hrest_lt hclt.1 hclt.2
          (by rw [L8.get?_set 4 _ _ true seen hck hck, if_pos rfl])
    unfold dedupEdgesAux; dsimp only
    cases hs : seen.get? 4 (pairKey (canonPair d).1 (canonPair d).2) with
    | some b =>
      cases b with
      | true =>
        obtain ⟨hm1, hm2, hnd⟩ := ih seen hrest_lt
        refine ⟨fun e he => ?_, fun x hx hns => ?_, hnd⟩
        · obtain ⟨⟨d', hd', rfl⟩, h1, h2⟩ := hm1 e he
          exact ⟨⟨d', List.mem_cons_of_mem _ hd', rfl⟩, h1, h2⟩
        · rcases List.mem_cons.mp hx with rfl | hxr
          · exact absurd hs hns
          · exact hm2 x hxr hns
      | false => exact hcons_case
    | none => exact hcons_case

private theorem buildEdgeIdxTreeAux_spec :
    ∀ (es : List (Nat × Nat)) (ei0 : Nat) (t : L8 Nat),
      es.Nodup → (∀ e ∈ es, e.1 < 32 ∧ e.2 < 32 ∧ e.1 ≤ e.2) →
      ∀ (u v : Nat), u < 32 → v < 32 →
        (buildEdgeIdxTreeAux ei0 es t).get? 4 (pairKey u v) =
          if h : canonPair (u, v) ∈ es then some (ei0 + es.idxOf (canonPair (u, v))) else t.get? 4 (pairKey u v) := by
  intro es
  induction es with
  | nil => intro ei0 t _ _ u v _ _; simp [buildEdgeIdxTreeAux]
  | cons e rest ih =>
    intro ei0 t hnd hlt u v hu hv
    rw [List.nodup_cons] at hnd
    have helt := hlt e (List.mem_cons_self ..)
    have hrest_lt : ∀ x ∈ rest, x.1 < 32 ∧ x.2 < 32 ∧ x.1 ≤ x.2 :=
      fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    have hk1 : pairKey e.1 e.2 < 8 ^ 4 := by unfold pairKey; simp only [nat_add_eq, nat_mul_eq]; omega
    have hk2 : pairKey e.2 e.1 < 8 ^ 4 := by unfold pairKey; simp only [nat_add_eq, nat_mul_eq]; omega
    have hkuv : pairKey u v < 8 ^ 4 := by unfold pairKey; simp only [nat_add_eq, nat_mul_eq]; omega
    unfold buildEdgeIdxTreeAux
    rw [ih (ei0 + 1) _ hnd.2 hrest_lt u v hu hv]
    rw [L8.get?_set 4 _ _ ei0 _ hk2 hkuv, L8.get?_set 4 _ _ ei0 t hk1 hkuv]
    by_cases hcr : canonPair (u, v) ∈ rest
    · rw [dif_pos hcr, dif_pos (List.mem_cons_of_mem _ hcr)]
      have hne : e ≠ canonPair (u, v) := fun h => hnd.1 (h ▸ hcr)
      rw [List.idxOf_cons_ne _ (by simp [hne])]
      congr 1; omega
    · rw [dif_neg hcr]
      have hmatch : (pairKey u v = pairKey e.2 e.1 ∨ pairKey u v = pairKey e.1 e.2) ↔ canonPair (u, v) = e := by
        constructor
        · rintro (h | h)
          · obtain ⟨h1, h2⟩ := pairKey_inj hu helt.2.1 h
            unfold canonPair; dsimp only
            by_cases hle : Nat.ble u v = true
            · rw [if_pos hle]; have := Nat.ble_eq.mp hle; exact Prod.ext (by omega) (by omega)
            · rw [if_neg hle]; exact Prod.ext h2 h1
          · obtain ⟨h1, h2⟩ := pairKey_inj hu helt.1 h
            unfold canonPair; dsimp only
            rw [if_pos (Nat.ble_eq.mpr (by omega))]; exact Prod.ext h1 h2
        · intro heq
          rcases canonPair_spec (u, v) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; rw [← heq, h1, h2]
          · left; rw [← heq, h1, h2]
      by_cases hceq : canonPair (u, v) = e
      · rw [dif_pos (hceq ▸ List.mem_cons_self ..), hceq, List.idxOf_cons_self, Nat.add_zero]
        rcases hmatch.mpr hceq with h2 | h1
        · rw [if_pos h2]
        · by_cases h2 : pairKey u v = pairKey e.2 e.1
          · rw [if_pos h2]
          · rw [if_neg h2, if_pos h1]
      · rw [dif_neg (by simp [hceq, hcr])]
        have hnot := mt hmatch.mp hceq
        rw [if_neg (fun h => hnot (Or.inl h)), if_neg (fun h => hnot (Or.inr h))]

private theorem buildRawByPair_spec :
    ∀ (rds : List RawDart) (t : L8 RawDart),
      (rds.map (fun rd => rd.d)).Nodup →
      (∀ rd ∈ rds, rd.d.1 < 32 ∧ rd.d.2 < 32) →
      ∀ (u v : Nat), u < 32 → v < 32 →
        (buildRawByPair rds t).get? 4 (pairKey u v) =
          match rds.find? (fun rd => decide (rd.d = (u, v))) with
          | some rd => some rd
          | none => t.get? 4 (pairKey u v) := by
  intro rds
  induction rds with
  | nil => intro t _ _ u v _ _; rfl
  | cons rd rest ih =>
    intro t hnd hlt u v hu hv
    rw [List.map_cons, List.nodup_cons] at hnd
    have hrd := hlt rd (List.mem_cons_self ..)
    have hrest_lt : ∀ x ∈ rest, x.d.1 < 32 ∧ x.d.2 < 32 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    have hkr : pairKey rd.d.1 rd.d.2 < 8 ^ 4 := by unfold pairKey; simp only [nat_add_eq, nat_mul_eq]; omega
    have hkuv : pairKey u v < 8 ^ 4 := by unfold pairKey; simp only [nat_add_eq, nat_mul_eq]; omega
    unfold buildRawByPair
    rw [ih (t.set 4 (pairKey rd.d.1 rd.d.2) rd) hnd.2 hrest_lt u v hu hv]
    rw [L8.get?_set 4 _ _ rd t hkr hkuv]
    by_cases hdeq : rd.d = (u, v)
    · have hfind_none : rest.find? (fun x => decide (x.d = (u, v))) = none := by
        rw [List.find?_eq_none]
        intro x hx heq
        exact hnd.1 (List.mem_map.mpr ⟨x, hx, (of_decide_eq_true heq).trans hdeq.symm⟩)
      rw [hfind_none, if_pos (by rw [hdeq])]
      simp [List.find?_cons, hdeq]
    · have hkne : pairKey u v ≠ pairKey rd.d.1 rd.d.2 := by
        intro hk; obtain ⟨h1, h2⟩ := pairKey_inj hu hrd.1 hk
        exact hdeq (Prod.ext h1.symm h2.symm)
      rw [if_neg hkne]
      simp [List.find?_cons, hdeq]

private theorem buildRawDartsAll_spec (g : GraphData) (hnd : g.darts.Nodup) :
    ∀ (fi0 di0 : Nat) (fs : List (List Nat)),
      (∀ j (hj : j < fs.length), ∃ hlt : fi0 + j < g.faces.length, fs[j] = g.faces[fi0 + j]'hlt) →
      (∀ j (hj : j < fs.length), 0 < fs[j].length) →
      let rds := buildRawDartsAll fi0 di0 fs
      rds.length = (fs.map Core.listPairs).flatten.length ∧
      ∀ (k : Nat) (hk : k < rds.length),
        let rd := rds[k]
        let d := (fs.map Core.listPairs).flatten[k]'(by rw [← buildRawDartsAll_length fi0 di0 fs]; exact hk)
        rd.d = d ∧ rd.di = di0 + k ∧ rd.fi = g.faceOf d ∧ rd.fi < g.faces.length ∧
        rd.flen = (g.faces.getD rd.fi []).length ∧
        rd.nextD = g.nextDart d ∧ rd.prevD = g.prevDart d := by
  intro fi0 di0 fs
  induction fs generalizing fi0 di0 with
  | nil => intro _ _; exact ⟨rfl, fun _ hk => by cases hk⟩
  | cons f rest ih =>
    intro halign hne
    obtain ⟨hfi0_lt, hf_eq⟩ := halign 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hfi0_lt hf_eq
    have hfi0_pl : fi0 < g.pairLists.length := by simpa [GraphData.pairLists] using hfi0_lt
    have hpl_eq : Core.listPairs f = g.pairLists[fi0] := by
      simp [GraphData.pairLists, ← hf_eq, listPairs_eq_gd]
    have hface := buildRawDartsFace_spec fi0 f.length (Core.listPairs f) di0
    have halign' : ∀ j (hj : j < rest.length), ∃ hlt : fi0 + 1 + j < g.faces.length, rest[j] = g.faces[fi0 + 1 + j]'hlt := by
      intro j hj; obtain ⟨hlt, heq⟩ := halign (j + 1) (by simp; omega)
      exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using heq⟩
    have hne' : ∀ j (hj : j < rest.length), 0 < rest[j].length := fun j hj => hne (j + 1) (by simp; omega)
    obtain ⟨hlen_r, hspec_r⟩ := ih (fi0 + 1) (di0 + (Core.listPairs f).length) halign' hne'
    refine ⟨buildRawDartsAll_length fi0 di0 (f :: rest), fun k hk => ?_⟩
    set rds1 := buildRawDartsFace fi0 f.length (Core.listPairs f) di0
    set rds2 := buildRawDartsAll (fi0 + 1) (di0 + (Core.listPairs f).length) rest
    have hlen1 : rds1.length = (Core.listPairs f).length := hface.1
    by_cases hk1 : k < (Core.listPairs f).length
    · have hrd_eq : (buildRawDartsAll fi0 di0 (f :: rest))[k]'hk = rds1[k]'(by omega) := by
        unfold buildRawDartsAll; exact List.getElem_append_left (by omega)
      have hd_eq : ((f :: rest).map Core.listPairs).flatten[k]'(by rw [← buildRawDartsAll_length fi0 di0]; exact hk) =
          (Core.listPairs f)[k]'hk1 := by
        simp only [List.map_cons, List.flatten_cons]; exact List.getElem_append_left hk1
      have hs := hface.2 k hk1
      have hdm : (Core.listPairs f)[k] ∈ g.pairLists[fi0] := by rw [← hpl_eq]; exact List.getElem_mem hk1
      have hfo : g.faceOf (Core.listPairs f)[k] = fi0 := by
        unfold GraphData.faceOf
        have hfind : g.pairLists.findIdx? (fun l => l.contains (Core.listPairs f)[k]) = some fi0 := by
          rw [List.findIdx?_eq_some_iff_getElem]
          refine ⟨hfi0_pl, List.contains_iff_mem.mpr hdm, fun j hj => ?_⟩
          by_contra hc
          have ht : g.pairLists[j].contains (Core.listPairs f)[k] = true := by
            cases hb : g.pairLists[j].contains (Core.listPairs f)[k] <;> simp_all
          have hdisj := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hnd).2 j fi0 (Nat.lt_trans hj hfi0_pl) hfi0_pl hj
          exact hdisj (List.contains_iff_mem.mp ht) hdm
        rw [hfind]; rfl
      have hpos_eq : g.posInFace (Core.listPairs f)[k] = k := by
        unfold GraphData.posInFace
        rw [hfo, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi0_pl, Option.getD_some]
        have hnd_pl : (g.pairLists[fi0]).Nodup := (List.nodup_flatten.mp hnd).1 _ (List.getElem_mem hfi0_pl)
        have hkeq : (Core.listPairs f)[k] = g.pairLists[fi0][k]'(by rw [← hpl_eq]; exact hk1) := by simp [hpl_eq]
        rw [hkeq]; exact List.Nodup.idxOf_getElem hnd_pl k (by rw [← hpl_eq]; exact hk1)
      have hgetD_f : g.faces.getD fi0 [] = f := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi0_lt, Option.getD_some, hf_eq]
      have hgetD_pl : g.pairLists.getD fi0 [] = Core.listPairs f := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi0_pl, Option.getD_some, hpl_eq]
      dsimp only [rds1] at hs ⊢
      rw [hrd_eq, hd_eq]
      refine ⟨hs.1, hs.2.1, by rw [hs.2.2.1, hfo], by rw [hs.2.2.1]; exact hfi0_lt,
        by rw [hs.2.2.1, hs.2.2.2.1, hgetD_f], ?_, ?_⟩
      · rw [hs.2.2.2.2.1]; unfold GraphData.nextDart; dsimp only; rw [hfo, hgetD_pl, hpos_eq]
      · rw [hs.2.2.2.2.2]; unfold GraphData.prevDart; dsimp only; rw [hfo, hgetD_pl, hpos_eq]
    · have hk2 : k - (Core.listPairs f).length < rds2.length := by
        have htot : (buildRawDartsAll fi0 di0 (f :: rest)).length = rds1.length + rds2.length := by
          unfold buildRawDartsAll; simp only [nat_add_eq]; exact List.length_append
        omega
      have hrd_eq : (buildRawDartsAll fi0 di0 (f :: rest))[k]'hk = rds2[k - (Core.listPairs f).length]'hk2 := by
        unfold buildRawDartsAll
        simp only [nat_add_eq]
        rw [List.getElem_append_right (by omega)]
        simp [rds1, rds2, hlen1]
      have hd_eq : ((f :: rest).map Core.listPairs).flatten[k]'(by rw [← buildRawDartsAll_length fi0 di0]; exact hk) =
          (rest.map Core.listPairs).flatten[k - (Core.listPairs f).length]'(by rw [← buildRawDartsAll_length (fi0 + 1) (di0 + (Core.listPairs f).length)]; exact hk2) := by
        simp only [List.map_cons, List.flatten_cons]
        exact List.getElem_append_right (by omega)
      have hs := hspec_r (k - (Core.listPairs f).length) hk2
      dsimp only
      rw [hrd_eq, hd_eq]
      refine ⟨hs.1, by rw [hs.2.1]; omega, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩

/-- Master cache validity theorem: `buildDenseCache fs = some dgc` establishes ALL
lookup, alias-equality, and guard-alignment specs in `DenseCacheValid st fs dgc`! -/
theorem buildDenseCache_sound {st0 : LpGeoState} {fs : DenseFaceState} {st : LpGeoState}
    (hpv : PathStateValid st0 (toM25PS fs) st) {dgc : DenseGraphCache}
    (hgc : buildDenseCache fs = some dgc) :
    DenseCacheValid st fs dgc := by
  have hfaces : st.ctx.L = fs.faces := hpv.faces_eq
  have hgdata : st.ctx.gdata = ⟨fs.faces⟩ := by
    show ({ faces := st.ctx.L } : GraphData) = ⟨fs.faces⟩; rw [hfaces]
  set g := st.ctx.gdata
  unfold buildDenseCache at hgc
  by_cases hfb : facesBoundOk fs.faces = false
  · rw [hfb] at hgc; simp at hgc
  have hfb_t : facesBoundOk fs.faces = true := Bool.eq_true_of_not_eq_false hfb
  rw [hfb_t] at hgc; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgc
  set rawDarts := buildRawDartsAll 0 0 fs.faces
  set allDarts := rawDarts.map (fun rd => rd.d)
  by_cases hndb : checkNodupDartsAux allDarts .e = false
  · rw [hndb] at hgc; simp at hgc
  have hndb_t : checkNodupDartsAux allDarts .e = true := Bool.eq_true_of_not_eq_false hndb
  rw [hndb_t] at hgc; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgc
  -- Extract bounds from `facesBoundOk`
  have hfb_parts : fs.faces.length < 32 ∧ ∀ f ∈ fs.faces, 0 < f.length ∧ ∀ x ∈ f, x < 32 := by
    unfold facesBoundOk at hfb_t
    simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at hfb_t
    exact hfb_t
  -- Unpack `buildDenseCache` remaining size check
  set elems := elementsOfFaces fs.faces
  set edges := dedupEdgesAux allDarts .e
  set nE := elems.length
  set nEd := edges.length
  set nF := fs.faces.length
  set nD := rawDarts.length
  set baseLn := nE
  set baseRho := Nat.add baseLn nE
  set baseYe := Nat.add baseRho nE
  set baseSol := Nat.add baseYe nEd
  set baseTau := Nat.add baseSol nF
  set baseAz := Nat.add baseTau nF
  set baseRh := Nat.add baseAz nD
  set nVars := Nat.add baseRh nD
  have hbLn : baseLn = nE := rfl
  have hbRho : baseRho = baseLn + nE := rfl
  have hbYe : baseYe = baseRho + nE := rfl
  have hbSol : baseSol = baseYe + nEd := rfl
  have hbTau : baseTau = baseSol + nF := rfl
  have hbAz : baseAz = baseTau + nF := rfl
  have hbRh : baseRh = baseAz + nD := rfl
  have hnVars : nVars = baseRh + nD := rfl
  by_cases hsz : (Nat.blt 31 nE || Nat.blt 63 nEd || Nat.blt 127 nD || Nat.blt 512 nVars) = true
  · rw [if_pos hsz] at hgc; cases hgc
  rw [if_neg hsz] at hgc
  have hsz_ok : nE ≤ 31 ∧ nEd ≤ 63 ∧ nD ≤ 127 ∧ nVars ≤ 512 := by
    simp only [Bool.or_eq_true, Nat.blt_eq, not_or, not_lt] at hsz
    exact ⟨hsz.1.1.1, hsz.1.1.2, hsz.1.2, hsz.2⟩
  simp only [Option.some.injEq] at hgc
  let dgc0 := dgc
  subst hgc
  -- Show `allDarts = g.darts` and `g.darts.Nodup`
  have hallDarts_eq : allDarts = g.darts := by
    have hmap_len : allDarts.length = (fs.faces.map Core.listPairs).flatten.length := by
      simp [allDarts, rawDarts, buildRawDartsAll_length]
    have hg_darts : g.darts = (fs.faces.map Core.listPairs).flatten := by
      show (g.faces.map GraphData.listPairs).flatten = _
      rw [hgdata]; rfl
    rw [hg_darts]
    apply List.ext_getElem hmap_len
    intro k hk1 hk2
    -- Each rawDart's `.d` matches the corresponding dart in `(fs.faces.map Core.listPairs).flatten`
    have hgo : ∀ (fi0 di0 : Nat) (fs' : List (List Nat)),
        (buildRawDartsAll fi0 di0 fs').map (fun rd => rd.d) = (fs'.map Core.listPairs).flatten := by
      intro fi0 di0 fs'
      induction fs' generalizing fi0 di0 with
      | nil => rfl
      | cons f rest ih =>
        simp only [buildRawDartsAll, List.map_append, List.map_cons, List.flatten_cons, ih]
        congr 1
        have hs := buildRawDartsFace_spec fi0 f.length (Core.listPairs f) di0
        apply List.ext_getElem (by rw [List.length_map]; exact hs.1)
        intro j hj1 hj2; simp only [List.getElem_map]; exact (hs.2 j hj2).1
    have h := hgo 0 0 fs.faces
    have hh : allDarts[k]? = (fs.faces.map Core.listPairs).flatten[k]? := congrArg (fun l => l[k]?) h
    rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at hh
    exact Option.some.inj hh
  have hd_lt32 : ∀ d ∈ allDarts, d.1 < 32 ∧ d.2 < 32 := by
    intro d hd
    rw [hallDarts_eq] at hd
    obtain ⟨ps, hps, hdm⟩ := List.mem_flatten.mp hd
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hps
    have hff : f ∈ fs.faces := by rw [hgdata] at hf; exact hf
    have hfl := (hfb_parts.2 f hff).2
    unfold GraphData.listPairs at hdm
    have hp := List.of_mem_zip hdm
    refine ⟨hfl d.1 hp.1, hfl d.2 ?_⟩
    cases f with
    | nil => simp [GraphData.rot1] at hp
    | cons a t =>
      simp only [GraphData.rot1, List.mem_append, List.mem_singleton] at hp
      rcases hp.2 with ht | rfl
      · exact List.mem_cons_of_mem _ ht
      · exact List.mem_cons_self ..
  have hnd_darts : g.darts.Nodup := by
    rw [← hallDarts_eq]; exact (checkNodupDartsAux_sound allDarts .e hd_lt32 hndb_t).1
  have hraw_spec := buildRawDartsAll_spec g hnd_darts 0 0 fs.faces
    (fun j hj => ⟨by rw [hgdata]; simpa using hj, by simp [hgdata]⟩)
    (fun j hj => (hfb_parts.2 fs.faces[j] (List.getElem_mem hj)).1)
  have helems_eq : elems = g.elements := by rw [hgdata]; exact elementsOfFaces_eq fs.faces
  have helems_lt : ∀ v ∈ elems, v < 32 := by
    intro v hv
    have hm : v ∈ fs.faces.flatten := by
      have : ∀ l : List Nat, ∀ x ∈ Core.elementsGo l, x ∈ l := by
        intro l; induction l with
        | nil => intro x h; cases h
        | cons a tl ih =>
          intro x hx; unfold Core.elementsGo at hx
          split at hx
          · exact List.mem_cons_of_mem _ (ih x hx)
          · rcases List.mem_cons.mp hx with rfl | htl
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (ih x htl)
      exact this _ v hv
    obtain ⟨f, hf, hvf⟩ := List.mem_flatten.mp hm
    exact (hfb_parts.2 f hf).2 v hvf
  have helems_nd : elems.Nodup := by
    have hgo : ∀ l : List Nat, (Core.elementsGo l).Nodup ∧ ∀ x, x ∈ Core.elementsGo l ↔ x ∈ l := by
      intro l; induction l with
      | nil => exact ⟨List.nodup_nil, fun _ => Iff.rfl⟩
      | cons a tl ih =>
        unfold Core.elementsGo
        by_cases hc : tl.contains a = true
        · rw [if_pos hc]; refine ⟨ih.1, fun x => ?_⟩
          rw [ih.2, List.mem_cons]; constructor
          · exact Or.inr
          · rintro (rfl | h); exact List.contains_iff_mem.mp hc; exact h
        · rw [if_neg hc]
          have hna : a ∉ tl := fun h => hc (List.contains_iff_mem.mpr h)
          refine ⟨List.nodup_cons.mpr ⟨fun h => hna ((ih.2 a).mp h), ih.1⟩, fun x => ?_⟩
          rw [List.mem_cons, List.mem_cons, ih.2]
    exact (hgo _).1
  have hedges_spec := dedupEdgesAux_spec allDarts .e hd_lt32
  have hedges_le : ∀ e ∈ edges, e.1 < 32 ∧ e.2 < 32 ∧ e.1 ≤ e.2 := by
    intro e he
    obtain ⟨⟨d, _, rfl⟩, h1, h2⟩ := hedges_spec.1 e he
    refine ⟨h1, h2, ?_⟩
    unfold canonPair
    by_cases hle : Nat.ble d.1 d.2 = true
    · rw [if_pos hle]; exact Nat.ble_eq.mp hle
    · rw [if_neg hle]; dsimp only
      have : ¬(d.1 ≤ d.2) := fun h => hle (Nat.ble_eq.mpr h)
      omega
  -- Verify `buildNodeIdxTreeAux`, `buildEdgeIdxTreeAux`, `buildRawByPair`
  have hnodeIdx := buildNodeIdxTreeAux_spec elems 0 .e helems_nd helems_lt
  have hedgeIdx := buildEdgeIdxTreeAux_spec edges 0 .e hedges_spec.2.2 hedges_le
  have hrawByPair := buildRawByPair_spec rawDarts .e (by rw [← hallDarts_eq] at hnd_darts; exact hnd_darts)
    (fun rd hrd => by
      have : rd.d ∈ allDarts := List.mem_map.mpr ⟨rd, hrd, rfl⟩
      exact hd_lt32 rd.d this)
  -- Helper: `rawByPair` lookup for ANY dart `d ∈ g.darts`!
  have hraw_lookup : ∀ {d : Nat × Nat} (hd : d ∈ g.darts),
      ∃ (k : Nat) (hk : k < rawDarts.length),
        let rd := rawDarts[k]
        (buildRawByPair rawDarts .e).get? 4 (pairKey d.1 d.2) = some rd ∧
        rd.d = d ∧ rd.di = k ∧ rd.fi = g.faceOf d ∧ rd.fi < nF ∧
        rd.flen = (g.faces.getD rd.fi []).length ∧
        rd.nextD = g.nextDart d ∧ rd.prevD = g.prevDart d := by
    intro d hd
    have hda : d ∈ allDarts := hallDarts_eq ▸ hd
    have hdlt := hd_lt32 d hda
    obtain ⟨k, hk, hdk⟩ := List.getElem_of_mem hda
    have hk_raw : k < rawDarts.length := by simpa [allDarts] using hk
    have hrk := hraw_spec.2 k hk_raw
    have hdk_eq : rawDarts[k].d = d := by simpa [allDarts] using hdk
    have hfind : rawDarts.find? (fun rd => decide (rd.d = d)) = some rawDarts[k] := by
      have hm : rawDarts[k] ∈ rawDarts := List.getElem_mem hk_raw
      cases hf : rawDarts.find? (fun rd => decide (rd.d = d)) with
      | none =>
        have := (List.find?_eq_none.mp hf) rawDarts[k] hm
        exact absurd (decide_eq_true hdk_eq) this
      | some rd' =>
        have hsat := List.find?_some hf
        have hmem' := List.mem_of_find?_eq_some hf
        obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hmem'
        have heq_d : rawDarts[k'].d = rawDarts[k].d := (of_decide_eq_true hsat).trans hdk_eq.symm
        have hkk : k' = k := by
          have hnd_a : allDarts.Nodup := hallDarts_eq ▸ hnd_darts
          have hfin := List.nodup_iff_injective_getElem.mp hnd_a
            (a₁ := ⟨k', by simpa [allDarts] using hk'⟩) (a₂ := ⟨k, hk⟩) (by simpa [allDarts] using heq_d)
          exact Fin.mk.inj hfin
        subst hkk; rfl
    have hget := hrawByPair d.1 d.2 hdlt.1 hdlt.2
    rw [hfind] at hget
    have hd_flat : (fs.faces.map Core.listPairs).flatten[k]'(by rw [← buildRawDartsAll_length 0 0]; exact hk_raw) = d :=
      hrk.1.symm.trans hdk_eq
    rw [hd_flat] at hrk
    exact ⟨k, hk_raw, hget, hdk_eq, by simpa using hrk.2.1,
      hrk.2.2.1, by rw [hgdata] at hrk; exact hrk.2.2.2.1,
      hrk.2.2.2.2.1, hrk.2.2.2.2.2.1, hrk.2.2.2.2.2.2⟩
  -- Helper: `denseVal` on each of the 8 regions!
  have hdv_yn : ∀ {v : Nat}, v ∈ elems →
      let ni := (buildNodeIdxTreeAux 0 elems .e).getD 2 v 0
      ni < nVars ∧ denseVal st dgc0 ni = st.ctx.P (.inl (.yn v)) := by
    intro v hv
    have hv32 := helems_lt v hv
    have hget := hnodeIdx v hv32
    rw [dif_pos hv, Nat.zero_add] at hget
    have hni_eq : (buildNodeIdxTreeAux 0 elems .e).getD 2 v 0 = elems.idxOf v := by
      unfold L8.getD; rw [hget]
    have hni_lt : elems.idxOf v < nE := List.idxOf_lt_length_iff.mpr hv
    rw [hni_eq]
    refine ⟨by omega, ?_⟩
    unfold denseVal; rw [if_pos hni_lt]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hni_lt, Option.getD_some, List.getElem_idxOf]
  have hdv_ye : ∀ {d : Nat × Nat}, d ∈ g.darts →
      let ei := (buildEdgeIdxTreeAux 0 edges .e).getD 4 (pairKey d.1 d.2) 0
      ei < nEd ∧ Nat.add baseYe ei < nVars ∧
      (let e := edges.getD ei (0, 0); (e.1 = d.1 ∧ e.2 = d.2) ∨ (e.1 = d.2 ∧ e.2 = d.1)) ∧
      denseVal st dgc0 (Nat.add baseYe ei) = dist (st.ctx.h d.1) (st.ctx.h d.2) := by
    intro d hd
    have hda : d ∈ allDarts := hallDarts_eq ▸ hd
    have hdlt := hd_lt32 d hda
    have hcm : canonPair d ∈ edges := hedges_spec.2.1 d hda (by simp [L8.get?])
    have hget := hedgeIdx d.1 d.2 hdlt.1 hdlt.2
    rw [dif_pos hcm, Nat.zero_add] at hget
    have hei_eq : (buildEdgeIdxTreeAux 0 edges .e).getD 4 (pairKey d.1 d.2) 0 = edges.idxOf (canonPair d) := by
      unfold L8.getD; rw [hget]
    have hei_lt : edges.idxOf (canonPair d) < nEd := List.idxOf_lt_length_iff.mpr hcm
    have he_eq : edges.getD (edges.idxOf (canonPair d)) (0, 0) = canonPair d := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hei_lt, Option.getD_some, List.getElem_idxOf]
    rw [hei_eq]
    refine ⟨hei_lt, by simp only [nat_add_eq]; omega, by rw [he_eq]; exact canonPair_spec d, ?_⟩
    unfold denseVal; dsimp only [dgc0]
    simp only [nat_add_eq]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hsub : baseYe + edges.idxOf (canonPair d) - baseYe = edges.idxOf (canonPair d) := by omega
    rw [hsub, he_eq]
    rcases canonPair_spec d with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, dist_comm]
  have hdv_sol : ∀ {fi : Nat}, fi < nF →
      Nat.add baseSol fi < nVars ∧ denseVal st dgc0 (Nat.add baseSol fi) = st.ctx.P (.inl (.sol fi)) := by
    intro fi hfi
    refine ⟨by simp only [nat_add_eq]; omega, ?_⟩
    unfold denseVal; dsimp only [dgc0]; simp only [nat_add_eq]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [show baseSol + fi - baseSol = fi by omega]
  have hdv_tau : ∀ {fi : Nat}, fi < nF →
      Nat.add baseTau fi < nVars ∧ denseVal st dgc0 (Nat.add baseTau fi) = st.ctx.P (.inl (.tau fi)) := by
    intro fi hfi
    refine ⟨by simp only [nat_add_eq]; omega, ?_⟩
    unfold denseVal; dsimp only [dgc0]; simp only [nat_add_eq]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [show baseTau + fi - baseTau = fi by omega]
  have hdv_az : ∀ {di : Nat}, di < nD →
      Nat.add baseAz di < nVars ∧ denseVal st dgc0 (Nat.add baseAz di) = st.ctx.P (.inl (.azim (dr g di))) := by
    intro di hdi
    refine ⟨by simp only [nat_add_eq]; omega, ?_⟩
    unfold denseVal; dsimp only [dgc0]; simp only [nat_add_eq]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [show baseAz + di - baseAz = di by omega]
  have hdv_rh : ∀ {di : Nat}, di < nD →
      Nat.add baseRh di < nVars ∧ denseVal st dgc0 (Nat.add baseRh di) = st.ctx.P (.inl (.rhazim (dr g di))) := by
    intro di hdi
    refine ⟨by simp only [nat_add_eq]; omega, ?_⟩
    unfold denseVal; dsimp only [dgc0]; simp only [nat_add_eq]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [show baseRh + di - baseRh = di by omega]
  have hdarts_eq_L : g.darts = listOfDarts st.ctx.L := by
    unfold GraphData.darts GraphData.pairLists listOfDarts
    rw [hgdata, hfaces]; congr 1; apply List.map_congr_left
    intro f _; cases f <;> rfl
  have hdr_eq : ∀ (m : Nat) (hm : m < rawDarts.length), dr g m = rawDarts[m].d := by
    intro m hm
    have hm_a : m < allDarts.length := by simpa [allDarts] using hm
    have hm_g : m < g.darts.length := hallDarts_eq ▸ hm_a
    unfold dr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_g, Option.getD_some]
    have h := congrArg (fun l => l[m]?) hallDarts_eq
    rw [List.getElem?_eq_getElem hm_a, List.getElem?_eq_getElem hm_g] at h
    have h' := (Option.some.inj h).symm
    simpa [allDarts] using h'
  have hdv_az_d : ∀ {d : Nat × Nat} (hd : d ∈ g.darts),
      let rd := (buildRawByPair rawDarts .e).getD 4 (pairKey d.1 d.2) defaultRawDart
      Nat.add baseAz rd.di < nVars ∧ denseVal st dgc0 (Nat.add baseAz rd.di) = st.ctx.P (.inl (.azim d)) := by
    intro d hd
    obtain ⟨k, hk, hget, hdeq, hdi, _⟩ := hraw_lookup hd
    have hrd_eq : (buildRawByPair rawDarts .e).getD 4 (pairKey d.1 d.2) defaultRawDart = rawDarts[k] := by
      unfold L8.getD; rw [hget]
    dsimp only; rw [hrd_eq, hdi]
    obtain ⟨hlt, hev⟩ := hdv_az hk
    exact ⟨hlt, by rw [hev, hdr_eq k hk, hdeq]⟩
  have hdv_rh_d : ∀ {d : Nat × Nat} (hd : d ∈ g.darts),
      let rd := (buildRawByPair rawDarts .e).getD 4 (pairKey d.1 d.2) defaultRawDart
      Nat.add baseRh rd.di < nVars ∧ denseVal st dgc0 (Nat.add baseRh rd.di) = st.ctx.P (.inl (.rhazim d)) := by
    intro d hd
    obtain ⟨k, hk, hget, hdeq, hdi, _⟩ := hraw_lookup hd
    have hrd_eq : (buildRawByPair rawDarts .e).getD 4 (pairKey d.1 d.2) defaultRawDart = rawDarts[k] := by
      unfold L8.getD; rw [hget]
    dsimp only; rw [hrd_eq, hdi]
    obtain ⟨hlt, hev⟩ := hdv_rh hk
    exact ⟨hlt, by rw [hev, hdr_eq k hk, hdeq]⟩
  have hv_mem_elems : ∀ {d : Nat × Nat}, d ∈ g.darts → d.1 ∈ elems ∧ d.2 ∈ elems := by
    intro d hd
    have hda : d ∈ allDarts := hallDarts_eq ▸ hd
    obtain ⟨ps, hps, hdm⟩ := List.mem_flatten.mp hd
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hps
    have hff : f ∈ fs.faces := by rw [hgdata] at hf; exact hf
    unfold GraphData.listPairs at hdm
    have hp := List.of_mem_zip hdm
    have hm1 : d.1 ∈ fs.faces.flatten := List.mem_flatten.mpr ⟨f, hff, hp.1⟩
    have hm2 : d.2 ∈ fs.faces.flatten := List.mem_flatten.mpr ⟨f, hff, by
      cases f with
      | nil => simp [GraphData.rot1] at hp
      | cons a t =>
        simp only [GraphData.rot1, List.mem_append, List.mem_singleton] at hp
        rcases hp.2 with ht | rfl
        · exact List.mem_cons_of_mem _ ht
        · exact List.mem_cons_self ..⟩
    have hmem_go : ∀ (l : List Nat) (x : Nat), x ∈ l → x ∈ Core.elementsGo l := by
      intro l; induction l with
      | nil => intro _ h; cases h
      | cons a tl ih =>
        intro x hx; unfold Core.elementsGo
        by_cases hc : tl.contains a = true
        · rw [if_pos hc]
          rcases List.mem_cons.mp hx with rfl | htl
          · exact ih x (List.contains_iff_mem.mp hc)
          · exact ih x htl
        · rw [if_neg hc]
          rcases List.mem_cons.mp hx with rfl | htl
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (ih x htl)
    exact ⟨hmem_go _ _ hm1, hmem_go _ _ hm2⟩
  -- Helper: filtered rawDarts match `g.dartsK k`!
  have hdk_align : ∀ (k : Nat),
      (rawDarts.filter (fun rd => Nat.beq rd.flen k)).map (fun rd => rd.d) = g.dartsK k := by
    intro k
    have hgo : ∀ (fi0 di0 : Nat) (fs' : List (List Nat)),
        ((buildRawDartsAll fi0 di0 fs').filter (fun rd => Nat.beq rd.flen k)).map (fun rd => rd.d) =
        ((fs'.zip (fs'.map Core.listPairs)).filterMap (fun p => if p.1.length == k then some p.2 else none)).flatten := by
      intro fi0 di0 fs'
      induction fs' generalizing fi0 di0 with
      | nil => rfl
      | cons f rest ih =>
        simp only [buildRawDartsAll, List.filter_append, List.map_append, List.map_cons,
          List.zip_cons_cons, List.filterMap_cons, List.flatten_append, ih]
        congr 1
        have hs := buildRawDartsFace_spec fi0 f.length (Core.listPairs f) di0
        have hall_fl : ∀ rd ∈ buildRawDartsFace fi0 f.length (Core.listPairs f) di0, rd.flen = f.length := by
          intro rd hrd
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrd
          exact (hs.2 j (by omega)).2.2.2.1
        by_cases hf : f.length = k
        · rw [if_pos (beq_iff_eq.mpr hf)]
          have hfilt : (buildRawDartsFace fi0 f.length (Core.listPairs f) di0).filter (fun rd => Nat.beq rd.flen k) =
              buildRawDartsFace fi0 f.length (Core.listPairs f) di0 :=
            List.filter_eq_self.mpr (fun rd hrd => Nat.beq_eq.mpr ((hall_fl rd hrd).trans hf))
          rw [hfilt]; simp only [List.flatten_cons]
          congr 1
          apply List.ext_getElem (by rw [List.length_map]; exact hs.1)
          intro j hj1 hj2; simp only [List.getElem_map]; exact (hs.2 j hj2).1
        · rw [if_neg (by simp [beq_iff_eq, hf])]
          have hfilt : (buildRawDartsFace fi0 f.length (Core.listPairs f) di0).filter (fun rd => Nat.beq rd.flen k) = [] :=
            List.filter_eq_nil_iff.mpr (fun rd hrd => by simp [Nat.beq_eq, hall_fl rd hrd, hf])
          rw [hfilt]; rfl
    have h1 := hgo 0 0 fs.faces
    rw [h1]
    unfold GraphData.dartsK GraphData.pairLists
    rw [hgdata]; rfl
  have hdk_len : ∀ k, (rawDarts.filter (fun rd => Nat.beq rd.flen k)).length = (g.dartsK k).length := by
    intro k; rw [← hdk_align k, List.length_map]
  have hdk_get : ∀ (k i : Nat) (hi : i < (rawDarts.filter (fun rd => Nat.beq rd.flen k)).length),
      let rd := (rawDarts.filter (fun rd => Nat.beq rd.flen k))[i]
      rd.d = dk g k i ∧ rd.d ∈ g.darts ∧ rd.fi = g.faceOf rd.d ∧ rd.fi < nF ∧
      rd.nextD = g.nextDart rd.d ∧ rd.prevD = g.prevDart rd.d ∧
      rd.di < nD ∧ dr g rd.di = rd.d := by
    intro k i hi
    have hmem_f : (rawDarts.filter (fun rd => Nat.beq rd.flen k))[i] ∈ rawDarts :=
      (List.mem_filter.mp (List.getElem_mem hi)).1
    obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem hmem_f
    have hr := hraw_spec.2 m hm
    have hd_flat : (fs.faces.map Core.listPairs).flatten[m]'(by rw [← buildRawDartsAll_length 0 0]; exact hm) = rawDarts[m].d :=
      hr.1.symm
    rw [hd_flat] at hr
    have hd_eq : (rawDarts.filter (fun rd => Nat.beq rd.flen k))[i].d = dk g k i := by
      have hi' : i < (g.dartsK k).length := by rw [← hdk_len k]; exact hi
      have hi_m : i < ((rawDarts.filter (fun rd => Nat.beq rd.flen k)).map (fun rd => rd.d)).length := by
        simpa [List.length_map] using hi
      unfold dk; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      have h := congrArg (fun l => l[i]?) (hdk_align k)
      rw [List.getElem?_eq_getElem hi_m, List.getElem?_eq_getElem hi'] at h
      have h' := Option.some.inj h
      simpa only [List.getElem_map] using h'
    have hda : rawDarts[m].d ∈ g.darts := by
      rw [← hallDarts_eq]; exact List.mem_map.mpr ⟨rawDarts[m], List.getElem_mem hm, rfl⟩
    have hdr_m : dr g m = rawDarts[m].d := hdr_eq m hm
    dsimp only at hr ⊢
    change rawDarts[m].d = rawDarts[m].d ∧ rawDarts[m].di = 0 + m ∧
      rawDarts[m].fi = g.faceOf rawDarts[m].d ∧ rawDarts[m].fi < g.faces.length ∧
      rawDarts[m].flen = (g.faces.getD rawDarts[m].fi []).length ∧
      rawDarts[m].nextD = g.nextDart rawDarts[m].d ∧ rawDarts[m].prevD = g.prevDart rawDarts[m].d at hr
    rw [hmeq] at hr hda hdr_m
    refine ⟨hd_eq, hda, hr.2.2.1, by rw [hgdata] at hr; exact hr.2.2.2.1,
      hr.2.2.2.2.2.1, hr.2.2.2.2.2.2, by rw [hr.2.1]; simpa using hm,
      by rw [hr.2.1, Nat.zero_add]; exact hdr_m⟩
  -- Assemble ALL fields of `DenseCacheValid`!
  refine
    { faces_eq := hfaces
      nE_eq := by show elems.length = g.elements.length; rw [helems_eq]
      nF_eq := by show fs.faces.length = g.faces.length; rw [hgdata]
      nD_eq := by rw [← hallDarts_eq]; simp [allDarts, nD]
      nD3_eq := by show (List.map _ _).length = _; rw [List.length_map, hdk_len 3]
      nD4_eq := by show (List.map _ _).length = _; rw [List.length_map, hdk_len 4]
      nD5_eq := by show (List.map _ _).length = _; rw [List.length_map, hdk_len 5]
      nD6_eq := by show (List.map _ _).length = _; rw [List.length_map, hdk_len 6]
      nE_lt := hsz_ok.1
      nEd_lt := hsz_ok.2.1
      nF_lt := hfb_parts.1
      nD_lt := hsz_ok.2.2.1
      nVars_le := hsz_ok.2.2.2
      baseLn_eq := rfl
      baseRho_eq := rfl
      baseYe_eq := rfl
      baseSol_eq := rfl
      baseTau_eq := rfl
      baseAz_eq := rfl
      baseRh_eq := rfl
      nVars_eq := rfl
      elems_eq := helems_eq
      elems_lt := helems_lt
      elemMask_iff := fun v => by
        show bitTest (buildElemMask elems 0) v = true ↔ v ∈ g.elements
        rw [buildElemMask_spec, bitTest_zero, Bool.false_eq_true, false_or, helems_eq]
      edges_len := rfl
      edgeClasses_eq := rfl
      edges_mem := fun ei hei => by
        have hmem : edges[ei] ∈ edges := List.getElem_mem hei
        obtain ⟨⟨d, hd, heq⟩, _⟩ := hedges_spec.1 _ hmem
        refine ⟨d, hallDarts_eq ▸ hd, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hei, Option.getD_some, heq]
        exact canonPair_spec d
      edgeIdx_spec := fun {u v ei} hu hv hget => by
        rw [hedgeIdx u v hu hv] at hget
        by_cases hcm : canonPair (u, v) ∈ edges
        · rw [dif_pos hcm, Nat.zero_add, Option.some.injEq] at hget
          subst hget
          have hei : edges.idxOf (canonPair (u, v)) < nEd := List.idxOf_lt_length_iff.mpr hcm
          refine ⟨hei, ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hei, Option.getD_some, List.getElem_idxOf]
          exact canonPair_spec (u, v)
        · rw [dif_neg hcm] at hget; cases hget
      rawByPair_spec := fun {u v rd} hu hv hget => by
        rw [hrawByPair u v hu hv] at hget
        cases hf : rawDarts.find? (fun x => decide (x.d = (u, v))) with
        | none => rw [hf] at hget; cases hget
        | some rd' =>
          rw [hf, Option.some.injEq] at hget; subst hget
          have hdeq : rd'.d = (u, v) := of_decide_eq_true (by simpa using List.find?_some hf)
          obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hf)
          subst hmeq
          have hr := hraw_spec.2 m hm
          have hd_flat : (fs.faces.map Core.listPairs).flatten[m]'(by rw [← buildRawDartsAll_length 0 0]; exact hm) = rawDarts[m].d :=
            hr.1.symm
          rw [hd_flat] at hr
          have hda : (u, v) ∈ g.darts := by
            rw [← hallDarts_eq, ← hdeq]; exact List.mem_map.mpr ⟨rawDarts[m], List.getElem_mem hm, rfl⟩
          exact ⟨hdeq, hda, by rw [← hdeq]; exact hr.2.2.1, by rw [hgdata] at hr; exact hr.2.2.2.1,
            hr.2.2.2.2.1, by rw [← hdeq]; exact hr.2.2.2.2.2.1, by rw [← hdeq]; exact hr.2.2.2.2.2.2⟩
      nodeInfo_spec := fun i hi => by
        dsimp only [dgc0] at hi
        rw [L8.ofList_getD 2 _ _ (by simp; omega) (by simp; omega)]
        simp only [List.getElem_map, List.getElem_range]
        have hv_eq : elems.getD i 0 = el g i := by unfold el; rw [helems_eq]
        have hln_ev : denseVal st dgc0 (Nat.add baseLn i) = st.ctx.P (.inl (.ln (el g i))) := by
          unfold denseVal; dsimp only [dgc0]; simp only [nat_add_eq]
          rw [if_neg (by omega), if_pos (by omega), show baseLn + i - baseLn = i by omega, hv_eq]
        have hrho_ev : denseVal st dgc0 (Nat.add baseRho i) = st.ctx.P (.inl (.rho (el g i))) := by
          unfold denseVal; dsimp only [dgc0]; simp only [nat_add_eq]
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show baseRho + i - baseRho = i by omega, hv_eq]
        have hyn_ev : denseVal st dgc0 i = st.ctx.P (.inl (.yn (el g i))) := by
          unfold denseVal; dsimp only [dgc0]; rw [if_pos hi, hv_eq]
        have hnds_map : ((rawDarts.filter (fun rd => Nat.beq rd.d.1 (elems.getD i 0))).map (fun rd => rd.d)) =
            g.nodeDarts (el g i) := by
          rw [hv_eq]; unfold GraphData.nodeDarts
          rw [← hallDarts_eq]; dsimp only [allDarts]
          rw [List.filter_map]; congr 1; apply List.filter_congr; intro rd _
          exact Bool.eq_iff_iff.mpr (by simp only [Function.comp_apply, Nat.beq_eq, beq_iff_eq])
        have hnds_az : ((rawDarts.filter (fun rd => Nat.beq rd.d.1 (elems.getD i 0))).map
            (fun rd => Nat.add baseAz rd.di)).map (denseVal st dgc0) =
            (g.nodeDarts (el g i)).map (fun d => st.ctx.P (.inl (.azim d))) := by
          rw [← hnds_map, List.map_map, List.map_map]
          apply List.map_congr_left
          intro rd hrd
          have hm : rd ∈ rawDarts := (List.mem_filter.mp hrd).1
          obtain ⟨m, hm', rfl⟩ := List.getElem_of_mem hm
          have hr := hraw_spec.2 m hm'; dsimp only at hr
          have hdi : rawDarts[m].di = m := by simpa [rawDarts] using hr.2.1
          simp only [Function.comp_apply, hdi]
          rw [(hdv_az hm').2, hdr_eq m hm']
        have hnds_rh : ((rawDarts.filter (fun rd => Nat.beq rd.d.1 (elems.getD i 0))).map
            (fun rd => Nat.add baseRh rd.di)).map (denseVal st dgc0) =
            (g.nodeDarts (el g i)).map (fun d => st.ctx.P (.inl (.rhazim d))) := by
          rw [← hnds_map, List.map_map, List.map_map]
          apply List.map_congr_left
          intro rd hrd
          have hm : rd ∈ rawDarts := (List.mem_filter.mp hrd).1
          obtain ⟨m, hm', rfl⟩ := List.getElem_of_mem hm
          have hr := hraw_spec.2 m hm'; dsimp only at hr
          have hdi : rawDarts[m].di = m := by simpa [rawDarts] using hr.2.1
          simp only [Function.comp_apply, hdi]
          rw [(hdv_rh hm').2, hdr_eq m hm']
        refine ⟨hv_eq, by omega, by simp only [nat_add_eq]; omega,
          by simp only [nat_add_eq]; omega,
          hyn_ev, hln_ev, hrho_ev, ?_, ?_, by rw [hnds_az], by rw [hnds_rh]⟩
        · intro k hk; obtain ⟨rd, hrd, rfl⟩ := List.mem_map.mp hk
          obtain ⟨m, hm', rfl⟩ := List.getElem_of_mem (List.mem_filter.mp hrd).1
          have hr := hraw_spec.2 m hm'; dsimp only at hr
          have hdi : rawDarts[m].di = m := by simpa [rawDarts] using hr.2.1
          simp only [nat_add_eq, hdi]; omega
        · intro k hk; obtain ⟨rd, hrd, rfl⟩ := List.mem_map.mp hk
          obtain ⟨m, hm', rfl⟩ := List.getElem_of_mem (List.mem_filter.mp hrd).1
          have hr := hraw_spec.2 m hm'; dsimp only at hr
          have hdi : rawDarts[m].di = m := by simpa [rawDarts] using hr.2.1
          simp only [nat_add_eq, hdi]; omega
      faceInfo_spec := fun i hi => by
        rw [L8.ofList_getD 2 _ _ (by simp; omega) (by simp; omega)]
        simp only [List.getElem_map, List.getElem_range]
        have hf_eq : (L8.ofList 2 fs.faces).getD 2 i [] = g.faces.getD i [] := by
          rw [L8.ofList_getD 2 fs.faces [] (by omega) hi, hgdata]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        have hpk_eq : Core.listPairs ((L8.ofList 2 fs.faces).getD 2 i []) = pk g i := by
          rw [hf_eq, listPairs_eq_gd]; unfold pk GraphData.pairLists
          have hi' : i < g.faces.length := by rw [hgdata]; exact hi
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
        have hpk_sub : ∀ d ∈ pk g i, d ∈ g.darts := by
          intro d hd
          have hi' : i < g.pairLists.length := by rw [GraphData.pairLists, List.length_map, hgdata]; exact hi
          unfold pk at hd
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some] at hd
          exact List.mem_flatten.mpr ⟨g.pairLists[i], List.getElem_mem hi', hd⟩
        refine ⟨by show (L8.ofList 2 fs.faces |>.getD 2 i []).length = (g.faces.getD i []).length; rw [hf_eq],
          trivial, (hdv_sol hi).1, (hdv_tau hi).1, (hdv_sol hi).2, (hdv_tau hi).2,
          ?_, ?_, ?_, ?_⟩
        · intro k hk; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hk
          exact (hdv_az_d (hpk_sub d (hpk_eq ▸ hd))).1
        · intro k hk; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hk
          exact (hdv_rh_d (hpk_sub d (hpk_eq ▸ hd))).1
        · rw [hpk_eq, List.map_map]; congr 1; apply List.map_congr_left
          intro d hd; exact (hdv_az_d (hpk_sub d hd)).2
        · rw [hpk_eq, List.map_map]; congr 1; apply List.map_congr_left
          intro d hd; exact (hdv_rh_d (hpk_sub d hd)).2
      dartInfo_spec := fun i hi => by
        rw [L8.ofList_getD 3 _ _ (by simp; omega) (by simp; omega)]
        simp only [List.getElem_map]
        have hr := hraw_spec.2 i hi
        have hdi_d : rawDarts[i].d = dr g i := (hdr_eq i hi).symm
        have hd_flat : (fs.faces.map Core.listPairs).flatten[i]'(by rw [← buildRawDartsAll_length 0 0]; exact hi) = dr g i :=
          hr.1.symm.trans hdi_d
        rw [hd_flat] at hr
        have hd_mem : dr g i ∈ g.darts := by
          rw [← hallDarts_eq, ← hdi_d]; exact List.mem_map.mpr ⟨rawDarts[i], List.getElem_mem hi, rfl⟩
        have hd_L : dr g i ∈ listOfDarts st.ctx.L := hdarts_eq_L ▸ hd_mem
        have hnp := dart_next_prev_mem' st hd_L
        have hprv_mem : g.prevDart (dr g i) ∈ g.darts := hdarts_eq_L.symm ▸ hnp.2
        have hal := dart_alias_eqs st hd_L
        have hv12 := hv_mem_elems hd_mem
        have hv3 := (hv_mem_elems hprv_mem).1
        have hdi_lt32 := hd_lt32 (dr g i) (hallDarts_eq ▸ hd_mem)
        have hprv_eq : rawDarts[i].prevD = g.prevDart (dr g i) := hr.2.2.2.2.2.2
        have hfi_eq : rawDarts[i].fi = g.faceOf (dr g i) := hr.2.2.1
        refine ⟨hdi_d, hfi_eq, trivial, by rw [hdi_d], by rw [hdi_d]; exact hdi_lt32.1,
          by rw [hdi_d]; exact (hdv_yn hv12.1).1, by rw [hdi_d]; exact (hdv_yn hv12.2).1,
          by rw [hprv_eq]; exact (hdv_yn hv3).1,
          by rw [hprv_eq]; exact (hdv_ye hprv_mem).2.1, by rw [hdi_d]; exact (hdv_ye hd_mem).2.1,
          by rw [hr.2.1, Nat.zero_add]; exact (hdv_az hi).1, by rw [hr.2.1, Nat.zero_add]; exact (hdv_rh hi).1,
          by rw [hdi_d, (hdv_yn hv12.1).2, hal.1],
          by rw [hdi_d, (hdv_yn hv12.2).2, hal.2.1],
          by rw [hprv_eq, (hdv_yn hv3).2, hal.2.2.1],
          by rw [hprv_eq, (hdv_ye hprv_mem).2.2.2, hal.2.2.2.2.1],
          by rw [hdi_d, (hdv_ye hd_mem).2.2.2, hal.2.2.2.2.2.1],
          by rw [hr.2.1, Nat.zero_add, (hdv_az hi).2],
          by rw [hr.2.1, Nat.zero_add, (hdv_rh hi).2],
          by rw [hprv_eq], by rw [hdi_d], by rw [hdi_d, hprv_eq],
          hr.2.2.2.2.1⟩
      dk3_spec := fun i hi => by
        have hi' : i < (rawDarts.filter (fun rd => Nat.beq rd.flen 3)).length := by simpa [List.length_map] using hi
        rw [L8.ofList_getD 3 _ _ (by simp [List.length_map]; have := List.length_filter_le (fun rd : RawDart => Nat.beq rd.flen 3) rawDarts; omega) hi]
        simp only [List.getElem_map]
        set rd := (rawDarts.filter (fun rd => Nat.beq rd.flen 3))[i]
        obtain ⟨hd_eq, hd_mem, hfi_eq, hfi_lt, hnxt_eq, hprv_eq, hdi_lt, hdr_di⟩ := hdk_get 3 i hi'
        have hd_L : dk g 3 i ∈ listOfDarts st.ctx.L := hdarts_eq_L ▸ (hd_eq ▸ hd_mem)
        have hnp := dart_next_prev_mem' st hd_L
        have hnxt_mem : g.nextDart (dk g 3 i) ∈ g.darts := hdarts_eq_L.symm ▸ hnp.1
        have hprv_mem : g.prevDart (dk g 3 i) ∈ g.darts := hdarts_eq_L.symm ▸ hnp.2
        have hopp_L : oppDart (dk g 3 i) ∈ listOfDarts st.ctx.L := dart_opp_mem' st hd_L
        have hopp_mem : oppDart (dk g 3 i) ∈ g.darts := hdarts_eq_L.symm ▸ hopp_L
        have hoppNxt_L : g.nextDart (oppDart (dk g 3 i)) ∈ listOfDarts st.ctx.L := (dart_next_prev_mem' st hopp_L).1
        have hoppNxt_mem : g.nextDart (oppDart (dk g 3 i)) ∈ g.darts := hdarts_eq_L.symm ▸ hoppNxt_L
        have hopp2_L : oppDart (g.nextDart (dk g 3 i)) ∈ listOfDarts st.ctx.L := dart_opp_mem' st hnp.1
        have hopp2_mem : oppDart (g.nextDart (dk g 3 i)) ∈ g.darts := hdarts_eq_L.symm ▸ hopp2_L
        have hyapex_L : g.prevDart (oppDart (g.nextDart (dk g 3 i))) ∈ listOfDarts st.ctx.L :=
          (dart_next_prev_mem' st hopp2_L).2
        have hyapex_mem : g.prevDart (oppDart (g.nextDart (dk g 3 i))) ∈ g.darts := hdarts_eq_L.symm ▸ hyapex_L
        have hyapexP_mem : g.prevDart (g.prevDart (oppDart (g.nextDart (dk g 3 i)))) ∈ g.darts :=
          hdarts_eq_L.symm ▸ (dart_next_prev_mem' st hyapex_L).2
        -- RawDart lookups for oppRd, oppNextRd, oppNxt, yapexRd
        obtain ⟨k1, hk1, hget1, _, _, _, _, _, hnxt1, _⟩ := hraw_lookup hopp_mem
        have hoppRd_nxt : ((buildRawByPair rawDarts .e).getD 4 (pairKey rd.d.2 rd.d.1) defaultRawDart).nextD =
            g.nextDart (oppDart (dk g 3 i)) := by
          rw [hd_eq]; unfold L8.getD; exact (by change _ = _; rw [show (dk g 3 i).2 = (oppDart (dk g 3 i)).1 from rfl,
            show (dk g 3 i).1 = (oppDart (dk g 3 i)).2 from rfl, hget1]; exact hnxt1)
        obtain ⟨k2, hk2, hget2, _, _, _, _, _, _, hprv2⟩ := hraw_lookup hopp2_mem
        have hopp2_prv : ((buildRawByPair rawDarts .e).getD 4 (pairKey rd.nextD.2 rd.nextD.1) defaultRawDart).prevD =
            g.prevDart (oppDart (g.nextDart (dk g 3 i))) := by
          rw [hnxt_eq, hd_eq]; unfold L8.getD
          rw [show (g.nextDart (dk g 3 i)).2 = (oppDart (g.nextDart (dk g 3 i))).1 from rfl,
              show (g.nextDart (dk g 3 i)).1 = (oppDart (g.nextDart (dk g 3 i))).2 from rfl, hget2]
          exact hprv2
        obtain ⟨k3, hk3, hget3, _, _, _, _, _, _, hprv3⟩ := hraw_lookup hyapex_mem
        have hyapex_prv : ((buildRawByPair rawDarts .e).getD 4
            (pairKey (g.prevDart (oppDart (g.nextDart (dk g 3 i)))).1 (g.prevDart (oppDart (g.nextDart (dk g 3 i)))).2)
            defaultRawDart).prevD = g.prevDart (g.prevDart (oppDart (g.nextDart (dk g 3 i)))) := by
          unfold L8.getD; rw [hget3]; exact hprv3
        have hal := dart_alias_eqs st hd_L
        have hal_prv := dart_alias_eqs st hnp.2
        have hal_on := dart_alias_eqs st hoppNxt_L
        have hal_yp := dart_alias_eqs st hyapex_L
        have hnp_inv : g.nextDart (g.prevDart (dk g 3 i)) = dk g 3 i := nextDart_prevDart_eq g hnd_darts (hd_eq ▸ hd_mem)
        have hv12 := hv_mem_elems (hd_eq ▸ hd_mem)
        have hv3 := (hv_mem_elems hprv_mem).1
        have hdl32 := hd_lt32 _ (hallDarts_eq ▸ (hd_eq ▸ hd_mem))
        have hpl32 := hd_lt32 _ (hallDarts_eq ▸ hprv_mem)
        rw [hd_eq] at hfi_eq hnxt_eq hprv_eq hdr_di hoppRd_nxt
        rw [hnxt_eq] at hopp2_prv
        rw [hfi_eq, hnxt_eq, hprv_eq, hd_eq]
        refine ⟨rfl, hfi_eq ▸ hfi_lt, trivial, rfl, rfl, rfl, hdl32.1, hdl32.2, hpl32.1,
          (hdv_ye hnxt_mem).1, (hdv_ye hprv_mem).1, (hdv_ye (hd_eq ▸ hd_mem)).1,
          (hdv_ye hnxt_mem).2.2.1, (hdv_ye hprv_mem).2.2.1, (hdv_ye (hd_eq ▸ hd_mem)).2.2.1,
          rfl, rfl, rfl,
          (hdv_yn hv12.1).1, (hdv_yn hv12.2).1, (hdv_yn hv3).1,
          (hdv_ye hnxt_mem).2.1, (hdv_ye hprv_mem).2.1, (hdv_ye (hd_eq ▸ hd_mem)).2.1,
          (hdv_az hdi_lt).1, (hdv_az_d hnxt_mem).1, (hdv_az_d hprv_mem).1,
          (hdv_rh hdi_lt).1, (hdv_rh_d hnxt_mem).1, (hdv_rh_d hprv_mem).1,
          (hdv_sol (hfi_eq ▸ hfi_lt)).1, (hdv_tau (hfi_eq ▸ hfi_lt)).1,
          by rw [hoppRd_nxt]; exact (hdv_yn (hv_mem_elems hoppNxt_mem).2).1,
          by rw [hoppRd_nxt]; exact (hdv_ye hoppNxt_mem).2.1,
          by rw [hoppRd_nxt]; exact (hdv_az_d hoppNxt_mem).1,
          by rw [hopp2_prv, hyapex_prv]; exact (hdv_ye hyapexP_mem).2.1,
          by rw [hopp2_prv]; exact (hdv_ye hyapex_mem).2.1,
          by rw [(hdv_yn hv12.1).2, hal.1],
          by rw [(hdv_yn hv12.2).2, hal.2.1],
          by rw [(hdv_yn hv3).2, hal.2.2.1],
          by rw [(hdv_ye hnxt_mem).2.2.2, hal.2.2.2.1],
          by rw [(hdv_ye hprv_mem).2.2.2, hal.2.2.2.2.1],
          by rw [(hdv_ye (hd_eq ▸ hd_mem)).2.2.2, hal.2.2.2.2.2.1],
          by rw [(hdv_ye (hd_eq ▸ hd_mem)).2.2.2, hal_prv.2.2.2.1, hnp_inv],
          by rw [(hdv_az hdi_lt).2, hdr_di],
          by rw [(hdv_az_d hnxt_mem).2, hal.2.2.2.2.2.2.1],
          by rw [(hdv_az_d hprv_mem).2, hal.2.2.2.2.2.2.2.1],
          by rw [(hdv_rh hdi_lt).2, hdr_di],
          by rw [(hdv_rh_d hnxt_mem).2, hal.2.2.2.2.2.2.2.2.1],
          by rw [(hdv_rh_d hprv_mem).2, hal.2.2.2.2.2.2.2.2.2],
          (hdv_sol (hfi_eq ▸ hfi_lt)).2,
          (hdv_tau (hfi_eq ▸ hfi_lt)).2,
          by rw [hoppRd_nxt, (hdv_yn (hv_mem_elems hoppNxt_mem).2).2, hal_on.2.1],
          by rw [hoppRd_nxt, (hdv_ye hoppNxt_mem).2.2.2, hal_on.2.2.2.2.2.1],
          by rw [hoppRd_nxt, (hdv_az_d hoppNxt_mem).2],
          by rw [hopp2_prv, hyapex_prv, (hdv_ye hyapexP_mem).2.2.2, hal_yp.2.2.2.2.1],
          by rw [hopp2_prv, (hdv_ye hyapex_mem).2.2.2, hal_yp.2.2.2.2.2.1],
          rfl, rfl⟩
      dk4_spec := fun i hi => by
        have hi' : i < (rawDarts.filter (fun rd => Nat.beq rd.flen 4)).length := by simpa [List.length_map] using hi
        rw [L8.ofList_getD 3 _ _ (by simp [List.length_map]; have := List.length_filter_le (fun rd : RawDart => Nat.beq rd.flen 4) rawDarts; omega) hi]
        simp only [List.getElem_map]
        set rd := (rawDarts.filter (fun rd => Nat.beq rd.flen 4))[i]
        obtain ⟨hd_eq, hd_mem, hfi_eq, hfi_lt, hnxt_eq, hprv_eq, hdi_lt, hdr_di⟩ := hdk_get 4 i hi'
        have hd_L : dk g 4 i ∈ listOfDarts st.ctx.L := hdarts_eq_L ▸ (hd_eq ▸ hd_mem)
        have hnp := dart_next_prev_mem' st hd_L
        have hnxt_mem : g.nextDart (dk g 4 i) ∈ g.darts := hdarts_eq_L.symm ▸ hnp.1
        have hprv_mem : g.prevDart (dk g 4 i) ∈ g.darts := hdarts_eq_L.symm ▸ hnp.2
        have hpp_mem : g.prevDart (g.prevDart (dk g 4 i)) ∈ g.darts := hdarts_eq_L.symm ▸ (dart_next_prev_mem' st hnp.2).2
        have hpn_mem : g.prevDart (g.nextDart (dk g 4 i)) ∈ g.darts := hdarts_eq_L.symm ▸ (dart_next_prev_mem' st hnp.1).2
        obtain ⟨_, _, hgp, _, _, _, _, _, _, hprv_p⟩ := hraw_lookup hprv_mem
        obtain ⟨_, _, hgn, _, _, _, _, _, _, hprv_n⟩ := hraw_lookup hnxt_mem
        have hpp_eq : ((buildRawByPair rawDarts .e).getD 4 (pairKey (g.prevDart (dk g 4 i)).1 (g.prevDart (dk g 4 i)).2) defaultRawDart).prevD =
            g.prevDart (g.prevDart (dk g 4 i)) := by unfold L8.getD; rw [hgp]; exact hprv_p
        have hpn_eq : ((buildRawByPair rawDarts .e).getD 4 (pairKey (g.nextDart (dk g 4 i)).1 (g.nextDart (dk g 4 i)).2) defaultRawDart).prevD =
            g.prevDart (g.nextDart (dk g 4 i)) := by unfold L8.getD; rw [hgn]; exact hprv_n
        have hal := dart_alias_eqs st hd_L
        have hal_prv := dart_alias_eqs st hnp.2
        have hal_nxt := dart_alias_eqs st hnp.1
        have hv12 := hv_mem_elems (hd_eq ▸ hd_mem)
        have hv3 := (hv_mem_elems hprv_mem).1
        have hf_eq : (L8.ofList 2 fs.faces).getD 2 rd.fi [] = g.faces.getD rd.fi [] := by
          have hfi_lt' : rd.fi < fs.faces.length := hfi_lt
          rw [L8.ofList_getD 2 fs.faces [] (by omega) hfi_lt', hgdata]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi_lt', Option.getD_some]
        rw [hd_eq] at hfi_eq hnxt_eq hprv_eq hdr_di
        rw [hf_eq, hfi_eq, hnxt_eq, hprv_eq, hd_eq]
        refine ⟨rfl, hfi_eq ▸ hfi_lt, trivial,
          (hdv_yn hv12.1).1, (hdv_yn hv12.2).1, (hdv_yn hv3).1,
          (hdv_ye hprv_mem).2.1, (hdv_ye (hd_eq ▸ hd_mem)).2.1,
          by rw [hpp_eq]; exact (hdv_ye hpp_mem).2.1, (hdv_ye hprv_mem).2.1,
          by rw [hpn_eq]; exact (hdv_ye hpn_mem).2.1, (hdv_ye hnxt_mem).2.1,
          (hdv_az hdi_lt).1, (hdv_tau (hfi_eq ▸ hfi_lt)).1,
          by rw [(hdv_yn hv12.1).2, hal.1],
          by rw [(hdv_yn hv12.2).2, hal.2.1],
          by rw [(hdv_yn hv3).2, hal.2.2.1],
          by rw [(hdv_ye hprv_mem).2.2.2, hal.2.2.2.2.1],
          by rw [(hdv_ye (hd_eq ▸ hd_mem)).2.2.2, hal.2.2.2.2.2.1],
          by rw [hpp_eq, (hdv_ye hpp_mem).2.2.2, hal_prv.2.2.2.2.1],
          by rw [(hdv_ye hprv_mem).2.2.2, hal_prv.2.2.2.2.2.1],
          by rw [hpn_eq, (hdv_ye hpn_mem).2.2.2, hal_nxt.2.2.2.2.1],
          by rw [(hdv_ye hnxt_mem).2.2.2, hal_nxt.2.2.2.2.2.1],
          by rw [(hdv_az hdi_lt).2, hdr_di],
          (hdv_tau (hfi_eq ▸ hfi_lt)).2,
          rfl, rfl, rfl, rfl, rfl, rfl⟩
      dk5_spec := fun i hi => by
        have hi' : i < (rawDarts.filter (fun rd => Nat.beq rd.flen 5)).length := by simpa [List.length_map] using hi
        rw [L8.ofList_getD 3 _ _ (by simp [List.length_map]; have := List.length_filter_le (fun rd : RawDart => Nat.beq rd.flen 5) rawDarts; omega) hi]
        simp only [List.getElem_map]
        set rd := (rawDarts.filter (fun rd => Nat.beq rd.flen 5))[i]
        obtain ⟨hd_eq, _, hfi_eq, hfi_lt, _⟩ := hdk_get 5 i hi'
        have hf_eq : (L8.ofList 2 fs.faces).getD 2 rd.fi [] = g.faces.getD rd.fi [] := by
          have hfi_lt' : rd.fi < fs.faces.length := hfi_lt
          rw [L8.ofList_getD 2 fs.faces [] (by omega) hfi_lt', hgdata]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi_lt', Option.getD_some]
        rw [hd_eq] at hfi_eq; rw [hf_eq, hfi_eq]
        exact ⟨rfl, hfi_eq ▸ hfi_lt, trivial, (hdv_tau (hfi_eq ▸ hfi_lt)).1, (hdv_tau (hfi_eq ▸ hfi_lt)).2, rfl⟩
      dk6_spec := fun i hi => by
        have hi' : i < (rawDarts.filter (fun rd => Nat.beq rd.flen 6)).length := by simpa [List.length_map] using hi
        rw [L8.ofList_getD 3 _ _ (by simp [List.length_map]; have := List.length_filter_le (fun rd : RawDart => Nat.beq rd.flen 6) rawDarts; omega) hi]
        simp only [List.getElem_map]
        set rd := (rawDarts.filter (fun rd => Nat.beq rd.flen 6))[i]
        obtain ⟨hd_eq, _, hfi_eq, hfi_lt, _⟩ := hdk_get 6 i hi'
        rw [hd_eq] at hfi_eq; rw [hfi_eq]
        exact ⟨rfl, hfi_eq ▸ hfi_lt, trivial, (hdv_tau (hfi_eq ▸ hfi_lt)).1, (hdv_tau (hfi_eq ▸ hfi_lt)).2⟩ }

end Kepler.Text.LP.DenseCore.Sound
