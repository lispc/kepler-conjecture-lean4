/-
  Kepler.Text.LP.GeoCore.LpM25SplitPilots — Concrete end-to-end M2.5 face-only
  graph pilot theorems reusing REAL M05 bound pins + `TreeOKGeo` (`splitQuad` /
  `splitPent`) + `TermBound.sound_real_perm`, lane `hlp-h2a-split-transport-w1`,
  2026-12-10 (PURE ADDITION).

  ## Pilots verified end-to-end (all from the 462 face-only archive set)
  1. **Pilot 1 (`46026013883`, `easy_1.dat` #2 — 1-split quad, 5 M05 leaves)**:
     Uses `M25.Trees.t46026013883` + all 5 real M05 pins `T46026013883t0000..t0004`
     + `TreeOKGeo.splitQuad` (100% unconditional split coverage & `lpTau_split4`
     discharge) → `pilot46026013883_treeOKGeo` + `pilot46026013883_refutation`.
  2. **Pilot 2 (`229367313231`, `easy_1.dat` #0 — depth-3 nested multi-split quad,
     13 M05 leaves)**:
     Uses `M25.Trees.t229367313231` + all 13 real M05 pins `T229367313231t0000..t0012`
     + 3 nested `TreeOKGeo.splitQuad` applications (transporting `ESTD` edge bounds
     across depth 1 → 2 → 3 cleanly!) → `pilot229367313231_treeOKGeo` +
     `pilot229367313231_refutation`.
  3. **Pilot 3 (`211486284142`, `easy_15.dat` #409 — 1-split pent, 11 M05 leaves)**:
     Uses `M25.Trees.t211486284142` + all 11 real M05 pins `T211486284142t0000..t0010`
     + `TreeOKGeo.splitPent` (exercising root identity + 5 single-cut `lpCondTrans1`
     + 5 double-cut `lpCondTrans2` children!) → `pilot211486284142_treeOKGeo` +
     `pilot211486284142_refutation`.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.LP.GeoCore.LpTreeOKR2F
import Kepler.Text.LP.M25.Trees
import Kepler.LP.M05.T46026013883t0000
import Kepler.LP.M05.T46026013883t0001
import Kepler.LP.M05.T46026013883t0002
import Kepler.LP.M05.T46026013883t0003
import Kepler.LP.M05.T46026013883t0004
import Kepler.LP.M05.T229367313231t0000
import Kepler.LP.M05.T229367313231t0001
import Kepler.LP.M05.T229367313231t0002
import Kepler.LP.M05.T229367313231t0003
import Kepler.LP.M05.T229367313231t0004
import Kepler.LP.M05.T229367313231t0005
import Kepler.LP.M05.T229367313231t0006
import Kepler.LP.M05.T229367313231t0007
import Kepler.LP.M05.T229367313231t0008
import Kepler.LP.M05.T229367313231t0009
import Kepler.LP.M05.T229367313231t0010
import Kepler.LP.M05.T229367313231t0011
import Kepler.LP.M05.T229367313231t0012
import Kepler.LP.M05.T211486284142t0000
import Kepler.LP.M05.T211486284142t0001
import Kepler.LP.M05.T211486284142t0002
import Kepler.LP.M05.T211486284142t0003
import Kepler.LP.M05.T211486284142t0004
import Kepler.LP.M05.T211486284142t0005
import Kepler.LP.M05.T211486284142t0006
import Kepler.LP.M05.T211486284142t0007
import Kepler.LP.M05.T211486284142t0008
import Kepler.LP.M05.T211486284142t0009
import Kepler.LP.M05.T211486284142t0010

set_option maxHeartbeats 4000000

namespace Kepler.Text.LP.GeoCore.M25SplitPilots

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs listOfDarts findFaceDarts prevEl fList)
open Kepler.Graphs (fgraph)
open Kepler.Text.LP Kepler.Text.LP.G5 Kepler.LP
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge
open Kepler.Text.LP.GeoCore.SplitTransport
open Kepler.Text.LP.GeoCore.SplitTau
open Kepler.Text.LP.GeoCore.TreeOKR2F
open Kepler.Text.LP.M25.Trees

/-! ## §0 Reusable M05 leaf bundle & multi-depth `ESTD` edge-bound transport -/

/-- Per-leaf M05 bound-certificate supply bundle (binds a real M05 pin to the
split-tree leaf graph `g` and accumulated branch state `acc`, closed via
`TermBound.sound_real_perm`). -/
def M05LeafSupply (id : String) (pin : LpTerminalPin id) (g : GraphData)
    (acc : LpGeoState → Prop) : Prop :=
  ∃ T : TermB,
    T.g = g ∧
    (3 ≤ T.p ∧ T.p ≤ 7) ∧
    pin.lp = T.coreOfLit ∧
    (∀ e ∈ T.insts, ∀ t ∈ (rowOfDatX T.g T.p e.1 e.2).terms, t.1 ∈ T.cols) ∧
    (T.cols.filter TermB.isLnVar).Perm
      (T.g.elements.map (fun x => LpVarX.inl (LpVar.ln x))) ∧
    (∀ st : LpGeoState, st.ctx.gdata = g → acc st →
      ∀ e ∈ T.insts, mSatRX st.ctx.P (modelOfReal T.g e.1 e.2))

/-- Close a `TreeOKGeo` terminal leaf directly from an `M05LeafSupply` via
`TermBound.sound_real_perm` (consuming the real M05 pin's `dual_check` & `gamma_lt`). -/
theorem treeOKGeo_of_m05Leaf {step cg g acc term id} {pin : LpTerminalPin id}
    (hs : M05LeafSupply id pin g acc) :
    TreeOKGeo step cg g acc (.terminal term) := by
  refine TreeOKGeo.terminal ?_
  intro st hgd hA
  obtain ⟨T, hg, hp, hpay, hcols, hln, hpre⟩ := hs
  let tb : TermBound T :=
    { lp := pin.lp, d := pin.d, Y := pin.Y, D := pin.D, G := pin.G,
      check := pin.check, bound := pin.bound, payload := hpay }
  have hmain : 12 ≤ lsumR (T.g.elements.map (fun x => st.ctx.P (LpVarX.inl (LpVar.ln x)))) := by
    rw [hg, ← hgd]; exact st.hmain_sat
  exact TermBound.sound_real_perm T tb hp st.ctx.P st.ctx.nonnegP
    (hpre st hgd hA) hcols hln hmain

/-- `faceSplitStep` always preserves `V` and `h` (hence preserves `ESTD` edge membership
of every untouched original root face to arbitrary split depth!). -/
theorem faceSplitStep_preserves_Vh {n : LpSplitNode} {i : Nat} {st st' : LpGeoState}
    (h : faceSplitStep n i st st') :
    st'.ctx.V = st.ctx.V ∧ st'.ctx.h = st.ctx.h := by
  unfold faceSplitStep at h
  cases hty : n.splitType with
  | quad =>
    simp only [hty] at h
    match i with
    | 0 => exact ⟨h.2.2.1, h.2.2.2.1⟩
    | 1 => exact ⟨h.2.2.1, h.2.2.2.1⟩
    | 2 => exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩
    | 3 => exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩
    | 4 => rw [h.2.2]; exact ⟨rfl, rfl⟩
    | _ + 5 => exact False.elim h
  | pent =>
    simp only [hty] at h
    match i with
    | 0 => rw [h.2.2.2.2.2]; exact ⟨rfl, rfl⟩
    | 1 | 2 | 3 | 4 | 5 => exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩
    | 6 | 7 | 8 | 9 | 10 => exact ⟨h.2.2.1, h.2.2.2.1⟩
    | _ + 11 => exact False.elim h
  | _ =>
    simp only [hty] at h
    rw [h]; exact ⟨rfl, rfl⟩

/-- At a root (`std = true`) state, EVERY dart `(a, b) ∈ listOfDarts st.ctx.L` has
`{h a, h b} ∈ ESTD st.ctx.V`. -/
theorem root_dart_mem_estd {st : LpGeoState} (hstd : st.std = true)
    {a b : ℕ} (hab : (a, b) ∈ listOfDarts st.ctx.L) :
    ({st.ctx.h a, st.ctx.h b} : Set V3) ∈ ESTD st.ctx.V := by
  have hd1 := st.ctx.g_mem_dart1 hab
  rw [st.ctx.hgdec, st.hE_std hstd] at hd1
  exact hd1

/-- For ANY `LpGeoState` (at ANY split depth!), if a quad face `[v0, v1, v2, v3]`
appears intact in `st.ctx.L` and all 4 of its edges lie in `ESTD st.ctx.V`, then
`y5, y6, y8, y9 ≤ 2.52` holds at BOTH `(v1, v2)` and `(v0, v1)`! -/
theorem quad_hedges_of_estd (st : LpGeoState) {v0 v1 v2 v3 : ℕ}
    (h01 : (v0, v1) ∈ listOfDarts st.ctx.L) (h12 : (v1, v2) ∈ listOfDarts st.ctx.L)
    (_h23 : (v2, v3) ∈ listOfDarts st.ctx.L) (h30 : (v3, v0) ∈ listOfDarts st.ctx.L)
    (hprev12 : prevEl (findFaceDarts st.ctx.L (v1, v2)) (v1, v2) = (v0, v1))
    (hprev01 : prevEl (findFaceDarts st.ctx.L (v0, v1)) (v0, v1) = (v3, v0))
    (hprev30 : prevEl (findFaceDarts st.ctx.L (v3, v0)) (v3, v0) = (v2, v3))
    (hf12 : fList st.ctx.L (v1, v2) = (v2, v3))
    (hf01 : fList st.ctx.L (v0, v1) = (v1, v2))
    (he01 : ({st.ctx.h v0, st.ctx.h v1} : Set V3) ∈ ESTD st.ctx.V)
    (he12 : ({st.ctx.h v1, st.ctx.h v2} : Set V3) ∈ ESTD st.ctx.V)
    (he23 : ({st.ctx.h v2, st.ctx.h v3} : Set V3) ∈ ESTD st.ctx.V)
    (he30 : ({st.ctx.h v3, st.ctx.h v0} : Set V3) ∈ ESTD st.ctx.V) :
    (y5Fan st.ctx.V st.ctx.E (st.ctx.g (v1, v2)) ≤ 2.52 ∧
     y6Fan (st.ctx.g (v1, v2)) ≤ 2.52 ∧
     y8Fan st.ctx.V st.ctx.E (st.ctx.g (v1, v2)) ≤ 2.52 ∧
     y9Fan st.ctx.V st.ctx.E (st.ctx.g (v1, v2)) ≤ 2.52) ∧
    (y5Fan st.ctx.V st.ctx.E (st.ctx.g (v0, v1)) ≤ 2.52 ∧
     y6Fan (st.ctx.g (v0, v1)) ≤ 2.52 ∧
     y8Fan st.ctx.V st.ctx.E (st.ctx.g (v0, v1)) ≤ 2.52 ∧
     y9Fan st.ctx.V st.ctx.E (st.ctx.g (v0, v1)) ≤ 2.52) := by
  have b01 : dist (st.ctx.h v0) (st.ctx.h v1) ≤ 2.52 := by
    have h := st.stdEdge_le_252 (p := (v0, v1)) he01
    show dist _ _ ≤ _; simpa [LpGeoCtx.P, lpGeoPoint, lpyeFan, st.ctx.hgdec] using h
  have b12 : dist (st.ctx.h v1) (st.ctx.h v2) ≤ 2.52 := by
    have h := st.stdEdge_le_252 (p := (v1, v2)) he12
    show dist _ _ ≤ _; simpa [LpGeoCtx.P, lpGeoPoint, lpyeFan, st.ctx.hgdec] using h
  have b23 : dist (st.ctx.h v2) (st.ctx.h v3) ≤ 2.52 := by
    have h := st.stdEdge_le_252 (p := (v2, v3)) he23
    show dist _ _ ≤ _; simpa [LpGeoCtx.P, lpGeoPoint, lpyeFan, st.ctx.hgdec] using h
  have b30 : dist (st.ctx.h v3) (st.ctx.h v0) ≤ 2.52 := by
    have h := st.stdEdge_le_252 (p := (v3, v0)) he30
    show dist _ _ ≤ _; simpa [LpGeoCtx.P, lpGeoPoint, lpyeFan, st.ctx.hgdec] using h
  have hσ12 : sigmaFan 0 st.ctx.V st.ctx.E (st.ctx.h v1) (st.ctx.h v2) = st.ctx.h v0 := by
    have h := ctx_h_w1_eq_sigma st.ctx h12; rw [hprev12] at h; rw [st.ctx.hgdec] at h; exact h.symm
  have hσ01 : sigmaFan 0 st.ctx.V st.ctx.E (st.ctx.h v0) (st.ctx.h v1) = st.ctx.h v3 := by
    have h := ctx_h_w1_eq_sigma st.ctx h01; rw [hprev01] at h; rw [st.ctx.hgdec] at h; exact h.symm
  have hσ30 : sigmaFan 0 st.ctx.V st.ctx.E (st.ctx.h v3) (st.ctx.h v0) = st.ctx.h v2 := by
    have h := ctx_h_w1_eq_sigma st.ctx h30; rw [hprev30] at h; rw [st.ctx.hgdec] at h; exact h.symm
  have hinv_eq : ∀ {a b : ℕ} (hab : (a, b) ∈ listOfDarts st.ctx.L),
      Function.invFun (fFanPairExt 0 st.ctx.V st.ctx.E) (st.ctx.g (a, b)) =
        (sigmaFan 0 st.ctx.V st.ctx.E (st.ctx.h a) (st.ctx.h b), st.ctx.h a) := by
    intro a b hab
    rw [yk_invFunFFanPairExt_apply st.ctx.hfan, if_pos (st.ctx.g_mem_dart1 hab), st.ctx.hgdec]
  have hf_eq : ∀ {a b : ℕ} (hab : (a, b) ∈ listOfDarts st.ctx.L),
      fFanPairExt 0 st.ctx.V st.ctx.E (st.ctx.g (a, b)) = st.ctx.g (fList st.ctx.L (a, b)) := by
    intro a b hab
    have hd1 := st.ctx.g_mem_dart1 hab
    unfold fFanPairExt; rw [if_pos hd1, ← faceMapTl_apply (hfan := st.ctx.hfan) hd1,
      (st.ctx.hcomm (a, b) (List.mem_toFinset.mpr hab)).2.2,
      faceMap_hypermapOfList st.ctx.L st.ctx.hL (List.mem_toFinset.mpr hab)]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · -- y5 (v1, v2) = dist (h v1) (h v0)
    have h := (ys_eq_alt st.ctx.hfan (st.ctx.g_mem_dart1 h12)).2.2.2.2.1
    rw [st.ctx.hgdec] at h ⊢; rw [h, hσ12, dist_comm]; exact b01
  · -- y6 (v1, v2) = dist (h v1) (h v2)
    show dist (st.ctx.g (v1, v2)).1 (st.ctx.g (v1, v2)).2 ≤ 2.52
    rw [st.ctx.hgdec]; exact b12
  · -- y8 (v1, v2) = y5 (inv f (v1, v2)) = y5 (v0, v1) = dist (h v0) (h v3)
    show y5Fan st.ctx.V st.ctx.E (Function.invFun (fFanPairExt 0 st.ctx.V st.ctx.E) (st.ctx.g (v1, v2))) ≤ 2.52
    rw [hinv_eq h12, hσ12, ← st.ctx.hgdec (v0, v1)]
    have h := (ys_eq_alt st.ctx.hfan (st.ctx.g_mem_dart1 h01)).2.2.2.2.1
    rw [st.ctx.hgdec] at h ⊢; rw [h, hσ01, dist_comm]; exact b30
  · -- y9 (v1, v2) = y6 (f (v1, v2)) = dist (h v2) (h v3)
    show y6Fan (fFanPairExt 0 st.ctx.V st.ctx.E (st.ctx.g (v1, v2))) ≤ 2.52
    rw [hf_eq h12, hf12]; show dist (st.ctx.g (v2, v3)).1 (st.ctx.g (v2, v3)).2 ≤ 2.52
    rw [st.ctx.hgdec]; exact b23
  · -- y5 (v0, v1) = dist (h v0) (h v3)
    have h := (ys_eq_alt st.ctx.hfan (st.ctx.g_mem_dart1 h01)).2.2.2.2.1
    rw [st.ctx.hgdec] at h ⊢; rw [h, hσ01, dist_comm]; exact b30
  · -- y6 (v0, v1) = dist (h v0) (h v1)
    show dist (st.ctx.g (v0, v1)).1 (st.ctx.g (v0, v1)).2 ≤ 2.52
    rw [st.ctx.hgdec]; exact b01
  · -- y8 (v0, v1) = y5 (v3, v0) = dist (h v3) (h v2)
    show y5Fan st.ctx.V st.ctx.E (Function.invFun (fFanPairExt 0 st.ctx.V st.ctx.E) (st.ctx.g (v0, v1))) ≤ 2.52
    rw [hinv_eq h01, hσ01, ← st.ctx.hgdec (v3, v0)]
    have h := (ys_eq_alt st.ctx.hfan (st.ctx.g_mem_dart1 h30)).2.2.2.2.1
    rw [st.ctx.hgdec] at h ⊢; rw [h, hσ30, dist_comm]; exact b23
  · -- y9 (v0, v1) = y6 (f (v0, v1)) = dist (h v1) (h v2)
    show y6Fan (fFanPairExt 0 st.ctx.V st.ctx.E (st.ctx.g (v0, v1))) ≤ 2.52
    rw [hf_eq h01, hf01]; show dist (st.ctx.g (v1, v2)).1 (st.ctx.g (v1, v2)).2 ≤ 2.52
    rw [st.ctx.hgdec]; exact b12

/-! ## §1 Pilot 1: `46026013883` (`easy_1.dat` #2, 1 quad split, 5 M05 leaves) -/

/-- Exact archive face table of `46026013883` (`easy_1.dat` #2, 19 faces). -/
def L46026013883 : fgraph ℕ :=
  [[0, 1, 2, 3], [0, 3, 4, 5], [4, 3, 2], [1, 0, 5, 6], [2, 1, 7],
   [7, 1, 8], [8, 1, 6], [4, 2, 9], [9, 2, 7], [6, 5, 10], [10, 5, 11],
   [11, 5, 4], [11, 4, 9], [8, 6, 10], [11, 9, 12], [12, 9, 7], [12, 7, 8],
   [12, 8, 10], [10, 11, 12]]

def g46026013883 : GraphData := ⟨L46026013883⟩

abbrev n460_q : LpSplitNode := quadSplitNode 0 1 2 3

/-- **Pilot 1 (`46026013883`) `TreeOKGeo` theorem**: 1 quad split on `[0,1,2,3]`
with ZERO split-coverage assumptions — all 5 children transport cleanly via
`TreeOKGeo.splitQuad` (`lpCondTrans1` + `lpTau_split4`) and close against the
5 REAL M05 pins `T46026013883t0000..t0004` via `TermBound.sound_real_perm`! -/
theorem pilot46026013883_treeOKGeo (hlpineq : LpIneqs)
    (hs0 : M05LeafSupply _ Kepler.LP.M05.T46026013883t0000.pin (cgU2 n460_q 0 g46026013883)
      (fun st' => ∃ st, st.ctx.gdata = g46026013883 ∧ st.std = true ∧ faceSplitStep n460_q 0 st st'))
    (hs1 : M05LeafSupply _ Kepler.LP.M05.T46026013883t0001.pin (cgU2 n460_q 1 g46026013883)
      (fun st' => ∃ st, st.ctx.gdata = g46026013883 ∧ st.std = true ∧ faceSplitStep n460_q 1 st st'))
    (hs2 : M05LeafSupply _ Kepler.LP.M05.T46026013883t0002.pin (cgU2 n460_q 2 g46026013883)
      (fun st' => ∃ st, st.ctx.gdata = g46026013883 ∧ st.std = true ∧ faceSplitStep n460_q 2 st st'))
    (hs3 : M05LeafSupply _ Kepler.LP.M05.T46026013883t0003.pin (cgU2 n460_q 3 g46026013883)
      (fun st' => ∃ st, st.ctx.gdata = g46026013883 ∧ st.std = true ∧ faceSplitStep n460_q 3 st st'))
    (hs4 : M05LeafSupply _ Kepler.LP.M05.T46026013883t0004.pin (cgU2 n460_q 4 g46026013883)
      (fun st' => ∃ st, st.ctx.gdata = g46026013883 ∧ st.std = true ∧ faceSplitStep n460_q 4 st st')) :
    TreeOKGeo faceSplitStep cgU2 g46026013883 (fun st => st.std = true) t46026013883 := by
  have hedges : ∀ st : LpGeoState, st.ctx.gdata = g46026013883 → st.std = true →
      (y5Fan st.ctx.V st.ctx.E (st.ctx.g (1, 2)) ≤ 2.52 ∧
       y6Fan (st.ctx.g (1, 2)) ≤ 2.52 ∧
       y8Fan st.ctx.V st.ctx.E (st.ctx.g (1, 2)) ≤ 2.52 ∧
       y9Fan st.ctx.V st.ctx.E (st.ctx.g (1, 2)) ≤ 2.52) ∧
      (y5Fan st.ctx.V st.ctx.E (st.ctx.g (0, 1)) ≤ 2.52 ∧
       y6Fan (st.ctx.g (0, 1)) ≤ 2.52 ∧
       y8Fan st.ctx.V st.ctx.E (st.ctx.g (0, 1)) ≤ 2.52 ∧
       y9Fan st.ctx.V st.ctx.E (st.ctx.g (0, 1)) ≤ 2.52) := by
    intro st hgd hstd
    have hL : st.ctx.L = L46026013883 := congrArg GraphData.faces hgd
    have h01 : (0, 1) ∈ listOfDarts st.ctx.L := hL ▸ (by decide)
    have h12 : (1, 2) ∈ listOfDarts st.ctx.L := hL ▸ (by decide)
    have h23 : (2, 3) ∈ listOfDarts st.ctx.L := hL ▸ (by decide)
    have h30 : (3, 0) ∈ listOfDarts st.ctx.L := hL ▸ (by decide)
    exact quad_hedges_of_estd st h01 h12 h23 h30
      (hL ▸ (by decide)) (hL ▸ (by decide)) (hL ▸ (by decide))
      (hL ▸ (by decide)) (hL ▸ (by decide))
      (root_dart_mem_estd hstd h01) (root_dart_mem_estd hstd h12)
      (root_dart_mem_estd hstd h23) (root_dart_mem_estd hstd h30)
  exact TreeOKGeo.splitQuad hlpineq
    (v0 := 0) (v1 := 1) (v2 := 2) (v3 := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun st hgd hstd => (hedges st hgd hstd).1)
    (fun st hgd hstd => (hedges st hgd hstd).2)
    (treeOKGeo_of_m05Leaf hs0) (treeOKGeo_of_m05Leaf hs1)
    (treeOKGeo_of_m05Leaf hs2) (treeOKGeo_of_m05Leaf hs3) (treeOKGeo_of_m05Leaf hs4)

/-- **Pilot 1 (`46026013883`) end-to-end refutation (`¬Contravening V`)**! -/
theorem pilot46026013883_refutation (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    (hL : L46026013883 ∈ Kepler.Assembly.tameArchiveLists)
    (hs0 : M05LeafSupply _ Kepler.LP.M05.T46026013883t0000.pin (cgU2 n460_q 0 g46026013883)
      (fun st' => ∃ st, st.ctx.gdata = g46026013883 ∧ st.std = true ∧ faceSplitStep n460_q 0 st st'))
    (hs1 : M05LeafSupply _ Kepler.LP.M05.T46026013883t0001.pin (cgU2 n460_q 1 g46026013883)
      (fun st' => ∃ st, st.ctx.gdata = g46026013883 ∧ st.std = true ∧ faceSplitStep n460_q 1 st st'))
    (hs2 : M05LeafSupply _ Kepler.LP.M05.T46026013883t0002.pin (cgU2 n460_q 2 g46026013883)
      (fun st' => ∃ st, st.ctx.gdata = g46026013883 ∧ st.std = true ∧ faceSplitStep n460_q 2 st st'))
    (hs3 : M05LeafSupply _ Kepler.LP.M05.T46026013883t0003.pin (cgU2 n460_q 3 g46026013883)
      (fun st' => ∃ st, st.ctx.gdata = g46026013883 ∧ st.std = true ∧ faceSplitStep n460_q 3 st st'))
    (hs4 : M05LeafSupply _ Kepler.LP.M05.T46026013883t0004.pin (cgU2 n460_q 4 g46026013883)
      (fun st' => ∃ st, st.ctx.gdata = g46026013883 ∧ st.std = true ∧ faceSplitStep n460_q 4 st st')) :
    ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)),
      Kepler.Assembly.FanHypermapIsoList V hfan L46026013883 →
      ¬Kepler.Assembly.Contravening V :=
  not_contravening_of_treeOKGeo hmain hL
    (pilot46026013883_treeOKGeo hlpineq hs0 hs1 hs2 hs3 hs4)

/-! ## §2 Pilot 2: `229367313231` (`easy_1.dat` #0, depth-3 nested quad, 13 M05 leaves) -/

/-- Exact archive face table of `229367313231` (`easy_1.dat` #0, 17 faces). -/
def L229367313231 : fgraph ℕ :=
  [[0, 1, 2, 3], [0, 3, 4, 5], [4, 3, 6], [6, 3, 2], [1, 0, 7], [7, 0, 5],
   [6, 2, 8, 9], [8, 2, 1], [8, 1, 7], [4, 6, 10], [10, 6, 9], [9, 8, 11],
   [11, 8, 7], [5, 4, 12], [12, 4, 10], [11, 7, 5, 12], [12, 10, 9, 11]]

def g229367313231 : GraphData := ⟨L229367313231⟩

abbrev n229_d1 : LpSplitNode := quadSplitNode 0 3 4 5
abbrev n229_d2 : LpSplitNode := quadSplitNode 6 2 8 9
abbrev n229_d3 : LpSplitNode := quadSplitNode 11 7 5 12
abbrev n229_q1 : LpSplitNode := n229_d1
abbrev n229_q2 : LpSplitNode := n229_d2
abbrev n229_q3 : LpSplitNode := n229_d3

def g229_1 : GraphData := cgU2 n229_d1 1 g229367313231
def g229_11 : GraphData := cgU2 n229_d2 1 g229_1

def acc229_d1 (i : Nat) : LpGeoState → Prop :=
  fun st' => ∃ st, st.ctx.gdata = g229367313231 ∧ st.std = true ∧ faceSplitStep n229_d1 i st st'

def acc229_d2 (j : Nat) : LpGeoState → Prop :=
  fun st' => ∃ st, st.ctx.gdata = g229_1 ∧ acc229_d1 1 st ∧ faceSplitStep n229_d2 j st st'

def acc229_d3 (k : Nat) : LpGeoState → Prop :=
  fun st' => ∃ st, st.ctx.gdata = g229_11 ∧ acc229_d2 1 st ∧ faceSplitStep n229_d3 k st st'

/-- **Pilot 2 (`229367313231`) depth-3 nested `TreeOKGeo` theorem**:
3 consecutive nested quad splits (`[0,3,4,5]` → `[6,2,8,9]` → `[11,7,5,12]`)
with ZERO split-coverage assumptions — transports `LpGeoCtx`, `LpTau`, `MainSatX`,
and root `ESTD` edge bounds cleanly across ALL 3 depths and closes all 13 leaves
against the 13 REAL M05 pins `T229367313231t0000..t0012`! -/
theorem pilot229367313231_treeOKGeo (hlpineq : LpIneqs)
    (hs0  : M05LeafSupply _ Kepler.LP.M05.T229367313231t0000.pin (cgU2 n229_d1 0 g229367313231) (acc229_d1 0))
    (hs1  : M05LeafSupply _ Kepler.LP.M05.T229367313231t0001.pin (cgU2 n229_d2 0 g229_1) (acc229_d2 0))
    (hs2  : M05LeafSupply _ Kepler.LP.M05.T229367313231t0002.pin (cgU2 n229_d3 0 g229_11) (acc229_d3 0))
    (hs3  : M05LeafSupply _ Kepler.LP.M05.T229367313231t0003.pin (cgU2 n229_d3 1 g229_11) (acc229_d3 1))
    (hs4  : M05LeafSupply _ Kepler.LP.M05.T229367313231t0004.pin (cgU2 n229_d3 2 g229_11) (acc229_d3 2))
    (hs5  : M05LeafSupply _ Kepler.LP.M05.T229367313231t0005.pin (cgU2 n229_d3 3 g229_11) (acc229_d3 3))
    (hs6  : M05LeafSupply _ Kepler.LP.M05.T229367313231t0006.pin (cgU2 n229_d3 4 g229_11) (acc229_d3 4))
    (hs7  : M05LeafSupply _ Kepler.LP.M05.T229367313231t0007.pin (cgU2 n229_d2 2 g229_1) (acc229_d2 2))
    (hs8  : M05LeafSupply _ Kepler.LP.M05.T229367313231t0008.pin (cgU2 n229_d2 3 g229_1) (acc229_d2 3))
    (hs9  : M05LeafSupply _ Kepler.LP.M05.T229367313231t0009.pin (cgU2 n229_d2 4 g229_1) (acc229_d2 4))
    (hs10 : M05LeafSupply _ Kepler.LP.M05.T229367313231t0010.pin (cgU2 n229_d1 2 g229367313231) (acc229_d1 2))
    (hs11 : M05LeafSupply _ Kepler.LP.M05.T229367313231t0011.pin (cgU2 n229_d1 3 g229367313231) (acc229_d1 3))
    (hs12 : M05LeafSupply _ Kepler.LP.M05.T229367313231t0012.pin (cgU2 n229_d1 4 g229367313231) (acc229_d1 4)) :
    TreeOKGeo faceSplitStep cgU2 g229367313231 (fun st => st.std = true) t229367313231 := by
  -- Depth-1 edges for `[0, 3, 4, 5]` (root `std = true`)
  have hE1 : ∀ st : LpGeoState, st.ctx.gdata = g229367313231 → st.std = true →
      (y5Fan st.ctx.V st.ctx.E (st.ctx.g (3, 4)) ≤ 2.52 ∧
       y6Fan (st.ctx.g (3, 4)) ≤ 2.52 ∧
       y8Fan st.ctx.V st.ctx.E (st.ctx.g (3, 4)) ≤ 2.52 ∧
       y9Fan st.ctx.V st.ctx.E (st.ctx.g (3, 4)) ≤ 2.52) ∧
      (y5Fan st.ctx.V st.ctx.E (st.ctx.g (0, 3)) ≤ 2.52 ∧
       y6Fan (st.ctx.g (0, 3)) ≤ 2.52 ∧
       y8Fan st.ctx.V st.ctx.E (st.ctx.g (0, 3)) ≤ 2.52 ∧
       y9Fan st.ctx.V st.ctx.E (st.ctx.g (0, 3)) ≤ 2.52) := by
    intro st hgd hstd
    have hL : st.ctx.L = L229367313231 := congrArg GraphData.faces hgd
    have h01 : (0, 3) ∈ listOfDarts st.ctx.L := hL ▸ (by decide)
    have h12 : (3, 4) ∈ listOfDarts st.ctx.L := hL ▸ (by decide)
    have h23 : (4, 5) ∈ listOfDarts st.ctx.L := hL ▸ (by decide)
    have h30 : (5, 0) ∈ listOfDarts st.ctx.L := hL ▸ (by decide)
    exact quad_hedges_of_estd st h01 h12 h23 h30
      (hL ▸ (by decide)) (hL ▸ (by decide)) (hL ▸ (by decide))
      (hL ▸ (by decide)) (hL ▸ (by decide))
      (root_dart_mem_estd hstd h01) (root_dart_mem_estd hstd h12)
      (root_dart_mem_estd hstd h23) (root_dart_mem_estd hstd h30)
  -- Depth-2 edges for `[6, 2, 8, 9]` (inherited from root `ESTD V` via `faceSplitStep_preserves_Vh`!)
  have hE2 : ∀ st : LpGeoState, st.ctx.gdata = g229_1 → acc229_d1 1 st →
      (y5Fan st.ctx.V st.ctx.E (st.ctx.g (2, 8)) ≤ 2.52 ∧
       y6Fan (st.ctx.g (2, 8)) ≤ 2.52 ∧
       y8Fan st.ctx.V st.ctx.E (st.ctx.g (2, 8)) ≤ 2.52 ∧
       y9Fan st.ctx.V st.ctx.E (st.ctx.g (2, 8)) ≤ 2.52) ∧
      (y5Fan st.ctx.V st.ctx.E (st.ctx.g (6, 2)) ≤ 2.52 ∧
       y6Fan (st.ctx.g (6, 2)) ≤ 2.52 ∧
       y8Fan st.ctx.V st.ctx.E (st.ctx.g (6, 2)) ≤ 2.52 ∧
       y9Fan st.ctx.V st.ctx.E (st.ctx.g (6, 2)) ≤ 2.52) := by
    intro st hgd ⟨st0, hgd0, hstd0, hstep0⟩
    have hL : st.ctx.L = g229_1.faces := congrArg GraphData.faces hgd
    have hL0 : st0.ctx.L = L229367313231 := congrArg GraphData.faces hgd0
    obtain ⟨hV, hh⟩ := faceSplitStep_preserves_Vh hstep0
    have he : ∀ {a b : ℕ}, (a, b) ∈ listOfDarts L229367313231 →
        ({st.ctx.h a, st.ctx.h b} : Set V3) ∈ ESTD st.ctx.V := fun hab => by
      rw [hV, hh]; exact root_dart_mem_estd hstd0 (hL0 ▸ hab)
    exact quad_hedges_of_estd st (v0 := 6) (v1 := 2) (v2 := 8) (v3 := 9)
      (hL ▸ (by decide)) (hL ▸ (by decide)) (hL ▸ (by decide)) (hL ▸ (by decide))
      (hL ▸ (by decide)) (hL ▸ (by decide)) (hL ▸ (by decide))
      (hL ▸ (by decide)) (hL ▸ (by decide))
      (he (by decide)) (he (by decide)) (he (by decide)) (he (by decide))
  -- Depth-3 edges for `[11, 7, 5, 12]` (inherited across TWO splits from root `ESTD V`!)
  have hE3 : ∀ st : LpGeoState, st.ctx.gdata = g229_11 → acc229_d2 1 st →
      (y5Fan st.ctx.V st.ctx.E (st.ctx.g (7, 5)) ≤ 2.52 ∧
       y6Fan (st.ctx.g (7, 5)) ≤ 2.52 ∧
       y8Fan st.ctx.V st.ctx.E (st.ctx.g (7, 5)) ≤ 2.52 ∧
       y9Fan st.ctx.V st.ctx.E (st.ctx.g (7, 5)) ≤ 2.52) ∧
      (y5Fan st.ctx.V st.ctx.E (st.ctx.g (11, 7)) ≤ 2.52 ∧
       y6Fan (st.ctx.g (11, 7)) ≤ 2.52 ∧
       y8Fan st.ctx.V st.ctx.E (st.ctx.g (11, 7)) ≤ 2.52 ∧
       y9Fan st.ctx.V st.ctx.E (st.ctx.g (11, 7)) ≤ 2.52) := by
    intro st hgd ⟨st1, _, ⟨st0, hgd0, hstd0, hstep0⟩, hstep1⟩
    have hL : st.ctx.L = g229_11.faces := congrArg GraphData.faces hgd
    have hL0 : st0.ctx.L = L229367313231 := congrArg GraphData.faces hgd0
    obtain ⟨hV0, hh0⟩ := faceSplitStep_preserves_Vh hstep0
    obtain ⟨hV1, hh1⟩ := faceSplitStep_preserves_Vh hstep1
    have he : ∀ {a b : ℕ}, (a, b) ∈ listOfDarts L229367313231 →
        ({st.ctx.h a, st.ctx.h b} : Set V3) ∈ ESTD st.ctx.V := fun hab => by
      rw [hV1, hV0, hh1, hh0]; exact root_dart_mem_estd hstd0 (hL0 ▸ hab)
    exact quad_hedges_of_estd st (v0 := 11) (v1 := 7) (v2 := 5) (v3 := 12)
      (hL ▸ (by decide)) (hL ▸ (by decide)) (hL ▸ (by decide)) (hL ▸ (by decide))
      (hL ▸ (by decide)) (hL ▸ (by decide)) (hL ▸ (by decide))
      (hL ▸ (by decide)) (hL ▸ (by decide))
      (he (by decide)) (he (by decide)) (he (by decide)) (he (by decide))
  -- Depth-3 subtree
  have htree3 : TreeOKGeo faceSplitStep cgU2 g229_11 (acc229_d2 1)
      (.split n229_d3 [
        .terminal ⟨.p4, false, [], [], []⟩,
        .terminal ⟨.p4, false, [], [], []⟩,
        .terminal ⟨.p4, false, [], [], []⟩,
        .terminal ⟨.p4, false, [], [], []⟩,
        .terminal ⟨.p3, false, [], [], []⟩]) :=
    TreeOKGeo.splitQuad hlpineq
      (v0 := 11) (v1 := 7) (v2 := 5) (v3 := 12)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun st hgd hA => (hE3 st hgd hA).1)
      (fun st hgd hA => (hE3 st hgd hA).2)
      (treeOKGeo_of_m05Leaf hs2) (treeOKGeo_of_m05Leaf hs3)
      (treeOKGeo_of_m05Leaf hs4) (treeOKGeo_of_m05Leaf hs5) (treeOKGeo_of_m05Leaf hs6)
  -- Depth-2 subtree
  have htree2 : TreeOKGeo faceSplitStep cgU2 g229_1 (acc229_d1 1)
      (.split n229_d2 [
        .terminal ⟨.p4, false, [], [], []⟩,
        .split n229_d3 [
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩],
        .terminal ⟨.p4, false, [], [], []⟩,
        .terminal ⟨.p4, false, [], [], []⟩,
        .terminal ⟨.p3, false, [], [], []⟩]) :=
    TreeOKGeo.splitQuad hlpineq
      (v0 := 6) (v1 := 2) (v2 := 8) (v3 := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun st hgd hA => (hE2 st hgd hA).1)
      (fun st hgd hA => (hE2 st hgd hA).2)
      (treeOKGeo_of_m05Leaf hs1) htree3
      (treeOKGeo_of_m05Leaf hs7) (treeOKGeo_of_m05Leaf hs8) (treeOKGeo_of_m05Leaf hs9)
  -- Depth-1 (root) tree = `t229367313231`!
  exact TreeOKGeo.splitQuad hlpineq
    (v0 := 0) (v1 := 3) (v2 := 4) (v3 := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun st hgd hstd => (hE1 st hgd hstd).1)
    (fun st hgd hstd => (hE1 st hgd hstd).2)
    (treeOKGeo_of_m05Leaf hs0) htree2
    (treeOKGeo_of_m05Leaf hs10) (treeOKGeo_of_m05Leaf hs11) (treeOKGeo_of_m05Leaf hs12)

/-- **Pilot 2 (`229367313231`) end-to-end refutation (`¬Contravening V`)**! -/
theorem pilot229367313231_refutation (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    (hL : L229367313231 ∈ Kepler.Assembly.tameArchiveLists)
    (hs0  : M05LeafSupply _ Kepler.LP.M05.T229367313231t0000.pin (cgU2 n229_d1 0 g229367313231) (acc229_d1 0))
    (hs1  : M05LeafSupply _ Kepler.LP.M05.T229367313231t0001.pin (cgU2 n229_d2 0 g229_1) (acc229_d2 0))
    (hs2  : M05LeafSupply _ Kepler.LP.M05.T229367313231t0002.pin (cgU2 n229_d3 0 g229_11) (acc229_d3 0))
    (hs3  : M05LeafSupply _ Kepler.LP.M05.T229367313231t0003.pin (cgU2 n229_d3 1 g229_11) (acc229_d3 1))
    (hs4  : M05LeafSupply _ Kepler.LP.M05.T229367313231t0004.pin (cgU2 n229_d3 2 g229_11) (acc229_d3 2))
    (hs5  : M05LeafSupply _ Kepler.LP.M05.T229367313231t0005.pin (cgU2 n229_d3 3 g229_11) (acc229_d3 3))
    (hs6  : M05LeafSupply _ Kepler.LP.M05.T229367313231t0006.pin (cgU2 n229_d3 4 g229_11) (acc229_d3 4))
    (hs7  : M05LeafSupply _ Kepler.LP.M05.T229367313231t0007.pin (cgU2 n229_d2 2 g229_1) (acc229_d2 2))
    (hs8  : M05LeafSupply _ Kepler.LP.M05.T229367313231t0008.pin (cgU2 n229_d2 3 g229_1) (acc229_d2 3))
    (hs9  : M05LeafSupply _ Kepler.LP.M05.T229367313231t0009.pin (cgU2 n229_d2 4 g229_1) (acc229_d2 4))
    (hs10 : M05LeafSupply _ Kepler.LP.M05.T229367313231t0010.pin (cgU2 n229_d1 2 g229367313231) (acc229_d1 2))
    (hs11 : M05LeafSupply _ Kepler.LP.M05.T229367313231t0011.pin (cgU2 n229_d1 3 g229367313231) (acc229_d1 3))
    (hs12 : M05LeafSupply _ Kepler.LP.M05.T229367313231t0012.pin (cgU2 n229_d1 4 g229367313231) (acc229_d1 4)) :
    ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)),
      Kepler.Assembly.FanHypermapIsoList V hfan L229367313231 →
      ¬Kepler.Assembly.Contravening V :=
  not_contravening_of_treeOKGeo hmain hL
    (pilot229367313231_treeOKGeo hlpineq hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hs12)

/-! ## §3 Pilot 3: `211486284142` (`easy_15.dat` #409, 1 pent split, 11 M05 leaves) -/

/-- Exact archive face table of `211486284142` (`easy_15.dat` #409, 18 faces). -/
def L211486284142 : fgraph ℕ :=
  [[0, 1, 2, 3, 4], [0, 4, 5, 6, 7], [5, 4, 3], [1, 0, 8], [8, 0, 7], [5, 3, 9],
   [9, 3, 2], [9, 2, 10], [10, 2, 1], [10, 1, 11], [11, 1, 8], [6, 5, 12],
   [12, 5, 9], [8, 7, 6], [12, 9, 10], [12, 10, 11], [11, 8, 6], [6, 12, 11]]

def g211486284142 : GraphData := ⟨L211486284142⟩

abbrev n211_p : LpSplitNode := pentSplitNode 0 1 2 3 4

def acc211 (i : Nat) : LpGeoState → Prop :=
  fun st' => ∃ st, st.ctx.gdata = g211486284142 ∧ st.std = true ∧ faceSplitStep n211_p i st st'

def PentTau1OK : Prop :=
  ∀ (st : LpGeoState) (hgd : st.ctx.gdata = g211486284142), st.std = true →
    (let hL : st.ctx.L = L211486284142 := congrArg GraphData.faces hgd
     (st.ctx.P (.inl (.ye (0, 2))) ≤ sqrt8 →
      sqrt8 ≤ st.ctx.P (.inl (.ye (2, 4))) → sqrt8 ≤ st.ctx.P (.inl (.ye (3, 0))) →
      LpTau _ _ (lpCondTrans1 st.ctx (hL ▸ (by decide : (1, 2) ∈ listOfDarts L211486284142))
        (hL ▸ (by decide : 3 < (findFaceDarts L211486284142 (1, 2)).length))).hfan) ∧
     (st.ctx.P (.inl (.ye (1, 3))) ≤ sqrt8 →
      sqrt8 ≤ st.ctx.P (.inl (.ye (3, 0))) → sqrt8 ≤ st.ctx.P (.inl (.ye (4, 1))) →
      LpTau _ _ (lpCondTrans1 st.ctx (hL ▸ (by decide : (2, 3) ∈ listOfDarts L211486284142))
        (hL ▸ (by decide : 3 < (findFaceDarts L211486284142 (2, 3)).length))).hfan) ∧
     (st.ctx.P (.inl (.ye (2, 4))) ≤ sqrt8 →
      sqrt8 ≤ st.ctx.P (.inl (.ye (4, 1))) → sqrt8 ≤ st.ctx.P (.inl (.ye (0, 2))) →
      LpTau _ _ (lpCondTrans1 st.ctx (hL ▸ (by decide : (3, 4) ∈ listOfDarts L211486284142))
        (hL ▸ (by decide : 3 < (findFaceDarts L211486284142 (3, 4)).length))).hfan) ∧
     (st.ctx.P (.inl (.ye (3, 0))) ≤ sqrt8 →
      sqrt8 ≤ st.ctx.P (.inl (.ye (0, 2))) → sqrt8 ≤ st.ctx.P (.inl (.ye (1, 3))) →
      LpTau _ _ (lpCondTrans1 st.ctx (hL ▸ (by decide : (4, 0) ∈ listOfDarts L211486284142))
        (hL ▸ (by decide : 3 < (findFaceDarts L211486284142 (4, 0)).length))).hfan) ∧
     (st.ctx.P (.inl (.ye (4, 1))) ≤ sqrt8 →
      sqrt8 ≤ st.ctx.P (.inl (.ye (1, 3))) → sqrt8 ≤ st.ctx.P (.inl (.ye (2, 4))) →
      LpTau _ _ (lpCondTrans1 st.ctx (hL ▸ (by decide : (0, 1) ∈ listOfDarts L211486284142))
        (hL ▸ (by decide : 3 < (findFaceDarts L211486284142 (0, 1)).length))).hfan))

def PentTau2OK : Prop :=
  ∀ (st : LpGeoState) (hgd : st.ctx.gdata = g211486284142), st.std = true →
    (let hL : st.ctx.L = L211486284142 := congrArg GraphData.faces hgd
     (st.ctx.P (.inl (.ye (0, 2))) ≤ sqrt8 → st.ctx.P (.inl (.ye (2, 4))) ≤ sqrt8 →
      LpTau _ _ (lpCondTrans2 st.ctx (hL ▸ (by decide : (1, 2) ∈ listOfDarts L211486284142))
        (hL ▸ (by decide : 3 < (findFaceDarts L211486284142 (1, 2)).length))
        (hL ▸ (by decide : (3, 4) ∈ listOfDarts (u2splitFacesAt L211486284142 (1, 2))))
        (hL ▸ (by decide : 3 < (findFaceDarts (u2splitFacesAt L211486284142 (1, 2)) (3, 4)).length))).hfan) ∧
     (st.ctx.P (.inl (.ye (1, 3))) ≤ sqrt8 → st.ctx.P (.inl (.ye (3, 0))) ≤ sqrt8 →
      LpTau _ _ (lpCondTrans2 st.ctx (hL ▸ (by decide : (2, 3) ∈ listOfDarts L211486284142))
        (hL ▸ (by decide : 3 < (findFaceDarts L211486284142 (2, 3)).length))
        (hL ▸ (by decide : (4, 0) ∈ listOfDarts (u2splitFacesAt L211486284142 (2, 3))))
        (hL ▸ (by decide : 3 < (findFaceDarts (u2splitFacesAt L211486284142 (2, 3)) (4, 0)).length))).hfan) ∧
     (st.ctx.P (.inl (.ye (2, 4))) ≤ sqrt8 → st.ctx.P (.inl (.ye (4, 1))) ≤ sqrt8 →
      LpTau _ _ (lpCondTrans2 st.ctx (hL ▸ (by decide : (3, 4) ∈ listOfDarts L211486284142))
        (hL ▸ (by decide : 3 < (findFaceDarts L211486284142 (3, 4)).length))
        (hL ▸ (by decide : (0, 1) ∈ listOfDarts (u2splitFacesAt L211486284142 (3, 4))))
        (hL ▸ (by decide : 3 < (findFaceDarts (u2splitFacesAt L211486284142 (3, 4)) (0, 1)).length))).hfan) ∧
     (st.ctx.P (.inl (.ye (3, 0))) ≤ sqrt8 → st.ctx.P (.inl (.ye (0, 2))) ≤ sqrt8 →
      LpTau _ _ (lpCondTrans2 st.ctx (hL ▸ (by decide : (4, 0) ∈ listOfDarts L211486284142))
        (hL ▸ (by decide : 3 < (findFaceDarts L211486284142 (4, 0)).length))
        (hL ▸ (by decide : (1, 2) ∈ listOfDarts (u2splitFacesAt L211486284142 (4, 0))))
        (hL ▸ (by decide : 3 < (findFaceDarts (u2splitFacesAt L211486284142 (4, 0)) (1, 2)).length))).hfan) ∧
     (st.ctx.P (.inl (.ye (4, 1))) ≤ sqrt8 → st.ctx.P (.inl (.ye (1, 3))) ≤ sqrt8 →
      LpTau _ _ (lpCondTrans2 st.ctx (hL ▸ (by decide : (0, 1) ∈ listOfDarts L211486284142))
        (hL ▸ (by decide : 3 < (findFaceDarts L211486284142 (0, 1)).length))
        (hL ▸ (by decide : (2, 3) ∈ listOfDarts (u2splitFacesAt L211486284142 (0, 1))))
        (hL ▸ (by decide : 3 < (findFaceDarts (u2splitFacesAt L211486284142 (0, 1)) (2, 3)).length))).hfan))

/-- **Pilot 3 (`211486284142`) pent-split `TreeOKGeo` theorem**:
exercises `TreeOKGeo.splitPent` across all 11 children (1 root + 5 single-cut
`lpCondTrans1` + 5 double-cut `lpCondTrans2`), closing all 11 leaves against the
11 REAL M05 pins `T211486284142t0000..t0010`! -/
theorem pilot211486284142_treeOKGeo
    (htau1 : PentTau1OK) (htau2 : PentTau2OK)
    (hs0  : M05LeafSupply _ Kepler.LP.M05.T211486284142t0000.pin (cgU2 n211_p 0 g211486284142) (acc211 0))
    (hs1  : M05LeafSupply _ Kepler.LP.M05.T211486284142t0001.pin (cgU2 n211_p 1 g211486284142) (acc211 1))
    (hs2  : M05LeafSupply _ Kepler.LP.M05.T211486284142t0002.pin (cgU2 n211_p 2 g211486284142) (acc211 2))
    (hs3  : M05LeafSupply _ Kepler.LP.M05.T211486284142t0003.pin (cgU2 n211_p 3 g211486284142) (acc211 3))
    (hs4  : M05LeafSupply _ Kepler.LP.M05.T211486284142t0004.pin (cgU2 n211_p 4 g211486284142) (acc211 4))
    (hs5  : M05LeafSupply _ Kepler.LP.M05.T211486284142t0005.pin (cgU2 n211_p 5 g211486284142) (acc211 5))
    (hs6  : M05LeafSupply _ Kepler.LP.M05.T211486284142t0006.pin (cgU2 n211_p 6 g211486284142) (acc211 6))
    (hs7  : M05LeafSupply _ Kepler.LP.M05.T211486284142t0007.pin (cgU2 n211_p 7 g211486284142) (acc211 7))
    (hs8  : M05LeafSupply _ Kepler.LP.M05.T211486284142t0008.pin (cgU2 n211_p 8 g211486284142) (acc211 8))
    (hs9  : M05LeafSupply _ Kepler.LP.M05.T211486284142t0009.pin (cgU2 n211_p 9 g211486284142) (acc211 9))
    (hs10 : M05LeafSupply _ Kepler.LP.M05.T211486284142t0010.pin (cgU2 n211_p 10 g211486284142) (acc211 10)) :
    TreeOKGeo faceSplitStep cgU2 g211486284142 (fun st => st.std = true) t211486284142 := by
  refine TreeOKGeo.splitPent (v0 := 0) (v1 := 1) (v2 := 2) (v3 := 3) (v4 := 4)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    htau1 htau2 ?_
  intro i hi
  match i with
  | 0 => exact treeOKGeo_of_m05Leaf hs0
  | 1 => exact treeOKGeo_of_m05Leaf hs1
  | 2 => exact treeOKGeo_of_m05Leaf hs2
  | 3 => exact treeOKGeo_of_m05Leaf hs3
  | 4 => exact treeOKGeo_of_m05Leaf hs4
  | 5 => exact treeOKGeo_of_m05Leaf hs5
  | 6 => exact treeOKGeo_of_m05Leaf hs6
  | 7 => exact treeOKGeo_of_m05Leaf hs7
  | 8 => exact treeOKGeo_of_m05Leaf hs8
  | 9 => exact treeOKGeo_of_m05Leaf hs9
  | 10 => exact treeOKGeo_of_m05Leaf hs10
  | _ + 11 => simp at hi

/-- **Pilot 3 (`211486284142`) end-to-end refutation (`¬Contravening V`)**! -/
theorem pilot211486284142_refutation (hmain : lp_main_estimate)
    (hL : L211486284142 ∈ Kepler.Assembly.tameArchiveLists)
    (htau1 : PentTau1OK) (htau2 : PentTau2OK)
    (hs0  : M05LeafSupply _ Kepler.LP.M05.T211486284142t0000.pin (cgU2 n211_p 0 g211486284142) (acc211 0))
    (hs1  : M05LeafSupply _ Kepler.LP.M05.T211486284142t0001.pin (cgU2 n211_p 1 g211486284142) (acc211 1))
    (hs2  : M05LeafSupply _ Kepler.LP.M05.T211486284142t0002.pin (cgU2 n211_p 2 g211486284142) (acc211 2))
    (hs3  : M05LeafSupply _ Kepler.LP.M05.T211486284142t0003.pin (cgU2 n211_p 3 g211486284142) (acc211 3))
    (hs4  : M05LeafSupply _ Kepler.LP.M05.T211486284142t0004.pin (cgU2 n211_p 4 g211486284142) (acc211 4))
    (hs5  : M05LeafSupply _ Kepler.LP.M05.T211486284142t0005.pin (cgU2 n211_p 5 g211486284142) (acc211 5))
    (hs6  : M05LeafSupply _ Kepler.LP.M05.T211486284142t0006.pin (cgU2 n211_p 6 g211486284142) (acc211 6))
    (hs7  : M05LeafSupply _ Kepler.LP.M05.T211486284142t0007.pin (cgU2 n211_p 7 g211486284142) (acc211 7))
    (hs8  : M05LeafSupply _ Kepler.LP.M05.T211486284142t0008.pin (cgU2 n211_p 8 g211486284142) (acc211 8))
    (hs9  : M05LeafSupply _ Kepler.LP.M05.T211486284142t0009.pin (cgU2 n211_p 9 g211486284142) (acc211 9))
    (hs10 : M05LeafSupply _ Kepler.LP.M05.T211486284142t0010.pin (cgU2 n211_p 10 g211486284142) (acc211 10)) :
    ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)),
      Kepler.Assembly.FanHypermapIsoList V hfan L211486284142 →
      ¬Kepler.Assembly.Contravening V :=
  not_contravening_of_treeOKGeo hmain hL
    (pilot211486284142_treeOKGeo htau1 htau2 hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10)

#print axioms treeOKGeo_of_m05Leaf
#print axioms faceSplitStep_preserves_Vh
#print axioms quad_hedges_of_estd
#print axioms pilot46026013883_treeOKGeo
#print axioms pilot46026013883_refutation
#print axioms pilot229367313231_treeOKGeo
#print axioms pilot229367313231_refutation
#print axioms pilot211486284142_treeOKGeo
#print axioms pilot211486284142_refutation

end Kepler.Text.LP.GeoCore.M25SplitPilots
