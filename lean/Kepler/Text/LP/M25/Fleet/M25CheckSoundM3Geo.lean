/-
  Kepler.Text.LP.M25.Fleet.M25CheckSoundM3Geo — General-`E` real-row supplies
  for ALL 100 `M3Fam` families (80 universal + 20 untouched-root-face via `st0`)
  + top-level `m3Row_sound_geo` dispatcher, lane `hlp-h2b-m25-close-w1`, 2026-12-10.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.LP.M25.Fleet.M25PathStateSound
import Kepler.Text.LP.M25.Fleet.M25CheckSoundM3A
import Kepler.Text.LP.M25.Fleet.M25CheckSoundM3B
import Kepler.Text.LP.GeoCore.LpGeoCoreXBody

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

namespace Kepler.Text.LP.M25.Fleet.Sound

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs listOfDarts findFaceDarts prevEl nextEl fList GoodList)
open Kepler.Graphs (fgraph)
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.RealConst
open Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge
open Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums
open Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.SplitFan
open Kepler.Text.LP.GeoCore.SplitListComb
open Kepler.Text.LP.GeoCore.SplitTransport
open Kepler.Text.LP.GeoCore.SplitTau
open Kepler.Text.LP.GeoCore.TreeOKR2F
open Kepler.Text.LP.GeoCore.SplitTauPent
open Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.GeoCore.GeoCoreXBody
open Kepler.Text.LP.M3.Core
open Kepler.Text.LP.M3.Sound
open Kepler.Text.LP.M25.Fleet.Core

private theorem faceOf_lt_of_mem (g : GraphData) {d : Nat × Nat} (hd : d ∈ g.darts) :
    g.faceOf d < g.faces.length := by
  have hd' : ∃ ps ∈ g.pairLists, d ∈ ps := by
    unfold GraphData.darts at hd; exact List.mem_flatten.mp hd
  obtain ⟨ps, hps, hdm⟩ := hd'
  have hex : ∃ ps ∈ g.pairLists, (fun f => f.contains d) ps = true :=
    ⟨ps, hps, List.elem_eq_true_of_mem hdm⟩
  have hsome : (g.pairLists.findIdx? (fun f => f.contains d)).isSome = true := by
    rw [List.findIdx?_isSome]; exact List.any_eq_true.mpr hex
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hsome
  have hlt : k < g.pairLists.length := (List.findIdx?_eq_some_iff_getElem.mp hk).1
  unfold GraphData.faceOf
  rw [hk, Option.getD_some]
  simpa [GraphData.pairLists] using hlt

private theorem faceOf_eq_of_nodup (g : GraphData) (hnd : g.darts.Nodup)
    {j : Nat} (hj : j < g.pairLists.length) {d : Nat × Nat} (hd : d ∈ g.pairLists[j]) :
    g.faceOf d = j := by
  have hfind : g.pairLists.findIdx? (fun f => f.contains d) = some j := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hj, List.elem_eq_true_of_mem hd, fun k hkj => ?_⟩
    cases hb : g.pairLists[k].contains d with
    | false => exact Bool.false_ne_true
    | true =>
      exfalso
      have hdk : d ∈ g.pairLists[k] := List.mem_of_elem_eq_true hb
      have hsub : ∀ (l : List (List (Nat × Nat))), l.flatten.Nodup →
          ∀ {a b : Nat} (ha : a < l.length) (hb' : b < l.length), a < b → d ∈ l[a] → d ∈ l[b] → False := by
        intro l
        induction l with
        | nil => intro _ _ _ ha; simp at ha
        | cons x xs ih =>
          intro hnd' a b ha hb' hab hda hdb
          rw [List.flatten_cons, List.nodup_append] at hnd'
          cases a with
          | zero =>
            cases b with
            | zero => omega
            | succ b' =>
              have hblt : b' < xs.length := by simpa using hb'
              have hdb' : d ∈ xs.flatten := List.mem_flatten.mpr ⟨xs[b'], List.getElem_mem hblt, hdb⟩
              exact hnd'.2.2 d hda d hdb' rfl
          | succ a' =>
            cases b with
            | zero => omega
            | succ b' => exact ih hnd'.2.1 (by simpa using ha) (by simpa using hb') (by omega) hda hdb
      exact hsub g.pairLists hnd (lt_trans hkj hj) hj hkj hdk hd
  unfold GraphData.faceOf; rw [hfind, Option.getD_some]

private theorem blt_of_if_bool {a b : Nat} {P : Bool}
    (h : (if Nat.blt a b then P else false) = true) : a < b := by
  by_contra hlt
  have hbf : Nat.blt a b = false := by
    cases hb : Nat.blt a b with
    | false => rfl
    | true => exact absurd (Nat.blt_eq.mp hb) hlt
  rw [hbf] at h; cases h

private theorem blt_of_if_opt {α : Type} {a b : Nat} {f : Option α}
    (h : (if Nat.blt a b then f else none).isSome = true) : a < b := by
  by_contra hlt
  have hbf : Nat.blt a b = false := by
    cases hb : Nat.blt a b with
    | false => rfl
    | true => exact absurd (Nat.blt_eq.mp hb) hlt
  rw [hbf] at h; cases h

/-! ## §6 General-`E` Real-Row Supplies for ALL 100 `M3Fam` Families -/

/-- General-`E` `tau_hi`: holds on ANY `LpGeoState` (from `st.hlptau` + `st.hc`, no `hE`!). -/
theorem mSatRX_tau_hi_gen (st : LpGeoState) {i : Nat} (hi : i ∈ faceIdx st.ctx.gdata) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata (.inl .tau_hi) i) := by
  have hf_mem := lpFanFace_mem_faceSet st.ctx hi
  have hfinFS : (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).faceSet.Finite :=
    (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).faceSet_finite
  have hle_sum : tauVEF_p2 st.ctx.V st.ctx.E (lpFanFace st.ctx.V st.ctx.E st.ctx.hfan st.ctx.g st.ctx.gdata i)
      ≤ setSum (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).faceSet
          (fun f' => tauVEF_p2 st.ctx.V st.ctx.E f') := by
    rw [setSum, dif_pos hfinFS]
    exact Finset.single_le_sum (fun x hx => st.hlptau x (hfinFS.mem_toFinset.mp hx))
      (hfinFS.mem_toFinset.mpr hf_mem)
  have hsum := sum_tauVEF_upper_bound st.ctx.V st.ctx.E st.ctx.hfan st.ctx.hlpfan.2.1 (le_of_lt st.hc.2.2.1)
  have htgt_eq : tgt = ((tgtM : ℚ) : ℝ) := by unfold tgt tgtM; norm_num
  unpack_row
  show |tauVEF_p2 st.ctx.V st.ctx.E (lpFanFace st.ctx.V st.ctx.E st.ctx.hfan st.ctx.g st.ctx.gdata i)| ≤ _
  rw [abs_of_nonneg (st.hlptau _ hf_mem)]
  linarith [four_pi_sub_20_sol0_lt_tgt]

/-- General-`E` `ye_hi`, `y4_hi`, `y5_hi`, `y6_hi` (all have RHS = `3`!): hold from `all_edges_le3`! -/
theorem mSatRX_edges_le3_gen {st0 : LpGeoState} {ps : PathState} {st : LpGeoState} (hpv : PathStateValid st0 ps st)
    {i : Nat} (hi : i ∈ dartIdx st.ctx.gdata) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata (.inl .ye_hi) i) ∧
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata (.inl .y4_hi) i) ∧
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata (.inl .y5_hi) i) ∧
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata (.inl .y6_hi) i) := by
  have hd : dr st.ctx.gdata i ∈ listOfDarts st.ctx.L := st.ctx.dr_mem_darts hi
  have hnx : st.ctx.gdata.nextDart (dr st.ctx.gdata i) ∈ listOfDarts st.ctx.L := by
    have hd' : dr { faces := st.ctx.L } i ∈ listOfDarts st.ctx.L := hd
    change ({ faces := st.ctx.L } : GraphData).nextDart (dr { faces := st.ctx.L } i) ∈ listOfDarts st.ctx.L
    rw [graphData_nextDart_eq_fList hd']
    obtain ⟨ps', hps', hdm⟩ := List.mem_flatten.mp hd'
    obtain ⟨fL, hfL, rfl⟩ := List.mem_map.mp hps'
    have hff := Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL hdm
    exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL, by rw [fList, hff]; exact nextEl_mem_of_mem hdm⟩
  have hpr : st.ctx.gdata.prevDart (dr st.ctx.gdata i) ∈ listOfDarts st.ctx.L := by
    have hd' : dr { faces := st.ctx.L } i ∈ listOfDarts st.ctx.L := hd
    change ({ faces := st.ctx.L } : GraphData).prevDart (dr { faces := st.ctx.L } i) ∈ listOfDarts st.ctx.L
    rw [graphData_prevDart_eq_prevEl hd']
    obtain ⟨ps', hps', hdm⟩ := List.mem_flatten.mp hd'
    obtain ⟨fL, hfL, rfl⟩ := List.mem_map.mp hps'
    have hff := Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL hdm
    exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL, by rw [hff]; exact prevEl_mem_of_mem hdm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unpack_row; unfold lpyeFan; rw [st.ctx.hgdec]; exact hpv.all_edges_le3 _ hd
  · unpack_row; unfold y4Fan
    have h := st.ctx.g_nextDart hd
    change dist (fFanPairExt 0 st.ctx.V st.ctx.E (st.ctx.g (dr st.ctx.gdata i))).1
      (fFanPairExt 0 st.ctx.V st.ctx.E (st.ctx.g (dr st.ctx.gdata i))).2 ≤ 3
    rw [← h, st.ctx.hgdec]; exact hpv.all_edges_le3 _ hnx
  · unpack_row; unfold y5Fan
    have h := st.ctx.g_prevDart hd
    change dist (Function.invFun (fFanPairExt 0 st.ctx.V st.ctx.E) (st.ctx.g (dr st.ctx.gdata i))).1
      (Function.invFun (fFanPairExt 0 st.ctx.V st.ctx.E) (st.ctx.g (dr st.ctx.gdata i))).2 ≤ 3
    rw [← h, st.ctx.hgdec]; exact hpv.all_edges_le3 _ hpr
  · unpack_row; unfold y6Fan; rw [st.ctx.hgdec]; exact hpv.all_edges_le3 _ hd

/-- Pointwise equality of all dart & face LP variables between `st` and root `st0`
on any untouched original root face `fL = ps.faces[fi]`! -/
theorem untouchedFace_point_eq {st0 : LpGeoState} {ps : PathState} {st : LpGeoState} (hpv : PathStateValid st0 ps st)
    {fi : Nat} (hfi : fi < ps.faces.length) (hold : ps.oldFlags.getD fi false = true) :
    let fL := ps.faces[fi]
    ∃ fi0 : Nat, ∃ hfi0 : fi0 < st0.ctx.L.length, st0.ctx.L[fi0] = fL ∧
    st.ctx.P (.inl (.tau fi)) = st0.ctx.P (.inl (.tau fi0)) ∧
    ∀ d ∈ Kepler.Assembly.listPairs fL,
      d ∈ listOfDarts st.ctx.L ∧ d ∈ listOfDarts st0.ctx.L ∧
      st.ctx.gdata.faceOf d = fi ∧ st0.ctx.gdata.faceOf d = fi0 ∧
      st.ctx.P (.inl (.azim d)) = st0.ctx.P (.inl (.azim d)) ∧
      st.ctx.P (.azim2 d) = st0.ctx.P (.azim2 d) ∧
      st.ctx.P (.azim3 d) = st0.ctx.P (.azim3 d) ∧
      st.ctx.P (.inl (.rhazim d)) = st0.ctx.P (.inl (.rhazim d)) ∧
      st.ctx.P (.rhazim2 d) = st0.ctx.P (.rhazim2 d) ∧
      st.ctx.P (.rhazim3 d) = st0.ctx.P (.rhazim3 d) ∧
      st.ctx.P (.inl (.ye d)) = st0.ctx.P (.inl (.ye d)) ∧
      st.ctx.P (.inl (.y1 d)) = st0.ctx.P (.inl (.y1 d)) ∧
      st.ctx.P (.inl (.y2 d)) = st0.ctx.P (.inl (.y2 d)) ∧
      st.ctx.P (.inl (.y3 d)) = st0.ctx.P (.inl (.y3 d)) ∧
      st.ctx.P (.inl (.y4 d)) = st0.ctx.P (.inl (.y4 d)) ∧
      st.ctx.P (.inl (.y5 d)) = st0.ctx.P (.inl (.y5 d)) ∧
      st.ctx.P (.inl (.y6 d)) = st0.ctx.P (.inl (.y6 d)) ∧
      st.ctx.P (.y8 d) = st0.ctx.P (.y8 d) ∧
      st.ctx.P (.y9 d) = st0.ctx.P (.y9 d) := by
  have hu := hpv.old_spec fi hfi hold
  obtain ⟨fi0, hfi0, hL0_eq⟩ := List.mem_iff_getElem.mp hu.1
  refine ⟨fi0, hfi0, hL0_eq, ?_, ?_⟩
  · -- `tau fi = tau fi0`
    have hfL_st00 : ps.faces[fi] ∈ st.ctx.L := by rw [hpv.faces_eq]; exact List.getElem_mem hfi
    have hne : ps.faces[fi] ≠ [] := st.ctx.hL.2.1 _ hfL_st00
    have hpos : 0 < (Kepler.Assembly.listPairs ps.faces[fi]).length := by
      rw [listPairs_length]; exact List.length_pos_of_ne_nil hne
    have hrep_eq : repDart st.ctx.gdata fi = repDart st0.ctx.gdata fi0 := by
      unfold repDart
      have hg1 : st.ctx.gdata.faces.getD fi [] = ps.faces[fi] := by
        show st.ctx.L.getD fi [] = _; rw [hpv.faces_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi, Option.getD_some]
      have hg0 : st0.ctx.gdata.faces.getD fi0 [] = ps.faces[fi] := by
        show st0.ctx.L.getD fi0 [] = _; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi0, Option.getD_some, hL0_eq]
      rw [hg1, hg0]
    have hrep_mem : repDart st.ctx.gdata fi ∈ Kepler.Assembly.listPairs ps.faces[fi] := by
      unfold repDart
      have hg1 : st.ctx.gdata.faces.getD fi [] = ps.faces[fi] := by
        show st.ctx.L.getD fi [] = _; rw [hpv.faces_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi, Option.getD_some]
      rw [hg1, graphData_listPairs_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
      exact List.getElem_mem hpos
    have htau := (hu.2 _ hrep_mem).2.2.2
    show |tauVEF_p2 st.ctx.V st.ctx.E (lpFanFace st.ctx.V st.ctx.E st.ctx.hfan st.ctx.g st.ctx.gdata fi)| =
      |tauVEF_p2 st0.ctx.V st0.ctx.E (lpFanFace st0.ctx.V st0.ctx.E st0.ctx.hfan st0.ctx.g st0.ctx.gdata fi0)|
    unfold lpFanFace; rw [← hrep_eq, htau]
  · -- Per-dart variable equalities on `fL`
    intro d hd
    have hfL_st : ps.faces[fi] ∈ st.ctx.L := by rw [hpv.faces_eq]; exact List.getElem_mem hfi
    have hfL_st0 : ps.faces[fi] ∈ st0.ctx.L := hu.1
    have hdL : d ∈ listOfDarts st.ctx.L := List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL_st, hd⟩
    have hdL0 : d ∈ listOfDarts st0.ctx.L := List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL_st0, hd⟩
    have hff_st : findFaceDarts st.ctx.L d = Kepler.Assembly.listPairs ps.faces[fi] :=
      Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL_st hd
    have hff_st0 : findFaceDarts st0.ctx.L d = Kepler.Assembly.listPairs ps.faces[fi] :=
      Kepler.Text.TameLp.findFaceDarts_eq_of_mem st0.ctx.hL.1 hfL_st0 hd
    have hfi_eq : st.ctx.gdata.faceOf d = fi := by
      have hnd : st.ctx.gdata.darts.Nodup := (graphData_darts_eq st.ctx.L) ▸ st.ctx.hL.1
      have hfi_lt : fi < st.ctx.gdata.pairLists.length := by simpa [GraphData.pairLists, LpGeoCtx.gdata, hpv.faces_eq] using hfi
      have hd_in : d ∈ st.ctx.gdata.pairLists[fi] := by
        simp only [GraphData.pairLists, LpGeoCtx.gdata, List.getElem_map]
        rw [graphData_listPairs_eq]; convert hd using 2; simp [hpv.faces_eq]
      exact faceOf_eq_of_nodup st.ctx.gdata hnd hfi_lt hd_in
    have hfi0_eq : st0.ctx.gdata.faceOf d = fi0 := by
      have hnd0 : st0.ctx.gdata.darts.Nodup := (graphData_darts_eq st0.ctx.L) ▸ st0.ctx.hL.1
      have hfi0_lt : fi0 < st0.ctx.gdata.pairLists.length := by simpa [GraphData.pairLists, LpGeoCtx.gdata] using hfi0
      have hd_in0 : d ∈ st0.ctx.gdata.pairLists[fi0] := by
        simp only [GraphData.pairLists, LpGeoCtx.gdata, List.getElem_map]
        rw [graphData_listPairs_eq, hL0_eq]; exact hd
      exact faceOf_eq_of_nodup st0.ctx.gdata hnd0 hfi0_lt hd_in0
    have hnx_eq : st.ctx.gdata.nextDart d = st0.ctx.gdata.nextDart d := by
      simp only [LpGeoCtx.gdata]
      rw [graphData_nextDart_eq_fList hdL, graphData_nextDart_eq_fList hdL0, fList, fList, hff_st, hff_st0]
    have hpr_eq : st.ctx.gdata.prevDart d = st0.ctx.gdata.prevDart d := by
      simp only [LpGeoCtx.gdata]
      rw [graphData_prevDart_eq_prevEl hdL, graphData_prevDart_eq_prevEl hdL0, hff_st, hff_st0]
    have hnx_mem : st.ctx.gdata.nextDart d ∈ Kepler.Assembly.listPairs ps.faces[fi] := by
      simp only [LpGeoCtx.gdata]
      rw [graphData_nextDart_eq_fList hdL, fList, hff_st]; exact nextEl_mem_of_mem hd
    have hpr_mem : st.ctx.gdata.prevDart d ∈ Kepler.Assembly.listPairs ps.faces[fi] := by
      simp only [LpGeoCtx.gdata]
      rw [graphData_prevDart_eq_prevEl hdL, hff_st]; exact prevEl_mem_of_mem hd
    have hg_d : ∀ x, st.ctx.g x = st0.ctx.g x := fun x => by rw [st.ctx.hgdec, st0.ctx.hgdec, hpv.st0_h]
    have hf_d : fFanPairExt 0 st.ctx.V st.ctx.E (st.ctx.g d) = fFanPairExt 0 st0.ctx.V st0.ctx.E (st0.ctx.g d) := by
      rw [← st.ctx.g_nextDart hdL, ← st0.ctx.g_nextDart hdL0, hnx_eq, hg_d]
    have hinv_d : Function.invFun (fFanPairExt 0 st.ctx.V st.ctx.E) (st.ctx.g d) =
        Function.invFun (fFanPairExt 0 st0.ctx.V st0.ctx.E) (st0.ctx.g d) := by
      rw [← st.ctx.g_prevDart hdL, ← st0.ctx.g_prevDart hdL0, hpr_eq, hg_d]
    have haz_all : ∀ x ∈ Kepler.Assembly.listPairs ps.faces[fi],
        azimDart st.ctx.V st.ctx.E (st.ctx.g x) = azimDart st0.ctx.V st0.ctx.E (st0.ctx.g x) :=
      fun x hx => (hu.2 x hx).2.2.1
    have hσ_all : ∀ x ∈ Kepler.Assembly.listPairs ps.faces[fi],
        sigmaFan 0 st.ctx.V st.ctx.E (st.ctx.h x.1) (st.ctx.h x.2) =
          sigmaFan 0 st0.ctx.V st0.ctx.E (st0.ctx.h x.1) (st0.ctx.h x.2) :=
      fun x hx => (hu.2 x hx).2.1
    refine ⟨hdL, hdL0, hfi_eq, hfi0_eq, haz_all d hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- azim2
      show azimDart _ _ (fFanPairExt _ _ _ (st.ctx.g d)) = azimDart _ _ (fFanPairExt _ _ _ (st0.ctx.g d))
      rw [← st.ctx.g_nextDart hdL, ← st0.ctx.g_nextDart hdL0, ← hnx_eq]; exact haz_all _ hnx_mem
    · -- azim3
      show azimDart _ _ (Function.invFun (fFanPairExt _ _ _) (st.ctx.g d)) =
        azimDart _ _ (Function.invFun (fFanPairExt _ _ _) (st0.ctx.g d))
      rw [← st.ctx.g_prevDart hdL, ← st0.ctx.g_prevDart hdL0, ← hpr_eq]; exact haz_all _ hpr_mem
    · -- rhazim
      show lprhoFan (st.ctx.g d).1 * azimDart _ _ (st.ctx.g d) =
        lprhoFan (st0.ctx.g d).1 * azimDart _ _ (st0.ctx.g d)
      rw [haz_all d hd, hg_d]
    · -- rhazim2
      show lprhazimFan _ _ (fFanPairExt _ _ _ (st.ctx.g d)) = lprhazimFan _ _ (fFanPairExt _ _ _ (st0.ctx.g d))
      rw [← st.ctx.g_nextDart hdL, ← st0.ctx.g_nextDart hdL0, ← hnx_eq]
      show lprhoFan (st.ctx.g _).1 * azimDart _ _ (st.ctx.g _) = lprhoFan (st0.ctx.g _).1 * azimDart _ _ (st0.ctx.g _)
      rw [haz_all _ hnx_mem, hg_d]
    · -- rhazim3
      show lprhazimFan _ _ (Function.invFun (fFanPairExt _ _ _) (st.ctx.g d)) =
        lprhazimFan _ _ (Function.invFun (fFanPairExt _ _ _) (st0.ctx.g d))
      rw [← st.ctx.g_prevDart hdL, ← st0.ctx.g_prevDart hdL0, ← hpr_eq]
      show lprhoFan (st.ctx.g _).1 * azimDart _ _ (st.ctx.g _) = lprhoFan (st0.ctx.g _).1 * azimDart _ _ (st0.ctx.g _)
      rw [haz_all _ hpr_mem, hg_d]
    · -- ye
      show lpyeFan (st.ctx.g d) = lpyeFan (st0.ctx.g d); rw [hg_d]
    · -- y1
      show y1Fan (st.ctx.g d) = y1Fan (st0.ctx.g d); rw [hg_d]
    · -- y2
      show y2Fan (st.ctx.g d) = y2Fan (st0.ctx.g d); rw [hg_d]
    · -- y3
      show y3Fan _ _ (st.ctx.g d) = y3Fan _ _ (st0.ctx.g d)
      unfold y3Fan; rw [hinv_d]
    · -- y4
      show y4Fan _ _ (st.ctx.g d) = y4Fan _ _ (st0.ctx.g d)
      unfold y4Fan; rw [hf_d]
    · -- y5
      show y5Fan _ _ (st.ctx.g d) = y5Fan _ _ (st0.ctx.g d)
      unfold y5Fan; rw [hinv_d]
    · -- y6
      show y6Fan (st.ctx.g d) = y6Fan (st0.ctx.g d); rw [hg_d]
    · -- y8
      show y5Fan _ _ (Function.invFun (fFanPairExt _ _ _) (st.ctx.g d)) =
        y5Fan _ _ (Function.invFun (fFanPairExt _ _ _) (st0.ctx.g d))
      rw [← st.ctx.g_prevDart hdL, ← st0.ctx.g_prevDart hdL0, ← hpr_eq]
      have hprL : st.ctx.gdata.prevDart d ∈ listOfDarts st.ctx.L :=
        List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL_st, hpr_mem⟩
      have hprL0 : st.ctx.gdata.prevDart d ∈ listOfDarts st0.ctx.L :=
        List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL_st0, hpr_mem⟩
      have hff_pr : findFaceDarts st.ctx.L (st.ctx.gdata.prevDart d) = Kepler.Assembly.listPairs ps.faces[fi] :=
        Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL_st hpr_mem
      have hff_pr0 : findFaceDarts st0.ctx.L (st.ctx.gdata.prevDart d) = Kepler.Assembly.listPairs ps.faces[fi] :=
        Kepler.Text.TameLp.findFaceDarts_eq_of_mem st0.ctx.hL.1 hfL_st0 hpr_mem
      have hpp_eq : st.ctx.gdata.prevDart (st.ctx.gdata.prevDart d) = st0.ctx.gdata.prevDart (st.ctx.gdata.prevDart d) := by
        set d' := st.ctx.gdata.prevDart d
        change ({ faces := st.ctx.L } : GraphData).prevDart d' = ({ faces := st0.ctx.L } : GraphData).prevDart d'
        rw [graphData_prevDart_eq_prevEl hprL, graphData_prevDart_eq_prevEl hprL0, hff_pr, hff_pr0]
      unfold y5Fan
      rw [← st.ctx.g_prevDart hprL, ← st0.ctx.g_prevDart hprL0, hpp_eq, hg_d]
    · -- y9
      show y6Fan (fFanPairExt _ _ _ (st.ctx.g d)) = y6Fan (fFanPairExt _ _ _ (st0.ctx.g d))
      rw [hf_d]

/-- Helper: find matching index `i0` in `st0.ctx.gdata.darts` (or `dartsK k`) for dart `d`! -/
private theorem exists_dr_idx {g : GraphData} {d : Nat × Nat} (hd : d ∈ g.darts) :
    ∃ i0 ∈ dartIdx g, dr g i0 = d := by
  obtain ⟨i0, hi0, heq⟩ := List.mem_iff_getElem.mp hd
  refine ⟨i0, List.mem_range.mpr hi0, ?_⟩
  unfold dr; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0, heq]

private theorem exists_dk_idx {g : GraphData} {k : Nat} {fL : List Nat} {d : Nat × Nat}
    (hf : fL ∈ g.faces) (hlen : fL.length = k) (hd : d ∈ Kepler.Assembly.listPairs fL) :
    ∃ i0 ∈ dartKIdx g k, dk g k i0 = d := by
  have hd_dk : d ∈ g.dartsK k := by
    unfold GraphData.dartsK
    rw [List.mem_flatten]
    obtain ⟨fi, hfi, rfl⟩ := List.mem_iff_getElem.mp hf
    refine ⟨GraphData.listPairs g.faces[fi], ?_, by rwa [graphData_listPairs_eq]⟩
    rw [List.mem_filterMap]
    have hzip_mem : (g.faces[fi], g.pairLists[fi]'(by simpa [GraphData.pairLists] using hfi)) ∈ g.faces.zip g.pairLists := by
      have hlen_zip : fi < (g.faces.zip g.pairLists).length := by simp [GraphData.pairLists, hfi]
      have hget : (g.faces.zip g.pairLists)[fi] = (g.faces[fi], g.pairLists[fi]'(by simpa [GraphData.pairLists] using hfi)) :=
        List.getElem_zip
      rw [← hget]; exact List.getElem_mem hlen_zip
    refine ⟨_, hzip_mem, ?_⟩
    simp [hlen, GraphData.pairLists]
  obtain ⟨i0, hi0, heq⟩ := List.mem_iff_getElem.mp hd_dk
  refine ⟨i0, List.mem_range.mpr hi0, ?_⟩
  unfold dk; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0, heq]

/-- **Master General-`E` Theorem for ALL 100 `M3Fam` Families**:
Under `PathStateValid ps st`, if `m3FaceIdxOk gc ps f i = true` and `m3Row gc p f i = some ...`,
then `mSatRX st.ctx.P (modelOfReal st.ctx.gdata (toFamX f) i)` holds UNCONDITIONALLY! -/
theorem mSatRX_of_m3Fam_geo (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {st0 : LpGeoState} {ps : PathState} {st : LpGeoState} (hpv : PathStateValid st0 ps st)
    {gc : GraphCache} (hcv : CacheValid st.ctx.gdata gc)
    {p : Nat} (f : M3Fam) {i : Nat}
    (hok : m3FaceIdxOk gc ps f i = true)
    (hsome : (m3Row gc p f i).isSome = true) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata (toFamX f) i) := by
  -- Helper: extract index membership from `m3Row ... isSome`
  have hM0 : ModelSatR2 st0.ctx.gdata true st0.ctx.P :=
    st0.modelSatR2_of_std hpv.st0_std hlpineq hmain
  -- First handle the 20 `std`-only families (all via `untouchedFace_point_eq` + `hM0`!)
  -- and the 80 universal families (via `mSatRX_uncondHead`, `mSatRX_uncondOrbit`,
  -- `mSatRX_tauSums`, `mSatRX_tau_hi_gen`, `mSatRX_edges_le3_gen`)!
  cases f with
  -- 54 uncondHead + 13 uncondOrbit + 8 tauSums + 5 universal (`tau_hi`, `ye_hi`, `y4_hi`, `y5_hi`, `y6_hi`)
  | RHA | RHB | azim2_hi | azim2_lo | azim2c | azim2c_neg | azim3_hi | azim3_lo | azim3c | azim3c_neg
  | azim_hi | azim_lo | edge_sym | edge_sym_neg | rhazim2c | rhazim3c | rhazim_hi | rhazim_lo
  | y1_def | y1_def_neg | y1_hi | y1_lo | y2_def | y2_def_neg | y2_hi | y2_lo
  | y3_def | y3_def_neg | y3_hi | y3_lo | y4_def | y4_def_neg | y4_lo
  | y5_def | y5_def_neg | y5_lo | y6_def | y6_def_neg | y6_lo
  | y8_def_neg | y9_def_neg | ye_lo =>
    have hi : i < gc.nDarts := by
      dsimp only [m3Row] at hsome; by_contra h; rw [if_neg (by simp [Nat.blt_eq, h])] at hsome; cases hsome
    exact mSatRX_uncondHead st.ctx (by decide) (List.mem_range.mpr (hcv.nDarts_eq ▸ hi))
  | ln_def | ln_def_neg | ln_hi | ln_lo | rho_def | rho_def_neg | rho_hi | rho_lo | yn_hi | yn_lo =>
    have hi : i < gc.nElems := by
      dsimp only [m3Row] at hsome; by_contra h; rw [if_neg (by simp [Nat.blt_eq, h])] at hsome; cases hsome
    exact mSatRX_uncondHead st.ctx (by decide) (List.mem_range.mpr (hcv.nElems_eq ▸ hi))
  | sol_lo | tau_lo =>
    have hi : i < gc.nFaces := by
      dsimp only [m3Row] at hsome; by_contra h; rw [if_neg (by simp [Nat.blt_eq, h])] at hsome; cases hsome
    exact mSatRX_uncondHead st.ctx (by decide) (List.mem_range.mpr (hcv.nFaces_eq ▸ hi))
  | azim_sum | azim_sum_neg | rhazim_sum | rhazim_sum_neg =>
    have hi : i < gc.nElems := by
      dsimp only [m3Row] at hsome; by_contra h; rw [if_neg (by simp [Nat.blt_eq, h])] at hsome; cases hsome
    exact mSatRX_uncondOrbit st.ctx (by decide) (List.mem_range.mpr (hcv.nElems_eq ▸ hi))
  | sol_hi =>
    have hi : i < gc.nFaces := by
      dsimp only [m3Row] at hsome; by_contra h; rw [if_neg (by simp [Nat.blt_eq, h])] at hsome; cases hsome
    exact mSatRX_uncondOrbit st.ctx (by decide) (List.mem_range.mpr (hcv.nFaces_eq ▸ hi))
  | sol_sum3 | sol_sum3_neg =>
    have hi : i < gc.nFaces ∧ gc.faceLenTree.getD 5 i 0 = 3 := by
      dsimp only [m3Row] at hsome; by_contra h
      rw [if_neg (by simp [Nat.blt_eq, Nat.beq_eq, h])] at hsome; cases hsome
    exact mSatRX_uncondOrbit st.ctx (by decide)
      ((mem_faceKIdx_iff _ 3 i).mpr ⟨hcv.nFaces_eq ▸ hi.1, (hcv.faceLen_spec i hi.1) ▸ hi.2⟩)
  | sol_sum4 | sol_sum4_neg =>
    have hi : i < gc.nFaces ∧ gc.faceLenTree.getD 5 i 0 = 4 := by
      dsimp only [m3Row] at hsome; by_contra h
      rw [if_neg (by simp [Nat.blt_eq, Nat.beq_eq, h])] at hsome; cases hsome
    exact mSatRX_uncondOrbit st.ctx (by decide)
      ((mem_faceKIdx_iff _ 4 i).mpr ⟨hcv.nFaces_eq ▸ hi.1, (hcv.faceLen_spec i hi.1) ▸ hi.2⟩)
  | sol_sum5 | sol_sum5_neg =>
    have hi : i < gc.nFaces ∧ gc.faceLenTree.getD 5 i 0 = 5 := by
      dsimp only [m3Row] at hsome; by_contra h
      rw [if_neg (by simp [Nat.blt_eq, Nat.beq_eq, h])] at hsome; cases hsome
    exact mSatRX_uncondOrbit st.ctx (by decide)
      ((mem_faceKIdx_iff _ 5 i).mpr ⟨hcv.nFaces_eq ▸ hi.1, (hcv.faceLen_spec i hi.1) ▸ hi.2⟩)
  | sol_sum6 | sol_sum6_neg =>
    have hi : i < gc.nFaces ∧ gc.faceLenTree.getD 5 i 0 = 6 := by
      dsimp only [m3Row] at hsome; by_contra h
      rw [if_neg (by simp [Nat.blt_eq, Nat.beq_eq, h])] at hsome; cases hsome
    exact mSatRX_uncondOrbit st.ctx (by decide)
      ((mem_faceKIdx_iff _ 6 i).mpr ⟨hcv.nFaces_eq ▸ hi.1, (hcv.faceLen_spec i hi.1) ▸ hi.2⟩)
  | tau_sum3 | tau_sum3_neg =>
    have hi : i < gc.nFaces ∧ gc.faceLenTree.getD 5 i 0 = 3 := by
      dsimp only [m3Row] at hsome; by_contra h
      rw [if_neg (by simp [Nat.blt_eq, Nat.beq_eq, h])] at hsome; cases hsome
    exact mSatRX_tauSums st.ctx st.hlptau (by decide)
      ((mem_faceKIdx_iff _ 3 i).mpr ⟨hcv.nFaces_eq ▸ hi.1, (hcv.faceLen_spec i hi.1) ▸ hi.2⟩)
  | tau_sum4 | tau_sum4_neg =>
    have hi : i < gc.nFaces ∧ gc.faceLenTree.getD 5 i 0 = 4 := by
      dsimp only [m3Row] at hsome; by_contra h
      rw [if_neg (by simp [Nat.blt_eq, Nat.beq_eq, h])] at hsome; cases hsome
    exact mSatRX_tauSums st.ctx st.hlptau (by decide)
      ((mem_faceKIdx_iff _ 4 i).mpr ⟨hcv.nFaces_eq ▸ hi.1, (hcv.faceLen_spec i hi.1) ▸ hi.2⟩)
  | tau_sum5 | tau_sum5_neg =>
    have hi : i < gc.nFaces ∧ gc.faceLenTree.getD 5 i 0 = 5 := by
      dsimp only [m3Row] at hsome; by_contra h
      rw [if_neg (by simp [Nat.blt_eq, Nat.beq_eq, h])] at hsome; cases hsome
    exact mSatRX_tauSums st.ctx st.hlptau (by decide)
      ((mem_faceKIdx_iff _ 5 i).mpr ⟨hcv.nFaces_eq ▸ hi.1, (hcv.faceLen_spec i hi.1) ▸ hi.2⟩)
  | tau_sum6 | tau_sum6_neg =>
    have hi : i < gc.nFaces ∧ gc.faceLenTree.getD 5 i 0 = 6 := by
      dsimp only [m3Row] at hsome; by_contra h
      rw [if_neg (by simp [Nat.blt_eq, Nat.beq_eq, h])] at hsome; cases hsome
    exact mSatRX_tauSums st.ctx st.hlptau (by decide)
      ((mem_faceKIdx_iff _ 6 i).mpr ⟨hcv.nFaces_eq ▸ hi.1, (hcv.faceLen_spec i hi.1) ▸ hi.2⟩)
  | tau_hi =>
    have hi : i < gc.nFaces := by
      dsimp only [m3Row] at hsome; by_contra h; rw [if_neg (by simp [Nat.blt_eq, h])] at hsome; cases hsome
    exact mSatRX_tau_hi_gen st (List.mem_range.mpr (hcv.nFaces_eq ▸ hi))
  | ye_hi =>
    have hi : i < gc.nDarts := by
      dsimp only [m3Row] at hsome; by_contra h; rw [if_neg (by simp [Nat.blt_eq, h])] at hsome; cases hsome
    exact (mSatRX_edges_le3_gen hpv (List.mem_range.mpr (hcv.nDarts_eq ▸ hi))).1
  | y4_hi =>
    have hi : i < gc.nDarts := by
      dsimp only [m3Row] at hsome; by_contra h; rw [if_neg (by simp [Nat.blt_eq, h])] at hsome; cases hsome
    exact (mSatRX_edges_le3_gen hpv (List.mem_range.mpr (hcv.nDarts_eq ▸ hi))).2.1
  | y5_hi =>
    have hi : i < gc.nDarts := by
      dsimp only [m3Row] at hsome; by_contra h; rw [if_neg (by simp [Nat.blt_eq, h])] at hsome; cases hsome
    exact (mSatRX_edges_le3_gen hpv (List.mem_range.mpr (hcv.nDarts_eq ▸ hi))).2.2.1
  | y6_hi =>
    have hi : i < gc.nDarts := by
      dsimp only [m3Row] at hsome; by_contra h; rw [if_neg (by simp [Nat.blt_eq, h])] at hsome; cases hsome
    exact (mSatRX_edges_le3_gen hpv (List.mem_range.mpr (hcv.nDarts_eq ▸ hi))).2.2.2
  -- 4 dart-indexed std-only families (`y8_hi`, `y9_hi`, `yy10`, `ineq106`)
  | y8_hi | y9_hi | yy10 | ineq106 =>
    have hi : i < gc.nDarts := blt_of_if_bool (by simpa only [m3FaceIdxOk, isStdOnlyM3Fam, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hok)
    have hold : ps.oldFlags.getD (gc.dartTree.getD 7 i defaultDartInfo).fi false = true := by
      dsimp only [m3FaceIdxOk, isStdOnlyM3Fam] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      rwa [if_pos (Nat.blt_eq.mpr hi)] at hok
    have hsp := hcv.dart_spec i hi
    set fi := (gc.dartTree.getD 7 i defaultDartInfo).fi
    have hfi_lt : fi < ps.faces.length := by
      have hfi_eq : fi = st.ctx.gdata.faceOf (dr st.ctx.gdata i) := hsp.2.1
      rw [hfi_eq, ← hpv.faces_eq]
      exact faceOf_lt_of_mem st.ctx.gdata ((graphData_darts_eq st.ctx.L).symm ▸ st.ctx.dr_mem_darts (List.mem_range.mpr (hcv.nDarts_eq ▸ hi)))
    have hd_in_f : dr st.ctx.gdata i ∈ Kepler.Assembly.listPairs ps.faces[fi] := by
      have hdL := st.ctx.dr_mem_darts (List.mem_range.mpr (hcv.nDarts_eq ▸ hi))
      have hfi_eq : fi = st.ctx.gdata.faceOf (dr st.ctx.gdata i) := hsp.2.1
      have hnd : st.ctx.gdata.darts.Nodup := (graphData_darts_eq st.ctx.L) ▸ st.ctx.hL.1
      obtain ⟨fL, hfL, hdm⟩ : ∃ fL ∈ st.ctx.L, dr st.ctx.gdata i ∈ Kepler.Assembly.listPairs fL := by
        unfold listOfDarts at hdL; rw [List.mem_flatten] at hdL
        obtain ⟨ps', hps', hm⟩ := hdL; obtain ⟨fL, hfL, rfl⟩ := List.mem_map.mp hps'; exact ⟨fL, hfL, hm⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hfL
      have hjeq : st.ctx.gdata.faceOf (dr st.ctx.gdata i) = j := by
        refine faceOf_eq_of_nodup st.ctx.gdata hnd (by simpa [GraphData.pairLists, LpGeoCtx.gdata] using hj) ?_
        simp only [GraphData.pairLists, LpGeoCtx.gdata, List.getElem_map]; rwa [graphData_listPairs_eq]
      have hfij : fi = j := hfi_eq.trans hjeq
      subst hfij; convert hdm using 2; simp [hpv.faces_eq]
    obtain ⟨fi0, hfi0, hL0_eq, _htau_eq, hpt⟩ := untouchedFace_point_eq hpv hfi_lt hold
    obtain ⟨_, hdL0, _, hfi0_d, haz, _, _, _, _, _, hye, hy1, hy2, hy3, _, hy5, hy6, hy8, hy9⟩ := hpt _ hd_in_f
    obtain ⟨i0, hi0, hdr0⟩ := exists_dr_idx (g := st0.ctx.gdata) ((graphData_darts_eq st0.ctx.L).symm ▸ hdL0)
    first
    | (have h0 := hM0 .y8_hi i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
       simp only [toFamX, mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
         List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
       rw [hdr0] at h0; simpa only [hy8] using h0)
    | (have h0 := hM0 .y9_hi i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
       simp only [toFamX, mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
         List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
       rw [hdr0] at h0; simpa only [hy9] using h0)
    | (have h0 := hM0 .yy10 i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
       simp only [toFamX, mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
         List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
       rw [hdr0] at h0; simpa only [hye] using h0)
    | (have hfl3 : 3 < (gc.dartTree.getD 7 i defaultDartInfo).flen := by
         dsimp only [m3Row] at hsome; rw [if_pos (Nat.blt_eq.mpr hi)] at hsome
         exact blt_of_if_opt hsome
       have hlen0 : 3 < (st0.ctx.gdata.faces.getD (st0.ctx.gdata.faceOf (dr st0.ctx.gdata i0)) []).length := by
         rw [hdr0, hfi0_d]
         show 3 < (st0.ctx.L.getD fi0 []).length
         rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi0, Option.getD_some, hL0_eq]
         have hfeq := hsp.2.2.1; rw [← hsp.2.1] at hfeq
         have hget1 : st.ctx.gdata.faces.getD fi [] = ps.faces[fi] := by
           show st.ctx.L.getD fi [] = _; rw [hpv.faces_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi_lt, Option.getD_some]
         rw [hget1] at hfeq; omega
       have h0 := hM0 (.inl .ineq106) i0 hi0 (famGuard2_ineq106_of_len' hlen0)
       simp only [toFamX, mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
         List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
       rw [hdr0] at h0
       simpa only [haz, hy1, hy2, hy3, hy5, hy6] using h0)
  -- 11 dart3-indexed std-only families (`ineq107..117`)
  | ineq107 | ineq108 | ineq109 | ineq110 | ineq111 | ineq112 | ineq113 | ineq114 | ineq115 | ineq116 | ineq117 =>
    have hi : i < gc.nDarts3 := blt_of_if_bool (by simpa only [m3FaceIdxOk, isStdOnlyM3Fam, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hok)
    have hold : ps.oldFlags.getD (gc.dk3Tree.getD 7 i ((0, 0), 0)).2 false = true := by
      dsimp only [m3FaceIdxOk, isStdOnlyM3Fam] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      rwa [if_pos (Nat.blt_eq.mpr hi)] at hok
    have hsp := hcv.dk3_spec i hi
    set fi := (gc.dk3Tree.getD 7 i ((0, 0), 0)).2
    have hd_dk : dk st.ctx.gdata 3 i ∈ st.ctx.gdata.darts := dk_mem_darts st.ctx.gdata 3 i (hcv.nDarts3_eq ▸ hi)
    have hfi_eq : fi = st.ctx.gdata.faceOf (dk st.ctx.gdata 3 i) := hsp.2.1
    have hfi_lt : fi < ps.faces.length := by
      rw [hfi_eq, ← hpv.faces_eq]; exact faceOf_lt_of_mem st.ctx.gdata hd_dk
    have hd_in_f : dk st.ctx.gdata 3 i ∈ Kepler.Assembly.listPairs ps.faces[fi] := by
      have hdL := st.ctx.dk_mem_darts (List.mem_range.mpr (hcv.nDarts3_eq ▸ hi))
      have hnd : st.ctx.gdata.darts.Nodup := (graphData_darts_eq st.ctx.L) ▸ st.ctx.hL.1
      obtain ⟨fL, hfL, hdm⟩ : ∃ fL ∈ st.ctx.L, dk st.ctx.gdata 3 i ∈ Kepler.Assembly.listPairs fL := by
        unfold listOfDarts at hdL; rw [List.mem_flatten] at hdL
        obtain ⟨ps', hps', hm⟩ := hdL; obtain ⟨fL, hfL, rfl⟩ := List.mem_map.mp hps'; exact ⟨fL, hfL, hm⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hfL
      have hjeq : st.ctx.gdata.faceOf (dk st.ctx.gdata 3 i) = j := by
        refine faceOf_eq_of_nodup st.ctx.gdata hnd (by simpa [GraphData.pairLists, LpGeoCtx.gdata] using hj) ?_
        simp only [GraphData.pairLists, LpGeoCtx.gdata, List.getElem_map]; rwa [graphData_listPairs_eq]
      have hfij : fi = j := hfi_eq.trans hjeq
      subst hfij; convert hdm using 2; simp [hpv.faces_eq]
    have hflen3 : ps.faces[fi].length = 3 := by
      have hcard := (st.ctx.g_dk_mem_dartsK (k := 3) (List.mem_range.mpr (hcv.nDarts3_eq ▸ hi))).2
      rw [ctx_face_ncard_eq st.ctx (st.ctx.dk_mem_darts (List.mem_range.mpr (hcv.nDarts3_eq ▸ hi)))] at hcard
      have hfL_st : ps.faces[fi] ∈ st.ctx.L := by rw [hpv.faces_eq]; exact List.getElem_mem hfi_lt
      have hff := Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL_st hd_in_f
      rw [hff, listPairs_length] at hcard; exact hcard
    obtain ⟨fi0, hfi0, hL0_eq, htau_eq, hpt⟩ := untouchedFace_point_eq hpv hfi_lt hold
    have hsol_eq : st.ctx.P (.inl (.sol fi)) = st0.ctx.P (.inl (.sol fi0)) := by
      have hfi_k : fi ∈ faceKIdx st.ctx.gdata 3 :=
        (mem_faceKIdx_iff _ 3 fi).mpr ⟨by show fi < st.ctx.L.length; rw [hpv.faces_eq]; exact hfi_lt, by
          show (st.ctx.L.getD fi []).length = 3
          rw [hpv.faces_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi_lt, Option.getD_some]
          exact hflen3⟩
      have hfi0_k : fi0 ∈ faceKIdx st0.ctx.gdata 3 :=
        (mem_faceKIdx_iff _ 3 fi0).mpr ⟨hfi0, by
          show (st0.ctx.L.getD fi0 []).length = 3
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi0, Option.getD_some, hL0_eq]
          exact hflen3⟩
      have hs1 := mSatRX_uncondOrbit st.ctx (f := .inl .sol_sum3) (by decide) hfi_k
      have hs2 := mSatRX_uncondOrbit st.ctx (f := .inl .sol_sum3_neg) (by decide) hfi_k
      have hs10 := mSatRX_uncondOrbit st0.ctx (f := .inl .sol_sum3) (by decide) hfi0_k
      have hs20 := mSatRX_uncondOrbit st0.ctx (f := .inl .sol_sum3_neg) (by decide) hfi0_k
      simp only [mSatRX, modelOfReal, List.map_cons, List.map_map, Function.comp_def, lsumR] at hs1 hs2 hs10 hs20
      have hpk_eq : pk st.ctx.gdata fi = Kepler.Assembly.listPairs ps.faces[fi] := by
        unfold pk GraphData.pairLists
        have hlt : fi < st.ctx.gdata.faces.length := by show fi < st.ctx.L.length; rw [hpv.faces_eq]; exact hfi_lt
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
        simp only [Option.map_some, Option.getD_some, graphData_listPairs_eq]
        congr 1; exact (congrArg (fun L => L.getD fi []) hpv.faces_eq).trans (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi_lt, Option.getD_some]) |> fun h => by
          have h1 : st.ctx.L[fi]'(hpv.faces_eq.symm ▸ hfi_lt) = ps.faces[fi] := by
            have := congrArg (fun L => L.getD fi []) hpv.faces_eq
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi_lt, List.getElem?_eq_getElem (hpv.faces_eq.symm ▸ hfi_lt)] using this
          exact h1
      have hpk0_eq : pk st0.ctx.gdata fi0 = Kepler.Assembly.listPairs ps.faces[fi] := by
        unfold pk GraphData.pairLists
        have hlt : fi0 < st0.ctx.gdata.faces.length := hfi0
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
        simp only [Option.map_some, Option.getD_some, graphData_listPairs_eq]
        congr 1
      have hmap_pos : (pk st.ctx.gdata fi).map (fun x => (1 : ℝ) * st.ctx.P (.inl (.azim x))) =
          (pk st0.ctx.gdata fi0).map (fun x => (1 : ℝ) * st0.ctx.P (.inl (.azim x))) := by
        rw [hpk_eq, hpk0_eq]; exact List.map_congr_left (fun d hd => by rw [(hpt d hd).2.2.2.2.1])
      have hmap_neg : (pk st.ctx.gdata fi).map (fun x => (-1 : ℝ) * st.ctx.P (.inl (.azim x))) =
          (pk st0.ctx.gdata fi0).map (fun x => (-1 : ℝ) * st0.ctx.P (.inl (.azim x))) := by
        rw [hpk_eq, hpk0_eq]; exact List.map_congr_left (fun d hd => by rw [(hpt d hd).2.2.2.2.1])
      rw [hmap_pos] at hs1; rw [hmap_neg] at hs2
      have hneg : ∀ (l : List (Nat × Nat)),
          lsumR (l.map (fun x => (-1 : ℝ) * st0.ctx.P (.inl (.azim x)))) =
          - lsumR (l.map (fun x => (1 : ℝ) * st0.ctx.P (.inl (.azim x)))) := by
        intro l; induction l with
        | nil => simp [lsumR]
        | cons x xs ih => simp only [List.map_cons, lsumR, ih]; ring
      rw [hneg] at hs2 hs20
      linarith
    obtain ⟨_, _, hfi_d, hfi0_d, haz, haz2, haz3, hrh, hrh2, hrh3, _, hy1, hy2, hy3, hy4, hy5, hy6, _, _⟩ := hpt _ hd_in_f
    obtain ⟨i0, hi0, hdk0⟩ := exists_dk_idx (g := st0.ctx.gdata) (k := 3)
      (hL0_eq ▸ List.getElem_mem hfi0) hflen3 hd_in_f
    first
    | (have h0 := hM0 (.inl .ineq107) i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
       simp only [toFamX, mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
         List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
       try simp only [hdk0, hfi0_d] at h0
       try simp only [hfi_d]
       simpa only [hsol_eq, htau_eq, haz, haz2, haz3, hrh, hrh2, hrh3, hy1, hy2, hy3, hy4, hy5, hy6] using h0)
    | (have h0 := hM0 (.inl .ineq108) i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
       simp only [toFamX, mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
         List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
       try simp only [hdk0, hfi0_d] at h0
       try simp only [hfi_d]
       simpa only [hsol_eq, htau_eq, haz, haz2, haz3, hrh, hrh2, hrh3, hy1, hy2, hy3, hy4, hy5, hy6] using h0)
    | (have h0 := hM0 (.inl .ineq109) i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
       simp only [toFamX, mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
         List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
       try simp only [hdk0, hfi0_d] at h0
       try simp only [hfi_d]
       simpa only [hsol_eq, htau_eq, haz, haz2, haz3, hrh, hrh2, hrh3, hy1, hy2, hy3, hy4, hy5, hy6] using h0)
    | (have h0 := hM0 (.inl .ineq110) i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
       simp only [toFamX, mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
         List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
       try simp only [hdk0, hfi0_d] at h0
       try simp only [hfi_d]
       simpa only [hsol_eq, htau_eq, haz, haz2, haz3, hrh, hrh2, hrh3, hy1, hy2, hy3, hy4, hy5, hy6] using h0)
    | (have h0 := hM0 (.inl .ineq111) i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
       simp only [toFamX, mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
         List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
       try simp only [hdk0, hfi0_d] at h0
       try simp only [hfi_d]
       simpa only [hsol_eq, htau_eq, haz, haz2, haz3, hrh, hrh2, hrh3, hy1, hy2, hy3, hy4, hy5, hy6] using h0)
    | (have h0 := hM0 (.inl .ineq112) i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
       simp only [toFamX, mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
         List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
       try simp only [hdk0, hfi0_d] at h0
       try simp only [hfi_d]
       simpa only [hsol_eq, htau_eq, haz, haz2, haz3, hrh, hrh2, hrh3, hy1, hy2, hy3, hy4, hy5, hy6] using h0)
    | (have h0 := hM0 (.inl .ineq113) i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
       simp only [toFamX, mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
         List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
       try simp only [hdk0, hfi0_d] at h0
       try simp only [hfi_d]
       simpa only [hsol_eq, htau_eq, haz, haz2, haz3, hrh, hrh2, hrh3, hy1, hy2, hy3, hy4, hy5, hy6] using h0)
    | (have h0 := hM0 (.inl .ineq114) i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
       simp only [toFamX, mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
         List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
       try simp only [hdk0, hfi0_d] at h0
       try simp only [hfi_d]
       simpa only [hsol_eq, htau_eq, haz, haz2, haz3, hrh, hrh2, hrh3, hy1, hy2, hy3, hy4, hy5, hy6] using h0)
    | (have h0 := hM0 (.inl .ineq115) i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
       simp only [toFamX, mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
         List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
       try simp only [hdk0, hfi0_d] at h0
       try simp only [hfi_d]
       simpa only [hsol_eq, htau_eq, haz, haz2, haz3, hrh, hrh2, hrh3, hy1, hy2, hy3, hy4, hy5, hy6] using h0)
    | (have h0 := hM0 .ineq116 i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
       simp only [toFamX, mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
         List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
       try simp only [hdk0, hfi0_d] at h0
       try simp only [hfi_d]
       simpa only [hsol_eq, htau_eq, haz, haz2, haz3, hrh, hrh2, hrh3, hy1, hy2, hy3, hy4, hy5, hy6] using h0)
    | (have h0 := hM0 .ineq117 i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
       simp only [toFamX, mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
         List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
       try simp only [hdk0, hfi0_d] at h0
       try simp only [hfi_d]
       simpa only [hsol_eq, htau_eq, haz, haz2, haz3, hrh, hrh2, hrh3, hy1, hy2, hy3, hy4, hy5, hy6] using h0)
  -- 3 dart4-indexed std-only families (`tau4`, `ineq119`, `ineq120`)
  | tau4 | ineq119 | ineq120 =>
    have hi : i < gc.nDarts4 := blt_of_if_bool (by simpa only [m3FaceIdxOk, isStdOnlyM3Fam, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hok)
    have hold : ps.oldFlags.getD (gc.dk4Tree.getD 7 i ((0, 0), 0)).2 false = true := by
      dsimp only [m3FaceIdxOk, isStdOnlyM3Fam] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      rwa [if_pos (Nat.blt_eq.mpr hi)] at hok
    have hsp := hcv.dk4_spec i hi
    set fi := (gc.dk4Tree.getD 7 i ((0, 0), 0)).2
    have hd_dk : dk st.ctx.gdata 4 i ∈ st.ctx.gdata.darts := dk_mem_darts st.ctx.gdata 4 i (hcv.nDarts4_eq ▸ hi)
    have hfi_eq : fi = st.ctx.gdata.faceOf (dk st.ctx.gdata 4 i) := hsp.2.1
    have hfi_lt : fi < ps.faces.length := by
      rw [hfi_eq, ← hpv.faces_eq]; exact faceOf_lt_of_mem st.ctx.gdata hd_dk
    have hd_in_f : dk st.ctx.gdata 4 i ∈ Kepler.Assembly.listPairs ps.faces[fi] := by
      have hdL := st.ctx.dk_mem_darts (List.mem_range.mpr (hcv.nDarts4_eq ▸ hi))
      have hnd : st.ctx.gdata.darts.Nodup := (graphData_darts_eq st.ctx.L) ▸ st.ctx.hL.1
      obtain ⟨fL, hfL, hdm⟩ : ∃ fL ∈ st.ctx.L, dk st.ctx.gdata 4 i ∈ Kepler.Assembly.listPairs fL := by
        unfold listOfDarts at hdL; rw [List.mem_flatten] at hdL
        obtain ⟨ps', hps', hm⟩ := hdL; obtain ⟨fL, hfL, rfl⟩ := List.mem_map.mp hps'; exact ⟨fL, hfL, hm⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hfL
      have hjeq : st.ctx.gdata.faceOf (dk st.ctx.gdata 4 i) = j := by
        refine faceOf_eq_of_nodup st.ctx.gdata hnd (by simpa [GraphData.pairLists, LpGeoCtx.gdata] using hj) ?_
        simp only [GraphData.pairLists, LpGeoCtx.gdata, List.getElem_map]; rwa [graphData_listPairs_eq]
      have hfij : fi = j := hfi_eq.trans hjeq
      subst hfij; convert hdm using 2; simp [hpv.faces_eq]
    have hflen4 : ps.faces[fi].length = 4 := by
      have hcard := (st.ctx.g_dk_mem_dartsK (k := 4) (List.mem_range.mpr (hcv.nDarts4_eq ▸ hi))).2
      rw [ctx_face_ncard_eq st.ctx (st.ctx.dk_mem_darts (List.mem_range.mpr (hcv.nDarts4_eq ▸ hi)))] at hcard
      have hfL_st : ps.faces[fi] ∈ st.ctx.L := by rw [hpv.faces_eq]; exact List.getElem_mem hfi_lt
      have hff := Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL_st hd_in_f
      rw [hff, listPairs_length] at hcard; exact hcard
    obtain ⟨fi0, hfi0, hL0_eq, htau_eq, hpt⟩ := untouchedFace_point_eq hpv hfi_lt hold
    obtain ⟨_, _, hfi_d, hfi0_d, haz, _, _, _, _, _, _, hy1, hy2, hy3, _, hy5, hy6, hy8, hy9⟩ := hpt _ hd_in_f
    obtain ⟨i0, hi0, hdk0⟩ := exists_dk_idx (g := st0.ctx.gdata) (k := 4)
      (hL0_eq ▸ List.getElem_mem hfi0) hflen4 hd_in_f
    first
    | (have h0 := hM0 (.inl .tau4) i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
       simp only [toFamX, mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
         List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
       simp only [hdk0, hfi0_d] at h0; simp only [hfi_d]
       simpa only [htau_eq] using h0)
    | (have h0 := mSatRX_ineq119_uncond st0.ctx (st0.hE_std hpv.st0_std) hlpineq hmain hi0
       simp only [toFamX, mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
         List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
       rw [hdk0, hfi0_d] at h0; rw [hfi_d, htau_eq, haz]; exact h0)
    | (have h0 := mSatRX_ineq120_uncond st0.ctx (st0.hE_std hpv.st0_std) hlpineq hmain hi0
       simp only [toFamX, mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
         List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
       simp only [hdk0, hfi0_d] at h0; simp only [hfi_d]
       simpa only [htau_eq, haz, hy1, hy2, hy3, hy5, hy6, hy8, hy9] using h0)
  -- `tau5` (dart5-indexed)
  | tau5 =>
    have hi : i < gc.nDarts5 := blt_of_if_bool (by simpa only [m3FaceIdxOk, isStdOnlyM3Fam, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hok)
    have hold : ps.oldFlags.getD (gc.dk5Tree.getD 7 i ((0, 0), 0)).2 false = true := by
      dsimp only [m3FaceIdxOk, isStdOnlyM3Fam] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      rwa [if_pos (Nat.blt_eq.mpr hi)] at hok
    have hsp := hcv.dk5_spec i hi
    set fi := (gc.dk5Tree.getD 7 i ((0, 0), 0)).2
    have hd_dk : dk st.ctx.gdata 5 i ∈ st.ctx.gdata.darts := dk_mem_darts st.ctx.gdata 5 i (hcv.nDarts5_eq ▸ hi)
    have hfi_eq : fi = st.ctx.gdata.faceOf (dk st.ctx.gdata 5 i) := hsp.2.1
    have hfi_lt : fi < ps.faces.length := by
      rw [hfi_eq, ← hpv.faces_eq]; exact faceOf_lt_of_mem st.ctx.gdata hd_dk
    have hd_in_f : dk st.ctx.gdata 5 i ∈ Kepler.Assembly.listPairs ps.faces[fi] := by
      have hdL := st.ctx.dk_mem_darts (List.mem_range.mpr (hcv.nDarts5_eq ▸ hi))
      have hnd : st.ctx.gdata.darts.Nodup := (graphData_darts_eq st.ctx.L) ▸ st.ctx.hL.1
      obtain ⟨fL, hfL, hdm⟩ : ∃ fL ∈ st.ctx.L, dk st.ctx.gdata 5 i ∈ Kepler.Assembly.listPairs fL := by
        unfold listOfDarts at hdL; rw [List.mem_flatten] at hdL
        obtain ⟨ps', hps', hm⟩ := hdL; obtain ⟨fL, hfL, rfl⟩ := List.mem_map.mp hps'; exact ⟨fL, hfL, hm⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hfL
      have hjeq : st.ctx.gdata.faceOf (dk st.ctx.gdata 5 i) = j := by
        refine faceOf_eq_of_nodup st.ctx.gdata hnd (by simpa [GraphData.pairLists, LpGeoCtx.gdata] using hj) ?_
        simp only [GraphData.pairLists, LpGeoCtx.gdata, List.getElem_map]; rwa [graphData_listPairs_eq]
      have hfij : fi = j := hfi_eq.trans hjeq
      subst hfij; convert hdm using 2; simp [hpv.faces_eq]
    have hflen5 : ps.faces[fi].length = 5 := by
      have hcard := (st.ctx.g_dk_mem_dartsK (k := 5) (List.mem_range.mpr (hcv.nDarts5_eq ▸ hi))).2
      rw [ctx_face_ncard_eq st.ctx (st.ctx.dk_mem_darts (List.mem_range.mpr (hcv.nDarts5_eq ▸ hi)))] at hcard
      have hfL_st : ps.faces[fi] ∈ st.ctx.L := by rw [hpv.faces_eq]; exact List.getElem_mem hfi_lt
      have hff := Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL_st hd_in_f
      rw [hff, listPairs_length] at hcard; exact hcard
    obtain ⟨fi0, hfi0, hL0_eq, htau_eq, hpt⟩ := untouchedFace_point_eq hpv hfi_lt hold
    obtain ⟨_, _, hfi_d, hfi0_d, _⟩ := hpt _ hd_in_f
    obtain ⟨i0, hi0, hdk0⟩ := exists_dk_idx (g := st0.ctx.gdata) (k := 5)
      (hL0_eq ▸ List.getElem_mem hfi0) hflen5 hd_in_f
    have h0 := hM0 (.inl .tau5) i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
    simp only [toFamX, mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
      List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
    rw [hdk0, hfi0_d] at h0; rw [hfi_d]
    simpa only [htau_eq] using h0
  -- `tau6` (dart6-indexed)
  | tau6 =>
    have hi : i < gc.nDarts6 := blt_of_if_bool (by simpa only [m3FaceIdxOk, isStdOnlyM3Fam, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hok)
    have hold : ps.oldFlags.getD (gc.dk6Tree.getD 7 i ((0, 0), 0)).2 false = true := by
      dsimp only [m3FaceIdxOk, isStdOnlyM3Fam] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      rwa [if_pos (Nat.blt_eq.mpr hi)] at hok
    have hsp := hcv.dk6_spec i hi
    set fi := (gc.dk6Tree.getD 7 i ((0, 0), 0)).2
    have hd_dk : dk st.ctx.gdata 6 i ∈ st.ctx.gdata.darts := dk_mem_darts st.ctx.gdata 6 i (hcv.nDarts6_eq ▸ hi)
    have hfi_eq : fi = st.ctx.gdata.faceOf (dk st.ctx.gdata 6 i) := hsp.2.1
    have hfi_lt : fi < ps.faces.length := by
      rw [hfi_eq, ← hpv.faces_eq]; exact faceOf_lt_of_mem st.ctx.gdata hd_dk
    have hd_in_f : dk st.ctx.gdata 6 i ∈ Kepler.Assembly.listPairs ps.faces[fi] := by
      have hdL := st.ctx.dk_mem_darts (List.mem_range.mpr (hcv.nDarts6_eq ▸ hi))
      have hnd : st.ctx.gdata.darts.Nodup := (graphData_darts_eq st.ctx.L) ▸ st.ctx.hL.1
      obtain ⟨fL, hfL, hdm⟩ : ∃ fL ∈ st.ctx.L, dk st.ctx.gdata 6 i ∈ Kepler.Assembly.listPairs fL := by
        unfold listOfDarts at hdL; rw [List.mem_flatten] at hdL
        obtain ⟨ps', hps', hm⟩ := hdL; obtain ⟨fL, hfL, rfl⟩ := List.mem_map.mp hps'; exact ⟨fL, hfL, hm⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hfL
      have hjeq : st.ctx.gdata.faceOf (dk st.ctx.gdata 6 i) = j := by
        refine faceOf_eq_of_nodup st.ctx.gdata hnd (by simpa [GraphData.pairLists, LpGeoCtx.gdata] using hj) ?_
        simp only [GraphData.pairLists, LpGeoCtx.gdata, List.getElem_map]; rwa [graphData_listPairs_eq]
      have hfij : fi = j := hfi_eq.trans hjeq
      subst hfij; convert hdm using 2; simp [hpv.faces_eq]
    have hflen6 : ps.faces[fi].length = 6 := by
      have hcard := (st.ctx.g_dk_mem_dartsK (k := 6) (List.mem_range.mpr (hcv.nDarts6_eq ▸ hi))).2
      rw [ctx_face_ncard_eq st.ctx (st.ctx.dk_mem_darts (List.mem_range.mpr (hcv.nDarts6_eq ▸ hi)))] at hcard
      have hfL_st : ps.faces[fi] ∈ st.ctx.L := by rw [hpv.faces_eq]; exact List.getElem_mem hfi_lt
      have hff := Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL_st hd_in_f
      rw [hff, listPairs_length] at hcard; exact hcard
    obtain ⟨fi0, hfi0, hL0_eq, htau_eq, hpt⟩ := untouchedFace_point_eq hpv hfi_lt hold
    obtain ⟨_, _, hfi_d, hfi0_d, _⟩ := hpt _ hd_in_f
    obtain ⟨i0, hi0, hdk0⟩ := exists_dk_idx (g := st0.ctx.gdata) (k := 6)
      (hL0_eq ▸ List.getElem_mem hfi0) hflen6 hd_in_f
    have h0 := hM0 .tau6 i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
    simp only [toFamX, mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
      List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
    rw [hdk0, hfi0_d] at h0; rw [hfi_d]
    simpa only [htau_eq] using h0


/-- **Master General-`E` M3 Row Soundness (ALL 100 `M3Fam` families)**:
Combines `mSatRX_of_m3Fam_geo` with `m3Row_align_*` from `M25CheckSoundM3A/B`! -/
theorem m3Row_sound_geo (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {st0 : LpGeoState} {ps : PathState} {st : LpGeoState} (hpv : PathStateValid st0 ps st)
    {gc : GraphCache} (hcv : CacheValid st.ctx.gdata gc)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7) (hpos : NonnegX st.ctx.P)
    (f : M3Fam) (i : Nat)
    (hok : m3FaceIdxOk gc ps f i = true)
    (terms : List SNTerm) (rhsNeg : Bool) (rhsMag : Nat)
    (hrow : m3Row gc p f i = some (terms, rhsNeg, rhsMag)) :
    (∀ t ∈ terms, t.1 < 32768) ∧ rowEvalSN (valOf st.ctx.P) terms ≤ snVal rhsNeg rhsMag := by
  have hreal := mSatRX_of_m3Fam_geo hlpineq hmain hpv hcv f hok (by rw [hrow]; rfl)
  cases f with
  | RHA => exact m3Row_align_RHA st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | RHB => exact m3Row_align_RHB st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | azim2_hi => exact m3Row_align_azim2_hi st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | azim2_lo => exact m3Row_align_azim2_lo st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | azim2c => exact m3Row_align_azim2c st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | azim2c_neg => exact m3Row_align_azim2c_neg st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | azim3_hi => exact m3Row_align_azim3_hi st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | azim3_lo => exact m3Row_align_azim3_lo st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | azim3c => exact m3Row_align_azim3c st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | azim3c_neg => exact m3Row_align_azim3c_neg st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | azim_hi => exact m3Row_align_azim_hi st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | azim_lo => exact m3Row_align_azim_lo st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | azim_sum => exact m3Row_align_azim_sum st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | azim_sum_neg => exact m3Row_align_azim_sum_neg st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | edge_sym => exact m3Row_align_edge_sym st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | edge_sym_neg => exact m3Row_align_edge_sym_neg st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | ineq106 => exact m3Row_align_ineq106 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | ineq107 => exact m3Row_align_ineq107 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | ineq108 => exact m3Row_align_ineq108 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | ineq109 => exact m3Row_align_ineq109 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | ineq110 => exact m3Row_align_ineq110 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | ineq111 => exact m3Row_align_ineq111 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | ineq112 => exact m3Row_align_ineq112 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | ineq113 => exact m3Row_align_ineq113 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | ineq114 => exact m3Row_align_ineq114 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | ineq115 => exact m3Row_align_ineq115 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | ineq116 => exact m3Row_align_ineq116 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | ineq117 => exact m3Row_align_ineq117 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | ineq119 => exact m3Row_align_ineq119 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | ineq120 => exact m3Row_align_ineq120 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | ln_def => exact m3Row_align_ln_def st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | ln_def_neg => exact m3Row_align_ln_def_neg st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | ln_hi => exact m3Row_align_ln_hi st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | ln_lo => exact m3Row_align_ln_lo st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | rhazim2c => exact m3Row_align_rhazim2c st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | rhazim3c => exact m3Row_align_rhazim3c st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | rhazim_hi => exact m3Row_align_rhazim_hi st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | rhazim_lo => exact m3Row_align_rhazim_lo st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | rhazim_sum => exact m3Row_align_rhazim_sum st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | rhazim_sum_neg => exact m3Row_align_rhazim_sum_neg st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | rho_def => exact m3Row_align_rho_def st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | rho_def_neg => exact m3Row_align_rho_def_neg st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | rho_hi => exact m3Row_align_rho_hi st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | rho_lo => exact m3Row_align_rho_lo st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | sol_hi => exact m3Row_align_sol_hi st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | sol_lo => exact m3Row_align_sol_lo st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | sol_sum3 => exact m3Row_align_sol_sum3 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | sol_sum3_neg => exact m3Row_align_sol_sum3_neg st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | sol_sum4 => exact m3Row_align_sol_sum4 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | sol_sum4_neg => exact m3Row_align_sol_sum4_neg st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | sol_sum5 => exact m3Row_align_sol_sum5 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | sol_sum5_neg => exact m3Row_align_sol_sum5_neg st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | sol_sum6 => exact m3Row_align_sol_sum6 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | sol_sum6_neg => exact m3Row_align_sol_sum6_neg st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | tau4 => exact m3Row_align_tau4 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | tau5 => exact m3Row_align_tau5 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | tau6 => exact m3Row_align_tau6 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | tau_hi => exact m3Row_align_tau_hi st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | tau_lo => exact m3Row_align_tau_lo st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | tau_sum3 => exact m3Row_align_tau_sum3 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | tau_sum3_neg => exact m3Row_align_tau_sum3_neg st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | tau_sum4 => exact m3Row_align_tau_sum4 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | tau_sum4_neg => exact m3Row_align_tau_sum4_neg st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | tau_sum5 => exact m3Row_align_tau_sum5 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | tau_sum5_neg => exact m3Row_align_tau_sum5_neg st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | tau_sum6 => exact m3Row_align_tau_sum6 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | tau_sum6_neg => exact m3Row_align_tau_sum6_neg st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y1_def => exact m3Row_align_y1_def st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y1_def_neg => exact m3Row_align_y1_def_neg st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y1_hi => exact m3Row_align_y1_hi st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y1_lo => exact m3Row_align_y1_lo st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y2_def => exact m3Row_align_y2_def st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y2_def_neg => exact m3Row_align_y2_def_neg st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y2_hi => exact m3Row_align_y2_hi st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y2_lo => exact m3Row_align_y2_lo st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y3_def => exact m3Row_align_y3_def st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y3_def_neg => exact m3Row_align_y3_def_neg st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y3_hi => exact m3Row_align_y3_hi st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y3_lo => exact m3Row_align_y3_lo st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y4_def => exact m3Row_align_y4_def st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y4_def_neg => exact m3Row_align_y4_def_neg st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y4_hi => exact m3Row_align_y4_hi st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y4_lo => exact m3Row_align_y4_lo st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y5_def => exact m3Row_align_y5_def st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y5_def_neg => exact m3Row_align_y5_def_neg st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y5_hi => exact m3Row_align_y5_hi st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y5_lo => exact m3Row_align_y5_lo st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y6_def => exact m3Row_align_y6_def st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y6_def_neg => exact m3Row_align_y6_def_neg st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y6_hi => exact m3Row_align_y6_hi st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y6_lo => exact m3Row_align_y6_lo st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y8_def_neg => exact m3Row_align_y8_def_neg st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y8_hi => exact m3Row_align_y8_hi st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y9_def_neg => exact m3Row_align_y9_def_neg st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | y9_hi => exact m3Row_align_y9_hi st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | ye_hi => exact m3Row_align_ye_hi st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | ye_lo => exact m3Row_align_ye_lo st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | yn_hi => exact m3Row_align_yn_hi st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | yn_lo => exact m3Row_align_yn_lo st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow
  | yy10 => exact m3Row_align_yy10 st.ctx.gdata gc hcv p hp st.ctx.P hpos i hreal terms rhsNeg rhsMag hrow

end Kepler.Text.LP.M25.Fleet.Sound

