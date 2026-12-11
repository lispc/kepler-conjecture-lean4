/-
End-to-end zero-sorry, pure Standard Three soundness for `ProdCert` v2
(`Kepler.Graphs.ProdCert.V2.Checker`).

Proves:
1. `ArchTree.getAt_mem_toListAux`: O(log N) archive tree membership via O(N) `toListAux`
2. `minimalVertexFast2_mem` & `validNode_of_rootPathV2`: `M2_simple` soundness
3. `strongB2_sound` (`b2RowInfoV2_sound`): `n=15` forced 3-gons + `deg + maxDegInc ≤ 4` + `vNoNewExc`
4. `b2SingleFast_sound`, `b2PairFast_sound`, `b2FarkasCheckV2_sound_plane0`, `b2FarkasCheckForPolyV2_sound_plane0`
5. `enhPre_sound` (`projDegExceedsV2_sound_plane0`): `newE` cap + `tame12o` + `nNf=1 ∧ deg<3`
6. `expandSplitFastV2_subset_next_plane0`, `expandSplitFastV2_complete_plane0`, `Safe_of_expandSplitFastV2`
7. `checkProdIsoDagChunkV2_sound`, `checkPackedIsoDagV2_sound`, `cached_safe_of_packed_isodag_v2`,
   `same_p_tame_of_packed_isodag_v2`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/
import Kepler.Graphs.ProdCert.V2.Checker
import Kepler.Graphs.ProdCert.Sound

namespace Kepler.Graphs.ProdCert.V2
open Kepler.Graphs
open Kepler.Graphs.KernCert
open Kepler.Graphs.KernCertFast
open Kepler.Graphs.IsoDag
open Kepler.Graphs.ProdCert
open Classical

/-! ### 1. `ArchTree` Membership Soundness -/

theorem ArchTree.mem_toListAux_of_mem_acc (t : ArchTree) (acc : List (List (List Nat)))
    {a : List (List Nat)} (h : a ∈ acc) : a ∈ t.toListAux acc := by
  induction t generalizing acc with
  | empty => exact h
  | leaf g => exact List.mem_cons_of_mem g h
  | node l r ihl ihr => exact ihl _ (ihr _ h)

theorem ArchTree.getAt_mem_toListAux :
    ∀ (d : Nat) (t : ArchTree) (idx : Nat) (acc : List (List (List Nat))) {a : List (List Nat)},
      ArchTree.getAt d t idx = some a → a ∈ t.toListAux acc
  | 0, .leaf g, _, acc, a, h => by
    simp only [ArchTree.getAt, Option.some.injEq] at h
    subst h; exact List.mem_cons_self
  | d + 1, .node l r, idx, acc, a, h => by
    unfold ArchTree.getAt at h
    dsimp only at h
    split at h
    · exact ArchTree.getAt_mem_toListAux d l idx _ h
    · exact ArchTree.mem_toListAux_of_mem_acc l _
        (ArchTree.getAt_mem_toListAux d r (idx - Nat.pow 2 d) acc h)

/-! ### 2. `M2_simple` (`minimalVertexFast2`) & `checkRootPathV2` Soundness -/

theorem minimalVertexAux2_mem (hs : List Nat) (fla : List (List Face))
    (vs : List Vertex) (best : Vertex) (bestH bestD : Nat) :
    minimalVertexAux2 hs fla vs best bestH bestD ∈ best :: vs := by
  induction vs generalizing best bestH bestD with
  | nil => exact List.mem_cons_self
  | cons v rest ih =>
    unfold minimalVertexAux2
    dsimp only
    split
    · exact List.mem_cons_of_mem best (ih v _ _)
    · rcases List.mem_cons.mp (ih best bestH bestD) with hm | hm
      · rw [hm]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem best (List.mem_cons_of_mem v hm)

theorem minimalVertexFast2_mem (g : Graph) {f : Face} (hne : f.vertices ≠ []) :
    minimalVertexFast2 g f ∈ f.vertices := by
  cases hvs : f.vertices with
  | nil => exact absurd hvs hne
  | cons v vs =>
    unfold minimalVertexFast2
    rw [hvs]
    exact minimalVertexAux2_mem g.heights g.faceListAt vs v _ _

theorem stepOneEdgeV2_mem_next_plane0 {p polySize candIdx : Nat} {g g' : Graph}
    (pl : inv g) (h : stepOneEdgeV2 p g polySize candIdx = some g') :
    g' ∈ next_plane0 p g := by
  unfold stepOneEdgeV2 at h
  cases hbad : (Nat.blt polySize 3 || Nat.blt (maxGon p) polySize) with
  | true => rw [hbad] at h; simp at h
  | false =>
    rw [hbad] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hge3_b, hle_b⟩ := Bool.or_eq_false_iff.mp hbad
    have hi3 : 3 ≤ polySize := by
      by_contra hc; have := Nat.blt_eq.mpr (show polySize < 3 by omega); rw [hge3_b] at this; cases this
    have hi_ub : polySize < 4 + p := by
      by_contra hc
      have := Nat.blt_eq.mpr (show maxGon p < polySize by unfold maxGon; omega)
      rw [hle_b] at this; cases this
    rw [findMinimalNonFinal_eq] at h
    cases hnf : (nonFinals g).isEmpty with
    | true => rw [hnf] at h; simp at h
    | false =>
      rw [hnf] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      set f := minimalFace (nonFinals g)
      have hnf_ne : nonFinals g ≠ [] := fun e => by rw [e] at hnf; simp at hnf
      have hf_nf : f ∈ nonFinals g := minimal_in_set _ hnf_ne
      have hf : f ∈ g.faces := (List.mem_filter.mp hf_nf).1
      have hfin : f.isFinal = false := by
        have h2 := (List.mem_filter.mp hf_nf).2
        cases hff : f.isFinal; rfl; simp [Face.final, hff] at h2
      have hf_ne : f.vertices ≠ [] := mgp_vertices_nonempty (inv_mgp pl) hf
      set v := minimalVertexFast2 g f
      have hv : v ∈ f.vertices := minimalVertexFast2_mem g hf_ne
      cases hget : listGetOpt (enumFast56 polySize f.vertices.length) candIdx with
      | none => rw [hget] at h; simp at h
      | some pr =>
        obtain ⟨is, add⟩ := pr
        rw [hget] at h; dsimp only at h
        cases hdup : containsDupEdgeFast f.vertices.length (buildBvs f v) (buildNbrs g (buildBvs f v)) is with
        | true => rw [hdup] at h; simp at h
        | false =>
          rw [hdup] at h; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          have hmem_ef : (is, add) ∈ enumFast56 polySize f.vertices.length :=
            List.mem_of_getElem? (listGetOpt_eq_getElem? _ _ ▸ hget)
          rw [enumFast56_eq, List.mem_map] at hmem_ef
          obtain ⟨is', his', heqp⟩ := hmem_ef
          obtain ⟨rfl, _⟩ := Prod.mk.inj heqp
          have hd := minGraphProps3 (inv_mgp pl) hf
          have hf2 := minGraphProps2 (inv_mgp pl) hf
          have hlen_is : is'.length = polySize := enumerator_length2 his' (by omega)
          have hincr : incrIndexList is' is'.length f.vertices.length := by
            have h0 := enumerator_correctness (by omega) (by omega) his'; rwa [← hlen_is] at h0
          have hbounds := (incrIndexList_props hincr).2.2.1
          have hdup_f : containsDuplicateEdge g f v is' = false :=
            containsDuplicateEdge_eq_false_of_fast hd hv hbounds hdup
          have hndup' : containsDuplicateEdge g f v is' ≠ true := by rw [hdup_f]; decide
          rw [subdivFaceFast_eq (inv_mgp pl) hf hfin hv (by omega) his' hndup']
          have hgen : subdivFace g f (indexToVertexList f v is') ∈ generatePolygon polySize v f g := by
            unfold generatePolygon
            simp only [List.mem_map, List.mem_filter]
            exact ⟨indexToVertexList f v is', ⟨is', ⟨his', by simp [hdup_f]⟩, rfl⟩, rfl⟩
          exact in_next_plane0I hgen hf_nf hv hi3 hi_ub

theorem followRootPathV2_rtrancl {p : Nat} {g g' : Graph} {path : List (Nat × Nat)}
    (pl : inv g) (h : followRootPathV2 p g path = some g') :
    RTranCl (next_plane0 p) g g' := by
  induction path generalizing g with
  | nil =>
    simp only [followRootPathV2, Option.some.injEq] at h
    subst h; exact RTranCl.refl
  | cons st rest ih =>
    obtain ⟨polySize, candIdx⟩ := st
    simp only [followRootPathV2] at h
    cases hstep : stepOneEdgeV2 p g polySize candIdx with
    | none => rw [hstep] at h; simp at h
    | some g1 =>
      rw [hstep] at h
      have hnp0 := stepOneEdgeV2_mem_next_plane0 pl hstep
      exact RTranCl.succs hnp0 (ih (inv_inv_next_plane0 g g1 hnp0 pl) h)

theorem checkRootPathV2_rtrancl {p : Nat} {path : List (Nat × Nat)} {target : Graph}
    (h : checkRootPathV2 p path target = true) :
    RTranCl (next_plane0 p) (Seed p) target := by
  unfold checkRootPathV2 at h
  cases hfol : followRootPathV2 p (Seed p) path with
  | none => rw [hfol] at h; simp at h
  | some g =>
    rw [hfol] at h
    have heq := graphEqFast_eq h
    subst heq
    exact followRootPathV2_rtrancl inv_Seed hfol

theorem validNode_of_rootPathV2 {p : Nat} {path : List (Nat × Nat)} {target : Graph}
    (h : checkRootPathV2 p path target = true) :
    ValidNode p target := by
  have hr := checkRootPathV2_rtrancl h
  exact ⟨rtrancl_inv inv_Seed hr, rtrancl_maxFinalLen inv_Seed hr (maxFinalLen_Seed p)⟩

/-! ### 3. Elementary Helpers on `natMax`, `natMin`, `faceStatsV2`, and `splitFace` -/

theorem natMax_eq_max (a b : Nat) : natMax a b = max a b := by
  unfold natMax
  by_cases h : a ≤ b
  · rw [if_pos (Nat.ble_eq.mpr h)]; omega
  · have hf : Nat.ble a b = false := by
      cases hb : Nat.ble a b; rfl; exact absurd (Nat.ble_eq.mp hb) h
    rw [if_neg (by simp [hf])]; omega

theorem natMin_eq_min (a b : Nat) : natMin a b = min a b := by
  unfold natMin
  by_cases h : a ≤ b
  · rw [if_pos (Nat.ble_eq.mpr h)]; omega
  · have hf : Nat.ble a b = false := by
      cases hb : Nat.ble a b; rfl; exact absurd (Nat.ble_eq.mp hb) h
    rw [if_neg (by simp [hf])]; omega

def maxNfLenSpec : List Face → Nat
  | [] => 0
  | f :: rest => if f.isFinal then maxNfLenSpec rest else max f.vertices.length (maxNfLenSpec rest)

def nNf3Spec (fs : List Face) : Nat :=
  (fs.filter (fun f => !f.isFinal && f.vertices.length == 3)).length

def maxDegIncSpec (fs : List Face) : Nat :=
  ((fs.filter (fun f => !f.isFinal)).map (fun f => f.vertices.length - 3)).sum

theorem maxNfLenSpec_le_iff (fs : List Face) (k : Nat) :
    maxNfLenSpec fs ≤ k ↔ ∀ f ∈ fs, f.isFinal = false → f.vertices.length ≤ k := by
  induction fs with
  | nil => simp [maxNfLenSpec]
  | cons f rest ih =>
    unfold maxNfLenSpec
    cases hfin : f.isFinal with
    | true =>
      simp only [↓reduceIte, ih]
      constructor
      · intro h x hx hxf
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [hfin] at hxf; cases hxf
        · exact h x hx hxf
      · intro h x hx hxf; exact h x (List.mem_cons_of_mem _ hx) hxf
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.max_le, ih]
      constructor
      · intro ⟨h1, h2⟩ x hx hxf
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h1
        · exact h2 x hx hxf
      · intro h
        exact ⟨h f List.mem_cons_self hfin, fun x hx hxf => h x (List.mem_cons_of_mem _ hx) hxf⟩

theorem faceStatsV2Aux_spec (fs : List Face) (deg0 : Nat) (fin0 : Bool)
    (t0 q0 e0 m0 nf3_0 inc0 : Nat) :
    let s := faceStatsV2Aux fs deg0 fin0 t0 q0 e0 m0 nf3_0 inc0
    s.deg = deg0 + fs.length ∧
    s.finV = (fin0 && fs.all Face.final) ∧
    s.t = t0 + (fs.filter (fun f => f.final && (f.vertices.length == 3))).length ∧
    s.q = q0 + (fs.filter (fun f => f.final && (f.vertices.length == 4))).length ∧
    s.e = e0 + (fs.filter (fun f => f.final && decide (5 ≤ f.vertices.length))).length ∧
    s.maxNfLen = max m0 (maxNfLenSpec fs) ∧
    s.nNf3 = nf3_0 + nNf3Spec fs ∧
    s.maxDegInc = inc0 + maxDegIncSpec fs := by
  have hfn : ∀ x : Face, x.final = x.isFinal := fun _ => rfl
  induction fs generalizing deg0 fin0 t0 q0 e0 m0 nf3_0 inc0 with
  | nil => simp [faceStatsV2Aux, maxNfLenSpec, nNf3Spec, maxDegIncSpec]
  | cons f rest ih =>
    unfold faceStatsV2Aux
    dsimp only
    cases hfin : f.isFinal with
    | true =>
      have hff : f.final = true := hfin
      simp only [↓reduceIte, hff, Bool.true_and, List.all_cons, List.length_cons,
        maxNfLenSpec, nNf3Spec, maxDegIncSpec, List.filter_cons, hfin, Bool.not_true, Bool.false_and,
        Bool.false_eq_true]
      by_cases h3 : f.vertices.length = 3
      · have hb3 : Nat.beq f.vertices.length 3 = true := Nat.beq_eq.mpr h3
        have hbe3 : (f.vertices.length == 3) = true := beq_iff_eq.mpr h3
        have hbe4 : (f.vertices.length == 4) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hge5 : decide (5 ≤ f.vertices.length) = false := decide_eq_false (by omega)
        rw [if_pos hb3]
        have hih := ih (deg0 + 1) fin0 (t0 + 1) q0 e0 m0 nf3_0 inc0
        simp only [hbe3, hbe4, hge5, ↓reduceIte, Bool.false_eq_true, List.length_cons] at hih ⊢
        refine ⟨by omega, hih.2.1, by omega, by omega, by omega, hih.2.2.2.2.2.1, hih.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2⟩
      · have hb3 : Nat.beq f.vertices.length 3 = false := (natBeq_false_iff _ _).mpr h3
        have hbe3 : (f.vertices.length == 3) = false := beq_eq_false_iff_ne.mpr h3
        rw [if_neg (by simp [hb3])]
        by_cases h4 : f.vertices.length = 4
        · have hb4 : Nat.beq f.vertices.length 4 = true := Nat.beq_eq.mpr h4
          have hbe4 : (f.vertices.length == 4) = true := beq_iff_eq.mpr h4
          have hge5 : decide (5 ≤ f.vertices.length) = false := decide_eq_false (by omega)
          rw [if_pos hb4]
          have hih := ih (deg0 + 1) fin0 t0 (q0 + 1) e0 m0 nf3_0 inc0
          simp only [hbe3, hbe4, hge5, ↓reduceIte, Bool.false_eq_true, List.length_cons] at hih ⊢
          refine ⟨by omega, hih.2.1, by omega, by omega, by omega, hih.2.2.2.2.2.1, hih.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2⟩
        · have hb4 : Nat.beq f.vertices.length 4 = false := (natBeq_false_iff _ _).mpr h4
          have hbe4 : (f.vertices.length == 4) = false := beq_eq_false_iff_ne.mpr h4
          rw [if_neg (by simp [hb4])]
          by_cases h5 : 5 ≤ f.vertices.length
          · have hb5 : Nat.ble 5 f.vertices.length = true := Nat.ble_eq.mpr h5
            have hge5 : decide (5 ≤ f.vertices.length) = true := decide_eq_true h5
            rw [if_pos hb5]
            have hih := ih (deg0 + 1) fin0 t0 q0 (e0 + 1) m0 nf3_0 inc0
            simp only [hbe3, hbe4, hge5, ↓reduceIte, Bool.false_eq_true, List.length_cons] at hih ⊢
            refine ⟨by omega, hih.2.1, by omega, by omega, by omega, hih.2.2.2.2.2.1, hih.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2⟩
          · have hb5 : Nat.ble 5 f.vertices.length = false := by
              cases hb : Nat.ble 5 f.vertices.length; rfl; exact absurd (Nat.ble_eq.mp hb) h5
            have hge5 : decide (5 ≤ f.vertices.length) = false := decide_eq_false h5
            rw [if_neg (by simp [hb5])]
            have hih := ih (deg0 + 1) fin0 t0 q0 e0 m0 nf3_0 inc0
            simp only [hbe3, hbe4, hge5, ↓reduceIte, Bool.false_eq_true] at hih ⊢
            refine ⟨by omega, hih.2.1, by omega, by omega, by omega, hih.2.2.2.2.2.1, hih.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2⟩
    | false =>
      have hff : f.final = false := hfin
      simp only [Bool.false_eq_true, ↓reduceIte, hff, hfin, Bool.false_and, Bool.and_false,
        List.all_cons, List.length_cons, maxNfLenSpec, nNf3Spec, maxDegIncSpec, List.filter_cons,
        Bool.not_false, Bool.true_and, List.map_cons, List.sum_cons, natMax_eq_max]
      have hih := ih (deg0 + 1) false t0 q0 e0 (max m0 f.vertices.length)
        (if Nat.beq f.vertices.length 3 then nf3_0 + 1 else nf3_0) (inc0 + (f.vertices.length - 3))
      have hmax_assoc : max (max m0 f.vertices.length) (maxNfLenSpec rest) =
          max m0 (max f.vertices.length (maxNfLenSpec rest)) := by omega
      by_cases h3 : f.vertices.length = 3
      · have hb3 : Nat.beq f.vertices.length 3 = true := Nat.beq_eq.mpr h3
        have hbe3 : (f.vertices.length == 3) = true := beq_iff_eq.mpr h3
        simp only [hb3, hbe3, ↓reduceIte, List.length_cons, nNf3Spec, maxDegIncSpec] at hih ⊢
        refine ⟨by omega, by simpa using hih.2.1, by omega, by omega, by omega,
          hih.2.2.2.2.2.1.trans hmax_assoc, by omega, by omega⟩
      · have hb3 : Nat.beq f.vertices.length 3 = false := (natBeq_false_iff _ _).mpr h3
        have hbe3 : (f.vertices.length == 3) = false := beq_eq_false_iff_ne.mpr h3
        simp only [hb3, hbe3, Bool.false_eq_true, ↓reduceIte, nNf3Spec, maxDegIncSpec] at hih ⊢
        refine ⟨by omega, by simpa using hih.2.1, by omega, by omega, by omega,
          hih.2.2.2.2.2.1.trans hmax_assoc, by omega, by omega⟩

theorem faceStatsV2_graph (g : Graph) (v : Vertex) :
    let s := faceStatsV2 (faceListGet g.faceListAt v)
    s.deg = degree g v ∧
    s.finV = finalVertex g v ∧
    s.t = tri g v ∧
    s.q = quad g v ∧
    s.e = except g v ∧
    s.maxNfLen = maxNfLenSpec (g.facesAt v) ∧
    s.nNf3 = nNf3Spec (g.facesAt v) ∧
    s.maxDegInc = maxDegIncSpec (g.facesAt v) := by
  unfold faceStatsV2
  rw [faceListGet_eq_getD]
  have h := faceStatsV2Aux_spec (g.facesAt v) 0 true 0 0 0 0 0 0
  simpa [degree, finalVertex, tri, quad, except, Graph.facesAt] using h

/-! ### 4. `strongB2` Structural Invariants (`n=15` Forced 3-Gons, `maxDegInc`, `vNoNewExc`) -/

private theorem between_lengths_sum {vs : List Vertex} {u w : Vertex}
    (hp : pre_between vs u w) :
    (between vs u w).length + (between vs w u).length + 2 = vs.length := by
  rcases pre_between_before hp with hb | hb
  · have hvs := between_vs hb hp
    have hb2 := between_simp2 hb hp
    have hlen := congrArg List.length hvs
    simp only [List.length_append, List.length_cons] at hlen
    have hlen2 := congrArg List.length hb2
    simp only [List.length_append] at hlen2
    omega
  · have hp' := pre_between_symI hp
    have hvs := between_vs hb hp'
    have hb2 := between_simp2 hb hp'
    have hlen := congrArg List.length hvs
    simp only [List.length_append, List.length_cons] at hlen
    have hlen2 := congrArg List.length hb2
    simp only [List.length_append] at hlen2
    omega

private theorem splitFace_facesAt_cases {g : Graph} {u w : Vertex} {f : Face} {ws : List Vertex}
    (mgp : minGraphProps g) (hpre : pre_splitFace g u w f ws) (x : Vertex) (hx : x ∈ g.vertices) :
    let sf := splitFace g u w f ws
    let f₁ := sf.1
    let f₂ := sf.2.1
    let g' := sf.2.2
    g'.facesAt x =
      if x = u then replace f [f₂, f₁] (g.facesAt x)
      else if x = w then replace f [f₁, f₂] (g.facesAt x)
      else if x ∈ between f.vertices u w then replace f [f₁] (g.facesAt x)
      else if x ∈ between f.vertices w u then replace f [f₂] (g.facesAt x)
      else g.facesAt x := by
  obtain ⟨hf_mem, -, -, -, -, -, hu_f, hw_f, hne, -⟩ := hpre
  have hnd : f.vertices.Nodup := minGraphProps3 mgp hf_mem
  have hlen_g : g.faceListAt.length = g.countVertices := minGraphProps4 mgp
  have hx_lt : x < g.faceListAt.length := hlen_g.symm ▸ List.mem_range.mp hx
  set vs₁ := between f.vertices u w
  set vs₂ := between f.vertices w u
  set f₁ := (split_face f u w ws).1
  set f₂ := (split_face f u w ws).2
  set Fs0 := replacefacesAt [w] f [f₁, f₂] (replacefacesAt [u] f [f₂, f₁]
               (replacefacesAt vs₂ f [f₂] (replacefacesAt vs₁ f [f₁] g.faceListAt)))
  have hFs0_len : Fs0.length = g.faceListAt.length := by simp only [Fs0, replacefacesAt, length_mapAt]
  have hx_lt0 : x < Fs0.length := hFs0_len.symm ▸ hx_lt
  have hfacesAt_eq : (splitFace g u w f ws).2.2.facesAt x = Fs0[x]'hx_lt0 := by
    show (Fs0 ++ List.replicate ws.length [f₁, f₂]).getD x [] = Fs0[x]'hx_lt0
    rw [← List.getElem_eq_getD (h := Nat.lt_of_lt_of_le hx_lt0 (by simp)),
        List.getElem_append_left hx_lt0]
  have hpre1 : pre_between f.vertices u w := ⟨hnd, hu_f, hw_f, hne⟩
  have hg_at : g.facesAt x = g.faceListAt[x]'hx_lt := by
    unfold Graph.facesAt; rw [← List.getElem_eq_getD (h := hx_lt)]
  dsimp only
  rw [hfacesAt_eq, hg_at]
  have hget_r : Fs0[x]'hx_lt0 =
      (mapAt [w] (replace f [f₁, f₂])
        (mapAt [u] (replace f [f₂, f₁])
          (mapAt vs₂ (replace f [f₂])
            (mapAt vs₁ (replace f [f₁]) g.faceListAt))))[x]'(by simp [length_mapAt, hx_lt]) := rfl
  rw [hget_r]
  rw [mapAt_getElem [w] _ _ (List.nodup_singleton w) x (by simp [length_mapAt, hx_lt])]
  rw [mapAt_getElem [u] _ _ (List.nodup_singleton u) x (by simp [length_mapAt, hx_lt])]
  rw [mapAt_getElem vs₂ _ _ (between_distinct hnd) x (by simp [length_mapAt, hx_lt])]
  rw [mapAt_getElem vs₁ _ _ (between_distinct hnd) x hx_lt]
  have hr1_1 : u ∉ vs₁ := between_not_r1 hnd
  have hr2_1 : w ∉ vs₁ := between_not_r2 hnd
  have hr1_2 : u ∉ vs₂ := between_not_r2 hnd
  have hr2_2 : w ∉ vs₂ := between_not_r1 hnd
  have hdisj : ∀ z, z ∈ vs₁ → z ∉ vs₂ := fun z hz1 hz2 => between_inter_empty hpre1 hz1 hz2
  by_cases hxu : x = u
  · subst hxu; simp [hne, hr1_1, hr1_2, splitFace, f₁, f₂]
  · by_cases hxw : x = w
    · subst hxw; simp [hxu, hr2_1, hr2_2, splitFace, f₁, f₂]
    · by_cases h1 : x ∈ vs₁
      · simp [hxu, hxw, h1, hdisj x h1, splitFace, f₁]
      · by_cases h2 : x ∈ vs₂
        · simp [hxu, hxw, h1, h2, splitFace, f₂]
        · simp [hxu, hxw, h1, h2]

private theorem makeFaceFinal_facesAt_eq (f : Face) (g : Graph) (x : Vertex) (hx : x < g.faceListAt.length) :
    (makeFaceFinal f g).facesAt x = replace f [setFinal f] (g.facesAt x) := by
  unfold Graph.facesAt makeFaceFinal makeFaceFinalFaceList
  have hlen : x < (g.faceListAt.map (replace f [setFinal f])).length := by simpa using hx
  rw [← List.getElem_eq_getD (h := hlen), List.getElem_map, ← List.getElem_eq_getD (h := hx)]

private theorem replace_mem_iff {α : Type _} [BEq α] [LawfulBEq α] (f : α) (ys xs : List α)
    (hnd : xs.Nodup) :
    ∀ z, z ∈ replace f ys xs → z ∈ ys ∨ (z ∈ xs ∧ z ≠ f) := by
  induction xs with
  | nil => simp [replace]
  | cons a as ih =>
    intro z hz
    have hnd' := List.nodup_cons.mp hnd
    unfold replace at hz
    by_cases haf : a = f
    · subst haf
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_append] at hz
      rcases hz with hz | hz
      · exact Or.inl hz
      · exact Or.inr ⟨List.mem_cons_of_mem _ hz, fun e => hnd'.1 (e ▸ hz)⟩
    · simp only [beq_eq_false_iff_ne.mpr haf, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Or.inr ⟨List.mem_cons_self, haf⟩
      · rcases ih hnd'.2 z hz with h1 | ⟨h2, h3⟩
        · exact Or.inl h1
        · exact Or.inr ⟨List.mem_cons_of_mem _ h2, h3⟩

-- Rule 2c (`vNoNewExc`): `maxNfLen + (15 - g.countVertices) < 5` prevents any new exceptional face!
private theorem vNoNewExc_splitFace {g : Graph} {u w : Vertex} {f : Face} {ws : List Vertex}
    (mgp : minGraphProps g) (hpre : pre_splitFace g u w f ws)
    {x : Vertex} (hx : x ∈ g.vertices)
    (hn15 : g.countVertices + ws.length ≤ 15)
    (hinv : ∀ y ∈ g.facesAt x, y.isFinal = false → y.vertices.length + (15 - g.countVertices) < 5) :
    let g' := (splitFace g u w f ws).2.2
    (∀ y ∈ g'.facesAt x, y.isFinal = false → y.vertices.length + (15 - g'.countVertices) < 5) ∧
    except g' x = except g x := by
  have hpre_copy := hpre
  obtain ⟨hf_mem, hfin_f, -, -, -, -, hu_f, hw_f, hne, -⟩ := hpre_copy
  have hnd_f : f.vertices.Nodup := minGraphProps3 mgp hf_mem
  have hlen_sum := between_lengths_sum ⟨hnd_f, hu_f, hw_f, hne⟩
  have hfat := splitFace_facesAt_cases mgp hpre x hx
  have hnd_at : (g.facesAt x).Nodup := mgp_dist_facesAt mgp hx
  set sf := splitFace g u w f ws
  set f₁ := sf.1
  set f₂ := sf.2.1
  set g' := sf.2.2
  have hf1_fin : f₁.isFinal = false := rfl
  have hf2_fin : f₂.isFinal = false := rfl
  have hf1_len : f₁.vertices.length = ws.length + (between f.vertices u w).length + 2 := by
    change (ws.reverse ++ (u :: between f.vertices u w ++ [w])).length = _
    simp; omega
  have hf2_len : f₂.vertices.length = (between f.vertices w u).length + 2 + ws.length := by
    change ((w :: between f.vertices w u ++ [u]) ++ ws).length = _
    simp; omega
  have hg'_cnt : g'.countVertices = g.countVertices + ws.length := rfl
  have hmem_of_between : ∀ {a b z : Vertex}, pre_between f.vertices a b →
      z ∈ between f.vertices a b → z ∈ f.vertices := by
    intro a b z hp hz
    rcases pre_between_before hp with hb | hb
    · rw [between_vs hb hp]; simp [hz]
    · have hp' := pre_between_symI hp
      have hb2 := between_simp2 hb hp'
      rw [hb2, List.mem_append] at hz
      rw [between_vs hb hp']
      rcases hz with hz | hz <;> simp [hz]
  have hfx_of_mem : ∀ (ys : List Face),
      (∀ z ∈ ys, z.isFinal = false ∧ z.vertices.length ≤ f.vertices.length + ws.length) →
      (f ∈ g.facesAt x) →
      (∀ y ∈ replace f ys (g.facesAt x), y.isFinal = false →
        y.vertices.length + (15 - (g.countVertices + ws.length)) < 5) ∧
      ((replace f ys (g.facesAt x)).filter (fun y => y.final && decide (5 ≤ y.vertices.length))).length =
        ((g.facesAt x).filter (fun y => y.final && decide (5 ≤ y.vertices.length))).length := by
    intro ys hys hfx
    have hf_lt5 : f.vertices.length + (15 - g.countVertices) < 5 := hinv f hfx hfin_f
    constructor
    · intro y hy hyf
      rcases replace_mem_iff f ys (g.facesAt x) hnd_at y hy with hy1 | ⟨hy2, _⟩
      · have hle := (hys y hy1).2
        omega
      · have hlt := hinv y hy2 hyf
        omega
    · have hys_nf : ys.filter (fun y => y.final && decide (5 ≤ y.vertices.length)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro z hz; simp [Face.final, (hys z hz).1]
      clear hinv hf_lt5 hfx hnd_at hfat
      generalize g.facesAt x = fs
      induction fs with
      | nil => rfl
      | cons a as ih =>
        unfold replace
        by_cases haf : a = f
        · subst haf
          simp only [beq_self_eq_true, ↓reduceIte, List.filter_append, hys_nf, List.nil_append,
            List.filter_cons, hfin_f, Bool.false_and, Bool.false_eq_true]
        · simp only [beq_eq_false_iff_ne.mpr haf, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
          split <;> simp [ih]
  have hf12_ok : ∀ z ∈ [f₂, f₁], z.isFinal = false ∧ z.vertices.length ≤ f.vertices.length + ws.length := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨hf2_fin, by omega⟩
    · rcases List.mem_singleton.mp hz with rfl
      exact ⟨hf1_fin, by omega⟩
  have hf21_ok : ∀ z ∈ [f₁, f₂], z.isFinal = false ∧ z.vertices.length ≤ f.vertices.length + ws.length := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨hf1_fin, by omega⟩
    · rcases List.mem_singleton.mp hz with rfl
      exact ⟨hf2_fin, by omega⟩
  change (∀ y ∈ g'.facesAt x, y.isFinal = false → y.vertices.length + (15 - g'.countVertices) < 5) ∧
    except g' x = except g x
  unfold except
  change g'.facesAt x = _ at hfat
  rw [hfat, hg'_cnt]
  dsimp only [f₁, f₂] at hf12_ok hf21_ok ⊢
  by_cases hxu : x = u
  · simp only [if_pos hxu]
    exact hfx_of_mem [f₂, f₁] hf12_ok (minGraphProps7 mgp hf_mem (hxu ▸ hu_f))
  · simp only [if_neg hxu]
    by_cases hxw : x = w
    · simp only [if_pos hxw]
      exact hfx_of_mem [f₁, f₂] hf21_ok (minGraphProps7 mgp hf_mem (hxw ▸ hw_f))
    · simp only [if_neg hxw]
      by_cases h1 : x ∈ between f.vertices u w
      · simp only [if_pos h1]
        have hx_f : x ∈ f.vertices := hmem_of_between ⟨hnd_f, hu_f, hw_f, hne⟩ h1
        exact hfx_of_mem [f₁] (fun z hz => by
          rcases List.mem_singleton.mp hz with rfl; exact ⟨hf1_fin, by omega⟩)
          (minGraphProps7 mgp hf_mem hx_f)
      · simp only [if_neg h1]
        by_cases h2 : x ∈ between f.vertices w u
        · simp only [if_pos h2]
          have hx_f : x ∈ f.vertices := hmem_of_between ⟨hnd_f, hw_f, hu_f, hne.symm⟩ h2
          exact hfx_of_mem [f₂] (fun z hz => by
            rcases List.mem_singleton.mp hz with rfl; exact ⟨hf2_fin, by omega⟩)
            (minGraphProps7 mgp hf_mem hx_f)
        · simp only [if_neg h2]
          exact ⟨fun y hy hyf => by have := hinv y hy hyf; omega, trivial⟩

private theorem vNoNewExc_makeFaceFinal {g : Graph} {f : Face}
    (mgp : minGraphProps g) (hfin_f : f.isFinal = false)
    {x : Vertex} (hx : x ∈ g.vertices)
    (hinv : ∀ y ∈ g.facesAt x, y.isFinal = false → y.vertices.length + (15 - g.countVertices) < 5) :
    let g' := makeFaceFinal f g
    (∀ y ∈ g'.facesAt x, y.isFinal = false → y.vertices.length + (15 - g'.countVertices) < 5) ∧
    except g' x = except g x := by
  have hx_lt : x < g.faceListAt.length := (minGraphProps4 mgp).symm ▸ List.mem_range.mp hx
  have hfat := makeFaceFinal_facesAt_eq f g x hx_lt
  have hnd_at : (g.facesAt x).Nodup := mgp_dist_facesAt mgp hx
  dsimp only
  rw [hfat]
  constructor
  · intro y hy hyf
    rcases replace_mem_iff f [setFinal f] (g.facesAt x) hnd_at y hy with hy1 | ⟨hy2, _⟩
    · rcases List.mem_singleton.mp hy1 with rfl
      simp [setFinal] at hyf
    · exact hinv y hy2 hyf
  · unfold except
    rw [hfat]
    by_cases hfx : f ∈ g.facesAt x
    · have hflt : f.vertices.length < 5 := by have := hinv f hfx hfin_f; omega
      have hge5 : decide (5 ≤ (setFinal f).vertices.length) = false := decide_eq_false (by simp [setFinal]; omega)
      clear hinv hfx hnd_at hfat hx_lt
      induction g.facesAt x with
      | nil => rfl
      | cons a as ih =>
        unfold replace
        by_cases haf : a = f
        · subst haf
          simp [Face.final, hfin_f, hge5]
        · simp only [beq_eq_false_iff_ne.mpr haf, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
          split <;> simp [ih]
    · have hrep_id : ∀ xs : List Face, f ∉ xs → replace f [setFinal f] xs = xs := by
        intro xs hm; induction xs with
        | nil => rfl
        | cons a as ih =>
          unfold replace
          have hne : a ≠ f := fun e => hm (e ▸ List.mem_cons_self)
          simp [beq_eq_false_iff_ne.mpr hne, ih (fun h => hm (List.mem_cons_of_mem _ h))]
      rw [hrep_id _ hfx]

private theorem subdivFace'_countVertices_mono {v0 : Vertex} :
    ∀ {g : Graph} {f : Face} {u : Vertex} {n : Nat} {ovs : List (Option Vertex)},
      minGraphProps g → pre_subdivFace' g f v0 u n ovs → f ∈ g.faces →
      g.countVertices ≤ (subdivFace' g f u n ovs).countVertices := by
  intro g f u n ovs
  induction ovs generalizing g f u n with
  | nil => intro _ _ _; rw [subdivFace'_nil]; exact le_refl _
  | cons ov rest ih =>
    intro mgp hpre hf
    cases ov with
    | none => rw [subdivFace'_cons_none]; exact ih mgp (pre_subdivFace'_None hpre) hf
    | some w =>
      rw [subdivFace'_cons_some]
      by_cases hadj : (f.nextVertex u == w && n == 0) = true
      · rw [if_pos hadj]
        have hn0 : n = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hadj).2
        subst hn0; exact ih mgp (pre_subdivFace'_Some2 hpre) hf
      · rw [if_neg hadj]
        have hnext : f.nextVertex u = w → n ≠ 0 := by intro h1 h2; apply hadj; rw [h1, h2]; simp
        have hsubg : ∀ y ∈ f.vertices, y ∈ g.vertices := fun y hy => minGraphProps9 mgp hf hy
        have hpre_sf := pre_subdivFace'_preFaceDiv hpre hf hnext hsubg
        have mgp1 := splitFace_holds_minGraphProps hpre_sf mgp
        have hf2 := splitFace_add_f21' (v := u) (a := w) (nvl := List.range' g.countVertices n) hf
        have hpre1 := pre_subdivFace'_Some1 hpre hf hnext hsubg rfl rfl
        have hstep : g.countVertices ≤ (splitFace g u w f (List.range' g.countVertices n)).2.2.countVertices :=
          Nat.le_add_right _ _
        exact le_trans hstep (ih mgp1 hpre1 hf2)

private theorem vNoNewExc_subdivFace' {v0 : Vertex} :
    ∀ {g : Graph} {f : Face} {u : Vertex} {n : Nat} {ovs : List (Option Vertex)} {x : Vertex},
      minGraphProps g → pre_subdivFace' g f v0 u n ovs → f ∈ g.faces → f.isFinal = false →
      x ∈ g.vertices → (subdivFace' g f u n ovs).countVertices ≤ 15 →
      (∀ y ∈ g.facesAt x, y.isFinal = false → y.vertices.length + (15 - g.countVertices) < 5) →
      (∀ y ∈ (subdivFace' g f u n ovs).facesAt x, y.isFinal = false →
        y.vertices.length + (15 - (subdivFace' g f u n ovs).countVertices) < 5) ∧
      except (subdivFace' g f u n ovs) x = except g x := by
  intro g f u n ovs
  induction ovs generalizing g f u n with
  | nil =>
    intro x mgp _ _ hfin hx _ hinv
    rw [subdivFace'_nil]
    exact vNoNewExc_makeFaceFinal mgp hfin hx hinv
  | cons ov rest ih =>
    intro x mgp hpre hf hfin hx hle15 hinv
    cases ov with
    | none =>
      rw [subdivFace'_cons_none] at hle15 ⊢
      exact ih mgp (pre_subdivFace'_None hpre) hf hfin hx hle15 hinv
    | some w =>
      rw [subdivFace'_cons_some] at hle15 ⊢
      by_cases hadj : (f.nextVertex u == w && n == 0) = true
      · rw [if_pos hadj] at hle15 ⊢
        have hn0 : n = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hadj).2
        subst hn0
        exact ih mgp (pre_subdivFace'_Some2 hpre) hf hfin hx hle15 hinv
      · rw [if_neg hadj] at hle15 ⊢
        have hnext : f.nextVertex u = w → n ≠ 0 := by intro h1 h2; apply hadj; rw [h1, h2]; simp
        have hsubg : ∀ y ∈ f.vertices, y ∈ g.vertices := fun y hy => minGraphProps9 mgp hf hy
        have hpre_sf := pre_subdivFace'_preFaceDiv hpre hf hnext hsubg
        set g1 := (splitFace g u w f (List.range' g.countVertices n)).2.2
        set f₂ := (splitFace g u w f (List.range' g.countVertices n)).2.1
        have mgp1 := splitFace_holds_minGraphProps hpre_sf mgp
        have hf2 := splitFace_add_f21' (v := u) (a := w) (nvl := List.range' g.countVertices n) hf
        have hpre1 := pre_subdivFace'_Some1 hpre hf hnext hsubg rfl rfl
        have hle_mono : g1.countVertices ≤ (subdivFace' g1 f₂ w 0 rest).countVertices :=
          subdivFace'_countVertices_mono mgp1 hpre1 hf2
        have hn15 : g.countVertices + (List.range' g.countVertices n).length ≤ 15 := by
          have : g1.countVertices = g.countVertices + (List.range' g.countVertices n).length := rfl
          omega
        obtain ⟨hinv1, hexc1⟩ := vNoNewExc_splitFace mgp hpre_sf hx hn15 hinv
        have hx1 : x ∈ g1.vertices := by
          show x ∈ List.range (g.countVertices + (List.range' g.countVertices n).length)
          exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hx) (Nat.le_add_right _ _))
        obtain ⟨hinv2, hexc2⟩ := ih mgp1 hpre1 hf2 rfl hx1 hle15 hinv1
        exact ⟨hinv2, hexc2.trans hexc1⟩

theorem vNoNewExc_rtrancl {p : Nat} {g g' : Graph} {x : Vertex}
    (pl : inv g) (hr : RTranCl (next_plane0 p) g g') (hx : x ∈ g.vertices)
    (hle15 : g'.countVertices ≤ 15)
    (hinv : maxNfLenSpec (g.facesAt x) + (15 - g.countVertices) < 5) :
    except g' x = except g x := by
  have hinv_all : ∀ y ∈ g.facesAt x, y.isFinal = false → y.vertices.length + (15 - g.countVertices) < 5 := by
    intro y hy hyf
    have hle := (maxNfLenSpec_le_iff (g.facesAt x) (maxNfLenSpec (g.facesAt x))).mp (le_refl _) y hy hyf
    omega
  clear hinv
  induction hr with
  | refl => rfl
  | @succs a b c hab hbc ih =>
    have plb : inv b := inv_inv_next_plane0 a b hab pl
    have hxb : x ∈ b.vertices := rtrancl_vertices_subset pl (RTranCl.succs hab RTranCl.refl) x hx
    have hb15 : b.countVertices ≤ 15 := le_trans (rtrancl_countVertices_mono plb hbc) hle15
    have hab_copy := hab
    unfold next_plane0 at hab_copy
    split at hab_copy
    · simp at hab_copy
    · simp only [List.mem_flatMap] at hab_copy
      obtain ⟨f, hf_nf, ⟨v, hv, ⟨k, hk, hb_gen⟩⟩⟩ := hab_copy
      have hf : f ∈ a.faces := (List.mem_filter.mp hf_nf).1
      have hfin_f : f.isFinal = false := by
        have h2 := (List.mem_filter.mp hf_nf).2
        cases hff : f.isFinal; rfl; simp [Face.final, hff] at h2
      have hk3 : 3 ≤ k := by simp only [List.mem_range'] at hk; omega
      simp only [generatePolygon, List.mem_map, List.mem_filter] at hb_gen
      obtain ⟨_, ⟨is, ⟨his, hndup⟩, rfl⟩, hb_eq⟩ := hb_gen
      have hndup' : containsDuplicateEdge a f v is ≠ true := by
        intro h; rw [h] at hndup; simp at hndup
      have hpre := pre_subdivFace_indexToVertexList (inv_mgp pl) hf_nf hv his hndup' hk3
      have hne_iv : indexToVertexList f v is ≠ [] := by
        intro e
        have hlen := congrArg List.length e
        rw [length_indexToVertexList, enumerator_length2 his (by omega)] at hlen
        simp at hlen; omega
      have hpre' := pre_subdivFace_pre_subdivFace' hv ((List.cons_head!_tail hne_iv).symm ▸ hpre)
      have heq_sf : b = subdivFace' a f v 0 (indexToVertexList f v is).tail := by
        rw [← hb_eq]; exact subdivFace_subdivFace'_eq hpre
      rw [heq_sf] at hb15
      obtain ⟨hinv_b, hexc_b⟩ := vNoNewExc_subdivFace' (inv_mgp pl) hpre' hf hfin_f hx hb15 hinv_all
      rw [← heq_sf] at hinv_b hexc_b
      exact (ih plb hxb hle15 hinv_b).trans hexc_b

-- Rules 2a & 2b (`n = 15`): zero-new-vertex steps preserve `triPlusNf3` (non-decreasing) and `Φ` (non-increasing)!
private def triPlusNf3 (g : Graph) (x : Vertex) : Nat :=
  ((g.facesAt x).filter (fun f => f.vertices.length == 3)).length

private def degPotential (g : Graph) (x : Vertex) : Nat :=
  degree g x + maxDegIncSpec (g.facesAt x)

private theorem splitFace_nil_invariants {g : Graph} {u w : Vertex} {f : Face}
    (mgp : minGraphProps g) (hpre : pre_splitFace g u w f [])
    (x : Vertex) (hx : x ∈ g.vertices) :
    let g' := (splitFace g u w f []).2.2
    triPlusNf3 g x ≤ triPlusNf3 g' x ∧
    degPotential g' x ≤ degPotential g x := by
  have hpre0 : pre_splitFace g u w f (List.range' g.countVertices 0) := by simpa using hpre
  have mgp' := splitFace_holds_minGraphProps hpre0 mgp
  have hpre_copy := hpre
  obtain ⟨hf_mem, hfin_f, -, -, -, -, hu_f, hw_f, hne, -⟩ := hpre_copy
  set sf := splitFace g u w f []
  set f₁ := sf.1
  set f₂ := sf.2.1
  set g' := sf.2.2
  have hf1_mem : f₁ ∈ g'.faces := by
    change f₁ ∈ replace f [f₂] g.faces ++ [f₁]
    exact List.mem_append_right _ List.mem_cons_self
  have hf2_mem : f₂ ∈ g'.faces := splitFace_add_f21' (v := u) (a := w) (nvl := []) hf_mem
  have hf1_ge3 : 3 ≤ f₁.vertices.length := minGraphProps2 mgp' hf1_mem
  have hf2_ge3 : 3 ≤ f₂.vertices.length := minGraphProps2 mgp' hf2_mem
  have hnd_f : f.vertices.Nodup := minGraphProps3 mgp hf_mem
  have hlen_sum := between_lengths_sum ⟨hnd_f, hu_f, hw_f, hne⟩
  have hf1_len : f₁.vertices.length = (between f.vertices u w).length + 2 := by
    change ([] ++ (u :: between f.vertices u w ++ [w])).length = _; simp
  have hf2_len : f₂.vertices.length = (between f.vertices w u).length + 2 := by
    change ((w :: between f.vertices w u ++ [u]) ++ []).length = _; simp
  have hf_ge4 : 4 ≤ f.vertices.length := by omega
  have hf_ne3 : (f.vertices.length == 3) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hf1_fin : f₁.isFinal = false := rfl
  have hf2_fin : f₂.isFinal = false := rfl
  have hfat := splitFace_facesAt_cases mgp hpre x hx
  have hrep_tri : ∀ (ys xs : List Face),
      (xs.filter (fun y => y.vertices.length == 3)).length ≤
      ((replace f ys xs).filter (fun y => y.vertices.length == 3)).length := by
    intro ys xs
    induction xs with
    | nil => simp [replace]
    | cons a as ih =>
      unfold replace
      by_cases haf : a = f
      · subst haf
        simp only [beq_self_eq_true, ↓reduceIte, List.filter_append, List.filter_cons, hf_ne3,
          Bool.false_eq_true, List.length_append]
        omega
      · simp only [beq_eq_false_iff_ne.mpr haf, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
        split <;> (try simp only [List.length_cons]) <;> omega
  have hrep_pot1 : ∀ (y : Face) (xs : List Face), y.isFinal = false →
      y.vertices.length ≤ f.vertices.length →
      (replace f [y] xs).length + maxDegIncSpec (replace f [y] xs) ≤
      xs.length + maxDegIncSpec xs := by
    intro y xs hyf hyle
    induction xs with
    | nil => simp [replace, maxDegIncSpec]
    | cons a as ih =>
      unfold replace
      simp only [maxDegIncSpec] at ih
      by_cases haf : a = f
      · subst haf
        have hfin_a : a.isFinal = false := hfin_f
        simp only [beq_self_eq_true, ↓reduceIte, List.singleton_append, List.length_cons,
          maxDegIncSpec, List.filter_cons, hyf, hfin_a, Bool.not_false, List.map_cons, List.sum_cons]
        omega
      · simp only [beq_eq_false_iff_ne.mpr haf, Bool.false_eq_true, ↓reduceIte, List.length_cons,
          maxDegIncSpec, List.filter_cons]
        cases h : (!a.isFinal) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] <;> omega
  have hrep_pot2 : ∀ (y1 y2 : Face) (xs : List Face),
      y1.isFinal = false → y2.isFinal = false →
      (y1.vertices.length - 3) + (y2.vertices.length - 3) + 1 = f.vertices.length - 3 →
      (replace f [y1, y2] xs).length + maxDegIncSpec (replace f [y1, y2] xs) ≤
      xs.length + maxDegIncSpec xs := by
    intro y1 y2 xs hy1f hy2f hsum
    induction xs with
    | nil => simp [replace, maxDegIncSpec]
    | cons a as ih =>
      unfold replace
      simp only [maxDegIncSpec] at ih
      by_cases haf : a = f
      · subst haf
        have hfin_a : a.isFinal = false := hfin_f
        simp only [beq_self_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons,
          maxDegIncSpec, List.filter_cons, hy1f, hy2f, hfin_a, Bool.not_false, List.map_cons, List.sum_cons]
        omega
      · simp only [beq_eq_false_iff_ne.mpr haf, Bool.false_eq_true, ↓reduceIte, List.length_cons,
          maxDegIncSpec, List.filter_cons]
        cases h : (!a.isFinal) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] <;> omega
  unfold triPlusNf3 degPotential degree
  dsimp only [g', f₁, f₂, sf] at hfat ⊢
  rw [hfat]
  by_cases hxu : x = u
  · rw [if_pos hxu]
    exact ⟨hrep_tri _ _, hrep_pot2 f₂ f₁ _ hf2_fin hf1_fin (by omega)⟩
  · rw [if_neg hxu]
    by_cases hxw : x = w
    · rw [if_pos hxw]
      exact ⟨hrep_tri _ _, hrep_pot2 f₁ f₂ _ hf1_fin hf2_fin (by omega)⟩
    · rw [if_neg hxw]
      by_cases h1 : x ∈ between f.vertices u w
      · rw [if_pos h1]
        exact ⟨hrep_tri _ _, hrep_pot1 f₁ _ hf1_fin (by omega)⟩
      · rw [if_neg h1]
        by_cases h2 : x ∈ between f.vertices w u
        · rw [if_pos h2]
          exact ⟨hrep_tri _ _, hrep_pot1 f₂ _ hf2_fin (by omega)⟩
        · rw [if_neg h2]
          exact ⟨le_refl _, le_refl _⟩

private theorem makeFaceFinal_invariants {g : Graph} {f : Face}
    (mgp : minGraphProps g) (x : Vertex) (hx : x ∈ g.vertices) :
    let g' := makeFaceFinal f g
    triPlusNf3 g x ≤ triPlusNf3 g' x ∧
    degPotential g' x ≤ degPotential g x := by
  have hx_lt : x < g.faceListAt.length := (minGraphProps4 mgp).symm ▸ List.mem_range.mp hx
  have hfat := makeFaceFinal_facesAt_eq f g x hx_lt
  unfold triPlusNf3 degPotential degree
  dsimp only
  rw [hfat]
  clear hfat hx_lt hx mgp
  induction g.facesAt x with
  | nil => simp [replace, maxDegIncSpec]
  | cons a as ih =>
    unfold replace
    simp only [maxDegIncSpec] at ih
    by_cases haf : a = f
    · subst haf
      simp only [beq_self_eq_true, ↓reduceIte, List.singleton_append, List.length_cons,
        List.filter_cons, maxDegIncSpec, setFinal, Bool.not_true, Bool.false_eq_true]
      constructor
      · split <;> simp
      · cases ha : (!a.isFinal) <;> simp
    · simp only [beq_eq_false_iff_ne.mpr haf, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        List.filter_cons, maxDegIncSpec]
      constructor
      · split <;> (try simp only [List.length_cons]) <;> omega
      · cases ha : (!a.isFinal) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] <;> omega

private theorem zeroAdd_subdivFace'_invariants {v0 : Vertex} {x : Vertex}
    {g : Graph} {f : Face} {u : Vertex} {ovs : List (Option Vertex)}
    (mgp : minGraphProps g) (hpre : pre_subdivFace' g f v0 u 0 ovs) (hf : f ∈ g.faces)
    (hx : x ∈ g.vertices)
    (hcnt : (subdivFace' g f u 0 ovs).countVertices = g.countVertices) :
    triPlusNf3 g x ≤ triPlusNf3 (subdivFace' g f u 0 ovs) x ∧
    degPotential (subdivFace' g f u 0 ovs) x ≤ degPotential g x := by
  induction ovs generalizing g f u with
  | nil =>
    rw [subdivFace'_nil]
    exact makeFaceFinal_invariants mgp x hx
  | cons ov rest ih =>
    cases ov with
    | none =>
      rw [subdivFace'_cons_none] at hcnt
      simp only [Nat.zero_add] at hcnt
      exfalso
      have hrest_ne : rest ≠ [] := by
        intro hnil; subst hnil
        obtain ⟨_, _, _, _, _, hmain⟩ := hpre
        rcases hmain with hbig | ⟨h1, _⟩
        · have hgl := hbig.2.2.1
          simp at hgl
        · simp at h1
      have hlt : g.countVertices < (subdivFace' g f u 1 rest).countVertices :=
        subdivFace'_pos_n_gt mgp (pre_subdivFace'_None hpre) hf hrest_ne (by omega)
      omega
    | some w =>
      rw [subdivFace'_cons_some] at hcnt ⊢
      by_cases hadj : (f.nextVertex u == w && (0 : Nat) == 0) = true
      · rw [if_pos hadj] at hcnt ⊢
        exact ih mgp (pre_subdivFace'_Some2 hpre) hf hx hcnt
      · rw [if_neg hadj] at hcnt ⊢
        have hnext : f.nextVertex u = w → (0 : Nat) ≠ 0 := by intro h1 _; apply hadj; rw [h1]; simp
        have hsubg : ∀ y ∈ f.vertices, y ∈ g.vertices := fun y hy => minGraphProps9 mgp hf hy
        have hpre_sf := pre_subdivFace'_preFaceDiv hpre hf hnext hsubg
        have hrange0 : List.range' g.countVertices 0 = [] := rfl
        rw [hrange0] at hpre_sf hcnt ⊢
        set g1 := (splitFace g u w f []).2.2
        set f₂ := (splitFace g u w f []).2.1
        have mgp1 := splitFace_holds_minGraphProps (by simpa using hpre_sf : pre_splitFace g u w f (List.range' g.countVertices 0)) mgp
        have hf2 := splitFace_add_f21' (v := u) (a := w) (nvl := []) hf
        have hpre1 := pre_subdivFace'_Some1 hpre hf hnext hsubg rfl rfl
        rw [hrange0] at hpre1
        have hg1_cnt : g1.countVertices = g.countVertices := by
          change g.countVertices + ([] : List Vertex).length = g.countVertices; simp
        have hx1 : x ∈ g1.vertices := by
          show x ∈ List.range g1.countVertices; rw [hg1_cnt]; exact hx
        obtain ⟨h1a, h1b⟩ := splitFace_nil_invariants mgp hpre_sf x hx
        obtain ⟨h2a, h2b⟩ := ih mgp1 hpre1 hf2 hx1 (hcnt.trans hg1_cnt.symm)
        exact ⟨le_trans h1a h2a, le_trans h2b h1b⟩
where
  subdivFace'_pos_n_gt {v0 : Vertex} :
      ∀ {g : Graph} {f : Face} {u : Vertex} {n : Nat} {ovs : List (Option Vertex)},
        minGraphProps g → pre_subdivFace' g f v0 u n ovs → f ∈ g.faces → ovs ≠ [] → 0 < n →
        g.countVertices < (subdivFace' g f u n ovs).countVertices := by
    intro g f u n ovs
    induction ovs generalizing g f u n with
    | nil => intro _ _ _ hne _; exact absurd rfl hne
    | cons ov rest ih =>
      intro mgp hpre hf _ hn
      cases ov with
      | none =>
        rw [subdivFace'_cons_none]
        have hrest_ne : rest ≠ [] := by
          intro hnil; subst hnil
          obtain ⟨_, _, _, _, _, hmain⟩ := hpre
          rcases hmain with hbig | ⟨h1, _⟩
          · have hgl := hbig.2.2.1; simp at hgl
          · simp at h1
        exact ih mgp (pre_subdivFace'_None hpre) hf hrest_ne (by omega)
      | some w =>
        rw [subdivFace'_cons_some]
        have hn0 : (n == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp only [hn0, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have hnext : f.nextVertex u = w → n ≠ 0 := fun _ => by omega
        have hsubg : ∀ y ∈ f.vertices, y ∈ g.vertices := fun y hy => minGraphProps9 mgp hf hy
        have hpre_sf := pre_subdivFace'_preFaceDiv hpre hf hnext hsubg
        set g1 := (splitFace g u w f (List.range' g.countVertices n)).2.2
        set f₂ := (splitFace g u w f (List.range' g.countVertices n)).2.1
        have mgp1 := splitFace_holds_minGraphProps hpre_sf mgp
        have hf2 := splitFace_add_f21' (v := u) (a := w) (nvl := List.range' g.countVertices n) hf
        have hpre1 := pre_subdivFace'_Some1 hpre hf hnext hsubg rfl rfl
        have hstep : g.countVertices < g1.countVertices := by
          change g.countVertices < g.countVertices + (List.range' g.countVertices n).length
          simp; omega
        have hmono : g1.countVertices ≤ (subdivFace' g1 f₂ w 0 rest).countVertices :=
          subdivFace'_countVertices_mono mgp1 hpre1 hf2
        omega

theorem n15_rtrancl_invariants {p : Nat} {g g' : Graph} {x : Vertex}
    (pl : inv g) (hr : RTranCl (next_plane0 p) g g') (hx : x ∈ g.vertices)
    (heq_n : g'.countVertices = g.countVertices) :
    triPlusNf3 g x ≤ triPlusNf3 g' x ∧
    degPotential g' x ≤ degPotential g x := by
  induction hr with
  | refl => exact ⟨le_refl _, le_refl _⟩
  | @succs a b c hab hbc ih =>
    have plb : inv b := inv_inv_next_plane0 a b hab pl
    have hxb : x ∈ b.vertices := rtrancl_vertices_subset pl (RTranCl.succs hab RTranCl.refl) x hx
    have hle_ab : a.countVertices ≤ b.countVertices :=
      rtrancl_countVertices_mono pl (RTranCl.succs hab RTranCl.refl)
    have hle_bc : b.countVertices ≤ c.countVertices := rtrancl_countVertices_mono plb hbc
    have hab_eq : b.countVertices = a.countVertices := by omega
    have hbc_eq : c.countVertices = b.countVertices := by omega
    have hab_copy := hab
    unfold next_plane0 at hab_copy
    split at hab_copy
    · simp at hab_copy
    · simp only [List.mem_flatMap] at hab_copy
      obtain ⟨f, hf_nf, ⟨v, hv, ⟨k, hk, hb_gen⟩⟩⟩ := hab_copy
      have hf : f ∈ a.faces := (List.mem_filter.mp hf_nf).1
      have hk3 : 3 ≤ k := by simp only [List.mem_range'] at hk; omega
      simp only [generatePolygon, List.mem_map, List.mem_filter] at hb_gen
      obtain ⟨_, ⟨is, ⟨his, hndup⟩, rfl⟩, hb_eq⟩ := hb_gen
      have hndup' : containsDuplicateEdge a f v is ≠ true := by
        intro h; rw [h] at hndup; simp at hndup
      have hpre := pre_subdivFace_indexToVertexList (inv_mgp pl) hf_nf hv his hndup' hk3
      have hne_iv : indexToVertexList f v is ≠ [] := by
        intro e
        have hlen := congrArg List.length e
        rw [length_indexToVertexList, enumerator_length2 his (by omega)] at hlen
        simp at hlen; omega
      have hpre' := pre_subdivFace_pre_subdivFace' hv ((List.cons_head!_tail hne_iv).symm ▸ hpre)
      have heq_sf : b = subdivFace' a f v 0 (indexToVertexList f v is).tail := by
        rw [← hb_eq]; exact subdivFace_subdivFace'_eq hpre
      rw [heq_sf] at hab_eq
      obtain ⟨h1a, h1b⟩ := zeroAdd_subdivFace'_invariants (inv_mgp pl) hpre' hf hx hab_eq
      rw [← heq_sf] at h1a h1b
      obtain ⟨h2a, h2b⟩ := ih plb hxb hbc_eq
      exact ⟨le_trans h1a h2a, le_trans h2b h1b⟩

/-! ### 5. `minBGenCap` & `b2RowInfoV2_sound` (`strongB2_sound`) -/

private theorem minBestWForTd_le (t td fuel qq best : Nat) :
    minBestWForTd t td fuel qq best ≤ best ∧
    ∀ q', qq ≤ q' → q' < qq + fuel → minBestWForTd t td fuel qq best ≤ squanderVertex (td - q') q' := by
  induction fuel generalizing qq best with
  | zero => exact ⟨le_refl _, fun _ h1 h2 => by omega⟩
  | succ fuel ih =>
    unfold minBestWForTd
    dsimp only
    rw [natMin_eq_min, squanderVertexFast_eq]
    obtain ⟨h1, h2⟩ := ih (qq + 1) (min best (squanderVertex (td - qq) qq))
    refine ⟨le_trans h1 (Nat.min_le_left _ _), fun q' hlo hhi => ?_⟩
    by_cases hq : q' = qq
    · subst hq; exact le_trans h1 (Nat.min_le_right _ _)
    · exact h2 q' (by omega) (by omega)

private theorem minBestWRange_le (t q fuel td best : Nat) :
    minBestWRange t q fuel td best ≤ best ∧
    ∀ td' q', td ≤ td' → td' < td + fuel → q ≤ q' → t + q' ≤ td' →
      minBestWRange t q fuel td best ≤ squanderVertex (td' - q') q' := by
  induction fuel generalizing td best with
  | zero => exact ⟨le_refl _, fun _ _ h1 h2 _ _ => by omega⟩
  | succ fuel ih =>
    unfold minBestWRange
    dsimp only
    set best' := if Nat.ble (t + q) td then minBestWForTd t td (td - t - q + 1) q best else best
    have hbest'_le : best' ≤ best := by
      dsimp only [best']
      split
      · exact (minBestWForTd_le t td (td - t - q + 1) q best).1
      · exact le_refl _
    obtain ⟨h1, h2⟩ := ih (td + 1) best'
    refine ⟨le_trans h1 hbest'_le, fun td' q' htd1 htd2 hq1 htq => ?_⟩
    by_cases hteq : td' = td
    · subst hteq
      have hble : Nat.ble (t + q) td' = true := Nat.ble_eq.mpr (by omega)
      have hfor := (minBestWForTd_le t td' (td' - t - q + 1) q best).2 q' hq1 (by omega)
      have hbest'_eq : best' = minBestWForTd t td' (td' - t - q + 1) q best := by
        dsimp only [best']; rw [if_pos hble]
      exact le_trans h1 (hbest'_eq ▸ hfor)
    · exact h2 td' q' (by omega) (by omega) hq1 htq

theorem minBGenCap_le {t q deg hiD t' q' : Nat}
    (ht : t ≤ t') (hq : q ≤ q') (hd1 : deg ≤ t' + q') (hd2 : t' + q' ≤ hiD) :
    minBGenCap t q deg hiD ≤ squanderVertex t' q' := by
  unfold minBGenCap
  have hblt : Nat.blt hiD deg = false := by
    cases h : Nat.blt hiD deg; rfl; have := Nat.blt_eq.mp h; omega
  rw [if_neg (by simp [hblt])]
  have h := (minBestWRange_le t q (hiD - deg + 1) deg 15410).2 (t' + q') q' hd1 (by omega) hq (by omega)
  have hsub : t' + q' - q' = t' := by omega
  rwa [hsub] at h

private theorem triPlusNf3_eq_tri_add_nNf3 (g : Graph) (v : Vertex) :
    triPlusNf3 g v = tri g v + nNf3Spec (g.facesAt v) := by
  unfold triPlusNf3 tri nNf3Spec
  simp only [Face.final]
  generalize g.facesAt v = fs
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.filter_cons]
    cases hf : f.isFinal <;> cases h3 : (f.vertices.length == 3) <;> simp [ih] <;> omega

private theorem triPlusNf3_eq_tri_of_final {g : Graph} {v : Vertex}
    (pl : inv g) (hfin : g.final = true) (hv : v ∈ g.vertices) :
    triPlusNf3 g v = tri g v := by
  unfold triPlusNf3 tri
  congr 1
  apply List.filter_congr
  intro f hf
  rw [plane_final_facesAt pl hfin hv hf, Bool.true_and]

private theorem maxDegIncSpec_eq_zero_of_final {g : Graph} {v : Vertex}
    (pl : inv g) (hfin : g.final = true) (hv : v ∈ g.vertices) :
    maxDegIncSpec (g.facesAt v) = 0 := by
  unfold maxDegIncSpec
  have hnil : (g.facesAt v).filter (fun f => !f.isFinal) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro f hf
    have hff := plane_final_facesAt pl hfin hv hf
    simp [Face.final] at hff
    simp [hff]
  rw [hnil]; rfl

private theorem deg_eq_t_q_e_nf (g : Graph) (v : Vertex) (pl : inv g) (hv : v ∈ g.vertices) :
    degree g v = tri g v + quad g v + except g v + ((g.facesAt v).filter (fun f => !f.isFinal)).length := by
  have hge3 : ∀ f ∈ g.facesAt v, 3 ≤ f.vertices.length := fun f hf =>
    planeN4 pl (minGraphProps5 (inv_mgp pl) hv hf)
  unfold degree tri quad except
  simp only [Face.final]
  generalize g.facesAt v = fs at hge3 ⊢
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    have hf3 := hge3 f List.mem_cons_self
    have hih := ih (fun x hx => hge3 x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.filter_cons]
    cases hfin : f.isFinal with
    | false => simp [hih]; omega
    | true =>
      by_cases h3 : f.vertices.length = 3
      · have hb3 : (f.vertices.length == 3) = true := beq_iff_eq.mpr h3
        have hb4 : (f.vertices.length == 4) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hb5 : decide (5 ≤ f.vertices.length) = false := decide_eq_false (by omega)
        simp [hb3, hb4, hb5, hih]; omega
      · by_cases h4 : f.vertices.length = 4
        · have hb3 : (f.vertices.length == 3) = false := beq_eq_false_iff_ne.mpr h3
          have hb4 : (f.vertices.length == 4) = true := beq_iff_eq.mpr h4
          have hb5 : decide (5 ≤ f.vertices.length) = false := decide_eq_false (by omega)
          simp [hb3, hb4, hb5, hih]; omega
        · have hb3 : (f.vertices.length == 3) = false := beq_eq_false_iff_ne.mpr h3
          have hb4 : (f.vertices.length == 4) = false := beq_eq_false_iff_ne.mpr h4
          have hb5 : decide (5 ≤ f.vertices.length) = true := decide_eq_true (by omega)
          simp [hb3, hb4, hb5, hih]; omega

private theorem maxDegInc_zero_of_all_nf3 (fs : List Face)
    (h : (fs.filter (fun f => !f.isFinal)).length = nNf3Spec fs) :
    maxDegIncSpec fs = 0 := by
  have hall : ∀ f ∈ fs, f.isFinal = false → f.vertices.length = 3 := by
    induction fs with
    | nil => simp
    | cons f rest ih =>
      unfold nNf3Spec at h
      simp only [List.filter_cons] at h
      cases hfin : f.isFinal with
      | true =>
        simp only [hfin, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
        intro x hx hxf
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [hfin] at hxf; cases hxf
        · exact ih h x hx hxf
      | false =>
        simp only [hfin, Bool.not_false, Bool.true_and, ↓reduceIte, List.length_cons] at h
        have hle : (rest.filter (fun f => !f.isFinal && (f.vertices.length == 3))).length ≤
            (rest.filter (fun f => !f.isFinal)).length := by
          clear * - ; induction rest with
          | nil => simp
          | cons a as iha =>
            simp only [List.filter_cons]
            cases a.isFinal <;> cases (a.vertices.length == 3) <;> simp <;> omega
        cases h3 : (f.vertices.length == 3) with
        | false =>
          simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
          omega
        | true =>
          simp only [h3, ↓reduceIte, List.length_cons] at h
          intro x hx hxf
          rcases List.mem_cons.mp hx with rfl | hx
          · exact beq_iff_eq.mp h3
          · exact ih (by dsimp only [nNf3Spec] at *; omega) x hx hxf
  clear * - hall
  unfold maxDegIncSpec
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.filter_cons]
    cases hfin : f.isFinal with
    | true => simp [ih (fun x hx hxf => hall x (List.mem_cons_of_mem _ hx) hxf)]
    | false =>
      have h3 := hall f List.mem_cons_self hfin
      simp [h3, ih (fun x hx hxf => hall x (List.mem_cons_of_mem _ hx) hxf)]

/-- Zero-sorry soundness of `b2RowInfoV2` (`strongB2`: `n=15` forced 3-gons, `maxDegInc`, `vNoNewExc`). -/
theorem b2RowInfoV2_sound {p : Nat} {g g' : Graph} {v : Vertex} {w : Face → Nat}
    (pl : inv g) (hm : maxFinalLen p g) (hr : RTranCl (next_plane0 p) g g')
    (hfin : g'.final = true) (ht : tame g') (adm : admissible w g')
    (_hwsum : (g'.faces.map w).sum < squanderTarget) (hv : v ∈ g.vertices) :
    let fsq := faceSquanderLowerBound g
    let maxDeg := maxDegOfFsq fsq
    let noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    let st := faceStatsV2 (faceListGet g.faceListAt v)
    let (mode, rhs) := b2RowInfoV2 maxDeg noNewExc g.countVertices st
    (mode = 1 → rhs ≤ ((g'.facesAt v).map w).sum) ∧
    (mode = 2 → rhs ≤ (((g'.facesAt v).filter isTriOrNf).map w).sum) := by
  have pl' : inv g' := rtrancl_inv pl hr
  have hv' : v ∈ g'.vertices := rtrancl_vertices_subset pl hr v hv
  have hfsq_le : faceSquanderLowerBound g ≤ faceSquanderLowerBound g' := rtrancl_faceSquander_mono pl hr
  have hdeg_le_max : degree g' v ≤ maxDegOfFsq (faceSquanderLowerBound g) :=
    tame_final_deg_le_maxDeg pl' hfin ht hv' hfsq_le
  have hdeg_mono : degree g v ≤ degree g' v := rtrancl_degree_mono pl hr hv
  have ht_mono : tri g v ≤ tri g' v := rtrancl_tri_mono pl hr hv
  have hq_mono : quad g v ≤ quad g' v := rtrancl_quad_mono pl hr hv
  have he_mono : except g v ≤ except g' v := rtrancl_except_mono pl hr hv
  have hdeg_eq' : degree g' v = tri g' v + quad g' v + except g' v := degree_eq pl' hfin hv'
  have h3' : 3 ≤ degree g' v := tame11a_at ht hv'
  have h11b' := tame11b_at ht hv'
  have h10' : 13 ≤ g'.countVertices ∧ g'.countVertices ≤ 15 := of_decide_eq_true ht.2.1
  have hcnt_mono : g.countVertices ≤ g'.countVertices := rtrancl_countVertices_mono pl hr
  obtain ⟨adm1, adm2, adm3⟩ := adm
  have hst := faceStatsV2_graph g v
  set st := faceStatsV2 (faceListGet g.faceListAt v)
  obtain ⟨hs_deg, hs_fin, hs_t, hs_q, hs_e, hs_maxNf, hs_nf3, hs_inc⟩ := hst
  set fsq := faceSquanderLowerBound g
  set maxDeg := maxDegOfFsq fsq
  set noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
  dsimp only
  unfold b2RowInfoV2
  set isN15Nf := Nat.beq g.countVertices 15 && !st.finV
  set finV_eff := if isN15Nf then Nat.beq ((st.deg - st.t - st.q - st.e) - st.nNf3) 0 else st.finV
  set t_eff := if isN15Nf then st.t + st.nNf3 else st.t
  have hpair_eq :
      (if Nat.beq g.countVertices 15 && !st.finV then
        let nfRem := (st.deg - st.t - st.q - st.e) - st.nNf3
        (Nat.beq nfRem 0, st.t + st.nNf3)
      else (st.finV, st.t)) = (finV_eff, t_eff) := by
    by_cases h : isN15Nf = true <;> simp [finV_eff, t_eff, isN15Nf, h]
  rw [hpair_eq]; dsimp only
  have ht_eff_le : t_eff ≤ tri g' v := by
    dsimp only [t_eff]
    by_cases h15 : isN15Nf = true
    · rw [if_pos h15]
      have hn15 : g.countVertices = 15 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h15).1
      have heqn : g'.countVertices = g.countVertices := by omega
      have hinv := (n15_rtrancl_invariants pl hr hv heqn).1
      rw [triPlusNf3_eq_tri_add_nNf3, triPlusNf3_eq_tri_of_final pl' hfin hv'] at hinv
      omega
    · rw [if_neg h15]; omega
  have hfin_eff_eq : finV_eff = true →
      degree g' v = st.deg ∧ tri g' v = t_eff ∧ quad g' v = st.q ∧ except g' v = st.e := by
    intro hfe
    dsimp only [finV_eff] at hfe
    by_cases h15 : isN15Nf = true
    · rw [if_pos h15] at hfe
      have hn15 : g.countVertices = 15 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h15).1
      have heqn : g'.countVertices = g.countVertices := by omega
      have hpot := (n15_rtrancl_invariants pl hr hv heqn).2
      unfold degPotential at hpot
      rw [maxDegIncSpec_eq_zero_of_final pl' hfin hv', Nat.add_zero] at hpot
      have hnf_eq : ((g.facesAt v).filter (fun f => !f.isFinal)).length = nNf3Spec (g.facesAt v) := by
        have hdeg_split := deg_eq_t_q_e_nf g v pl hv
        have hrem0 : (st.deg - st.t - st.q - st.e) - st.nNf3 = 0 := Nat.beq_eq.mp hfe
        have hle_nf : nNf3Spec (g.facesAt v) ≤ ((g.facesAt v).filter (fun f => !f.isFinal)).length := by
          unfold nNf3Spec
          clear * -
          induction g.facesAt v with
          | nil => simp
          | cons a as iha =>
            simp only [List.filter_cons]
            cases a.isFinal <;> cases (a.vertices.length == 3) <;> simp <;> omega
        omega
      have hinc0 : maxDegIncSpec (g.facesAt v) = 0 := maxDegInc_zero_of_all_nf3 _ hnf_eq
      rw [hinc0, Nat.add_zero] at hpot
      have hdeq : degree g' v = degree g v := by omega
      have hteq_eff : t_eff = tri g v + nNf3Spec (g.facesAt v) := by
        dsimp only [t_eff]; rw [if_pos h15]; omega
      have hdeg_split := deg_eq_t_q_e_nf g v pl hv
      refine ⟨by omega, by omega, by omega, by omega⟩
    · rw [if_neg h15] at hfe
      have hfv : finalVertex g v = true := hs_fin.symm.trans hfe
      obtain ⟨hdeq, hteq, hqeq, heeq⟩ := rtrancl_finalVertex_stats_eq pl hr hv hfv
      have hte_eq : t_eff = st.t := by dsimp only [t_eff]; rw [if_neg h15]
      refine ⟨by omega, by omega, by omega, by omega⟩
  cases hfe : finV_eff with
  | true =>
    simp only [↓reduceIte]
    obtain ⟨hdeq, hteq, hqeq, heeq⟩ := hfin_eff_eq hfe
    by_cases he0 : st.e = 0
    · rw [if_pos (Nat.beq_eq.mpr he0)]
      refine ⟨fun _ => ?_, fun h => (by cases h)⟩
      rw [squanderVertexFast_eq, ← hteq, ← hqeq]
      exact adm2 v hv' (by omega)
    · rw [if_neg (by simp [(natBeq_false_iff _ _).mpr he0])]
      by_cases hcond : (Nat.beq st.deg 6 && Nat.beq t_eff 5 && Nat.beq st.q 0 && Nat.beq st.e 1) = true
      · rw [if_pos hcond]
        refine ⟨fun h => (by cases h), fun _ => ?_⟩
        simp only [Bool.and_eq_true, Nat.beq_eq] at hcond
        have hvt' : vertextype g' v = (5, 0, 1) := by
          unfold vertextype; rw [hteq, hqeq, heeq, hcond.1.1.2, hcond.1.2, hcond.2]
        rw [filter_isTriOrNf_eq_triangle_of_final pl' hfin hv']
        exact adm3 v hv' hvt'
      · rw [if_neg hcond]
        exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases he0 : st.e = 0
    · rw [if_pos (Nat.beq_eq.mpr he0)]
      refine ⟨fun _ => ?_, fun h => (by cases h)⟩
      have hdeg_le_max0 : st.deg ≤ maxDeg := by omega
      have hblt_false : Nat.blt maxDeg st.deg = false := by
        cases h : Nat.blt maxDeg st.deg; rfl; have := Nat.blt_eq.mp h; omega
      have hble_true : Nat.ble st.deg maxDeg = true := Nat.ble_eq.mpr hdeg_le_max0
      by_cases he0' : except g' v = 0
      · have hadm := adm2 v hv' he0'
        have hmn0_le : (if Nat.blt maxDeg st.deg then 15410 else minBGenFast t_eff st.q st.deg) ≤
            squanderVertex (tri g' v) (quad g' v) := by
          rw [hblt_false]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [minBGenFast_eq]
          exact minBGen_le ht_eff_le (by omega) (by omega) (by omega)
        have hmn_le : (if Nat.beq g.countVertices 15 && Nat.ble (st.deg + st.maxDegInc) 4 then
            natMax (if Nat.blt maxDeg st.deg then 15410 else minBGenFast t_eff st.q st.deg)
              (minBGenCap t_eff st.q st.deg (natMin maxDeg (st.deg + st.maxDegInc)))
          else if Nat.blt maxDeg st.deg then 15410 else minBGenFast t_eff st.q st.deg) ≤
            squanderVertex (tri g' v) (quad g' v) := by
          split
          · rename_i hcond4
            rw [natMax_eq_max, natMin_eq_min]
            have hn15 : g.countVertices = 15 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp hcond4).1
            have heqn : g'.countVertices = g.countVertices := by omega
            have hpot := (n15_rtrancl_invariants pl hr hv heqn).2
            unfold degPotential at hpot
            rw [maxDegIncSpec_eq_zero_of_final pl' hfin hv', Nat.add_zero] at hpot
            have hhi : tri g' v + quad g' v ≤ min maxDeg (st.deg + st.maxDegInc) :=
              Nat.le_min.mpr ⟨by omega, by omega⟩
            have hcap := minBGenCap_le (t := t_eff) (q := st.q) (deg := st.deg)
              (hiD := min maxDeg (st.deg + st.maxDegInc)) ht_eff_le (by omega) (by omega) hhi
            exact max_le hmn0_le hcap
          · exact hmn0_le
        have hmn_w := le_trans hmn_le hadm
        dsimp only
        split
        · rw [natMin_eq_min]; exact le_trans (Nat.min_le_left _ _) hmn_w
        · exact hmn_w
      · have hno1 : noNewExc = false := by
          cases h : noNewExc with
          | false => rfl
          | true => exact absurd (tame_final_no_new_exc pl hm hr hfin ht hv (by omega) h) he0'
        have hno2 : Nat.blt (st.maxNfLen + (15 - g.countVertices)) 5 = false := by
          cases h : Nat.blt (st.maxNfLen + (15 - g.countVertices)) 5 with
          | false => rfl
          | true =>
            have hlt5 : maxNfLenSpec (g.facesAt v) + (15 - g.countVertices) < 5 := by
              have := Nat.blt_eq.mp h; omega
            have heeq := vNoNewExc_rtrancl pl hr hv h10'.2 hlt5
            omega
        have hvno_false : (noNewExc || Nat.blt (st.maxNfLen + (15 - g.countVertices)) 5) = false := by
          rw [hno1, hno2]; rfl
        have hdeg_le6' : degree g' v ≤ 6 := by rw [if_neg he0'] at h11b'; exact h11b'
        have hdeg_le6 : st.deg ≤ 6 := by omega
        have hex_pos : 0 < ((g'.facesAt v).filter (fun f => f.final && decide (5 ≤ f.vertices.length))).length := by
          change 0 < except g' v; omega
        obtain ⟨fe, hfe_mem⟩ := List.exists_mem_of_length_pos hex_pos
        rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hfe_mem
        have h4819 : 4819 ≤ w fe :=
          le_trans (squanderFace_ge_4819 hfe_mem.2.2) (adm1 fe (minGraphProps5 (inv_mgp pl') hv' hfe_mem.1))
        by_cases hd6 : st.deg = 6
        · have hd6' : degree g' v = 6 := by omega
          have hvt' := tame12o_at ht hv' he0' hd6'
          have hq0' : quad g' v = 0 := congrArg (fun x => x.2.1) hvt'
          have hq0 : st.q = 0 := by omega
          have hcan : (!(noNewExc || Nat.blt (st.maxNfLen + (15 - g.countVertices)) 5) &&
              Nat.ble st.deg maxDeg && (Nat.ble st.deg 5 || (Nat.beq st.deg 6 && Nat.beq st.q 0))) = true := by
            rw [hvno_false, hble_true]; simp [hd6, hq0]
          dsimp only
          rw [if_pos hcan]
          have hcond60 : (Nat.beq st.deg 6 && Nat.beq st.q 0) = true := by simp [hd6, hq0]
          rw [if_pos hcond60, natMin_eq_min]
          refine le_trans (Nat.min_le_right _ _) ?_
          have hadm3 := adm3 v hv' hvt'
          have hsplit : ((g'.facesAt v).map w).sum =
              (((g'.facesAt v).filter triangle).map w).sum +
              (((g'.facesAt v).filter (fun f => !triangle f)).map w).sum := by
            rw [← ListSum_eq_sum_map, ← ListSum_eq_sum_map, ← ListSum_eq_sum_map]
            exact (ListSum_compl2 triangle w (g'.facesAt v)).symm
          have hfe_nt : fe ∈ (g'.facesAt v).filter (fun f => !triangle f) := by
            refine List.mem_filter.mpr ⟨hfe_mem.1, ?_⟩
            unfold triangle
            simp [beq_eq_false_iff_ne.mpr (show fe.vertices.length ≠ 3 by omega)]
          have hfe_le : w fe ≤ (((g'.facesAt v).filter (fun f => !triangle f)).map w).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hfe_nt)
          have h6295 : excessTCount = 6295 := rfl
          rw [hsplit]
          omega
        · have hd5 : st.deg ≤ 5 := by omega
          have hcan : (!(noNewExc || Nat.blt (st.maxNfLen + (15 - g.countVertices)) 5) &&
              Nat.ble st.deg maxDeg && (Nat.ble st.deg 5 || (Nat.beq st.deg 6 && Nat.beq st.q 0))) = true := by
            rw [hvno_false, hble_true, Nat.ble_eq.mpr hd5]; rfl
          dsimp only
          rw [if_pos hcan]
          have hcond60 : (Nat.beq st.deg 6 && Nat.beq st.q 0) = false := by
            rw [(natBeq_false_iff _ _).mpr hd6]; rfl
          simp only [hcond60, Bool.false_eq_true, ↓reduceIte, natMin_eq_min]
          refine le_trans (Nat.min_le_right _ _) ?_
          have hd_at' : (g'.facesAt v).Nodup := mgp_dist_facesAt (inv_mgp pl') hv'
          rw [sum_map_eq_finset_sum hd_at']
          set Qs := ((g'.facesAt v).filter (fun f => f.final && (f.vertices.length == 4))).toFinset
          have hfe_not_Qs : fe ∉ Qs := by
            intro hmQ
            have h4 := (List.mem_filter.mp (List.mem_toFinset.mp hmQ)).2
            have hlen4 : fe.vertices.length = 4 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h4).2
            omega
          have hsub : insert fe Qs ⊆ (g'.facesAt v).toFinset := by
            intro f hf
            rcases Finset.mem_insert.mp hf with rfl | hf
            · exact List.mem_toFinset.mpr hfe_mem.1
            · exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hf)).1
          have hsum_ge := Finset.sum_le_sum_of_subset (f := w) hsub
          rw [Finset.sum_insert hfe_not_Qs] at hsum_ge
          have hq_sum : 2058 * Qs.card ≤ ∑ f ∈ Qs, w f := by
            calc 2058 * Qs.card = ∑ _f ∈ Qs, (2058 : Nat) := by simp [Nat.mul_comm]
              _ ≤ ∑ f ∈ Qs, w f := by
                apply Finset.sum_le_sum
                intro f hf
                have hmf := List.mem_filter.mp (List.mem_toFinset.mp hf)
                have hlen4 : f.vertices.length = 4 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hmf.2).2
                have hsq4 : squanderFace f.vertices.length = 2058 := by rw [hlen4]; rfl
                exact hsq4 ▸ adm1 f (minGraphProps5 (inv_mgp pl') hv' hmf.1)
          have hcard : Qs.card = quad g' v := by
            rw [List.toFinset_card_of_nodup (hd_at'.filter _)]; rfl
          have hq_le_card : st.q ≤ Qs.card := by omega
          have hq_mul : 2058 * st.q ≤ 2058 * Qs.card := Nat.mul_le_mul_left 2058 hq_le_card
          omega
    · rw [if_neg (by simp [(natBeq_false_iff _ _).mpr he0])]
      by_cases hcond : (Nat.beq st.deg 6 && Nat.beq st.q 0 && Nat.beq st.e 1) = true
      · rw [if_pos hcond]
        refine ⟨fun h => (by cases h), fun _ => ?_⟩
        simp only [Bool.and_eq_true, Nat.beq_eq] at hcond
        have hdeg_le6' : degree g' v ≤ 6 := by rw [if_neg (show except g' v ≠ 0 by omega)] at h11b'; exact h11b'
        have hd6' : degree g' v = 6 := by omega
        have hvt' := tame12o_at ht hv' (by omega) hd6'
        rw [filter_isTriOrNf_eq_triangle_of_final pl' hfin hv']
        exact adm3 v hv' hvt'
      · rw [if_neg hcond]
        exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- Alias matching acceptance checklist name. -/
theorem strongB2_sound {p : Nat} {g g' : Graph} {v : Vertex} {w : Face → Nat}
    (pl : inv g) (hm : maxFinalLen p g) (hr : RTranCl (next_plane0 p) g g')
    (hfin : g'.final = true) (ht : tame g') (adm : admissible w g')
    (hwsum : (g'.faces.map w).sum < squanderTarget) (hv : v ∈ g.vertices) :
    let fsq := faceSquanderLowerBound g
    let maxDeg := maxDegOfFsq fsq
    let noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    let st := faceStatsV2 (faceListGet g.faceListAt v)
    let (mode, rhs) := b2RowInfoV2 maxDeg noNewExc g.countVertices st
    (mode = 1 → rhs ≤ ((g'.facesAt v).map w).sum) ∧
    (mode = 2 → rhs ≤ (((g'.facesAt v).filter isTriOrNf).map w).sum) :=
  b2RowInfoV2_sound pl hm hr hfin ht adm hwsum hv

/-! ### 6. `b2SingleFast`, `b2PairFast`, `b2FarkasCheckV2`, `b2FarkasCheckForPolyV2` Soundness -/

private def finSq (f : Face) : Nat :=
  if f.isFinal then squanderFace f.vertices.length else 0

private theorem sum_finSq_faces {g : Graph} (pl : inv g) :
    ∑ f ∈ g.faces.toFinset, finSq f = faceSquanderLowerBound g := by
  have hd : g.faces.Nodup := minGraphProps11' (inv_mgp pl)
  rw [← sum_map_eq_finset_sum hd]
  unfold faceSquanderLowerBound finals finSq
  generalize g.faces = fs
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases h : f.isFinal <;> simp [Face.final, h, ih]

private theorem sum_finSq_facesAt_nonexc {g : Graph} {v : Vertex}
    (pl : inv g) (hv : v ∈ g.vertices) (he : except g v = 0) :
    ∑ f ∈ (g.facesAt v).toFinset, finSq f = 2058 * quad g v := by
  have hd : (g.facesAt v).Nodup := mgp_dist_facesAt (inv_mgp pl) hv
  rw [← sum_map_eq_finset_sum hd]
  have hlt5 : ∀ f ∈ g.facesAt v, f.isFinal = true → f.vertices.length = 3 ∨ f.vertices.length = 4 := by
    intro f hf hff
    have hge3 := planeN4 pl (minGraphProps5 (inv_mgp pl) hv hf)
    have hnot5 : ¬ (5 ≤ f.vertices.length) := by
      intro h5
      have hm : f ∈ (g.facesAt v).filter (fun x => x.final && decide (5 ≤ x.vertices.length)) :=
        List.mem_filter.mpr ⟨hf, by simp [Face.final, hff, h5]⟩
      have hpos : 0 < except g v := List.length_pos_of_mem hm
      omega
    omega
  unfold quad finSq
  simp only [Face.final]
  generalize g.facesAt v = fs at hlt5 ⊢
  induction fs with
  | nil => simp
  | cons f rest ih =>
    have hih := ih (fun x hx => hlt5 x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases hff : f.isFinal with
    | false => simp [hih]
    | true =>
      rcases hlt5 f List.mem_cons_self hff with h3 | h4
      · have hb4 : (f.vertices.length == 4) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hsq3 : squanderFace f.vertices.length = 0 := by rw [h3]; rfl
        simp [hb4, hsq3, hih]
      · have hb4 : (f.vertices.length == 4) = true := beq_iff_eq.mpr h4
        have hsq4 : squanderFace f.vertices.length = 2058 := by rw [h4]; rfl
        simp [hb4, hsq4, hih]; omega

private theorem sum_finSq_triOrNf (fs : List Face) :
    ∑ f ∈ (fs.filter isTriOrNf).toFinset, finSq f = 0 := by
  apply Finset.sum_eq_zero
  intro f hf
  have htr := (List.mem_filter.mp (List.mem_toFinset.mp hf)).2
  unfold finSq
  unfold isTriOrNf at htr
  cases hff : f.isFinal with
  | false => simp
  | true =>
    simp only [hff, Bool.not_true, Bool.false_or, beq_iff_eq] at htr
    simp [htr]; rfl

private theorem b2RowInfoV2_mode_props {maxDeg nVert : Nat} {noNewExc : Bool} {s : VStatsV2}
    {mode rhs : Nat} (h : b2RowInfoV2 maxDeg noNewExc nVert s = (mode, rhs)) :
    (mode = 1 → s.e = 0) ∧ (mode = 2 → rhs = 6295) ∧ (mode = 0 ∨ mode = 1 ∨ mode = 2) := by
  unfold b2RowInfoV2 at h
  dsimp only at h
  generalize (if Nat.beq nVert 15 && !s.finV then
      (Nat.beq ((s.deg - s.t - s.q - s.e) - s.nNf3) 0, s.t + s.nNf3)
    else (s.finV, s.t)) = pr at h
  rcases pr with ⟨finV, t⟩
  dsimp only at h
  cases finV with
  | true =>
    simp only [↓reduceIte] at h
    split at h
    · rename_i he0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨fun _ => Nat.beq_eq.mp he0, fun hc => (by cases hc), Or.inr (Or.inl rfl)⟩
    · split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨fun hc => (by cases hc), fun _ => rfl, Or.inr (Or.inr rfl)⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨fun hc => (by cases hc), fun hc => (by cases hc), Or.inl rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i he0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨fun _ => Nat.beq_eq.mp he0, fun hc => (by cases hc), Or.inr (Or.inl rfl)⟩
    · split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨fun hc => (by cases hc), fun _ => rfl, Or.inr (Or.inr rfl)⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨fun hc => (by cases hc), fun hc => (by cases hc), Or.inl rfl⟩

theorem b2SingleFast_sound {p : Nat} {g : Graph} {v : Nat}
    (pl : inv g) (hm : maxFinalLen p g)
    (hchk : b2SingleFast p g v = true) :
    ∀ g', RTranCl (next_plane0 p) g g' → g'.final = true → ¬ tame g' := by
  intro g' hr hfin ht
  obtain ⟨w, adm, hwsum⟩ := ht.2.2.2.2.2
  obtain ⟨W, hW_sum, hW_fin, hW_at⟩ := weight_pullback_rtrancl pl hr w
  unfold b2SingleFast at hchk
  cases hge : Nat.ble g.countVertices v with
  | true => rw [hge] at hchk; simp at hchk
  | false =>
    rw [hge] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hv_lt : v < g.countVertices := by
      by_contra hc; have := Nat.ble_eq.mpr (show g.countVertices ≤ v by omega); rw [hge] at this; cases this
    have hv : v ∈ g.vertices := List.mem_range.mpr hv_lt
    rw [faceSquanderFast2_eq, faceSquanderFast_graph] at hchk
    set fsq := faceSquanderLowerBound g
    set maxDeg := maxDegOfFsq fsq
    set noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    set st := faceStatsV2 (faceListGet g.faceListAt v)
    obtain ⟨_, _, _, hs_q, hs_e, _, _, _⟩ := faceStatsV2_graph g v
    cases hrow_eq : b2RowInfoV2 maxDeg noNewExc g.countVertices st with
    | mk mode rhs =>
      rw [hrow_eq] at hchk; dsimp only at hchk
      have hrow := b2RowInfoV2_sound pl hm hr hfin ht adm hwsum hv
      dsimp only at hrow
      rw [hrow_eq] at hrow
      have hprops := b2RowInfoV2_mode_props hrow_eq
      have hhat := hW_at v hv
      have hd_g : g.faces.Nodup := minGraphProps11' (inv_mgp pl)
      have hd_at : (g.facesAt v).Nodup := mgp_dist_facesAt (inv_mgp pl) hv
      have hd_le_W : ∀ f ∈ g.faces, finSq f ≤ W f := by
        intro f hf
        unfold finSq
        cases hff : f.isFinal with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          obtain ⟨hfg', hWf⟩ := hW_fin f hf hff
          rw [hWf]; exact adm.1 f hfg'
      have hW_finset : ∑ f ∈ g.faces.toFinset, W f = (g'.faces.map w).sum := by
        rw [← sum_map_eq_finset_sum hd_g, hW_sum]
      have hfsq_finset : ∑ f ∈ g.faces.toFinset, finSq f = fsq := sum_finSq_faces pl
      by_cases hm1 : mode = 1
      · rw [if_pos (Nat.beq_eq.mpr hm1)] at hchk
        have hbound : 15410 + 2058 * quad g v ≤ fsq + rhs := hs_q ▸ Nat.ble_eq.mp hchk
        have he0 : except g v = 0 := hs_e.symm.trans (hprops.1 hm1)
        have hrhs_le : rhs ≤ ∑ f ∈ (g.facesAt v).toFinset, W f := by
          rw [← sum_map_eq_finset_sum hd_at]
          exact le_trans (hrow.1 hm1) hhat.1
        have hsub : (g.facesAt v).toFinset ⊆ g.faces.toFinset := fun f hf =>
          List.mem_toFinset.mpr (minGraphProps5 (inv_mgp pl) hv (List.mem_toFinset.mp hf))
        have hsub_sq := sum_finSq_facesAt_nonexc pl hv he0
        have hpart1 : fsq = (∑ f ∈ (g.facesAt v).toFinset, finSq f) +
            (∑ f ∈ g.faces.toFinset \ (g.facesAt v).toFinset, finSq f) := by
          rw [← hfsq_finset, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
        have hpart2 : ∑ f ∈ g.faces.toFinset, W f = (∑ f ∈ (g.facesAt v).toFinset, W f) +
            (∑ f ∈ g.faces.toFinset \ (g.facesAt v).toFinset, W f) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
        have hrest : ∑ f ∈ g.faces.toFinset \ (g.facesAt v).toFinset, finSq f ≤
            ∑ f ∈ g.faces.toFinset \ (g.facesAt v).toFinset, W f :=
          Finset.sum_le_sum (fun f hf => hd_le_W f (List.mem_toFinset.mp (Finset.mem_sdiff.mp hf).1))
        unfold squanderTarget at hwsum
        omega
      · rw [if_neg (by simp [(natBeq_false_iff _ _).mpr hm1])] at hchk
        by_cases hm2 : mode = 2
        · rw [if_pos (Nat.beq_eq.mpr hm2)] at hchk
          have hbound : 15410 ≤ fsq + 6295 := Nat.ble_eq.mp hchk
          have hrhs_eq : rhs = 6295 := hprops.2.1 hm2
          set T := ((g.facesAt v).filter isTriOrNf).toFinset
          have hrhs_le : 6295 ≤ ∑ f ∈ T, W f := by
            rw [← sum_map_eq_finset_sum (hd_at.filter _), ← hrhs_eq]
            exact le_trans (hrow.2 hm2) hhat.2
          have hsub : T ⊆ g.faces.toFinset := fun f hf =>
            List.mem_toFinset.mpr (minGraphProps5 (inv_mgp pl) hv
              (List.mem_filter.mp (List.mem_toFinset.mp hf)).1)
          have hT0 : ∑ f ∈ T, finSq f = 0 := sum_finSq_triOrNf (g.facesAt v)
          have hpart1 : fsq = ∑ f ∈ g.faces.toFinset \ T, finSq f := by
            have h := Finset.sum_union (f := finSq) (s₁ := T) (s₂ := g.faces.toFinset \ T) Finset.disjoint_sdiff
            rw [Finset.union_sdiff_of_subset hsub, hT0, Nat.zero_add] at h
            rw [← hfsq_finset, h]
          have hpart2 : ∑ f ∈ g.faces.toFinset, W f = (∑ f ∈ T, W f) + (∑ f ∈ g.faces.toFinset \ T, W f) := by
            rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
          have hrest : ∑ f ∈ g.faces.toFinset \ T, finSq f ≤ ∑ f ∈ g.faces.toFinset \ T, W f :=
            Finset.sum_le_sum (fun f hf => hd_le_W f (List.mem_toFinset.mp (Finset.mem_sdiff.mp hf).1))
          unfold squanderTarget at hwsum
          omega
        · rw [if_neg (by simp [(natBeq_false_iff _ _).mpr hm2])] at hchk
          cases hchk

private theorem anyFaceContains_false_spec {targetV : Nat} {onlyTriOrNf : Bool} {fs : List Face}
    (h : anyFaceContains targetV onlyTriOrNf fs = false) :
    ∀ f ∈ fs, (onlyTriOrNf = false ∨ isTriOrNf f = true) → targetV ∉ f.vertices := by
  induction fs with
  | nil => simp
  | cons f rest ih =>
    unfold anyFaceContains at h
    cases hc : ((!onlyTriOrNf || !f.isFinal || Nat.beq f.vertices.length 3) && natContains targetV f.vertices) with
    | true => rw [hc] at h; simp at h
    | false =>
      rw [hc] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      intro x hx hcond hmem
      rcases List.mem_cons.mp hx with rfl | hx
      · have hnc : natContains targetV x.vertices = true := (natContains_iff targetV x.vertices).mpr hmem
        have hpre : (!onlyTriOrNf || !x.isFinal || Nat.beq x.vertices.length 3) = true := by
          rcases hcond with h0 | ht
          · simp [h0]
          · unfold isTriOrNf at ht
            rcases Bool.or_eq_true_iff.mp ht with hnf | h3
            · simp [hnf]
            · simp [Nat.beq_eq.mpr (beq_iff_eq.mp h3)]
        rw [hpre, hnc] at hc; cases hc
      · exact ih h x hx hcond hmem

theorem b2PairFast_sound {p : Nat} {g : Graph} {u v : Nat}
    (pl : inv g) (hm : maxFinalLen p g)
    (hchk : b2PairFast p g u v = true) :
    ∀ g', RTranCl (next_plane0 p) g g' → g'.final = true → ¬ tame g' := by
  intro g' hr hfin ht
  obtain ⟨w, adm, hwsum⟩ := ht.2.2.2.2.2
  obtain ⟨W, hW_sum, hW_fin, hW_at⟩ := weight_pullback_rtrancl pl hr w
  unfold b2PairFast at hchk
  cases hbad : (Nat.ble g.countVertices u || Nat.ble g.countVertices v || Nat.beq u v) with
  | true => rw [hbad] at hchk; simp at hchk
  | false =>
    rw [hbad] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    obtain ⟨hbad1, huv_b⟩ := Bool.or_eq_false_iff.mp hbad
    obtain ⟨hu_b, hv_b⟩ := Bool.or_eq_false_iff.mp hbad1
    have hu_lt : u < g.countVertices := by
      by_contra hc; have := Nat.ble_eq.mpr (show g.countVertices ≤ u by omega); rw [hu_b] at this; cases this
    have hv_lt : v < g.countVertices := by
      by_contra hc; have := Nat.ble_eq.mpr (show g.countVertices ≤ v by omega); rw [hv_b] at this; cases this
    have hu : u ∈ g.vertices := List.mem_range.mpr hu_lt
    have hv : v ∈ g.vertices := List.mem_range.mpr hv_lt
    rw [faceSquanderFast2_eq, faceSquanderFast_graph] at hchk
    set fsq := faceSquanderLowerBound g
    set maxDeg := maxDegOfFsq fsq
    set noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    set s1 := faceStatsV2 (faceListGet g.faceListAt u)
    set s2 := faceStatsV2 (faceListGet g.faceListAt v)
    obtain ⟨_, _, _, hs1_q, hs1_e, _, _, _⟩ := faceStatsV2_graph g u
    obtain ⟨_, _, _, hs2_q, hs2_e, _, _, _⟩ := faceStatsV2_graph g v
    cases hr1_eq : b2RowInfoV2 maxDeg noNewExc g.countVertices s1 with
    | mk m1 r1 =>
      cases hr2_eq : b2RowInfoV2 maxDeg noNewExc g.countVertices s2 with
      | mk m2 r2 =>
        rw [hr1_eq, hr2_eq] at hchk; dsimp only at hchk
        cases hm0 : (Nat.beq m1 0 || Nat.beq m2 0) with
        | true => rw [hm0] at hchk; simp at hchk
        | false =>
          rw [hm0] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
          obtain ⟨hm1_nz_b, hm2_nz_b⟩ := Bool.or_eq_false_iff.mp hm0
          have hm1_nz : m1 ≠ 0 := (natBeq_false_iff _ _).mp hm1_nz_b
          have hm2_nz : m2 ≠ 0 := (natBeq_false_iff _ _).mp hm2_nz_b
          have hm1_12 : m1 = 1 ∨ m1 = 2 := by
            rcases (b2RowInfoV2_mode_props hr1_eq).2.2 with h0 | h12
            · exact absurd h0 hm1_nz
            · exact h12
          have hm2_12 : m2 = 1 ∨ m2 = 2 := by
            rcases (b2RowInfoV2_mode_props hr2_eq).2.2 with h0 | h12
            · exact absurd h0 hm2_nz
            · exact h12
          set onlyTri := Nat.beq m1 2 || Nat.beq m2 2
          cases hany : anyFaceContains v onlyTri (faceListGet g.faceListAt u) with
          | true => rw [hany] at hchk; simp at hchk
          | false =>
            rw [hany] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
            rw [faceListGet_eq_getD] at hany
            have hdisj_spec := anyFaceContains_false_spec hany
            have hbound : 15410 + (if Nat.beq m1 1 then 2058 * s1.q else 0) +
                (if Nat.beq m2 1 then 2058 * s2.q else 0) ≤ fsq + r1 + r2 := Nat.ble_eq.mp hchk
            set S1 : Finset Face :=
              if m1 = 1 then (g.facesAt u).toFinset else ((g.facesAt u).filter isTriOrNf).toFinset
            set S2 : Finset Face :=
              if m2 = 1 then (g.facesAt v).toFinset else ((g.facesAt v).filter isTriOrNf).toFinset
            have hS1_sub : S1 ⊆ g.faces.toFinset := by
              intro f hf; dsimp only [S1] at hf
              split at hf
              · exact List.mem_toFinset.mpr (minGraphProps5 (inv_mgp pl) hu (List.mem_toFinset.mp hf))
              · exact List.mem_toFinset.mpr (minGraphProps5 (inv_mgp pl) hu
                  (List.mem_filter.mp (List.mem_toFinset.mp hf)).1)
            have hS2_sub : S2 ⊆ g.faces.toFinset := by
              intro f hf; dsimp only [S2] at hf
              split at hf
              · exact List.mem_toFinset.mpr (minGraphProps5 (inv_mgp pl) hv (List.mem_toFinset.mp hf))
              · exact List.mem_toFinset.mpr (minGraphProps5 (inv_mgp pl) hv
                  (List.mem_filter.mp (List.mem_toFinset.mp hf)).1)
            have hdisj : Disjoint S1 S2 := by
              rw [Finset.disjoint_left]
              intro f hf1 hf2
              have hfu : f ∈ g.facesAt u := by
                dsimp only [S1] at hf1; split at hf1
                · exact List.mem_toFinset.mp hf1
                · exact (List.mem_filter.mp (List.mem_toFinset.mp hf1)).1
              have hfv : f ∈ g.facesAt v := by
                dsimp only [S2] at hf2; split at hf2
                · exact List.mem_toFinset.mp hf2
                · exact (List.mem_filter.mp (List.mem_toFinset.mp hf2)).1
              have hv_in_f : v ∈ f.vertices := minGraphProps6 (inv_mgp pl) hv hfv
              have hcond : onlyTri = false ∨ isTriOrNf f = true := by
                rcases hm1_12 with rfl | rfl
                · rcases hm2_12 with rfl | rfl
                  · left; rfl
                  · right
                    dsimp only [S2] at hf2; rw [if_neg (by omega)] at hf2
                    exact (List.mem_filter.mp (List.mem_toFinset.mp hf2)).2
                · right
                  dsimp only [S1] at hf1; rw [if_neg (by omega)] at hf1
                  exact (List.mem_filter.mp (List.mem_toFinset.mp hf1)).2
              exact hdisj_spec f hfu hcond hv_in_f
            have hrow1 := b2RowInfoV2_sound pl hm hr hfin ht adm hwsum hu
            dsimp only at hrow1
            rw [hr1_eq] at hrow1
            have hrow2 := b2RowInfoV2_sound pl hm hr hfin ht adm hwsum hv
            dsimp only at hrow2
            rw [hr2_eq] at hrow2
            have hW1 : r1 ≤ ∑ f ∈ S1, W f := by
              have hnd := mgp_dist_facesAt (inv_mgp pl) hu
              rcases hm1_12 with rfl | rfl
              · dsimp only [S1]; rw [if_pos rfl, ← sum_map_eq_finset_sum hnd]
                exact le_trans (hrow1.1 rfl) (hW_at u hu).1
              · dsimp only [S1]; rw [if_neg (by omega), ← sum_map_eq_finset_sum (hnd.filter _)]
                exact le_trans (hrow1.2 rfl) (hW_at u hu).2
            have hW2 : r2 ≤ ∑ f ∈ S2, W f := by
              have hnd := mgp_dist_facesAt (inv_mgp pl) hv
              rcases hm2_12 with rfl | rfl
              · dsimp only [S2]; rw [if_pos rfl, ← sum_map_eq_finset_sum hnd]
                exact le_trans (hrow2.1 rfl) (hW_at v hv).1
              · dsimp only [S2]; rw [if_neg (by omega), ← sum_map_eq_finset_sum (hnd.filter _)]
                exact le_trans (hrow2.2 rfl) (hW_at v hv).2
            have hsq1 : ∑ f ∈ S1, finSq f = if Nat.beq m1 1 then 2058 * s1.q else 0 := by
              rcases hm1_12 with rfl | rfl
              · dsimp only [S1]; rw [if_pos rfl, if_pos (by decide)]
                have he0 : except g u = 0 := hs1_e.symm.trans ((b2RowInfoV2_mode_props hr1_eq).1 rfl)
                rw [sum_finSq_facesAt_nonexc pl hu he0, hs1_q]
              · dsimp only [S1]; rw [if_neg (by omega), if_neg (by decide)]
                exact sum_finSq_triOrNf (g.facesAt u)
            have hsq2 : ∑ f ∈ S2, finSq f = if Nat.beq m2 1 then 2058 * s2.q else 0 := by
              rcases hm2_12 with rfl | rfl
              · dsimp only [S2]; rw [if_pos rfl, if_pos (by decide)]
                have he0 : except g v = 0 := hs2_e.symm.trans ((b2RowInfoV2_mode_props hr2_eq).1 rfl)
                rw [sum_finSq_facesAt_nonexc pl hv he0, hs2_q]
              · dsimp only [S2]; rw [if_neg (by omega), if_neg (by decide)]
                exact sum_finSq_triOrNf (g.facesAt v)
            have hUsub : S1 ∪ S2 ⊆ g.faces.toFinset := Finset.union_subset hS1_sub hS2_sub
            have hfsq_part : fsq = (∑ f ∈ S1, finSq f) + (∑ f ∈ S2, finSq f) +
                (∑ f ∈ g.faces.toFinset \ (S1 ∪ S2), finSq f) := by
              dsimp only [fsq]
              rw [← sum_finSq_faces pl, ← Finset.sum_union hdisj,
                  ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hUsub]
            have hW_part : ∑ f ∈ g.faces.toFinset, W f = (∑ f ∈ S1, W f) + (∑ f ∈ S2, W f) +
                (∑ f ∈ g.faces.toFinset \ (S1 ∪ S2), W f) := by
              rw [← Finset.sum_union hdisj, ← Finset.sum_union Finset.disjoint_sdiff,
                  Finset.union_sdiff_of_subset hUsub]
            have hrest : ∑ f ∈ g.faces.toFinset \ (S1 ∪ S2), finSq f ≤
                ∑ f ∈ g.faces.toFinset \ (S1 ∪ S2), W f := by
              apply Finset.sum_le_sum
              intro f hf
              have hfg := List.mem_toFinset.mp (Finset.mem_sdiff.mp hf).1
              unfold finSq
              cases hff : f.isFinal with
              | false => simp
              | true =>
                simp only [↓reduceIte]
                obtain ⟨hfg', hWf⟩ := hW_fin f hfg hff
                rw [hWf]; exact adm.1 f hfg'
            have hW_tot : ∑ f ∈ g.faces.toFinset, W f = (g'.faces.map w).sum := by
              rw [← sum_map_eq_finset_sum (minGraphProps11' (inv_mgp pl)), hW_sum]
            unfold squanderTarget at hwsum
            omega

private theorem buildActiveDualsV2_sound {maxDeg : Nat} {noNewExc : Bool} {g : Graph} {W : Face → Nat}
    (hrow : ∀ v ∈ g.vertices,
      let st := faceStatsV2 (faceListGet g.faceListAt v)
      let (mode, rhs) := b2RowInfoV2 maxDeg noNewExc g.countVertices st
      (mode = 1 → rhs ≤ ((g.facesAt v).map W).sum) ∧
      (mode = 2 → rhs ≤ (((g.facesAt v).filter isTriOrNf).map W).sum))
    (duals : List (Nat × Nat)) (acc : List (Nat × Nat × Bool)) (lhs0 : Nat)
    (active : List (Nat × Nat × Bool)) (lhs : Nat)
    (hacc_v : ∀ a ∈ acc, a.1 ∈ g.vertices)
    (hacc_le : lhs0 ≤ (acc.map (fun a => a.2.1 * ((if a.2.2 then (g.facesAt a.1).filter isTriOrNf else g.facesAt a.1).map W).sum)).sum)
    (hbuild : buildActiveDualsV2 maxDeg noNewExc g duals acc lhs0 = some (active, lhs)) :
    (∀ a ∈ active, a.1 ∈ g.vertices) ∧
    lhs ≤ (active.map (fun a => a.2.1 * ((if a.2.2 then (g.facesAt a.1).filter isTriOrNf else g.facesAt a.1).map W).sum)).sum := by
  induction duals generalizing acc lhs0 with
  | nil =>
    simp only [buildActiveDualsV2, Option.some.injEq, Prod.mk.injEq] at hbuild
    obtain ⟨rfl, rfl⟩ := hbuild
    exact ⟨hacc_v, hacc_le⟩
  | cons pr rest ih =>
    obtain ⟨v, y⟩ := pr
    unfold buildActiveDualsV2 at hbuild
    dsimp only at hbuild
    cases hge : Nat.ble g.countVertices v with
    | true => rw [hge] at hbuild; simp at hbuild
    | false =>
      rw [hge] at hbuild; simp only [Bool.false_eq_true, ↓reduceIte] at hbuild
      have hv_lt : v < g.countVertices := by
        by_contra hc; have := Nat.ble_eq.mpr (show g.countVertices ≤ v by omega); rw [hge] at this; cases this
      have hv : v ∈ g.vertices := List.mem_range.mpr hv_lt
      have hrv := hrow v hv
      dsimp only at hrv
      cases hbr : b2RowInfoV2 maxDeg noNewExc g.countVertices (faceStatsV2 (faceListGet g.faceListAt v)) with
      | mk mode rhs =>
        rw [hbr] at hbuild hrv; dsimp only at hbuild hrv
        by_cases hm1 : mode = 1
        · rw [if_pos (Nat.beq_eq.mpr hm1)] at hbuild
          refine ih ((v, y, false) :: acc) (lhs0 + y * rhs) ?_ ?_ hbuild
          · intro a ha; rcases List.mem_cons.mp ha with rfl | ha; exact hv; exact hacc_v a ha
          · simp only [List.map_cons, List.sum_cons, Bool.false_eq_true, ↓reduceIte]
            have h1 := Nat.mul_le_mul_left y (hrv.1 hm1)
            omega
        · rw [if_neg (by simp [(natBeq_false_iff _ _).mpr hm1])] at hbuild
          by_cases hm2 : mode = 2
          · rw [if_pos (Nat.beq_eq.mpr hm2)] at hbuild
            refine ih ((v, y, true) :: acc) (lhs0 + y * rhs) ?_ ?_ hbuild
            · intro a ha; rcases List.mem_cons.mp ha with rfl | ha; exact hv; exact hacc_v a ha
            · simp only [List.map_cons, List.sum_cons, ↓reduceIte]
              have h2 := Nat.mul_le_mul_left y (hrv.2 hm2)
              omega
          · rw [if_neg (by simp [(natBeq_false_iff _ _).mpr hm2])] at hbuild
            exact ih acc lhs0 hacc_v hacc_le hbuild

theorem b2FarkasCheckV2_sound_plane0 {p : Nat} {g : Graph} {D : Nat} {duals : List (Nat × Nat)}
    (pl : inv g) (hm : maxFinalLen p g)
    (hchk : b2FarkasCheckV2 p g D duals = true) :
    ∀ g', RTranCl (next_plane0 p) g g' → g'.final = true → ¬ tame g' := by
  intro g' hr hfin ht
  obtain ⟨w, adm, hwsum⟩ := ht.2.2.2.2.2
  obtain ⟨W, hW_sum, hW_fin, hW_at⟩ := weight_pullback_rtrancl pl hr w
  unfold b2FarkasCheckV2 at hchk
  cases hD0 : Nat.beq D 0 with
  | true => rw [hD0] at hchk; simp at hchk
  | false =>
    have hDpos : 0 < D := by have := (natBeq_false_iff _ _).mp hD0; omega
    rw [hD0] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    rw [faceSquanderFast2_eq, faceSquanderFast_graph] at hchk
    set fsq := faceSquanderLowerBound g
    set maxDeg := maxDegOfFsq fsq
    set noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    cases hbuild : buildActiveDualsV2 maxDeg noNewExc g duals [] 0 with
    | none => rw [hbuild] at hchk; simp at hchk
    | some pair =>
      obtain ⟨active, lhs0⟩ := pair
      rw [hbuild] at hchk; dsimp only at hchk
      rw [checkFacesDualFast_eq] at hchk
      cases hfaces : checkFacesDual D active g.faces lhs0 with
      | none => rw [hfaces] at hchk; simp at hchk
      | some lhs =>
        rw [hfaces] at hchk; dsimp only at hchk
        have hbound : squanderTarget * D ≤ lhs := Nat.ble_eq.mp hchk
        have hrow : ∀ v ∈ g.vertices,
            let st := faceStatsV2 (faceListGet g.faceListAt v)
            let (mode, rhs) := b2RowInfoV2 maxDeg noNewExc g.countVertices st
            (mode = 1 → rhs ≤ ((g.facesAt v).map W).sum) ∧
            (mode = 2 → rhs ≤ (((g.facesAt v).filter isTriOrNf).map W).sum) := by
          intro v hv
          have hri := b2RowInfoV2_sound pl hm hr hfin ht adm hwsum hv
          have hat := hW_at v hv
          exact ⟨fun h1 => le_trans (hri.1 h1) hat.1, fun h2 => le_trans (hri.2 h2) hat.2⟩
        obtain ⟨hact_v, hlhs0_le⟩ := buildActiveDualsV2_sound hrow duals [] 0 active lhs0
          (by simp) (by simp) hbuild
        have hswap := double_sum_active_eq (inv_mgp pl) W active hact_v
        have hvert : lhs0 ≤ (g.faces.map (fun f => faceDualSum f.vertices (isTriOrNf f) active 0 * W f)).sum :=
          hswap ▸ hlhs0_le
        obtain ⟨hc_le, hlhs_eq⟩ := checkFacesDual_sound D active g.faces lhs0 lhs hfaces
        have hd_le : ∀ f ∈ g.faces,
            (if f.isFinal then squanderFace f.vertices.length else 0) ≤ W f := by
          intro f hf
          cases hff : f.isFinal with
          | false => simp
          | true =>
            simp only [↓reduceIte]
            obtain ⟨hfg', hWf⟩ := hW_fin f hf hff
            rw [hWf]; exact adm.1 f hfg'
        have htarget : squanderTarget ≤ (g.faces.map W).sum :=
          farkas_algebra_sound hDpos hc_le hd_le hvert (hlhs_eq ▸ hbound)
        omega

theorem b2FarkasCheckForPolyV2_sound_plane0 {p k k0 : Nat} {g c g' : Graph} {f : Face} {v : Vertex}
    {D : Nat} {duals : List (Nat × Nat)}
    (pl : inv g) (hm : maxFinalLen p g)
    (hf : f ∈ g.faces) (hfin : f.isFinal = false) (hv : v ∈ f.vertices)
    (hk0 : 3 ≤ k0) (hkk0 : k0 ≤ k)
    (hc_gen : c ∈ generatePolygon k v f g)
    (hc_np0 : c ∈ next_plane0 p g)
    (hr_cg' : RTranCl (next_plane0 p) c g') (hg'fin : g'.final = true) (ht : tame g') :
    b2FarkasCheckForPolyV2 p g f (squanderFaceFast k0) D duals = false := by
  by_contra htrue
  have hchk : b2FarkasCheckForPolyV2 p g f (squanderFaceFast k0) D duals = true := by
    cases h : b2FarkasCheckForPolyV2 p g f (squanderFaceFast k0) D duals
    · exact absurd h htrue
    · rfl
  have mgp := inv_mgp pl
  have plc : inv c := inv_inv_next_plane0 g c hc_np0 pl
  have hr_gg' : RTranCl (next_plane0 p) g g' := RTranCl.succs hc_np0 hr_cg'
  obtain ⟨w, adm, hwsum⟩ := ht.2.2.2.2.2
  obtain ⟨f_new, hf_new_in, hf_new_not, hf_new_len⟩ :=
    genPoly_new_face hc_gen mgp (List.mem_filter.mpr ⟨hf, by simp [Face.final, hfin]⟩) hv (by omega)
  have hf_new_faces : f_new ∈ c.faces := (List.mem_filter.mp hf_new_in).1
  have hf_new_fin : f_new.final = true := (List.mem_filter.mp hf_new_in).2
  have hf_new_not_g : f_new ∉ g.faces := fun hmem =>
    hf_new_not (List.mem_filter.mpr ⟨hmem, hf_new_fin⟩)
  obtain ⟨W1, hW1_sum, hW1_fin, hW1_at⟩ := weight_pullback_rtrancl plc hr_cg' w
  have hc_gen_mem := hc_gen
  simp only [generatePolygon, List.mem_map, List.mem_filter] at hc_gen_mem
  obtain ⟨_, ⟨is, ⟨his, hndup⟩, rfl⟩, hc_eq⟩ := hc_gen_mem
  have hd := minGraphProps3 mgp hf
  have hf2 := minGraphProps2 mgp hf
  have hlen_is : is.length = k := enumerator_length2 his (by omega)
  have hincr : incrIndexList is is.length f.vertices.length := by
    have h := enumerator_correctness (by omega) (by omega) his; rwa [← hlen_is] at h
  have hndup' : containsDuplicateEdge g f v is ≠ true := by
    intro h; rw [h] at hndup; simp at hndup
  have hf_nf : f ∈ nonFinals g := List.mem_filter.mpr ⟨hf, by simp [Face.final, hfin]⟩
  have hpre_full : pre_subdivFace g f v (indexToVertexList f v is) :=
    pre_subdivFace_indexToVertexList mgp hf_nf hv his hndup' (by omega)
  have hpre_sf' : pre_subdivFace' g f v (indexToVertexList f v is).head!.get! 0
      (indexToVertexList f v is).tail := by
    obtain ⟨hne, hhd0, _, _⟩ := incrIndexList_props hincr
    cases is with
    | nil => exact absurd rfl hne
    | cons i0 ks =>
      simp only [List.head!_cons] at hhd0; subst hhd0
      have h1 : pre_subdivFace g f v (some (f.nextVertices 0 v) ::
          hideDupsRec (f.nextVertices 0 v) (ks.map (fun k => f.nextVertices k v))) := by
        simpa [indexToVertexList, hideDups] using hpre_full
      have h2 := pre_subdivFace_pre_subdivFace' hv h1
      simpa [indexToVertexList, hideDups, Face.nextVertices] using h2
  obtain ⟨W, hW_sum_c, hW_other, hW_at_c⟩ :=
    PullbackRel_subdivFace_exact_other mgp hpre_sf' hf W1
  rw [← subdivFace, hc_eq] at hW_sum_c hW_other hW_at_c
  have hWf_ge : W1 f_new ≤ W f := by
    have hnd_g := minGraphProps11' mgp
    have hnd_c := minGraphProps11' (inv_mgp plc)
    rw [sum_map_eq_finset_sum hnd_g, sum_map_eq_finset_sum hnd_c] at hW_sum_c
    set S := g.faces.toFinset.erase f
    have hsub : insert f_new S ⊆ c.faces.toFinset := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact List.mem_toFinset.mpr hf_new_faces
      · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
        exact List.mem_toFinset.mpr (hW_other x (List.mem_toFinset.mp hmem) hne).1
    have hf_new_not_S : f_new ∉ S := fun hm =>
      hf_new_not_g (List.mem_toFinset.mp (Finset.mem_erase.mp hm).2)
    have hsum_le : ∑ x ∈ insert f_new S, W1 x ≤ ∑ x ∈ c.faces.toFinset, W1 x :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_insert hf_new_not_S] at hsum_le
    have hS_eq : ∑ x ∈ S, W1 x = ∑ x ∈ S, W x := by
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
      exact (hW_other x (List.mem_toFinset.mp hmem) hne).2.symm
    have hg_split : ∑ x ∈ S, W x + W f = ∑ x ∈ g.faces.toFinset, W x :=
      Finset.sum_erase_add g.faces.toFinset W (List.mem_toFinset.mpr hf)
    omega
  obtain ⟨hf_new_g', hW1_fnew⟩ := hW1_fin f_new hf_new_faces hf_new_fin
  have hWf_lb : squanderFace k0 ≤ W f := by
    have h1 : squanderFace k0 ≤ squanderFace k := squanderFace_mono hk0 hkk0
    have h2 : squanderFace f_new.vertices.length ≤ w f_new := adm.1 f_new hf_new_g'
    rw [hf_new_len] at h2
    omega
  have hW_sum : (g.faces.map W).sum = (g'.faces.map w).sum := hW_sum_c.trans hW1_sum
  unfold b2FarkasCheckForPolyV2 at hchk
  cases hD0 : Nat.beq D 0 with
  | true => rw [hD0] at hchk; simp at hchk
  | false =>
    have hDpos : 0 < D := by have := (natBeq_false_iff _ _).mp hD0; omega
    rw [hD0] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    rw [faceSquanderFast2_eq, faceSquanderFast_graph] at hchk
    set fsq := faceSquanderLowerBound g
    set maxDeg := maxDegOfFsq fsq
    set noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    cases hbuild : buildActiveDualsV2 maxDeg noNewExc g duals [] 0 with
    | none => rw [hbuild] at hchk; simp at hchk
    | some pair =>
      obtain ⟨active, lhs0⟩ := pair
      rw [hbuild] at hchk; dsimp only at hchk
      cases hfaces : checkFacesDualPoly D active f.vertices (squanderFaceFast k0) g.faces lhs0 with
      | none => rw [hfaces] at hchk; simp at hchk
      | some lhs =>
        rw [hfaces] at hchk; dsimp only at hchk
        have hbound : squanderTarget * D ≤ lhs := Nat.ble_eq.mp hchk
        have hrow : ∀ u ∈ g.vertices,
            let st := faceStatsV2 (faceListGet g.faceListAt u)
            let (mode, rhs) := b2RowInfoV2 maxDeg noNewExc g.countVertices st
            (mode = 1 → rhs ≤ ((g.facesAt u).map W).sum) ∧
            (mode = 2 → rhs ≤ (((g.facesAt u).filter isTriOrNf).map W).sum) := by
          intro u hu
          have hri := b2RowInfoV2_sound pl hm hr_gg' hg'fin ht adm hwsum hu
          have hu_c : u ∈ c.vertices := rtrancl_vertices_subset pl (RTranCl.succs hc_np0 RTranCl.refl) u hu
          have hat1 := hW1_at u hu_c
          have hat2 := hW_at_c u hu
          exact ⟨fun h1 => le_trans (hri.1 h1) (le_trans hat1.1 hat2.1),
                 fun h2 => le_trans (hri.2 h2) (le_trans hat1.2 hat2.2)⟩
        obtain ⟨hact_v, hlhs0_le⟩ := buildActiveDualsV2_sound hrow duals [] 0 active lhs0
          (by simp) (by simp) hbuild
        have hswap := double_sum_active_eq mgp W active hact_v
        have hvert : lhs0 ≤ (g.faces.map (fun x => faceDualSum x.vertices (isTriOrNf x) active 0 * W x)).sum :=
          hswap ▸ hlhs0_le
        obtain ⟨hc_le, hlhs_eq⟩ := checkFacesDualPoly_sound D active f.vertices (squanderFaceFast k0)
          g.faces lhs0 lhs hfaces
        have hd_le : ∀ x ∈ g.faces,
            (if x.isFinal then squanderFace x.vertices.length
             else if listNatEqFast x.vertices f.vertices then squanderFaceFast k0 else 0) ≤ W x := by
          intro x hx
          cases hxf : x.isFinal with
          | true =>
            simp only [↓reduceIte]
            have hxf_ne : x ≠ f := fun e => by rw [e, hfin] at hxf; cases hxf
            obtain ⟨hxc, hWx⟩ := hW_other x hx hxf_ne
            obtain ⟨hxg', hW1x⟩ := hW1_fin x hxc hxf
            rw [hWx, hW1x]; exact adm.1 x hxg'
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases heqv : listNatEqFast x.vertices f.vertices with
            | false => simp
            | true =>
              simp only [↓reduceIte, squanderFaceFast_eq]
              have hvs_eq : x.vertices = f.vertices := (listNatEqFast_iff _ _).mp heqv
              have hxeqf : x = f := by cases x; cases f; simp_all
              subst hxeqf; exact hWf_lb
        have htarget : squanderTarget ≤ (g.faces.map W).sum :=
          farkas_algebra_sound hDpos hc_le hd_le hvert (hlhs_eq ▸ hbound)
        omega

/-! ### 7. `enhPre` (`projDegExceedsV2`) Soundness -/

theorem bdStatV2Aux_spec (fs : List Face) (deg0 q0 e0 nNf0 : Nat) :
    let st := bdStatV2Aux fs deg0 q0 e0 nNf0
    st.deg = deg0 + fs.length ∧
    st.q = q0 + (fs.filter (fun f => f.final && (f.vertices.length == 4))).length ∧
    st.e = e0 + (fs.filter (fun f => f.final && decide (5 ≤ f.vertices.length))).length ∧
    st.only1Nf = Nat.beq (nNf0 + (fs.filter (fun f => !f.isFinal)).length) 1 := by
  simp only [Face.final]
  induction fs generalizing deg0 q0 e0 nNf0 with
  | nil => simp [bdStatV2Aux]
  | cons f rest ih =>
    unfold bdStatV2Aux
    dsimp only
    cases hfin : f.isFinal with
    | true =>
      simp only [↓reduceIte, hfin, Bool.true_and, List.length_cons, List.filter_cons,
        Bool.not_true, Bool.false_eq_true]
      by_cases h4 : f.vertices.length = 4
      · have hb4 : Nat.beq f.vertices.length 4 = true := Nat.beq_eq.mpr h4
        have hbe4 : (f.vertices.length == 4) = true := beq_iff_eq.mpr h4
        have hge5 : decide (5 ≤ f.vertices.length) = false := decide_eq_false (by omega)
        rw [if_pos hb4]
        have hih := ih (deg0 + 1) (q0 + 1) e0 nNf0
        simp only [hbe4, hge5, ↓reduceIte, Bool.false_eq_true, List.length_cons] at hih ⊢
        exact ⟨by omega, by omega, by omega, hih.2.2.2⟩
      · have hb4 : Nat.beq f.vertices.length 4 = false := (natBeq_false_iff _ _).mpr h4
        have hbe4 : (f.vertices.length == 4) = false := beq_eq_false_iff_ne.mpr h4
        rw [if_neg (by simp [hb4])]
        by_cases h5 : 5 ≤ f.vertices.length
        · have hb5 : Nat.ble 5 f.vertices.length = true := Nat.ble_eq.mpr h5
          have hge5 : decide (5 ≤ f.vertices.length) = true := decide_eq_true h5
          rw [if_pos hb5]
          have hih := ih (deg0 + 1) q0 (e0 + 1) nNf0
          simp only [hbe4, hge5, ↓reduceIte, Bool.false_eq_true, List.length_cons] at hih ⊢
          exact ⟨by omega, by omega, by omega, hih.2.2.2⟩
        · have hb5 : Nat.ble 5 f.vertices.length = false := by
            cases hb : Nat.ble 5 f.vertices.length; rfl; exact absurd (Nat.ble_eq.mp hb) h5
          have hge5 : decide (5 ≤ f.vertices.length) = false := decide_eq_false h5
          rw [if_neg (by simp [hb5])]
          have hih := ih (deg0 + 1) q0 e0 nNf0
          simp only [hbe4, hge5, ↓reduceIte, Bool.false_eq_true] at hih ⊢
          exact ⟨by omega, by omega, by omega, hih.2.2.2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hfin, Bool.false_and, List.length_cons,
        List.filter_cons, Bool.not_false]
      have hih := ih (deg0 + 1) q0 e0 (nNf0 + 1)
      have hsum : nNf0 + 1 + (rest.filter (fun f => !f.isFinal)).length =
          nNf0 + ((rest.filter (fun f => !f.isFinal)).length + 1) := by omega
      exact ⟨by omega, by omega, by omega, hsum ▸ hih.2.2.2⟩

theorem bdStatGetV2_buildBdStatsV2 (g : Graph) (bvs : List Vertex) (pos : Nat) (hpos : pos < bvs.length) :
    let u := natGet bvs pos
    let st := bdStatGetV2 (buildBdStatsV2 g bvs) pos
    st.deg = degree g u ∧
    st.q = quad g u ∧
    st.e = except g u ∧
    st.only1Nf = Nat.beq ((g.facesAt u).filter (fun f => !f.isFinal)).length 1 := by
  induction bvs generalizing pos with
  | nil => simp at hpos
  | cons u us ih =>
    cases pos with
    | zero =>
      simp only [buildBdStatsV2, bdStatGetV2, natGet, faceListGet_eq_getD]
      have h := bdStatV2Aux_spec (g.facesAt u) 0 0 0 0
      simpa [degree, quad, except, Graph.facesAt] using h
    | succ k =>
      simp only [buildBdStatsV2, bdStatGetV2, natGet]
      exact ih k (by simpa using hpos)

private theorem mem_between_of_nextVertex_chain {f : Face} {bvs : List Vertex}
    (hd : f.vertices.Nodup) (hbnd : bvs.Nodup)
    {a b : Nat} (hab : a < b) (hb : b < bvs.length)
    (hchain : ∀ j (hj : j + 1 < bvs.length), a ≤ j → j < b →
      bvs[j]'(by omega) ∈ f.vertices ∧
      f.nextVertex (bvs[j]'(by omega)) = bvs[j + 1]'hj)
    (hb_mem : bvs[b]'hb ∈ f.vertices) :
    ∀ y ∈ between f.vertices (bvs[a]'(by omega)) (bvs[b]'hb),
      ∃ j, a < j ∧ j < b ∧ y = natGet bvs j := by
  obtain ⟨d, hd_eq⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  induction d generalizing b with
  | zero =>
    subst hd_eq
    have h1 := hchain a (by omega) (le_refl _) (by omega)
    rw [← h1.2]
    have hempty : between f.vertices (bvs[a]'(by omega)) (f.nextVertex (bvs[a]'(by omega))) = [] :=
      between_next_empty hd
    rw [hempty]
    intro y hy; cases hy
  | succ d ih =>
    subst hd_eq
    set b0 := a + 1 + d
    have hb0_lt : b0 < bvs.length := by omega
    have hstep := hchain b0 (by omega) (by omega) (by omega)
    have ha_mem : bvs[a]'(by omega) ∈ f.vertices := (hchain a (by omega) (le_refl _) (by omega)).1
    have hne : bvs[a]'(by omega) ≠ bvs[b0]'hb0_lt := fun e => by
      have hfin_eq : (⟨a, by omega⟩ : Fin bvs.length) = ⟨b0, hb0_lt⟩ :=
        List.nodup_iff_injective_getElem.mp hbnd e
      have : a = b0 := congrArg Fin.val hfin_eq
      omega
    have hpre_b : pre_between f.vertices (bvs[a]'(by omega)) (bvs[b0]'hb0_lt) :=
      ⟨hd, ha_mem, hstep.1, hne⟩
    have hbn := between_nextElem hpre_b
    have hnv_eq : nextElem f.vertices f.vertices.head! (bvs[b0]'hb0_lt) = bvs[a + 1 + (d + 1)]'hb := hstep.2
    rw [hnv_eq] at hbn
    intro y hy
    rw [hbn, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · obtain ⟨j, h1, h2, rfl⟩ := ih (by omega) hb0_lt
        (fun j hj hja hjb => hchain j hj hja (by omega)) hstep.1 rfl y hy
      exact ⟨j, h1, by omega, rfl⟩
    · refine ⟨b0, by omega, by omega, ?_⟩
      rw [List.getElem_eq_getD (0 : Nat), ← natGet_eq_getD]

private theorem splitFace_finals_mem_iff {g : Graph} {u w : Vertex} {f : Face} {ws : List Vertex}
    (mgp : minGraphProps g) (hfin : f.isFinal = false) (z : Face) :
    z ∈ finals (splitFace g u w f ws).2.2 ↔ z ∈ finals g := by
  have hnd := minGraphProps11' mgp
  set sf := splitFace g u w f ws
  set f₁ := sf.1
  set f₂ := sf.2.1
  have hf1_fin : f₁.isFinal = false := rfl
  have hf2_fin : f₂.isFinal = false := rfl
  unfold finals
  simp only [List.mem_filter, Face.final]
  constructor
  · rintro ⟨hz, hzfin⟩
    change z ∈ replace f [f₂] g.faces ++ [f₁] at hz
    rcases List.mem_append.mp hz with hz1 | hz2
    · rcases replace_mem_iff f [f₂] g.faces hnd z hz1 with h1 | ⟨h2, _⟩
      · rcases List.mem_singleton.mp h1 with rfl; rw [hf2_fin] at hzfin; cases hzfin
      · exact ⟨h2, hzfin⟩
    · rcases List.mem_singleton.mp hz2 with rfl; rw [hf1_fin] at hzfin; cases hzfin
  · rintro ⟨hz, hzfin⟩
    refine ⟨?_, hzfin⟩
    change z ∈ replace f [f₂] g.faces ++ [f₁]
    apply List.mem_append_left
    have hne : z ≠ f := fun e => by rw [e, hfin] at hzfin; cases hzfin
    clear * - hz hne
    generalize g.faces = fs at hz ⊢
    induction fs with
    | nil => cases hz
    | cons a as ih =>
      unfold replace
      by_cases haf : a = f
      · subst haf
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact absurd rfl hne
        · simp [hz']
      · rcases List.mem_cons.mp hz with rfl | hz'
        · simp [beq_eq_false_iff_ne.mpr haf]
        · simp [beq_eq_false_iff_ne.mpr haf, ih hz']

private theorem subdivFace'_unique_new_final {v0 : Vertex} :
    ∀ {g : Graph} {f : Face} {u : Vertex} {n : Nat} {ovs : List (Option Vertex)},
      minGraphProps g → pre_subdivFace' g f v0 u n ovs → f ∈ g.faces → f.isFinal = false →
      ∀ f1 f2, f1 ∈ finals (subdivFace' g f u n ovs) → f1 ∉ finals g →
               f2 ∈ finals (subdivFace' g f u n ovs) → f2 ∉ finals g → f1 = f2 := by
  intro g f u n ovs
  induction ovs generalizing g f u n with
  | nil =>
    intro mgp _ _ _ f1 f2 h1 h1n h2 h2n
    rw [subdivFace'_nil] at h1 h2
    have hnd := minGraphProps11' mgp
    have heq1 : f1 = setFinal f := by
      have hm := List.mem_filter.mp h1
      rcases replace_mem_iff f [setFinal f] g.faces hnd f1 hm.1 with ha | ⟨hb, _⟩
      · exact List.mem_singleton.mp ha
      · exact absurd (List.mem_filter.mpr ⟨hb, hm.2⟩) h1n
    have heq2 : f2 = setFinal f := by
      have hm := List.mem_filter.mp h2
      rcases replace_mem_iff f [setFinal f] g.faces hnd f2 hm.1 with ha | ⟨hb, _⟩
      · exact List.mem_singleton.mp ha
      · exact absurd (List.mem_filter.mpr ⟨hb, hm.2⟩) h2n
    exact heq1.trans heq2.symm
  | cons ov rest ih =>
    intro mgp hpre hf hfin f1 f2 h1 h1n h2 h2n
    cases ov with
    | none =>
      rw [subdivFace'_cons_none] at h1 h2
      exact ih mgp (pre_subdivFace'_None hpre) hf hfin f1 f2 h1 h1n h2 h2n
    | some w =>
      rw [subdivFace'_cons_some] at h1 h2
      by_cases hadj : (f.nextVertex u == w && n == 0) = true
      · rw [if_pos hadj] at h1 h2
        have hn0 : n = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hadj).2
        subst hn0
        exact ih mgp (pre_subdivFace'_Some2 hpre) hf hfin f1 f2 h1 h1n h2 h2n
      · rw [if_neg hadj] at h1 h2
        have hnext : f.nextVertex u = w → n ≠ 0 := by intro h1' h2'; apply hadj; rw [h1', h2']; simp
        have hsubg : ∀ y ∈ f.vertices, y ∈ g.vertices := fun y hy => minGraphProps9 mgp hf hy
        have hpre_sf := pre_subdivFace'_preFaceDiv hpre hf hnext hsubg
        have mgp1 := splitFace_holds_minGraphProps hpre_sf mgp
        have hf2 := splitFace_add_f21' (v := u) (a := w) (nvl := List.range' g.countVertices n) hf
        have hpre1 := pre_subdivFace'_Some1 hpre hf hnext hsubg rfl rfl
        have h1n' : f1 ∉ finals (splitFace g u w f (List.range' g.countVertices n)).2.2 :=
          fun hm => h1n ((splitFace_finals_mem_iff mgp hfin f1).mp hm)
        have h2n' : f2 ∉ finals (splitFace g u w f (List.range' g.countVertices n)).2.2 :=
          fun hm => h2n ((splitFace_finals_mem_iff mgp hfin f2).mp hm)
        exact ih mgp1 hpre1 hf2 rfl f1 f2 h1 h1n' h2 h2n'

private theorem subdivFace'_vertex_on_final {f0 : Face} {v0 : Vertex}
    (hd0 : f0.vertices.Nodup) (hv0 : v0 ∈ f0.vertices) :
    let bvs := buildBvs f0 v0
    ∀ {g : Graph} {f : Face} {prevIdx n : Nat} {ks : List Nat} {x : Vertex},
      minGraphProps g → f ∈ g.faces → f.isFinal = false →
      prevIdx < f0.vertices.length →
      (∀ k ∈ ks, prevIdx ≤ k ∧ k < f0.vertices.length) →
      ks.Pairwise (· ≤ ·) →
      x ∈ g.vertices → x ∈ f.vertices →
      (∀ j, j < f0.vertices.length → prevIdx ≤ j → x ≠ natGet bvs j) →
      pre_subdivFace' g f v0 (f0.nextVertices prevIdx v0) n
        (hideDupsRec (f0.nextVertices prevIdx v0) (ks.map (fun k => f0.nextVertices k v0))) →
      (∀ j (hj : j + 1 < f0.vertices.length), prevIdx ≤ j →
        bvs[j]'(by rw [buildBvs_length hv0]; omega) ∈ f.vertices ∧
        f.nextVertex (bvs[j]'(by rw [buildBvs_length hv0]; omega)) =
          bvs[j + 1]'(by rw [buildBvs_length hv0]; omega)) →
      let c := subdivFace' g f (f0.nextVertices prevIdx v0) n
        (hideDupsRec (f0.nextVertices prevIdx v0) (ks.map (fun k => f0.nextVertices k v0)))
      degree c x = degree g x ∧
      ((g.facesAt x).filter (fun z => !z.isFinal) = [f] → finalVertex c x = true) ∧
      ∃ f_new ∈ finals c, f_new ∉ finals g ∧ x ∈ f_new.vertices := by
  intro bvs g f prevIdx n ks
  have hbvs_len : bvs.length = f0.vertices.length := buildBvs_length hv0
  have hbvs_nd : bvs.Nodup := buildBvs_nodup hd0 hv0
  induction ks generalizing g f prevIdx n with
  | nil =>
    intro x mgp hf hfin hprev_lt _ _ hx hxf _ hpre _
    simp only [List.map_nil, hideDupsRec, subdivFace'_nil]
    have hx_lt : x < g.faceListAt.length := (minGraphProps4 mgp).symm ▸ List.mem_range.mp hx
    have hdeg := degree_makeFaceFinal f g x hx_lt
    have hfinV : (g.facesAt x).filter (fun z => !z.isFinal) = [f] → finalVertex (makeFaceFinal f g) x = true := by
      intro hfilt
      unfold finalVertex
      rw [makeFaceFinal_facesAt_eq f g x hx_lt]
      have hall : ∀ xs : List Face, xs.filter (fun z => !z.isFinal) = [f] →
          (replace f [setFinal f] xs).all Face.final = true := by
        intro xs hxs
        induction xs with
        | nil => simp at hxs
        | cons a as iha =>
          unfold replace
          simp only [List.filter_cons] at hxs
          by_cases haf : a = f
          · subst haf
            simp only [beq_self_eq_true, ↓reduceIte, List.singleton_append, List.all_cons,
              Face.final, setFinal, Bool.true_and]
            simp only [hfin, Bool.not_false, ↓reduceIte, List.cons.injEq] at hxs
            rw [List.all_eq_true]
            intro z hz
            cases hzf : z.isFinal with
            | true => exact hzf
            | false =>
              have hm : z ∈ as.filter (fun y => !y.isFinal) := List.mem_filter.mpr ⟨hz, by simp [hzf]⟩
              rw [hxs.2] at hm; cases hm
          · simp only [beq_eq_false_iff_ne.mpr haf, Bool.false_eq_true, ↓reduceIte, List.all_cons]
            cases ha : a.isFinal with
            | false =>
              simp only [ha, Bool.not_false, ↓reduceIte, List.cons.injEq] at hxs
              exact absurd hxs.1 haf
            | true =>
              simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hxs
              simp [Face.final, ha, iha hxs]
      exact hall _ hfilt
    have hsf_in : setFinal f ∈ finals (makeFaceFinal f g) :=
      (set_finals_makeFaceFinal (minGraphProps11' mgp) hf).mpr (Or.inl rfl)
    have hsf_not : setFinal f ∉ finals g := setFinal_notin_finals hf hfin mgp
    exact ⟨hdeg, hfinV, setFinal f, hsf_in, hsf_not, hxf⟩
  | cons k ks ih =>
    intro x mgp hf hfin hprev_lt hbounds hpw hx hxf hx_ne hpre hchain
    have hk_ge : prevIdx ≤ k := (hbounds k List.mem_cons_self).1
    have hk_lt : k < f0.vertices.length := (hbounds k List.mem_cons_self).2
    have hks_bounds : ∀ y ∈ ks, k ≤ y ∧ y < f0.vertices.length := fun y hy =>
      ⟨(List.pairwise_cons.mp hpw).1 y hy, (hbounds y (List.mem_cons_of_mem _ hy)).2⟩
    have hks_pw : ks.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
    simp only [List.map_cons, hideDupsRec, subdivFace']
    by_cases hkeq : k = prevIdx
    · subst hkeq
      simp only [beq_self_eq_true, ↓reduceIte]
      simp only [List.map_cons, hideDupsRec, beq_self_eq_true, ↓reduceIte] at hpre
      exact ih mgp hf hfin hprev_lt hks_bounds hks_pw hx hxf hx_ne (pre_subdivFace'_None hpre) hchain
    · have hne_v : f0.nextVertices prevIdx v0 ≠ f0.nextVertices k v0 := fun e =>
        hkeq (nextVertices_inj_lt hd0 hv0 hprev_lt hk_lt e).symm
      have hvb : (f0.nextVertices prevIdx v0 == f0.nextVertices k v0) = false :=
        beq_eq_false_iff_ne.mpr hne_v
      rw [hvb]; simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [List.map_cons, hideDupsRec, hvb, Bool.false_eq_true, ↓reduceIte] at hpre
      have hprev_lt_k : prevIdx < k := by omega
      have hx_ne_k : ∀ j (hj : j < f0.vertices.length), k ≤ j → x ≠ natGet bvs j :=
        fun j hj hkj => hx_ne j hj (by omega)
      by_cases hadj : (f.nextVertex (f0.nextVertices prevIdx v0) == f0.nextVertices k v0 && n == 0) = true
      · rw [if_pos hadj]
        have hn0 : n = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hadj).2
        subst hn0
        exact ih mgp hf hfin hk_lt hks_bounds hks_pw hx hxf hx_ne_k (pre_subdivFace'_Some2 hpre)
          (fun j hj hkj => hchain j hj (by omega))
      · rw [if_neg hadj]
        have hnext_cond : f.nextVertex (f0.nextVertices prevIdx v0) = f0.nextVertices k v0 → n ≠ 0 := by
          intro h1 h2; apply hadj; rw [h1, h2]; simp
        have hsubg : ∀ y ∈ f.vertices, y ∈ g.vertices := fun y hy => minGraphProps9 mgp hf hy
        have hpre_sf := pre_subdivFace'_preFaceDiv hpre hf hnext_cond hsubg
        have hpre_sf_copy := hpre_sf
        obtain ⟨_, _, _, _, hws_disj, _, hu_f, hw_f, hne_uw, _⟩ := hpre_sf_copy
        set g' := (splitFace g (f0.nextVertices prevIdx v0) (f0.nextVertices k v0) f (List.range' g.countVertices n)).2.2
        set f₂ := (splitFace g (f0.nextVertices prevIdx v0) (f0.nextVertices k v0) f (List.range' g.countVertices n)).2.1
        have mgp' := splitFace_holds_minGraphProps hpre_sf mgp
        have hf2 := splitFace_add_f21' (v := f0.nextVertices prevIdx v0) (a := f0.nextVertices k v0)
          (nvl := List.range' g.countVertices n) hf
        have hpre' := pre_subdivFace'_Some1 hpre hf hnext_cond hsubg rfl rfl
        have hb_prev : bvs[prevIdx]'(by omega) = f0.nextVertices prevIdx v0 := by
          rw [List.getElem_eq_getD (0 : Nat), ← natGet_eq_getD, natGet_buildBvs hd0 hv0 hprev_lt]
        have hb_k : bvs[k]'(by omega) = f0.nextVertices k v0 := by
          rw [List.getElem_eq_getD (0 : Nat), ← natGet_eq_getD, natGet_buildBvs hd0 hv0 hk_lt]
        have hnd_f : f.vertices.Nodup := minGraphProps3 mgp hf
        have hx_ne_u : x ≠ f0.nextVertices prevIdx v0 := by
          rw [← natGet_buildBvs hd0 hv0 hprev_lt]; exact hx_ne prevIdx hprev_lt (le_refl _)
        have hx_ne_w : x ≠ f0.nextVertices k v0 := by
          rw [← natGet_buildBvs hd0 hv0 hk_lt]; exact hx_ne k hk_lt (by omega)
        have hx_not_vs1 : x ∉ between f.vertices (f0.nextVertices prevIdx v0) (f0.nextVertices k v0) := by
          intro hmem
          rw [← hb_prev, ← hb_k] at hmem
          obtain ⟨j, hja, hjb, hxj⟩ := mem_between_of_nextVertex_chain hnd_f hbvs_nd hprev_lt_k
            (by omega) (fun j hj h1 _ => hchain j (by omega) h1) (hb_k.symm ▸ hw_f) x hmem
          exact hx_ne j (by omega) (by omega) hxj
        have hx_vs2 : x ∈ between f.vertices (f0.nextVertices k v0) (f0.nextVertices prevIdx v0) := by
          have hp_b : pre_between f.vertices (f0.nextVertices prevIdx v0) (f0.nextVertices k v0) :=
            ⟨hnd_f, hu_f, hw_f, hne_uw⟩
          rcases pre_between_before hp_b with hb | hb
          · rcases between_in hb hp_b hxf with h1 | h2 | h3 | h4
            · exact absurd h1 hx_ne_u
            · exact absurd h2 hx_not_vs1
            · exact absurd h3 hx_ne_w
            · exact h4
          · rcases between_in hb (pre_between_symI hp_b) hxf with h1 | h2 | h3 | h4
            · exact absurd h1 hx_ne_w
            · exact h2
            · exact absurd h3 hx_ne_u
            · exact absurd h4 hx_not_vs1
        have hfat := splitFace_facesAt_cases mgp hpre_sf x hx
        dsimp only at hfat
        rw [if_neg hx_ne_u, if_neg hx_ne_w, if_neg hx_not_vs1, if_pos hx_vs2] at hfat
        have hdeg_step : degree g' x = degree g x := by
          unfold degree; rw [hfat]
          clear * - ; induction g.facesAt x with
          | nil => rfl
          | cons a as iha =>
            unfold replace
            by_cases h : a = f
            · subst h; simp
            · simp [beq_eq_false_iff_ne.mpr h, iha]
        have hx_f2 : x ∈ f₂.vertices := by
          show x ∈ ((f0.nextVertices k v0 :: between f.vertices (f0.nextVertices k v0)
            (f0.nextVertices prevIdx v0) ++ [f0.nextVertices prevIdx v0]) ++ List.range' g.countVertices n)
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ hx_vs2))
        have hx' : x ∈ g'.vertices := by
          show x ∈ List.range (g.countVertices + (List.range' g.countVertices n).length)
          exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hx) (Nat.le_add_right _ _))
        have hws_disj_f : ∀ y ∈ List.range' g.countVertices n, y ∉ f.vertices := fun y hy hyf =>
          hws_disj y (minGraphProps9 mgp hf hyf) hy
        have hchain' := nextVertex_splitFace_preserve hnd_f hu_f hw_f hne_uw hws_disj_f
          hbvs_nd (by omega) (by omega) hprev_lt_k hb_prev hb_k
          (fun j hj hpj => hchain j (by omega) hpj)
        obtain ⟨hdeg2, hfv2, f_new, hf1, hf2_old, hf3⟩ :=
          ih mgp' hf2 rfl hk_lt hks_bounds hks_pw hx' hx_f2 hx_ne_k hpre'
            (fun j hj hkj => hchain' j (by omega) hkj)
        refine ⟨hdeg2.trans hdeg_step, ?_, f_new, hf1, ?_, hf3⟩
        · intro hfilt
          apply hfv2
          rw [hfat]
          have hrep_nf : ∀ xs : List Face, xs.filter (fun z => !z.isFinal) = [f] →
              (replace f [f₂] xs).filter (fun z => !z.isFinal) = [f₂] := by
            intro xs hxs
            induction xs with
            | nil => simp at hxs
            | cons a as iha =>
              unfold replace
              simp only [List.filter_cons] at hxs
              by_cases haf : a = f
              · subst haf
                simp only [hfin, Bool.not_false, ↓reduceIte, List.cons.injEq] at hxs
                have hf2_fin : f₂.isFinal = false := rfl
                simp [hf2_fin, hxs.2]
              · simp only [beq_eq_false_iff_ne.mpr haf, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
                cases ha : a.isFinal with
                | false =>
                  simp only [ha, Bool.not_false, ↓reduceIte, List.cons.injEq] at hxs
                  exact absurd hxs.1 haf
                | true =>
                  simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hxs
                  simp [iha hxs]
          exact hrep_nf _ hfilt
        · intro hm
          exact hf2_old ((splitFace_finals_mem_iff mgp hfin f_new).mpr hm)

private theorem projDegExceedsV2Go_sound (g0 : Graph) (f0 : Face) (v0 : Vertex) (md polySize : Nat)
    (mgp0 : minGraphProps g0) (hf0 : f0 ∈ g0.faces) (hv0 : v0 ∈ f0.vertices) :
    let bvs := buildBvs f0 v0
    let bdStats := buildBdStatsV2 g0 bvs
    ∀ {g : Graph} {f : Face} {prevIdx n prevAdd : Nat} {hasGap : Bool} {ks : List Nat},
      minGraphProps g → f ∈ g.faces → f.isFinal = false →
      prevIdx < f0.vertices.length →
      (∀ k ∈ ks, prevIdx ≤ k ∧ k < f0.vertices.length) →
      ks.Pairwise (· ≤ ·) →
      (hasGap = true ↔ 0 < n) →
      (∀ pos < f0.vertices.length, degree g0 (natGet bvs pos) ≤ degree g (natGet bvs pos)) →
      degree g0 (natGet bvs prevIdx) + prevAdd ≤ degree g (natGet bvs prevIdx) →
      (∀ pos < f0.vertices.length, natGet bvs pos ∈ g.vertices) →
      (natGet bvs prevIdx ∈ f.vertices) →
      (prevAdd = 0 →
        degree g (natGet bvs prevIdx) = degree g0 (natGet bvs prevIdx) ∧
        (((g0.facesAt (natGet bvs prevIdx)).filter (fun z => !z.isFinal)).length = 1 →
          (g.facesAt (natGet bvs prevIdx)).filter (fun z => !z.isFinal) = [f])) →
      (∀ j (hj : j < f0.vertices.length), prevIdx < j →
        natGet bvs j ∈ f.vertices ∧
        degree g (natGet bvs j) = degree g0 (natGet bvs j) ∧
        (((g0.facesAt (natGet bvs j)).filter (fun z => !z.isFinal)).length = 1 →
          (g.facesAt (natGet bvs j)).filter (fun z => !z.isFinal) = [f])) →
      pre_subdivFace' g f v0 (f0.nextVertices prevIdx v0) n
        (hideDupsRec (f0.nextVertices prevIdx v0) (ks.map (fun k => f0.nextVertices k v0))) →
      (∀ j (hj : j + 1 < f0.vertices.length), prevIdx ≤ j →
        bvs[j]'(by rw [buildBvs_length hv0]; omega) ∈ f.vertices ∧
        f.nextVertex (bvs[j]'(by rw [buildBvs_length hv0]; omega)) =
          bvs[j + 1]'(by rw [buildBvs_length hv0]; omega)) →
      projDegExceedsV2Go bdStats md polySize prevIdx hasGap prevAdd ks = true →
      let c := subdivFace' g f (f0.nextVertices prevIdx v0) n
        (hideDupsRec (f0.nextVertices prevIdx v0) (ks.map (fun k => f0.nextVertices k v0)))
      ∃ pos < f0.vertices.length, ∃ f_new ∈ finals c, f_new ∉ finals g ∧
        let u := natGet bvs pos
        u ∈ f_new.vertices ∧
        let newE := except g0 u + (if 5 ≤ polySize then 1 else 0)
        let newQ := quad g0 u + (if polySize = 4 then 1 else 0)
        let lim := if newE = 0 then md else min 6 md
        (lim < degree c u) ∨
        (0 < newE ∧ 6 ≤ degree c u ∧ (0 < newQ ∨ 2 ≤ newE)) ∨
        (degree c u < 3 ∧ finalVertex c u = true) := by
  intro bvs bdStats g f prevIdx n prevAdd hasGap ks
  have hd0 : f0.vertices.Nodup := minGraphProps3 mgp0 hf0
  have hbvs_len : bvs.length = f0.vertices.length := buildBvs_length hv0
  have hbvs_nd : bvs.Nodup := buildBvs_nodup hd0 hv0
  induction ks generalizing g f prevIdx n prevAdd hasGap with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp [projDegExceedsV2Go] at h
  | cons k ks ih =>
    intro mgp hf hfin hprev_lt hbounds hpw hgap hmono hprev_deg hverts hprev_in hprev_zero hfuture hpre hchain hproj
    have hk_ge : prevIdx ≤ k := (hbounds k List.mem_cons_self).1
    have hk_lt : k < f0.vertices.length := (hbounds k List.mem_cons_self).2
    have hks_bounds : ∀ x ∈ ks, k ≤ x ∧ x < f0.vertices.length := fun x hx =>
      ⟨(List.pairwise_cons.mp hpw).1 x hx, (hbounds x (List.mem_cons_of_mem _ hx)).2⟩
    have hks_pw : ks.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
    unfold projDegExceedsV2Go at hproj
    simp only [List.map_cons, hideDupsRec, subdivFace']
    by_cases hkeq : k = prevIdx
    · subst hkeq
      simp only [Nat.beq_refl, ↓reduceIte, beq_self_eq_true] at hproj ⊢
      simp only [List.map_cons, hideDupsRec, beq_self_eq_true, ↓reduceIte] at hpre
      exact ih mgp hf hfin hprev_lt hks_bounds hks_pw (by simp) hmono hprev_deg hverts hprev_in
        hprev_zero hfuture (pre_subdivFace'_None hpre) hchain hproj
    · have hkb : Nat.beq k prevIdx = false := (natBeq_false_iff _ _).mpr hkeq
      have hne_v : f0.nextVertices prevIdx v0 ≠ f0.nextVertices k v0 := fun e =>
        hkeq (nextVertices_inj_lt hd0 hv0 hprev_lt hk_lt e).symm
      have hvb : (f0.nextVertices prevIdx v0 == f0.nextVertices k v0) = false :=
        beq_eq_false_iff_ne.mpr hne_v
      rw [hkb] at hproj; rw [hvb]
      simp only [List.map_cons, hideDupsRec, hvb, Bool.false_eq_true, ↓reduceIte] at hpre
      simp only [Bool.false_eq_true, ↓reduceIte] at hproj ⊢
      have hprev_lt_k : prevIdx < k := by omega
      have hstep_next : f.nextVertex (f0.nextVertices prevIdx v0) = f0.nextVertices (prevIdx + 1) v0 := by
        have h1 := (hchain prevIdx (by omega) (le_refl _)).2
        have hb1 : bvs[prevIdx]'(by omega) = f0.nextVertices prevIdx v0 := by
          rw [List.getElem_eq_getD (0 : Nat), ← natGet_eq_getD, natGet_buildBvs hd0 hv0 hprev_lt]
        have hb2 : bvs[prevIdx + 1]'(by omega) = f0.nextVertices (prevIdx + 1) v0 := by
          rw [List.getElem_eq_getD (0 : Nat), ← natGet_eq_getD, natGet_buildBvs hd0 hv0 (by omega)]
        rwa [hb1, hb2] at h1
      have hsplit_iff : (hasGap || !Nat.beq (prevIdx + 1) k) =
          !(f.nextVertex (f0.nextVertices prevIdx v0) == f0.nextVertices k v0 && n == 0) := by
        apply Bool.eq_iff_iff.mpr
        rw [Bool.or_eq_true, hgap, Bool.not_eq_true', natBeq_false_iff,
            Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne,
            hstep_next]
        constructor
        · rintro (hn | hne1)
          · right; omega
          · left; intro e; exact hne1 (nextVertices_inj_lt hd0 hv0 (by omega) hk_lt e)
        · rintro (hne2 | hn)
          · right; intro e; apply hne2; rw [e]
          · left; omega
      have hchk_decode : ∀ pos (hpos : pos < f0.vertices.length) add,
          checkDegAddV2 bdStats md polySize pos add = true →
          let u := natGet bvs pos
          let newDeg := degree g0 u + add
          let newE := except g0 u + (if 5 ≤ polySize then 1 else 0)
          let newQ := quad g0 u + (if polySize = 4 then 1 else 0)
          let lim := if newE = 0 then md else min 6 md
          (lim < newDeg) ∨
          (0 < newE ∧ newDeg = 6 ∧ (0 < newQ ∨ 2 ≤ newE)) ∨
          (add = 0 ∧ newDeg < 3 ∧ ((g0.facesAt u).filter (fun z => !z.isFinal)).length = 1) := by
        intro pos hpos add hc
        unfold checkDegAddV2 at hc
        obtain ⟨hd_eq, hq_eq, he_eq, honly_eq⟩ := bdStatGetV2_buildBdStatsV2 g0 bvs pos (hbvs_len.symm ▸ hpos)
        dsimp only at hc ⊢
        set st := bdStatGetV2 bdStats pos
        have hne_eq : (if Nat.ble 5 polySize then st.e + 1 else st.e) =
            except g0 (natGet bvs pos) + (if 5 ≤ polySize then 1 else 0) := by
          by_cases h5 : 5 ≤ polySize
          · rw [if_pos (Nat.ble_eq.mpr h5), if_pos h5, he_eq]
          · have hf : Nat.ble 5 polySize = false := by
              cases hb : Nat.ble 5 polySize; rfl; exact absurd (Nat.ble_eq.mp hb) h5
            rw [if_neg (by simp [hf]), if_neg h5, he_eq]; omega
        have hnq_eq : (if Nat.beq polySize 4 then st.q + 1 else st.q) =
            quad g0 (natGet bvs pos) + (if polySize = 4 then 1 else 0) := by
          by_cases h4 : polySize = 4
          · rw [if_pos (Nat.beq_eq.mpr h4), if_pos h4, hq_eq]
          · rw [if_neg (by simp [(natBeq_false_iff _ _).mpr h4]), if_neg h4, hq_eq]; omega
        have hlim_eq : (if Nat.beq (if Nat.ble 5 polySize then st.e + 1 else st.e) 0 then md
            else natMin 6 md) = if except g0 (natGet bvs pos) + (if 5 ≤ polySize then 1 else 0) = 0 then md else min 6 md := by
          rw [hne_eq, natMin_eq_min]
          by_cases h0 : except g0 (natGet bvs pos) + (if 5 ≤ polySize then 1 else 0) = 0
          · rw [if_pos (Nat.beq_eq.mpr h0), if_pos h0]
          · rw [if_neg (by simp [(natBeq_false_iff _ _).mpr h0]), if_neg h0]
        rw [hlim_eq] at hc
        by_cases h1 : Nat.blt (if except g0 (natGet bvs pos) + (if 5 ≤ polySize then 1 else 0) = 0 then md else min 6 md) (st.deg + add) = true
        · left; have := Nat.blt_eq.mp h1; omega
        · rw [if_neg h1] at hc
          by_cases h2 : ((!Nat.beq (if Nat.ble 5 polySize then st.e + 1 else st.e) 0) &&
              Nat.beq (st.deg + add) 6 &&
              ((!Nat.beq (if Nat.beq polySize 4 then st.q + 1 else st.q) 0) ||
               Nat.ble 2 (if Nat.ble 5 polySize then st.e + 1 else st.e))) = true
          · right; left
            rw [hne_eq, hnq_eq] at h2
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', natBeq_false_iff,
              Nat.beq_eq, Nat.ble_eq] at h2
            omega
          · rw [if_neg h2] at hc
            right; right
            simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, honly_eq] at hc
            omega
      have hne_prev_future : ∀ j (hj : j < f0.vertices.length), k ≤ j → natGet bvs prevIdx ≠ natGet bvs j := by
        intro j hj hkj heq
        rw [natGet_buildBvs hd0 hv0 hprev_lt, natGet_buildBvs hd0 hv0 hj] at heq
        have := nextVertices_inj_lt hd0 hv0 hprev_lt hj heq
        omega
      cases hisSplit : (hasGap || !Nat.beq (prevIdx + 1) k) with
      | false =>
        have hadj : (f.nextVertex (f0.nextVertices prevIdx v0) == f0.nextVertices k v0 && n == 0) = true := by
          rw [hisSplit] at hsplit_iff; cases h : (f.nextVertex (f0.nextVertices prevIdx v0) == f0.nextVertices k v0 && n == 0)
          · rw [h] at hsplit_iff; simp at hsplit_iff
          · rfl
        have hn0 : n = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hadj).2
        subst hn0
        rw [if_pos hadj]
        have hpre' := pre_subdivFace'_Some2 hpre
        rw [hisSplit] at hproj
        simp only [Bool.false_eq_true, ↓reduceIte] at hproj
        cases hc1 : checkDegAddV2 bdStats md polySize prevIdx prevAdd with
        | true =>
          have hdec := hchk_decode prevIdx hprev_lt prevAdd hc1
          obtain ⟨hdeg_eq, hfv_of, f_new, hf_new_in, hf_new_not, hmem_new⟩ :=
            subdivFace'_vertex_on_final hd0 hv0 mgp hf hfin hk_lt hks_bounds hks_pw
              (hverts prevIdx hprev_lt) hprev_in hne_prev_future hpre'
              (fun j hj hkj => hchain j hj (by omega))
          refine ⟨prevIdx, hprev_lt, f_new, hf_new_in, hf_new_not, hmem_new, ?_⟩
          rcases hdec with h1 | ⟨h2a, h2b, h2c⟩ | ⟨h3a, h3b, h3c⟩
          · left; omega
          · right; left; exact ⟨h2a, by omega, h2c⟩
          · right; right
            obtain ⟨hd0_eq, hnf_eq⟩ := hprev_zero h3a
            exact ⟨by omega, hfv_of (hnf_eq h3c)⟩
        | false =>
          rw [hc1] at hproj; simp only [Bool.false_eq_true, ↓reduceIte] at hproj
          obtain ⟨hk_in_f, hk_deg_eq, hk_nf_eq⟩ := hfuture k hk_lt hprev_lt_k
          cases ks with
          | nil =>
            have hdec := hchk_decode k hk_lt 0 hproj
            simp only [List.map_nil, hideDupsRec, subdivFace'_nil] at hpre' ⊢
            have hsf_in : setFinal f ∈ finals (makeFaceFinal f g) :=
              (set_finals_makeFaceFinal (minGraphProps11' mgp) hf).mpr (Or.inl rfl)
            have hsf_not : setFinal f ∉ finals g := setFinal_notin_finals hf hfin mgp
            have hk_lt_at : natGet bvs k < g.faceListAt.length :=
              (minGraphProps4 mgp).symm ▸ List.mem_range.mp (hverts k hk_lt)
            have hdeg_mff := degree_makeFaceFinal f g (natGet bvs k) hk_lt_at
            refine ⟨k, hk_lt, setFinal f, hsf_in, hsf_not, hk_in_f, ?_⟩
            rcases hdec with h1 | ⟨h2a, h2b, h2c⟩ | ⟨_, h3b, h3c⟩
            · left; omega
            · right; left; exact ⟨h2a, by omega, h2c⟩
            · right; right
              refine ⟨by omega, ?_⟩
              unfold finalVertex
              rw [makeFaceFinal_facesAt_eq f g (natGet bvs k) hk_lt_at]
              have hfilt := hk_nf_eq h3c
              clear * - hfilt hfin
              generalize g.facesAt (natGet bvs k) = fs at hfilt ⊢
              induction fs with
              | nil => simp at hfilt
              | cons a as iha =>
                unfold replace
                simp only [List.filter_cons] at hfilt
                by_cases haf : a = f
                · subst haf
                  simp only [beq_self_eq_true, ↓reduceIte, List.singleton_append, List.all_cons,
                    Face.final, setFinal, Bool.true_and]
                  simp only [hfin, Bool.not_false, ↓reduceIte, List.cons.injEq] at hfilt
                  rw [List.all_eq_true]
                  intro z hz
                  cases hzf : z.isFinal with
                  | true => exact hzf
                  | false =>
                    have hm : z ∈ as.filter (fun y => !y.isFinal) := List.mem_filter.mpr ⟨hz, by simp [hzf]⟩
                    rw [hfilt.2] at hm; cases hm
                · simp only [beq_eq_false_iff_ne.mpr haf, Bool.false_eq_true, ↓reduceIte, List.all_cons]
                  cases ha : a.isFinal with
                  | false =>
                    simp only [ha, Bool.not_false, ↓reduceIte, List.cons.injEq] at hfilt
                    exact absurd hfilt.1 haf
                  | true =>
                    simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfilt
                    simp [Face.final, ha, iha hfilt]
          | cons k2 ks2 =>
            exact ih mgp hf hfin hk_lt hks_bounds hks_pw (by simp) hmono
              (by simpa using hmono k hk_lt) hverts hk_in_f
              (fun _ => ⟨hk_deg_eq, hk_nf_eq⟩)
              (fun j hj hkj => hfuture j hj (by omega))
              hpre' (fun j hj hkj => hchain j hj (by omega)) hproj
      | true =>
        have hadj : (f.nextVertex (f0.nextVertices prevIdx v0) == f0.nextVertices k v0 && n == 0) = false := by
          rw [hisSplit] at hsplit_iff; cases h : (f.nextVertex (f0.nextVertices prevIdx v0) == f0.nextVertices k v0 && n == 0)
          · rfl
          · rw [h] at hsplit_iff; simp at hsplit_iff
        rw [if_neg (by rw [hadj]; simp)]
        have hnext_cond : f.nextVertex (f0.nextVertices prevIdx v0) = f0.nextVertices k v0 → n ≠ 0 := by
          intro h1 h2; rw [h1, h2] at hadj; simp at hadj
        have hsubg : ∀ x ∈ f.vertices, x ∈ g.vertices := fun x hx => minGraphProps9 mgp hf hx
        have hpre_sf := pre_subdivFace'_preFaceDiv hpre hf hnext_cond hsubg
        have hpre_sf_copy := hpre_sf
        obtain ⟨_, _, _, _, hws_disj, _, hu_f, hw_f, hne_uw, _⟩ := hpre_sf_copy
        set g' := (splitFace g (f0.nextVertices prevIdx v0) (f0.nextVertices k v0) f (List.range' g.countVertices n)).2.2
        set f₂ := (splitFace g (f0.nextVertices prevIdx v0) (f0.nextVertices k v0) f (List.range' g.countVertices n)).2.1
        have mgp' := splitFace_holds_minGraphProps hpre_sf mgp
        have hf2 := splitFace_add_f21' (v := f0.nextVertices prevIdx v0) (a := f0.nextVertices k v0)
          (nvl := List.range' g.countVertices n) hf
        have hpre' := pre_subdivFace'_Some1 hpre hf hnext_cond hsubg rfl rfl
        have hverts' : ∀ pos < f0.vertices.length, natGet bvs pos ∈ g'.vertices := by
          intro pos hpos
          show natGet bvs pos ∈ List.range (g.countVertices + (List.range' g.countVertices n).length)
          exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp (hverts pos hpos)) (Nat.le_add_right _ _))
        have hmono' : ∀ pos < f0.vertices.length, degree g0 (natGet bvs pos) ≤ degree g' (natGet bvs pos) := by
          intro pos hpos
          exact le_trans (hmono pos hpos) (degree_splitFace_ge mgp hpre_sf _ (hverts pos hpos)).1
        have hdeg_prev : degree g0 (natGet bvs prevIdx) + (prevAdd + 1) ≤ degree g' (natGet bvs prevIdx) := by
          have h1 : degree g (natGet bvs prevIdx) + 1 ≤ degree g' (natGet bvs prevIdx) :=
            (degree_splitFace_ge mgp hpre_sf (natGet bvs prevIdx) (hverts prevIdx hprev_lt)).2
              (Or.inl (natGet_buildBvs hd0 hv0 hprev_lt))
          omega
        have hdeg_k : degree g0 (natGet bvs k) + 1 ≤ degree g' (natGet bvs k) := by
          have h1 : degree g (natGet bvs k) + 1 ≤ degree g' (natGet bvs k) :=
            (degree_splitFace_ge mgp hpre_sf (natGet bvs k) (hverts k hk_lt)).2
              (Or.inr (natGet_buildBvs hd0 hv0 hk_lt))
          have hmk := hmono k hk_lt
          omega
        have hb_prev : bvs[prevIdx]'(by omega) = f0.nextVertices prevIdx v0 := by
          rw [List.getElem_eq_getD (0 : Nat), ← natGet_eq_getD, natGet_buildBvs hd0 hv0 hprev_lt]
        have hb_k : bvs[k]'(by omega) = f0.nextVertices k v0 := by
          rw [List.getElem_eq_getD (0 : Nat), ← natGet_eq_getD, natGet_buildBvs hd0 hv0 hk_lt]
        have hws_disj_f : ∀ x ∈ List.range' g.countVertices n, x ∉ f.vertices := fun x hx hxf =>
          hws_disj x (minGraphProps9 mgp hf hxf) hx
        have hchain' := nextVertex_splitFace_preserve (minGraphProps3 mgp hf) hu_f hw_f hne_uw
          hws_disj_f hbvs_nd (by omega) (by omega) hprev_lt_k hb_prev hb_k
          (fun j hj hpj => hchain j (by omega) hpj)
        have hprev_in_f2 : natGet bvs prevIdx ∈ f₂.vertices := by
          rw [natGet_buildBvs hd0 hv0 hprev_lt]
          show f0.nextVertices prevIdx v0 ∈ ((f0.nextVertices k v0 :: between f.vertices (f0.nextVertices k v0)
            (f0.nextVertices prevIdx v0) ++ [f0.nextVertices prevIdx v0]) ++ List.range' g.countVertices n)
          exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
        have hk_in_f2 : natGet bvs k ∈ f₂.vertices := by
          rw [natGet_buildBvs hd0 hv0 hk_lt]
          show f0.nextVertices k v0 ∈ ((f0.nextVertices k v0 :: between f.vertices (f0.nextVertices k v0)
            (f0.nextVertices prevIdx v0) ++ [f0.nextVertices prevIdx v0]) ++ List.range' g.countVertices n)
          exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
        rw [hisSplit] at hproj
        simp only [↓reduceIte] at hproj
        cases hc1 : checkDegAddV2 bdStats md polySize prevIdx (prevAdd + 1) with
        | true =>
          have hdec := hchk_decode prevIdx hprev_lt (prevAdd + 1) hc1
          obtain ⟨hdeg_eq, _, f_new, hf_new_in, hf_new_not, hmem_new⟩ :=
            subdivFace'_vertex_on_final hd0 hv0 mgp' hf2 rfl hk_lt hks_bounds hks_pw
              (hverts' prevIdx hprev_lt) hprev_in_f2 hne_prev_future hpre'
              (fun j hj hkj => hchain' j (by omega) hkj)
          refine ⟨prevIdx, hprev_lt, f_new, hf_new_in,
            fun hm => hf_new_not ((splitFace_finals_mem_iff mgp hfin f_new).mpr hm), hmem_new, ?_⟩
          dsimp only [g', f₂] at hdeg_prev hdeg_eq ⊢
          rcases hdec with h1 | ⟨h2a, h2b, h2c⟩ | ⟨h3a, _, _⟩
          · left; omega
          · right; left; exact ⟨h2a, by omega, h2c⟩
          · omega
        | false =>
          rw [hc1] at hproj; simp only [Bool.false_eq_true, ↓reduceIte] at hproj
          cases ks with
          | nil =>
            have hdec := hchk_decode k hk_lt 1 hproj
            simp only [List.map_nil, hideDupsRec, subdivFace'_nil] at hpre' ⊢
            have hsf_in : setFinal f₂ ∈ finals (makeFaceFinal f₂ g') :=
              (set_finals_makeFaceFinal (minGraphProps11' mgp') hf2).mpr (Or.inl rfl)
            have hsf_not : setFinal f₂ ∉ finals g' := setFinal_notin_finals hf2 rfl mgp'
            have hk_lt_at : natGet bvs k < g'.faceListAt.length :=
              (minGraphProps4 mgp').symm ▸ List.mem_range.mp (hverts' k hk_lt)
            have hdeg_mff := degree_makeFaceFinal f₂ g' (natGet bvs k) hk_lt_at
            refine ⟨k, hk_lt, setFinal f₂, hsf_in,
              fun hm => hsf_not ((splitFace_finals_mem_iff mgp hfin (setFinal f₂)).mpr hm),
              hk_in_f2, ?_⟩
            rcases hdec with h1 | ⟨h2a, h2b, h2c⟩ | ⟨h3a, _, _⟩
            · left; omega
            · right; left; exact ⟨h2a, by omega, h2c⟩
            · omega
          | cons k2 ks2 =>
            have hfuture' : ∀ j (hj : j < f0.vertices.length), k < j →
                natGet bvs j ∈ f₂.vertices ∧
                degree g' (natGet bvs j) = degree g0 (natGet bvs j) ∧
                (((g0.facesAt (natGet bvs j)).filter (fun z => !z.isFinal)).length = 1 →
                  (g'.facesAt (natGet bvs j)).filter (fun z => !z.isFinal) = [f₂]) := by
              intro j hj hkj
              obtain ⟨hj_in, hj_deg, hj_nf⟩ := hfuture j hj (by omega)
              have hnd_f := minGraphProps3 mgp hf
              have hj_ne_u : natGet bvs j ≠ f0.nextVertices prevIdx v0 := by
                rw [natGet_buildBvs hd0 hv0 hj]; intro e
                have := nextVertices_inj_lt hd0 hv0 hj hprev_lt e; omega
              have hj_ne_w : natGet bvs j ≠ f0.nextVertices k v0 := by
                rw [natGet_buildBvs hd0 hv0 hj]; intro e
                have := nextVertices_inj_lt hd0 hv0 hj hk_lt e; omega
              have hj_not_vs1 : natGet bvs j ∉ between f.vertices (f0.nextVertices prevIdx v0) (f0.nextVertices k v0) := by
                intro hmem
                rw [← hb_prev, ← hb_k] at hmem
                obtain ⟨j', hja, hjb, hxj⟩ := mem_between_of_nextVertex_chain hnd_f hbvs_nd hprev_lt_k
                  (by omega) (fun r hr h1 _ => hchain r (by omega) h1) (hb_k.symm ▸ hw_f) (natGet bvs j) hmem
                rw [natGet_buildBvs hd0 hv0 hj, natGet_buildBvs hd0 hv0 (by omega)] at hxj
                have := nextVertices_inj_lt hd0 hv0 hj (by omega) hxj
                omega
              have hj_vs2 : natGet bvs j ∈ between f.vertices (f0.nextVertices k v0) (f0.nextVertices prevIdx v0) := by
                have hp_b : pre_between f.vertices (f0.nextVertices prevIdx v0) (f0.nextVertices k v0) :=
                  ⟨hnd_f, hu_f, hw_f, hne_uw⟩
                rcases pre_between_before hp_b with hb | hb
                · rcases between_in hb hp_b hj_in with h1 | h2 | h3 | h4
                  · exact absurd h1 hj_ne_u
                  · exact absurd h2 hj_not_vs1
                  · exact absurd h3 hj_ne_w
                  · exact h4
                · rcases between_in hb (pre_between_symI hp_b) hj_in with h1 | h2 | h3 | h4
                  · exact absurd h1 hj_ne_w
                  · exact h2
                  · exact absurd h3 hj_ne_u
                  · exact absurd h4 hj_not_vs1
              have hfat := splitFace_facesAt_cases mgp hpre_sf (natGet bvs j) (hverts j hj)
              dsimp only at hfat
              rw [if_neg hj_ne_u, if_neg hj_ne_w, if_neg hj_not_vs1, if_pos hj_vs2] at hfat
              refine ⟨?_, ?_, ?_⟩
              · show natGet bvs j ∈ ((f0.nextVertices k v0 :: between f.vertices (f0.nextVertices k v0)
                  (f0.nextVertices prevIdx v0) ++ [f0.nextVertices prevIdx v0]) ++ List.range' g.countVertices n)
                exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ hj_vs2))
              · rw [← hj_deg]; unfold degree; rw [hfat]
                clear * - ; induction g.facesAt (natGet bvs j) with
                | nil => rfl
                | cons a as iha =>
                  unfold replace
                  by_cases h : a = f
                  · subst h; simp
                  · simp [beq_eq_false_iff_ne.mpr h, iha]
              · intro hlen1
                have hfilt := hj_nf hlen1
                rw [hfat]
                clear * - hfilt hfin
                generalize g.facesAt (natGet bvs j) = fs at hfilt ⊢
                induction fs with
                | nil => simp at hfilt
                | cons a as iha =>
                  unfold replace
                  simp only [List.filter_cons] at hfilt
                  by_cases haf : a = f
                  · subst haf
                    simp only [hfin, Bool.not_false, ↓reduceIte, List.cons.injEq] at hfilt
                    simp only [beq_self_eq_true, ↓reduceIte, List.singleton_append]
                    have hf2_fin : f₂.isFinal = false := rfl
                    change (f₂ :: as).filter (fun z => !z.isFinal) = [f₂]
                    simp [hf2_fin, hfilt.2]
                  · simp only [beq_eq_false_iff_ne.mpr haf, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
                    cases ha : a.isFinal with
                    | false =>
                      simp only [ha, Bool.not_false, ↓reduceIte, List.cons.injEq] at hfilt
                      exact absurd hfilt.1 haf
                    | true =>
                      simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfilt
                      simp [iha hfilt]
            obtain ⟨pos, hpos, f_new, hf_in, hf_not, hmem, hbad⟩ :=
              ih mgp' hf2 rfl hk_lt hks_bounds hks_pw (by simp) hmono' hdeg_k hverts'
                hk_in_f2 (fun h => by omega) hfuture' hpre'
                (fun j hj hkj => hchain' j (by omega) hkj) hproj
            exact ⟨pos, hpos, f_new, hf_in,
              fun hm => hf_not ((splitFace_finals_mem_iff mgp hfin f_new).mpr hm), hmem, hbad⟩

theorem projDegExceedsV2_sound_plane0 {p k : Nat} {g c g' : Graph} {f : Face} {v : Vertex} {is : List Nat}
    (pl : inv g) (hf : f ∈ g.faces) (hfin : f.isFinal = false) (hv : v ∈ f.vertices)
    (hk : 2 < k) (his : is ∈ enumerator k f.vertices.length)
    (hndup : containsDuplicateEdge g f v is ≠ true)
    (hc_eq : c = subdivFace g f (indexToVertexList f v is))
    (hc_gen : c ∈ generatePolygon k v f g)
    (hc_nt : c ∈ next_plane0 p g)
    (hr0_cg' : RTranCl (next_plane0 p) c g') (hg'fin : g'.final = true) (ht : tame g') :
    projDegExceedsV2 (buildBdStatsV2 g (buildBvs f v))
      (maxDegOfFsq (faceSquanderFast2 g.faces 0 + squanderFaceFast k)) k is = false := by
  by_contra htrue
  have hproj : projDegExceedsV2 (buildBdStatsV2 g (buildBvs f v))
      (maxDegOfFsq (faceSquanderFast2 g.faces 0 + squanderFaceFast k)) k is = true := by
    cases h : projDegExceedsV2 (buildBdStatsV2 g (buildBvs f v))
        (maxDegOfFsq (faceSquanderFast2 g.faces 0 + squanderFaceFast k)) k is
    · exact absurd h htrue
    · rfl
  have mgp := inv_mgp pl
  have hd := minGraphProps3 mgp hf
  have hf2 := minGraphProps2 mgp hf
  have hlen_is : is.length = k := enumerator_length2 his hk
  have hincr : incrIndexList is is.length f.vertices.length := by
    have h := enumerator_correctness hk (by omega) his; rwa [← hlen_is] at h
  obtain ⟨hne, hhd0, hbounds, hpw⟩ := incrIndexList_props hincr
  have hf_nf : f ∈ nonFinals g := List.mem_filter.mpr ⟨hf, by simp [Face.final, hfin]⟩
  have hpre_full : pre_subdivFace g f v (indexToVertexList f v is) :=
    pre_subdivFace_indexToVertexList mgp hf_nf hv his hndup hk
  cases is with
  | nil => exact absurd rfl hne
  | cons i0 ks =>
    simp only [List.head!_cons] at hhd0
    subst hhd0
    have hpre_sf' : pre_subdivFace' g f v v 0 (indexToVertexList f v (0 :: ks)).tail := by
      have h1 : pre_subdivFace g f v (some (f.nextVertices 0 v) ::
          hideDupsRec (f.nextVertices 0 v) (ks.map (fun k => f.nextVertices k v))) := by
        simpa [indexToVertexList, hideDups] using hpre_full
      have h2 := pre_subdivFace_pre_subdivFace' hv h1
      simpa [indexToVertexList, hideDups, Face.nextVertices] using h2
    have hverts : ∀ pos < f.vertices.length, natGet (buildBvs f v) pos ∈ g.vertices := by
      intro pos hpos
      rw [natGet_buildBvs hd hv hpos]
      exact minGraphProps9 mgp hf (nextVertices_in_face hv pos)
    have hchain0 : ∀ j (hj : j + 1 < f.vertices.length), 0 ≤ j →
        (buildBvs f v)[j]'(by rw [buildBvs_length hv]; omega) ∈ f.vertices ∧
        f.nextVertex ((buildBvs f v)[j]'(by rw [buildBvs_length hv]; omega)) =
          (buildBvs f v)[j + 1]'(by rw [buildBvs_length hv]; omega) := by
      intro j hj _
      have hjv : (buildBvs f v)[j]'(by rw [buildBvs_length hv]; omega) = f.nextVertices j v := by
        rw [List.getElem_eq_getD (0 : Nat), ← natGet_eq_getD, natGet_buildBvs hd hv (by omega)]
      have hj1v : (buildBvs f v)[j + 1]'(by rw [buildBvs_length hv]; omega) = f.nextVertices (j + 1) v := by
        rw [List.getElem_eq_getD (0 : Nat), ← natGet_eq_getD, natGet_buildBvs hd hv hj]
      rw [hjv, hj1v]; exact ⟨nextVertices_in_face hv j, rfl⟩
    have hks_bounds : ∀ x ∈ ks, 0 ≤ x ∧ x < f.vertices.length := fun x hx =>
      ⟨Nat.zero_le _, hbounds x (List.mem_cons_of_mem _ hx)⟩
    have hks_pw : ks.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
    have hnf_single : ∀ pos < f.vertices.length,
        ((g.facesAt (natGet (buildBvs f v) pos)).filter (fun z => !z.isFinal)).length = 1 →
        (g.facesAt (natGet (buildBvs f v) pos)).filter (fun z => !z.isFinal) = [f] := by
      intro pos hpos hlen1
      have hmem_f : f ∈ (g.facesAt (natGet (buildBvs f v) pos)).filter (fun z => !z.isFinal) := by
        refine List.mem_filter.mpr ⟨minGraphProps7 mgp hf ?_, by simp [hfin]⟩
        rw [natGet_buildBvs hd hv hpos]; exact nextVertices_in_face hv pos
      cases hls : (g.facesAt (natGet (buildBvs f v) pos)).filter (fun z => !z.isFinal) with
      | nil => rw [hls] at hlen1; simp at hlen1
      | cons a as =>
        rw [hls] at hlen1 hmem_f
        cases as with
        | cons _ _ => simp at hlen1
        | nil =>
          rcases List.mem_singleton.mp hmem_f with rfl
          rfl
    obtain ⟨pos, hpos, f_new, hf_new_in, hf_new_not, hu_in_new, hdisj⟩ :=
      projDegExceedsV2Go_sound g f v
        (maxDegOfFsq (faceSquanderFast2 g.faces 0 + squanderFaceFast k)) k mgp hf hv
        mgp hf hfin (by omega) hks_bounds hks_pw (by simp)
        (fun _ _ => le_refl _) (by simp) hverts
        (by rw [natGet_buildBvs hd hv (by omega)]; exact nextVertices_in_face hv 0)
        (fun _ => ⟨rfl, hnf_single 0 (by omega)⟩)
        (fun j hj _ => ⟨by rw [natGet_buildBvs hd hv hj]; exact nextVertices_in_face hv j,
                        rfl, hnf_single j hj⟩)
        hpre_sf' hchain0 hproj
    have hc_sf : subdivFace' g f (f.nextVertices 0 v) 0
        (hideDupsRec (f.nextVertices 0 v) (ks.map (fun x => f.nextVertices x v))) = c := by
      rw [hc_eq]; rfl
    rw [hc_sf] at hf_new_in hdisj
    -- Prove `f_new.vertices.length = k` via uniqueness of new final face + `genPoly_new_face`!
    obtain ⟨f_len, hf_len_in, hf_len_not, hf_len_eq⟩ := genPoly_new_face hc_gen mgp hf_nf hv (by omega)
    have hf_new_eq_len : f_new = f_len :=
      subdivFace'_unique_new_final mgp hpre_sf' hf hfin f_new f_len
        (hc_sf.symm ▸ hf_new_in) hf_new_not (hc_sf.symm ▸ hf_len_in) hf_len_not
    have hf_new_len : f_new.vertices.length = k := hf_new_eq_len ▸ hf_len_eq
    set u := natGet (buildBvs f v) pos
    have hu_g : u ∈ g.vertices := hverts pos hpos
    have plc : inv c := inv_inv_next_plane0 g c hc_nt pl
    have hr0_gg' : RTranCl (next_plane0 p) g g' := RTranCl.succs hc_nt hr0_cg'
    have hu_c : u ∈ c.vertices := rtrancl_vertices_subset pl (RTranCl.succs hc_nt RTranCl.refl) u hu_g
    have hu_g' : u ∈ g'.vertices := rtrancl_vertices_subset plc hr0_cg' u hu_c
    have hdeg_le : degree c u ≤ degree g' u := rtrancl_degree_mono plc hr0_cg' hu_c
    have hf_new_faces : f_new ∈ c.faces := (List.mem_filter.mp hf_new_in).1
    have hf_new_fin : f_new.final = true := (List.mem_filter.mp hf_new_in).2
    have hf_new_at_c : f_new ∈ c.facesAt u := minGraphProps7 (inv_mgp plc) hf_new_faces hu_in_new
    have hf_new_not_g : f_new ∉ g.facesAt u := fun hm =>
      hf_new_not (List.mem_filter.mpr ⟨minGraphProps5 mgp hu_g hm, hf_new_fin⟩)
    -- Prove `quad g u + (if k = 4 then 1 else 0) ≤ quad g' u` and `except g u + (if 5 ≤ k then 1 else 0) ≤ except g' u`!
    have hfin_incr : ∀ (P : Face → Bool),
        ((g.facesAt u).filter (fun z => z.final && P z)).length + (if P f_new then 1 else 0) ≤
        ((c.facesAt u).filter (fun z => z.final && P z)).length := by
      intro P
      have hsub_mem : ∀ x ∈ (g.facesAt u).filter (fun z => z.final && P z),
          x ∈ (c.facesAt u).filter (fun z => z.final && P z) := by
        intro x hx
        obtain ⟨hx_at, hx_p⟩ := List.mem_filter.mp hx
        obtain ⟨hx_fin, hx_P⟩ := Bool.and_eq_true_iff.mp hx_p
        have hx_g : x ∈ g.faces := minGraphProps5 mgp hu_g hx_at
        have hu_x : u ∈ x.vertices := minGraphProps6 mgp hu_g hx_at
        have hx_c : x ∈ c.faces :=
          (List.mem_filter.mp (next_plane0_finals_incr hc_nt (List.mem_filter.mpr ⟨hx_g, hx_fin⟩))).1
        exact List.mem_filter.mpr ⟨minGraphProps7 (inv_mgp plc) hx_c hu_x,
          Bool.and_eq_true_iff.mpr ⟨hx_fin, hx_P⟩⟩
      by_cases hp : P f_new = true
      · rw [if_pos hp]
        have hnd_g := (mgp_dist_facesAt mgp hu_g).filter (fun z => z.final && P z)
        have hnd_c := (mgp_dist_facesAt (inv_mgp plc) hu_c).filter (fun z => z.final && P z)
        rw [← List.toFinset_card_of_nodup hnd_g, ← List.toFinset_card_of_nodup hnd_c]
        have hsub : insert f_new ((g.facesAt u).filter (fun z => z.final && P z)).toFinset ⊆
            ((c.facesAt u).filter (fun z => z.final && P z)).toFinset := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hf_new_at_c, by simp [hf_new_fin, hp]⟩)
          · exact List.mem_toFinset.mpr (hsub_mem x (List.mem_toFinset.mp hx))
        have hnot : f_new ∉ ((g.facesAt u).filter (fun z => z.final && P z)).toFinset := fun hm =>
          hf_new_not_g (List.mem_filter.mp (List.mem_toFinset.mp hm)).1
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot] at hcard
        exact hcard
      · rw [if_neg hp, Nat.add_zero]
        exact next_plane0_incr_filter_final P hc_nt pl hu_g
    have hq_le' : quad g u + (if k = 4 then 1 else 0) ≤ quad g' u := by
      have h1 := hfin_incr (fun z => z.vertices.length == 4)
      have h2 := rtrancl_quad_mono plc hr0_cg' hu_c
      have hif : (if (f_new.vertices.length == 4) = true then 1 else 0) = (if k = 4 then 1 else 0) := by
        rw [hf_new_len]; by_cases h4 : k = 4 <;> simp [h4]
      rw [hif] at h1
      change quad g u + (if k = 4 then 1 else 0) ≤ quad c u at h1
      omega
    have he_le' : except g u + (if 5 ≤ k then 1 else 0) ≤ except g' u := by
      have h1 := hfin_incr (fun z => decide (5 ≤ z.vertices.length))
      have h2 := rtrancl_except_mono plc hr0_cg' hu_c
      have hif : (if decide (5 ≤ f_new.vertices.length) = true then 1 else 0) = (if 5 ≤ k then 1 else 0) := by
        rw [hf_new_len]; by_cases h5 : 5 ≤ k <;> simp [h5]
      rw [hif] at h1
      change except g u + (if 5 ≤ k then 1 else 0) ≤ except c u at h1
      omega
    have hfsq_c : faceSquanderLowerBound g + squanderFace k ≤ faceSquanderLowerBound c :=
      genPoly_incr_facesquander_lb hc_gen pl hf_nf hv (by omega)
    have hfsq_g' : faceSquanderLowerBound g + squanderFace k ≤ faceSquanderLowerBound g' :=
      le_trans hfsq_c (rtrancl_faceSquander_mono plc hr0_cg')
    have hfsq_eq : faceSquanderFast2 g.faces 0 + squanderFaceFast k =
        faceSquanderLowerBound g + squanderFace k := by
      rw [faceSquanderFast2_eq, faceSquanderFast_graph, squanderFaceFast_eq]
    rw [hfsq_eq] at hdisj
    have hdeg_md : degree g' u ≤ maxDegOfFsq (faceSquanderLowerBound g + squanderFace k) :=
      tame_final_deg_le_maxDeg (rtrancl_inv pl hr0_gg') hg'fin ht hu_g' hfsq_g'
    have hdeg_11b : degree g' u ≤ if except g' u = 0 then 7 else 6 := tame11b_at ht hu_g'
    rcases hdisj with h1 | ⟨h2a, h2b, h2c⟩ | ⟨h3a, h3b⟩
    · by_cases he0 : except g u + (if 5 ≤ k then 1 else 0) = 0
      · rw [if_pos he0] at h1; omega
      · rw [if_neg he0] at h1
        have he'_pos : except g' u ≠ 0 := by omega
        rw [if_neg he'_pos] at hdeg_11b
        omega
    · have he'_pos : except g' u ≠ 0 := by omega
      rw [if_neg he'_pos] at hdeg_11b
      have hd6' : degree g' u = 6 := by omega
      have hvt' := tame12o_at ht hu_g' he'_pos hd6'
      have hq0' : quad g' u = 0 := congrArg (fun x => x.2.1) hvt'
      have he1' : except g' u = 1 := congrArg (fun x => x.2.2) hvt'
      omega
    · have hdeq := (rtrancl_finalVertex_stats_eq plc hr0_cg' hu_c h3b).1
      have h3' := tame11a_at ht hu_g'
      omega

/-- Alias matching acceptance checklist name. -/
theorem enhPre_sound {p k : Nat} {g c g' : Graph} {f : Face} {v : Vertex} {is : List Nat}
    (pl : inv g) (hf : f ∈ g.faces) (hfin : f.isFinal = false) (hv : v ∈ f.vertices)
    (hk : 2 < k) (his : is ∈ enumerator k f.vertices.length)
    (hndup : containsDuplicateEdge g f v is ≠ true)
    (hc_eq : c = subdivFace g f (indexToVertexList f v is))
    (hc_gen : c ∈ generatePolygon k v f g)
    (hc_nt : c ∈ next_plane0 p g)
    (hr0_cg' : RTranCl (next_plane0 p) c g') (hg'fin : g'.final = true) (ht : tame g') :
    projDegExceedsV2 (buildBdStatsV2 g (buildBvs f v))
      (maxDegOfFsq (faceSquanderFast2 g.faces 0 + squanderFaceFast k)) k is = false :=
  projDegExceedsV2_sound_plane0 pl hf hfin hv hk his hndup hc_eq hc_gen hc_nt hr0_cg' hg'fin ht

/-! ### 8. `expandSplitFastV2` Soundness & Completeness over `next_plane0` -/

theorem generatePolygonFastV2Go_subset {g c : Graph} {f : Face} {m : Nat}
    {bvs : List Vertex} {nbrs : List (List Vertex)} {bdStats : List BdStatV2}
    {maxAdd md polySize : Nat} {xs : List (List Nat × Nat)}
    (hc : c ∈ generatePolygonFastV2Go g f m bvs nbrs bdStats maxAdd md polySize xs) :
    ∃ is add, (is, add) ∈ xs ∧
      containsDupEdgeFast m bvs nbrs is = false ∧
      c = subdivFaceFast g f bvs is := by
  induction xs with
  | nil => simp [generatePolygonFastV2Go] at hc
  | cons x rest ih =>
    obtain ⟨is0, add0⟩ := x
    unfold generatePolygonFastV2Go at hc
    dsimp only at hc
    split at hc
    · obtain ⟨is, add, hm, hd, heq⟩ := ih hc
      exact ⟨is, add, List.mem_cons_of_mem _ hm, hd, heq⟩
    · split at hc
      · obtain ⟨is, add, hm, hd, heq⟩ := ih hc
        exact ⟨is, add, List.mem_cons_of_mem _ hm, hd, heq⟩
      · rename_i hdup_neg
        have hdup_f : containsDupEdgeFast m bvs nbrs is0 = false := by
          cases h : containsDupEdgeFast m bvs nbrs is0
          · rfl
          · exact absurd h hdup_neg
        split at hc
        · obtain ⟨is, add, hm, hd, heq⟩ := ih hc
          exact ⟨is, add, List.mem_cons_of_mem _ hm, hd, heq⟩
        · split at hc
          · split at hc
            · rcases List.mem_cons.mp hc with rfl | hc'
              · exact ⟨is0, add0, List.mem_cons_self, hdup_f, rfl⟩
              · obtain ⟨is, add, hm, hd, heq⟩ := ih hc'
                exact ⟨is, add, List.mem_cons_of_mem _ hm, hd, heq⟩
            · obtain ⟨is, add, hm, hd, heq⟩ := ih hc
              exact ⟨is, add, List.mem_cons_of_mem _ hm, hd, heq⟩
          · rcases List.mem_cons.mp hc with rfl | hc'
            · exact ⟨is0, add0, List.mem_cons_self, hdup_f, rfl⟩
            · obtain ⟨is, add, hm, hd, heq⟩ := ih hc'
              exact ⟨is, add, List.mem_cons_of_mem _ hm, hd, heq⟩

theorem expandPolyRangeV2_subset {g c : Graph} {f : Face} {m fsq maxAdd : Nat}
    {bvs : List Vertex} {nbrs : List (List Vertex)} {bdStats : List BdStatV2}
    {ks : List Nat}
    (hc : c ∈ expandPolyRangeV2 g f m fsq maxAdd bvs nbrs bdStats ks) :
    ∃ i ∈ ks, ∃ is add, (is, add) ∈ enumFast56 i m ∧
      containsDupEdgeFast m bvs nbrs is = false ∧
      c = subdivFaceFast g f bvs is := by
  induction ks with
  | nil => simp [expandPolyRangeV2] at hc
  | cons k rest ih =>
    unfold expandPolyRangeV2 at hc
    dsimp only at hc
    split at hc
    · obtain ⟨i, hi, rest_ex⟩ := ih hc
      exact ⟨i, List.mem_cons_of_mem _ hi, rest_ex⟩
    · rcases List.mem_append.mp hc with h1 | h2
      · exact ⟨k, List.mem_cons_self, generatePolygonFastV2Go_subset h1⟩
      · obtain ⟨i, hi, rest_ex⟩ := ih h2
        exact ⟨i, List.mem_cons_of_mem _ hi, rest_ex⟩

theorem mem_generatePolygonFastV2Go {g c : Graph} {f : Face} {m : Nat}
    {bvs : List Vertex} {nbrs : List (List Vertex)} {bdStats : List BdStatV2}
    {maxAdd md polySize : Nat} {xs : List (List Nat × Nat)} {is : List Nat} {add : Nat}
    (hmem : (is, add) ∈ xs) (hadd : add ≤ maxAdd)
    (hdup : containsDupEdgeFast m bvs nbrs is = false)
    (hproj : projDegExceedsV2 bdStats md polySize is = false)
    (hc : c = subdivFaceFast g f bvs is)
    (htame : isFinalFaces c.faces = true → isTameFastV2b c = true) :
    c ∈ generatePolygonFastV2Go g f m bvs nbrs bdStats maxAdd md polySize xs := by
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
    obtain ⟨is0, add0⟩ := x
    unfold generatePolygonFastV2Go
    dsimp only
    rcases List.mem_cons.mp hmem with hpair | hrest
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hb_add : Nat.blt maxAdd add = false := by
        cases h : Nat.blt maxAdd add; rfl; have := Nat.blt_eq.mp h; omega
      rw [if_neg (by simp [hb_add]), if_neg (by simp [hdup]), if_neg (by simp [hproj]), ← hc]
      cases hfin : isFinalFaces c.faces with
      | false => simp
      | true => simp [htame hfin]
    · split
      · exact ih hrest
      · split
        · exact ih hrest
        · split
          · exact ih hrest
          · split
            · split
              · exact List.mem_cons_of_mem _ (ih hrest)
              · exact ih hrest
            · exact List.mem_cons_of_mem _ (ih hrest)

theorem mem_expandPolyRangeV2 {g c : Graph} {f : Face} {m fsq maxAdd i : Nat}
    {bvs : List Vertex} {nbrs : List (List Vertex)} {bdStats : List BdStatV2}
    {ks : List Nat}
    (hi : i ∈ ks) (hfsq : fsq + squanderFaceFast i < 15410)
    (hc : c ∈ generatePolygonFastV2Go g f m bvs nbrs bdStats maxAdd
            (maxDegOfFsq (fsq + squanderFaceFast i)) i (enumFast56 i m)) :
    c ∈ expandPolyRangeV2 g f m fsq maxAdd bvs nbrs bdStats ks := by
  induction ks with
  | nil => cases hi
  | cons k rest ih =>
    unfold expandPolyRangeV2
    dsimp only
    rcases List.mem_cons.mp hi with rfl | hrest
    · have hb : Nat.ble 15410 (fsq + squanderFaceFast i) = false := by
        cases h : Nat.ble 15410 (fsq + squanderFaceFast i); rfl; have := Nat.ble_eq.mp h; omega
      rw [if_neg (by simp [hb])]
      exact List.mem_append_left _ hc
    · split
      · exact ih hrest
      · exact List.mem_append_right _ (ih hrest)

theorem expandSplitFastV2_subset_next_plane0 {p maxPoly : Nat} {g c : Graph}
    {polyDual? : Option (Nat × List (Nat × Nat))} {ch : List Graph}
    (pl : inv g) (hexp : expandSplitFastV2 p g maxPoly polyDual? = some ch) (hc : c ∈ ch) :
    c ∈ next_plane0 p g := by
  unfold expandSplitFastV2 at hexp
  rw [findMinimalNonFinal_eq] at hexp
  cases hnf : (nonFinals g).isEmpty with
  | true => rw [hnf] at hexp; simp at hexp
  | false =>
    rw [hnf] at hexp; simp only [Bool.false_eq_true, ↓reduceIte] at hexp
    set f := minimalFace (nonFinals g)
    have hnf_ne : nonFinals g ≠ [] := fun e => by rw [e] at hnf; simp at hnf
    have hf_nf : f ∈ nonFinals g := minimal_in_set _ hnf_ne
    have hf : f ∈ g.faces := (List.mem_filter.mp hf_nf).1
    have hfin : f.isFinal = false := by
      have h2 := (List.mem_filter.mp hf_nf).2
      cases hff : f.isFinal; rfl; simp [Face.final, hff] at h2
    have hf_ne : f.vertices ≠ [] := mgp_vertices_nonempty (inv_mgp pl) hf
    split at hexp
    · simp at hexp
    · split at hexp
      · simp only [Option.some.injEq] at hexp; subst hexp; cases hc
      · split at hexp
        · simp only [Option.some.injEq] at hexp; subst hexp; cases hc
        · simp only [Option.some.injEq] at hexp
          subst hexp
          set v := minimalVertexFast2 g f
          have hv : v ∈ f.vertices := minimalVertexFast2_mem g hf_ne
          obtain ⟨i, hi_rng, is, add, hmem_ef, hdup_f, rfl⟩ := expandPolyRangeV2_subset hc
          have hi_bounds := List.mem_range'.mp hi_rng
          have hi3 : 3 ≤ i := by omega
          have hi_ub : i < 4 + p := by unfold maxGon at hi_bounds; omega
          rw [enumFast56_eq, List.mem_map] at hmem_ef
          obtain ⟨is', his', heqp⟩ := hmem_ef
          obtain ⟨rfl, _⟩ := Prod.mk.inj heqp
          have hd := minGraphProps3 (inv_mgp pl) hf
          have hf2 := minGraphProps2 (inv_mgp pl) hf
          have hlen_is : is'.length = i := enumerator_length2 his' (by omega)
          have hincr : incrIndexList is' is'.length f.vertices.length := by
            have h0 := enumerator_correctness (by omega) (by omega) his'; rwa [← hlen_is] at h0
          have hbounds := (incrIndexList_props hincr).2.2.1
          have hdup_orig : containsDuplicateEdge g f v is' = false :=
            containsDuplicateEdge_eq_false_of_fast hd hv hbounds hdup_f
          have hndup' : containsDuplicateEdge g f v is' ≠ true := by rw [hdup_orig]; decide
          rw [subdivFaceFast_eq (inv_mgp pl) hf hfin hv (by omega) his' hndup']
          have hgen : subdivFace g f (indexToVertexList f v is') ∈ generatePolygon i v f g := by
            unfold generatePolygon
            simp only [List.mem_map, List.mem_filter]
            exact ⟨indexToVertexList f v is', ⟨is', ⟨his', by simp [hdup_orig]⟩, rfl⟩, rfl⟩
          exact in_next_plane0I hgen hf_nf hv hi3 hi_ub

theorem expandSplitFastV2_complete_plane0 {p maxPoly : Nat} {H G : Graph}
    {polyDual? : Option (Nat × List (Nat × Nat))} {ch : List Graph}
    (pl : inv H) (hm : maxFinalLen p H)
    (hexp : expandSplitFastV2 p H maxPoly polyDual? = some ch)
    (hr : RTranCl (next_plane0 p) H G) (hfin : G.final = true) (ht : tame G) :
    ∃ C ∈ ch, ∃ G', RTranCl (next_plane0 p) C G' ∧ G'.final = true ∧ PartialIso G' G := by
  unfold expandSplitFastV2 at hexp
  rw [findMinimalNonFinal_eq] at hexp
  cases hnf : (nonFinals H).isEmpty with
  | true => rw [hnf] at hexp; simp at hexp
  | false =>
    rw [hnf] at hexp; simp only [Bool.false_eq_true, ↓reduceIte] at hexp
    set f := minimalFace (nonFinals H)
    set v := minimalVertexFast2 H f
    have hnf_ne : nonFinals H ≠ [] := fun e => by rw [e] at hnf; simp at hnf
    have hf_nf : f ∈ nonFinals H := minimal_in_set _ hnf_ne
    have hf : f ∈ H.faces := (List.mem_filter.mp hf_nf).1
    have hfin_f : f.isFinal = false := by
      have h2 := (List.mem_filter.mp hf_nf).2
      cases hff : f.isFinal; rfl; simp [Face.final, hff] at h2
    have hf_ne : f.vertices ≠ [] := mgp_vertices_nonempty (inv_mgp pl) hf
    have hv : v ∈ f.vertices := minimalVertexFast2_mem H hf_ne
    obtain ⟨i, hi3, hi_ub, C, hC_gen, G', hr', hfin', hiso⟩ :=
      peel_any_edge_complete pl hr hfin f hf_nf v hv
    have hstepC : C ∈ next_plane0 p H := in_next_plane0I hC_gen hf_nf hv hi3 hi_ub
    have plC : inv C := inv_inv_next_plane0 H C hstepC pl
    have plG : inv G := rtrancl_inv pl hr
    have plG' : inv G' := rtrancl_inv plC hr'
    have ht' : tame G' := PartialIso_tame (PartialIso_symm hiso) plG plG' ht
    have hfsq_lt : faceSquanderLowerBound H + squanderFace i < 15410 := by
      have hlb1 : faceSquanderLowerBound H + squanderFace i ≤ faceSquanderLowerBound C :=
        genPoly_incr_facesquander_lb hC_gen pl hf_nf hv hi3
      have hlb2 : faceSquanderLowerBound C ≤ faceSquanderLowerBound G' :=
        rtrancl_faceSquander_mono plC hr'
      obtain ⟨w, ⟨adm1, _, _⟩, hwsum⟩ := ht'.2.2.2.2.2
      have hlb3 : faceSquanderLowerBound G' ≤ (G'.faces.map w).sum :=
        faceSquander_le_total_weight hfin' adm1
      unfold squanderTarget at hwsum; omega
    cases hpb : checkSplitPolyBoundV2 p H f (faceSquanderFast2 H.faces 0) maxPoly polyDual? with
    | false => rw [hpb] at hexp; simp at hexp
    | true =>
      rw [hpb] at hexp; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hexp
      have hi_le_maxPoly : i ≤ maxPoly := by
        by_contra hgt
        have hlt_mp : maxPoly < i := by omega
        unfold checkSplitPolyBoundV2 at hpb
        have hble_mg : Nat.ble (maxGon p) maxPoly = false := by
          cases h : Nat.ble (maxGon p) maxPoly; rfl
          have := Nat.ble_eq.mp h; unfold maxGon at this; omega
        rw [hble_mg] at hpb; simp only [Bool.false_eq_true, ↓reduceIte] at hpb
        cases hlt2 : Nat.blt maxPoly 2 with
        | true => rw [hlt2] at hpb; simp at hpb
        | false =>
          rw [hlt2] at hpb; simp only [Bool.false_eq_true, ↓reduceIte] at hpb
          have hmp2 : 2 ≤ maxPoly := by
            by_contra hc; have := Nat.blt_eq.mpr (show maxPoly < 2 by omega)
            rw [hlt2] at this; cases this
          cases h0b : Nat.ble 15410 (faceSquanderFast2 H.faces 0 + squanderFaceFast (maxPoly + 1)) with
          | true =>
            have hge := Nat.ble_eq.mp h0b
            rw [faceSquanderFast2_eq, faceSquanderFast_graph, squanderFaceFast_eq] at hge
            have hmono : squanderFace (maxPoly + 1) ≤ squanderFace i :=
              squanderFace_mono (by omega) (by omega)
            omega
          | false =>
            rw [h0b] at hpb; simp only [Bool.false_eq_true, ↓reduceIte] at hpb
            cases hpd : polyDual? with
            | none => rw [hpd] at hpb; simp at hpb
            | some pr =>
              obtain ⟨D, duals⟩ := pr
              rw [hpd] at hpb; dsimp only at hpb
              have hfalse := b2FarkasCheckForPolyV2_sound_plane0 (k0 := maxPoly + 1)
                (D := D) (duals := duals) pl hm hf hfin_f hv (by omega) (by omega)
                hC_gen hstepC hr' hfin' ht'
              rw [hfalse] at hpb; cases hpb
      have hC_gen_mem := hC_gen
      unfold generatePolygon at hC_gen_mem
      simp only [List.mem_map, List.mem_filter] at hC_gen_mem
      obtain ⟨_, ⟨is, ⟨his, hndup_b⟩, rfl⟩, hC_eq⟩ := hC_gen_mem
      have hdup_f : containsDuplicateEdge H f v is = false := by
        cases h : containsDuplicateEdge H f v is
        · rfl
        · rw [h] at hndup_b; simp at hndup_b
      have hndup' : containsDuplicateEdge H f v is ≠ true := by rw [hdup_f]; decide
      have h10G' : 13 ≤ G'.countVertices ∧ G'.countVertices ≤ 15 := of_decide_eq_true ht'.2.1
      have hcv_C_le15 : C.countVertices ≤ 15 :=
        le_trans (rtrancl_countVertices_mono plC hr') h10G'.2
      have hcv_ge : H.countVertices + countAdjDups is ≤ C.countVertices := by
        rw [← hC_eq]; exact countVertices_subdivFace_ge (inv_mgp pl) hf hv (by omega) his
      have hcv_H_le15 : H.countVertices ≤ 15 := by omega
      have hadd_le : countAdjDups is ≤ 15 - H.countVertices := by omega
      have hb15 : Nat.blt 15 H.countVertices = false := by
        cases h : Nat.blt 15 H.countVertices; rfl; have := Nat.blt_eq.mp h; omega
      rw [hb15] at hexp; simp only [Bool.false_eq_true, ↓reduceIte] at hexp
      have hhi_ge3 : 3 ≤ min maxPoly (maxGon p) := by unfold maxGon; omega
      have hb3 : Nat.blt (min maxPoly (maxGon p)) 3 = false := by
        cases h : Nat.blt (min maxPoly (maxGon p)) 3; rfl; have := Nat.blt_eq.mp h; omega
      rw [hb3] at hexp; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hexp
      refine ⟨C, ?_, G', hr', hfin', hiso⟩
      rw [← hexp]
      apply mem_expandPolyRangeV2 (i := i)
      · exact List.mem_range'.mpr ⟨i - 3, by unfold maxGon; omega, by omega⟩
      · rw [faceSquanderFast2_eq, faceSquanderFast_graph, squanderFaceFast_eq]; exact hfsq_lt
      · have his_fast : (is, countAdjDups is) ∈ enumFast56 i f.vertices.length := by
          rw [enumFast56_eq]; exact List.mem_map.mpr ⟨is, his, rfl⟩
        have hdup_fast : containsDupEdgeFast f.vertices.length (buildBvs f v) (buildNbrs H (buildBvs f v)) is = false := by
          cases h : containsDupEdgeFast f.vertices.length (buildBvs f v) (buildNbrs H (buildBvs f v)) is
          · rfl
          · exfalso
            have hd := minGraphProps3 (inv_mgp pl) hf
            have hf2 := minGraphProps2 (inv_mgp pl) hf
            have hlen_is : is.length = i := enumerator_length2 his (by omega)
            have hincr : incrIndexList is is.length f.vertices.length := by
              have h0 := enumerator_correctness (by omega) (by omega) his; rwa [← hlen_is] at h0
            have hbounds := (incrIndexList_props hincr).2.2.1
            have hdt := containsDupEdgeFast_imp hd hv hbounds h
            rw [hdt] at hdup_f; cases hdup_f
        have hproj_false : projDegExceedsV2 (buildBdStatsV2 H (buildBvs f v))
            (maxDegOfFsq (faceSquanderFast2 H.faces 0 + squanderFaceFast i)) i is = false :=
          projDegExceedsV2_sound_plane0 pl hf hfin_f hv (by omega) his hndup' hC_eq.symm
            hC_gen hstepC hr' hfin' ht'
        have hsf_fast : C = subdivFaceFast H f (buildBvs f v) is := by
          rw [subdivFaceFast_eq (inv_mgp pl) hf hfin_f hv (by omega) his hndup', hC_eq]
        apply mem_generatePolygonFastV2Go his_fast hadd_le hdup_fast hproj_false hsf_fast
        intro hcf
        rw [isFinalFaces_eq_final] at hcf
        have hCG' : G' = C := by
          cases hr' with
          | refl => rfl
          | succs hst _ =>
            unfold next_plane0 at hst
            have hnf_nil : nonFinals C = [] := List.isEmpty_iff.mp hcf
            simp [hnf_nil] at hst
        subst hCG'
        unfold isTameFastV2b
        simp only [Bool.and_eq_true, Nat.ble_eq]
        exact ⟨⟨h10G'.1, h10G'.2⟩,
          tame11a12oFastAux_of (minGraphProps4 (inv_mgp plC)) ht'.2.2.1 ht'.2.2.2.2.1⟩

theorem Safe_of_expandSplitFastV2 {p maxPoly : Nat} {H : Graph}
    {polyDual? : Option (Nat × List (Nat × Nat))} {ch : List Graph}
    (hv : ValidNode p H)
    (hexp : expandSplitFastV2 p H maxPoly polyDual? = some ch)
    (hch : ∀ c ∈ ch, Safe p c) : Safe p H := by
  intro G hr hfin ht
  obtain ⟨C, hC_mem, G', hr', hfin', hiso⟩ :=
    expandSplitFastV2_complete_plane0 hv.1 hv.2 hexp hr hfin ht
  have plC : inv C := inv_inv_next_plane0 H C (expandSplitFastV2_subset_next_plane0 hv.1 hexp hC_mem) hv.1
  have plG : inv G := rtrancl_inv hv.1 hr
  have plG' : inv G' := rtrancl_inv plC hr'
  have ht' : tame G' := PartialIso_tame (PartialIso_symm hiso) plG plG' ht
  exact PartialIso_inIso_Archive hiso (hch C hC_mem G' hr' hfin' ht')

/-! ### 9. Unified `ProdCert` v2 Iso-DAG Soundness (`checkPackedIsoDagV2_sound`) -/

theorem checkProdIsoDagChunkV2_sound {p : Nat} {arch : List (fgraph Nat)}
    (harch : ∀ a ∈ arch, a ∈ Archive)
    (cs : List ProdIsoDagStepV2) :
    ∀ (st st' : List DagFrame) (tbl tbl' : CertMap) (Q : Prop),
      checkProdIsoDagChunkV2 p arch cs (st, tbl) = some (st', tbl') →
      tbl.All (CachedSafe p) →
      (tbl'.All (CachedSafe p) → StackOk p Q st') →
      StackOk p Q st := by
  induction cs with
  | nil =>
    intro st st' tbl tbl' Q hchk htbl hcont
    simp only [checkProdIsoDagChunkV2, Option.some.injEq, Prod.mk.injEq] at hchk
    obtain ⟨rfl, rfl⟩ := hchk
    exact hcont htbl
  | cons c cs ih =>
    intro st st' tbl tbl' Q hchk htbl hcont
    cases st with
    | nil => cases c <;> simp [checkProdIsoDagChunkV2] at hchk
    | cons fr rest =>
      cases fr with
      | todo g =>
        cases c with
        | prunedB1 =>
          simp only [checkProdIsoDagChunkV2] at hchk
          cases hb : pruneB1Fast g with
          | false => simp [hb] at hchk
          | true =>
            simp only [hb, ↓reduceIte] at hchk
            rw [pruneB1Fast_eq] at hb
            intro hvg
            exact ⟨fun G hr hfin ht => absurd ht (pruneB1_sound_plane0 hvg.1 hb G hr hfin),
              ih rest st' tbl tbl' Q hchk htbl hcont⟩
        | prunedB2Greedy =>
          simp only [checkProdIsoDagChunkV2] at hchk
          cases hb : b2FarkasCheckV2 p g 1 (greedyB2Duals p g) with
          | false => simp [hb] at hchk
          | true =>
            simp only [hb, ↓reduceIte] at hchk
            intro hvg
            exact ⟨fun G hr hfin ht => absurd ht (b2FarkasCheckV2_sound_plane0 hvg.1 hvg.2 hb G hr hfin),
              ih rest st' tbl tbl' Q hchk htbl hcont⟩
        | prunedB2Single v =>
          simp only [checkProdIsoDagChunkV2] at hchk
          cases hb : b2SingleFast p g v with
          | false => simp [hb] at hchk
          | true =>
            simp only [hb, ↓reduceIte] at hchk
            intro hvg
            exact ⟨fun G hr hfin ht => absurd ht (b2SingleFast_sound hvg.1 hvg.2 hb G hr hfin),
              ih rest st' tbl tbl' Q hchk htbl hcont⟩
        | prunedB2Pair u v =>
          simp only [checkProdIsoDagChunkV2] at hchk
          cases hb : b2PairFast p g u v with
          | false => simp [hb] at hchk
          | true =>
            simp only [hb, ↓reduceIte] at hchk
            intro hvg
            exact ⟨fun G hr hfin ht => absurd ht (b2PairFast_sound hvg.1 hvg.2 hb G hr hfin),
              ih rest st' tbl tbl' Q hchk htbl hcont⟩
        | prunedB2 D duals =>
          simp only [checkProdIsoDagChunkV2] at hchk
          cases hb : b2FarkasCheckV2 p g D duals with
          | false => simp [hb] at hchk
          | true =>
            simp only [hb, ↓reduceIte] at hchk
            intro hvg
            exact ⟨fun G hr hfin ht => absurd ht (b2FarkasCheckV2_sound_plane0 hvg.1 hvg.2 hb G hr hfin),
              ih rest st' tbl tbl' Q hchk htbl hcont⟩
        | final idx perm fm mir =>
          simp only [checkProdIsoDagChunkV2] at hchk
          cases hgf : isFinalFaces g.faces with
          | false => simp [hgf] at hchk
          | true =>
            simp only [hgf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
            cases hget : listGetOpt arch idx with
            | none => rw [hget] at hchk; simp at hchk
            | some a =>
              rw [hget] at hchk
              cases hiso : checkIsoWitnessFast (g.faces.map Face.vertices) a perm fm mir with
              | false => simp [hiso] at hchk
              | true =>
                simp only [hiso, ↓reduceIte] at hchk
                intro hvg
                refine ⟨fun G hr _ _ => ?_, ih rest st' tbl tbl' Q hchk htbl hcont⟩
                have hgf' : g.final = true := by rwa [← isFinalFaces_eq_final]
                have hGg : G = g := by
                  cases hr with
                  | refl => rfl
                  | succs hst _ =>
                    unfold next_plane0 at hst
                    have hnf_nil : nonFinals g = [] := List.isEmpty_iff.mp hgf'
                    simp [hnf_nil] at hst
                subst hGg
                exact ⟨a, harch a (listGetOpt_mem hget), checkIsoWitnessFast_sound hiso⟩
        | isoMerge targetSlot perm fm mir =>
          simp only [checkProdIsoDagChunkV2] at hchk
          cases hget : tbl.get targetSlot with
          | none => rw [hget] at hchk; simp at hchk
          | some target =>
            rw [hget] at hchk
            cases hiso : checkPartialIsoWitnessFast g target perm fm mir with
            | false => simp [hiso] at hchk
            | true =>
              simp only [hiso, ↓reduceIte] at hchk
              have htarget : CachedSafe p target := CertMap.get_all htbl hget
              have hpiso : PartialIso g target := checkPartialIsoWitnessFast_sound hiso
              intro hvg
              exact ⟨Safe_of_PartialIso hvg.1 htarget.1.1 hpiso htarget.2,
                ih rest st' tbl tbl' Q hchk htbl hcont⟩
        | split maxPoly polyDual? =>
          simp only [checkProdIsoDagChunkV2] at hchk
          cases hexp : expandSplitFastV2 p g maxPoly polyDual? with
          | none => rw [hexp] at hchk; simp at hchk
          | some ch =>
            rw [hexp] at hchk; dsimp only at hchk; rw [pushTodos_eq] at hchk
            intro hvg
            have hok := ih (ch.reverse.map DagFrame.todo ++ rest) st' tbl tbl' Q hchk htbl hcont
            obtain ⟨hch_safe, hrest_ok⟩ :=
              StackOk_map_todo_append
                (fun c hc => ValidNode_next_plane0 hvg
                  (expandSplitFastV2_subset_next_plane0 hvg.1 hexp (List.mem_reverse.mp hc)))
                hok
            exact ⟨Safe_of_expandSplitFastV2 hvg hexp (fun c hc => hch_safe c (List.mem_reverse.mpr hc)), hrest_ok⟩
        | splitCache slot maxPoly polyDual? =>
          simp only [checkProdIsoDagChunkV2] at hchk
          cases hexp : expandSplitFastV2 p g maxPoly polyDual? with
          | none => rw [hexp] at hchk; simp at hchk
          | some ch =>
            rw [hexp] at hchk; dsimp only at hchk; rw [pushTodos_eq] at hchk
            intro hvg
            have hok := ih (ch.reverse.map DagFrame.todo ++ (DagFrame.commit slot g :: rest))
              st' tbl tbl' Q hchk htbl hcont
            obtain ⟨hch_safe, hcommit_ok⟩ :=
              StackOk_map_todo_append
                (fun c hc => ValidNode_next_plane0 hvg
                  (expandSplitFastV2_subset_next_plane0 hvg.1 hexp (List.mem_reverse.mp hc)))
                hok
            have hg_safe : Safe p g :=
              Safe_of_expandSplitFastV2 hvg hexp (fun c hc => hch_safe c (List.mem_reverse.mpr hc))
            exact ⟨hg_safe, hcommit_ok ⟨hvg, hg_safe⟩⟩
        | commit | invalid => simp [checkProdIsoDagChunkV2] at hchk
      | commit slot g =>
        cases c with
        | commit =>
          simp only [checkProdIsoDagChunkV2] at hchk
          intro hcached
          exact ih rest st' (tbl.set slot g) tbl' Q hchk (CertMap.set_all htbl hcached) hcont
        | prunedB1 | prunedB2Greedy | prunedB2Single _ | prunedB2Pair _ _ | prunedB2 _ _
        | final _ _ _ _ | isoMerge _ _ _ _ | split _ _ | splitCache _ _ _ | invalid =>
          simp [checkProdIsoDagChunkV2] at hchk

theorem checkPackedIsoDagV2_sound {p : Nat} {arch : List (fgraph Nat)}
    {seedEntries : List (Nat × PackedGraph)} {root : Graph} {ps : List Nat}
    (harch : ∀ a ∈ arch, a ∈ Archive)
    (hseed : ∀ e ∈ seedEntries, CachedSafe p (unpackGraph e.2))
    (hvalid : ValidNode p root)
    (hchk : checkPackedIsoDagV2 p arch seedEntries root ps = true) :
    Safe p root := by
  unfold checkPackedIsoDagV2 at hchk
  rw [checkPackedIsoDagChunkV2_eq_decode] at hchk
  cases hres : checkProdIsoDagChunkV2 p arch (decodeIsoStepsV2 ps)
      ([DagFrame.todo root], certMapOfPackedList seedEntries) with
  | none => rw [hres] at hchk; simp at hchk
  | some pair =>
    obtain ⟨st', tbl'⟩ := pair
    cases st' with
    | cons _ _ => rw [hres] at hchk; simp at hchk
    | nil =>
      exact (checkProdIsoDagChunkV2_sound harch (decodeIsoStepsV2 ps) [DagFrame.todo root] []
        (certMapOfPackedList seedEntries) tbl' True hres
        (certMapOfPackedList_all seedEntries hseed) (fun _ => trivial) hvalid).1

theorem cached_safe_of_packed_isodag_v2 {p : Nat} {arch : List (fgraph Nat)}
    {seedEntries : List (Nat × PackedGraph)} {pg : PackedGraph}
    {path : List (Nat × Nat)} {ps : List Nat}
    (harch : ∀ a ∈ arch, a ∈ Archive)
    (hseed : ∀ e ∈ seedEntries, CachedSafe p (unpackGraph e.2))
    (hpath : checkRootPathV2 p path (unpackGraph pg) = true)
    (hchk : checkPackedIsoDagV2 p arch seedEntries (unpackGraph pg) ps = true) :
    CachedSafe p (unpackGraph pg) :=
  let hv := validNode_of_rootPathV2 hpath
  ⟨hv, checkPackedIsoDagV2_sound harch hseed hv hchk⟩

theorem same_p_tame_of_packed_isodag_v2 {p : Nat} {arch : List (fgraph Nat)}
    {seedEntries : List (Nat × PackedGraph)} {ps : List Nat}
    (harch : ∀ a ∈ arch, a ∈ Archive)
    (hseed : ∀ e ∈ seedEntries, CachedSafe p (unpackGraph e.2))
    (hchk : checkPackedIsoDagV2 p arch seedEntries (Seed p) ps = true) :
    ∀ g, TameEnumP p g → tame g → inIso g.fgraph Archive :=
  same_p_tame_of_safe (checkPackedIsoDagV2_sound harch hseed (ValidNode_Seed p) hchk)

end Kepler.Graphs.ProdCert.V2
