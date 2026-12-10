/-
Zero-sorry, standard-three soundness proofs for `Kepler.Graphs.KernCertChecker`.

Proves:
1. `checkIsoWitness_sound` & `farkas_algebra_sound`
2. `faceStats_spec` & `faceSquanderFast_graph`
3. Monotonicity & invariants along `RTranCl (next_plane0 p)` (`inv`, `maxFinalLen`,
   `degree`, `tri`, `quad`, `except`, `countVertices`, `faceSquanderLowerBound`, `finalVertex`)
4. Global degree bounds (`fsq >= 917 -> deg <= 6`, `fsq >= 9115 -> deg <= 5`) and
   Upgrade 4a (`fsq >= 10591 -> no new exceptional face`)
5. Backward weight pullback `weight_pullback_rtrancl`
6. `b2RowInfo_sound` & `b2FarkasCheck_sound`
7. `pruneB1_sound`
8. `next_tame_subset_v2b`
9. `runCert_sound`, `runCertChunk_sound`, `same_p_tame_of_cert`,
   `same_p_tame_of_cert_root`, and `completeness_tame`.
-/
import Kepler.Graphs.KernCertChecker
import Kepler.Graphs.CertCheck
import Kepler.Graphs.Worklist

namespace Kepler.Graphs.KernCert
open Kepler.Graphs

/-! ### 1. `checkIsoWitness_sound` & `farkas_algebra_sound` -/

theorem containsNat_iff (v : Nat) (xs : List Nat) : containsNat v xs = true ↔ v ∈ xs := by
  induction xs with
  | nil => simp [containsNat]
  | cons x xs ih =>
    simp only [containsNat, List.mem_cons]
    by_cases h : x = v
    · subst h; simp
    · have hb : (x == v) = false := beq_eq_false_iff_ne.mpr h
      simp [hb, Ne.symm h, ih]

theorem nodupNat_sound {xs : List Nat} (h : nodupNat xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hmem
    have hc := (containsNat_iff x xs).mpr hmem
    rw [h.1] at hc
    cases hc

theorem listNatEq_iff (xs ys : List Nat) : listNatEq xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [listNatEq]
    | cons _ _ => simp [listNatEq]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listNatEq]
    | cons y ys =>
      simp only [listNatEq, Bool.and_eq_true, beq_iff_eq, List.cons.injEq, ih]

theorem containsFace_iff (f : List Nat) (fs : List (List Nat)) :
    containsFace f fs = true ↔ f ∈ fs := by
  induction fs with
  | nil => simp [containsFace]
  | cons x xs ih =>
    simp only [containsFace, List.mem_cons]
    cases h : listNatEq x f with
    | true =>
      have heq := (listNatEq_iff x f).mp h
      simp [heq]
    | false =>
      have hne : f ≠ x := fun e => by
        subst e
        have ht := (listNatEq_iff f f).mpr rfl
        rw [h] at ht; cases ht
      simp [hne, ih]

theorem allContainedIn_iff (target xs : List (List Nat)) :
    allContainedIn target xs = true ↔ ∀ f ∈ xs, f ∈ target := by
  induction xs with
  | nil => simp [allContainedIn]
  | cons x xs ih =>
    simp only [allContainedIn, Bool.and_eq_true, containsFace_iff, ih]
    constructor
    · intro ⟨hx, hxs⟩ f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hx
      · exact hxs f hf
    · intro h
      exact ⟨h x List.mem_cons_self, fun f hf => h f (List.mem_cons_of_mem _ hf)⟩

theorem mapFacePerm_sound {n : Nat} {perm F F' : List Nat}
    (h : mapFacePerm n perm F = some F') :
    (∀ v ∈ F, v < n) ∧ F' = F.map (fun v => perm.getD v 0) := by
  induction F generalizing F' with
  | nil =>
    simp only [mapFacePerm, Option.some.injEq] at h
    exact ⟨by simp, h.symm⟩
  | cons v vs ih =>
    simp only [mapFacePerm] at h
    cases hle : Nat.ble n v with
    | true => rw [hle] at h; simp at h
    | false =>
      rw [hle] at h
      have hlt : v < n := by
        have hnot : ¬ (n ≤ v) := by
          intro hnv
          have ht : Nat.ble n v = true := Nat.ble_eq.mpr hnv
          rw [hle] at ht; cases ht
        omega
      cases hm : mapFacePerm n perm vs with
      | none => rw [hm] at h; simp at h
      | some ws =>
        rw [hm] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        obtain ⟨hvs, rfl⟩ := ih hm
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hlt
          · exact hvs x hx
        · rw [← h]; rfl

theorem mapFgraphPerm_sound {n : Nat} {perm : List Nat} {fg mapped : List (List Nat)}
    (h : mapFgraphPerm n perm fg = some mapped) :
    (∀ F ∈ fg, F ≠ [] ∧ ∀ v ∈ F, v < n) ∧
    mapped = fg.map (fun F => rotate_min (F.map (fun v => perm.getD v 0))) := by
  induction fg generalizing mapped with
  | nil =>
    simp only [mapFgraphPerm, Option.some.injEq] at h
    exact ⟨by simp, h.symm⟩
  | cons F Fs ih =>
    simp only [mapFgraphPerm] at h
    cases he : F.isEmpty with
    | true => rw [he] at h; simp at h
    | false =>
      rw [he] at h
      have hne : F ≠ [] := by intro e; subst e; simp at he
      cases h1 : mapFacePerm n perm F with
      | none => rw [h1] at h; simp at h
      | some F' =>
        rw [h1] at h
        cases h2 : mapFgraphPerm n perm Fs with
        | none => rw [h2] at h; simp at h
        | some Fs' =>
          rw [h2] at h
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          obtain ⟨hFlt, rfl⟩ := mapFacePerm_sound h1
          obtain ⟨hFs, rfl⟩ := ih h2
          refine ⟨?_, ?_⟩
          · intro G hG
            rcases List.mem_cons.mp hG with rfl | hG
            · exact ⟨hne, hFlt⟩
            · exact hFs G hG
          · rw [← h]; rfl

theorem min_list_mem_of_ne_nil {xs : List Nat} (h : xs ≠ []) : min_list xs ∈ xs := by
  induction xs with
  | nil => exact absurd rfl h
  | cons x xs ih =>
    cases xs with
    | nil => simp [min_list]
    | cons y ys =>
      have hne : y :: ys ≠ [] := List.cons_ne_nil _ _
      have hm := ih hne
      rw [min_list]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : x ≤ min_list (y :: ys)
      · rw [Nat.min_eq_left hle]; exact List.mem_cons_self
      · rw [Nat.min_eq_right (by omega)]; exact List.mem_cons_of_mem _ hm

theorem cong_rotate_min_of_ne_nil {xs : List Nat} (h : xs ≠ []) : cong xs (rotate_min xs) :=
  cong_rotate_to (min_list_mem_of_ne_nil h)

theorem injOn_getD_of_nodup {perm : List Nat} (hnd : perm.Nodup) :
    Set.InjOn (fun v => perm.getD v 0) {v | v < perm.length} := by
  intro a ha b hb hab
  have ha' : a < perm.length := ha
  have hb' : b < perm.length := hb
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha',
    List.getElem?_eq_getElem hb', Option.getD_some] at hab
  exact (List.Nodup.getElem_inj_iff hnd).mp hab

theorem checkIsoWitness_sound {fg arch : fgraph Nat} {perm : List Nat} {mirror : Bool}
    (h : checkIsoWitness fg arch perm mirror = true) : fg ≃ arch := by
  unfold checkIsoWitness at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hndB, _⟩, harchNe⟩, hmatch⟩ := h
  have hnd : perm.Nodup := nodupNat_sound hndB
  cases hm : mapFgraphPerm perm.length perm fg with
  | none => rw [hm] at hmatch; simp at hmatch
  | some mapped =>
    rw [hm] at hmatch
    simp only [Bool.and_eq_true] at hmatch
    obtain ⟨hsub1, hsub2⟩ := hmatch
    rw [allContainedIn_iff] at hsub1 hsub2
    obtain ⟨hfgInfo, rfl⟩ := mapFgraphPerm_sound hm
    set φ : Nat → Nat := fun v => perm.getD v 0
    have hinj : Set.InjOn φ (⋃ F ∈ {F | F ∈ fg}, {v | v ∈ F}) := by
      refine Set.InjOn.mono ?_ (injOn_getD_of_nodup hnd)
      intro v hv
      simp only [Set.mem_iUnion, Set.mem_setOf_eq] at hv ⊢
      obtain ⟨F, hF, hvF⟩ := hv
      exact (hfgInfo F hF).2 v hvF
    set target0 : fgraph Nat := if mirror then arch.map List.reverse else arch
    have htarget0Ne : ∀ F' ∈ target0, F' ≠ [] := by
      intro F' hF'
      cases mirror
      · simp only [target0, Bool.false_eq_true, ↓reduceIte] at hF'
        have hb := harchNe F' hF'
        intro e; subst e; simp at hb
      · simp only [target0, ↓reduceIte, List.mem_map] at hF'
        obtain ⟨G, hG, rfl⟩ := hF'
        have hb := harchNe G hG
        intro e
        have hG0 : G = [] := List.reverse_eq_nil_iff.mp e
        subst hG0; simp at hb
    have hHom : is_pr_Hom φ {F | F ∈ fg} {F | F ∈ target0} := by
      constructor
      · intro F hF
        have hmem : rotate_min (F.map φ) ∈ target0.map rotate_min :=
          hsub1 _ (List.mem_map_of_mem hF)
        obtain ⟨F', hF', heq⟩ := List.mem_map.mp hmem
        have hFne : F.map φ ≠ [] := by
          intro e; exact (hfgInfo F hF).1 (List.map_eq_nil_iff.mp e)
        have hc1 := cong_rotate_min_of_ne_nil hFne
        have hc2 := cong_rotate_min_of_ne_nil (htarget0Ne F' hF')
        exact ⟨F', hF', cong_trans hc1 (heq ▸ cong_sym hc2)⟩
      · intro F' hF'
        have hmem : rotate_min F' ∈ fg.map (fun F => rotate_min (F.map φ)) :=
          hsub2 _ (List.mem_map_of_mem hF')
        obtain ⟨F, hF, heq⟩ := List.mem_map.mp hmem
        have hFne : F.map φ ≠ [] := by
          intro e; exact (hfgInfo F hF).1 (List.map_eq_nil_iff.mp e)
        have hc1 := cong_rotate_min_of_ne_nil hFne
        have hc2 := cong_rotate_min_of_ne_nil (htarget0Ne F' hF')
        exact ⟨F, hF, cong_trans hc1 (heq ▸ cong_sym hc2)⟩
    refine ⟨φ, ?_⟩
    cases hm' : mirror
    · left
      simp only [target0, hm', Bool.false_eq_true, ↓reduceIte] at hHom
      exact ⟨hHom, hinj⟩
    · right
      simp only [target0, hm', ↓reduceIte] at hHom
      have hset : {F | F ∈ arch.map List.reverse} = List.reverse '' {F | F ∈ arch} := by
        ext F; simp [List.mem_map, Set.mem_image]
      rw [hset] at hHom
      exact ⟨hHom, hinj⟩

theorem farkas_sum_le (D : Nat) (c d W : Face → Nat) (fs : List Face)
    (hc : ∀ f ∈ fs, c f ≤ D) (hd : ∀ f ∈ fs, d f ≤ W f) :
    (fs.map (fun f => c f * W f)).sum + (fs.map (fun f => (D - c f) * d f)).sum ≤
      D * (fs.map W).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have hcf := hc f List.mem_cons_self
    have hdf := hd f List.mem_cons_self
    have hih := ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))
                   (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    have h1 : (D - c f) * d f ≤ (D - c f) * W f := Nat.mul_le_mul_left _ hdf
    have h2 : c f * W f + (D - c f) * W f = D * W f := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hcf]
    omega

theorem farkas_algebra_sound {D target rhsVert : Nat} {c d W : Face → Nat} {fs : List Face}
    (hD : 0 < D)
    (hc : ∀ f ∈ fs, c f ≤ D)
    (hd : ∀ f ∈ fs, d f ≤ W f)
    (hvert : rhsVert ≤ (fs.map (fun f => c f * W f)).sum)
    (hbound : target * D ≤ rhsVert + (fs.map (fun f => (D - c f) * d f)).sum) :
    target ≤ (fs.map W).sum := by
  have hsum := farkas_sum_le D c d W fs hc hd
  have hmul : D * target ≤ D * (fs.map W).sum := by
    rw [Nat.mul_comm D target]; omega
  exact Nat.le_of_mul_le_mul_left hmul hD

/-! ### 2. `faceStats_spec` & `faceSquanderFast` -/

theorem faceStatsAux_spec (fs : List Face) (deg0 : Nat) (fin0 : Bool) (t0 q0 e0 : Nat) :
    faceStatsAux fs deg0 fin0 t0 q0 e0 =
      (deg0 + fs.length,
       fin0 && fs.all Face.final,
       t0 + (fs.filter (fun f => f.final && f.vertices.length == 3)).length,
       q0 + (fs.filter (fun f => f.final && f.vertices.length == 4)).length,
       e0 + (fs.filter (fun f => f.final && decide (5 ≤ f.vertices.length))).length) := by
  induction fs generalizing deg0 fin0 t0 q0 e0 with
  | nil => simp [faceStatsAux]
  | cons f rest ih =>
    unfold faceStatsAux
    cases hf : f.isFinal with
    | false =>
      have hff : f.final = false := hf
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      simp only [List.length_cons, List.all_cons, hff, Bool.false_and, Bool.and_false,
        List.filter_cons]
      refine Prod.ext (by omega) (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl rfl)))
    | true =>
      have hff : f.final = true := hf
      simp only [↓reduceIte]
      by_cases h3 : f.vertices.length = 3
      · have hb3 : (f.vertices.length == 3) = true := beq_iff_eq.mpr h3
        have hb4 : (f.vertices.length == 4) = false := beq_eq_false_iff_ne.mpr (by omega)
        have h5 : ¬ (5 ≤ f.vertices.length) := by omega
        simp only [hb3, ↓reduceIte]
        rw [ih]
        simp only [List.length_cons, List.all_cons, hff, Bool.true_and, List.filter_cons,
          hb3, hb4, decide_eq_false h5, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq,
          and_true, true_and]
        exact ⟨by omega, by omega⟩
      · have hb3 : (f.vertices.length == 3) = false := beq_eq_false_iff_ne.mpr h3
        simp only [hb3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : f.vertices.length = 4
        · have hb4 : (f.vertices.length == 4) = true := beq_iff_eq.mpr h4
          have h5 : ¬ (5 ≤ f.vertices.length) := by omega
          simp only [hb4, ↓reduceIte]
          rw [ih]
          simp only [List.length_cons, List.all_cons, hff, Bool.true_and, List.filter_cons,
            hb3, hb4, decide_eq_false h5, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq,
            and_true, true_and]
          exact ⟨by omega, by omega⟩
        · have hb4 : (f.vertices.length == 4) = false := beq_eq_false_iff_ne.mpr h4
          simp only [hb4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : 5 ≤ f.vertices.length
          · have hb5 : Nat.ble 5 f.vertices.length = true := Nat.ble_eq.mpr h5
            simp only [hb5, ↓reduceIte]
            rw [ih]
            simp only [List.length_cons, List.all_cons, hff, Bool.true_and, List.filter_cons,
              hb3, hb4, decide_eq_true h5, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
            exact ⟨by omega, by omega⟩
          · have hb5 : Nat.ble 5 f.vertices.length = false := by
              cases h : Nat.ble 5 f.vertices.length with
              | false => rfl
              | true => exact absurd (Nat.ble_eq.mp h) h5
            simp only [hb5, Bool.false_eq_true, ↓reduceIte]
            rw [ih]
            simp only [List.length_cons, List.all_cons, hff, Bool.true_and, List.filter_cons,
              hb3, hb4, decide_eq_false h5, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]
            omega

theorem faceStats_spec (fs : List Face) :
    faceStats fs =
      (fs.length,
       fs.all Face.final,
       (fs.filter (fun f => f.final && f.vertices.length == 3)).length,
       (fs.filter (fun f => f.final && f.vertices.length == 4)).length,
       (fs.filter (fun f => f.final && decide (5 ≤ f.vertices.length))).length) := by
  unfold faceStats
  rw [faceStatsAux_spec]
  simp

theorem faceStats_graph (g : Graph) (v : Vertex) :
    faceStats (g.facesAt v) =
      (degree g v, finalVertex g v, tri g v, quad g v, except g v) := by
  rw [faceStats_spec]
  rfl

theorem faceSquanderFast_spec (fs : List Face) (acc : Nat) :
    faceSquanderFast fs acc =
      acc + ((fs.filter Face.final).map (fun f => squanderFace f.vertices.length)).sum := by
  induction fs generalizing acc with
  | nil => simp [faceSquanderFast]
  | cons f rest ih =>
    unfold faceSquanderFast
    cases hf : f.isFinal with
    | true =>
      have hff : f.final = true := hf
      simp only [↓reduceIte, List.filter_cons, hff, List.map_cons, List.sum_cons]
      rw [ih]; omega
    | false =>
      have hff : f.final = false := hf
      simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, hff]
      rw [ih]

theorem faceSquanderFast_graph (g : Graph) :
    faceSquanderFast g.faces 0 = faceSquanderLowerBound g := by
  rw [faceSquanderFast_spec, Nat.zero_add]
  rfl

/-! ### 3. Monotonicity & Invariants along `RTranCl (next_plane0 p)` -/

theorem next_tame_subset_next_plane0 {p : Nat} {g g' : Graph}
    (pl : inv g) (h : g' ∈ next_tame p g) : g' ∈ next_plane0 p g := by
  have h0 : g' ∈ next_tame0 p g := (List.mem_filter.mp h).1
  have hp : g' ∈ next_plane p g := next_tame0_subset_plane h0
  exact mgp_next_plane0_if_next_plane (inv_mgp pl) hp

theorem inv_inv_next_tame {p : Nat} {g g' : Graph}
    (h : g' ∈ next_tame p g) (pl : inv g) : inv g' :=
  inv_inv_next_plane0 g g' (next_tame_subset_next_plane0 pl h) pl

theorem rtrancl_inv {p : Nat} {g g' : Graph}
    (pl : inv g) (hr : RTranCl (next_plane0 p) g g') : inv g' :=
  RTranCl_induct hr pl inv_inv_next_plane0

theorem rtrancl_next_tame_to_plane0 {p : Nat} {g g' : Graph}
    (pl : inv g) (hr : RTranCl (next_tame p) g g') : RTranCl (next_plane0 p) g g' := by
  induction hr with
  | refl => exact .refl
  | succs hstep _ ih =>
    have h0 := next_tame_subset_next_plane0 pl hstep
    exact .succs h0 (ih (inv_inv_next_plane0 _ _ h0 pl))

theorem rtrancl_inv_next_tame {p : Nat} {g g' : Graph}
    (pl : inv g) (hr : RTranCl (next_tame p) g g') : inv g' :=
  rtrancl_inv pl (rtrancl_next_tame_to_plane0 pl hr)

/-- All final faces of `g` have length at most `maxGon p`. -/
def maxFinalLen (p : Nat) (g : Graph) : Prop :=
  ∀ f ∈ finals g, f.vertices.length ≤ maxGon p

theorem maxFinalLen_Seed (p : Nat) : maxFinalLen p (Seed p) := by
  intro f hf
  simp only [finals, Seed, graph, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf.1 with rfl | rfl
  · simp [List.length_range]
  · simp [Face.final] at hf

theorem maxFinalLen_next_plane0 {p : Nat} {g g' : Graph}
    (pl : inv g) (h : g' ∈ next_plane0 p g) (hm : maxFinalLen p g) :
    maxFinalLen p g' := by
  obtain ⟨f0, hf0, v0, hv0, i, hi, hg'⟩ := next_plane0_ex h
  have hi3 : 3 ≤ i := by rw [List.mem_range'] at hi; omega
  have himax : i ≤ maxGon p := by rw [List.mem_range'] at hi; unfold maxGon at *; omega
  obtain ⟨f', hf'new, hf'old, hlen'⟩ := genPoly_new_face hg' (inv_mgp pl) hf0 hv0 hi3
  have pl' : inv g' := inv_inv_next_plane0 g g' h pl
  have hd : (finals g).Nodup := (minGraphProps11' (inv_mgp pl)).filter _
  have hd' : (finals g').Nodup := (minGraphProps11' (inv_mgp pl')).filter _
  have hsub : (finals g).toFinset ⊆ (finals g').toFinset := fun x hx =>
    List.mem_toFinset.mpr (next_plane0_finals_incr h (List.mem_toFinset.mp hx))
  have hsub2 : insert f' (finals g).toFinset ⊆ (finals g').toFinset := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact List.mem_toFinset.mpr hf'new
    · exact hsub hx
  have hcard_eq : (insert f' (finals g).toFinset).card = (finals g').toFinset.card := by
    rw [Finset.card_insert_of_notMem (by rw [List.mem_toFinset]; exact hf'old),
      List.toFinset_card_of_nodup hd, List.toFinset_card_of_nodup hd',
      (next_plane0_incr_faces (inv_mgp pl) h).1]
  have heq : insert f' (finals g).toFinset = (finals g').toFinset :=
    Finset.eq_of_subset_of_card_le hsub2 (le_of_eq hcard_eq.symm)
  intro x hx
  have hxin : x ∈ insert f' (finals g).toFinset := heq ▸ List.mem_toFinset.mpr hx
  rcases Finset.mem_insert.mp hxin with rfl | hx0
  · omega
  · exact hm x (List.mem_toFinset.mp hx0)

theorem rtrancl_maxFinalLen {p : Nat} {g g' : Graph}
    (pl : inv g) (hr : RTranCl (next_plane0 p) g g') (hm : maxFinalLen p g) :
    maxFinalLen p g' := by
  induction hr with
  | refl => exact hm
  | succs hstep _ ih =>
    exact ih (inv_inv_next_plane0 _ _ hstep pl) (maxFinalLen_next_plane0 pl hstep hm)

theorem rtrancl_maxFinalLen_next_tame {p : Nat} {g g' : Graph}
    (pl : inv g) (hr : RTranCl (next_tame p) g g') (hm : maxFinalLen p g) :
    maxFinalLen p g' :=
  rtrancl_maxFinalLen pl (rtrancl_next_tame_to_plane0 pl hr) hm

theorem next_plane0_incr_filter_final {p : Nat} {g g' : Graph} {v : Vertex}
    (P : Face → Bool) (h : g' ∈ next_plane0 p g) (pl : inv g) (hv : v ∈ g.vertices) :
    ((g.facesAt v).filter (fun f => f.final && P f)).length ≤
      ((g'.facesAt v).filter (fun f => f.final && P f)).length := by
  have pl' : inv g' := inv_inv_next_plane0 g g' h pl
  have mgp := inv_mgp pl
  have mgp' := inv_mgp pl'
  have hvg' : v ∈ g'.vertices := next_plane0_vertices_subset h mgp v hv
  have dist : ((g.facesAt v).filter (fun f => f.final && P f)).Nodup :=
    (mgp_dist_facesAt mgp hv).filter _
  apply List.Subperm.length_le
  apply List.Nodup.subperm dist
  intro f hf
  rw [List.mem_filter] at hf
  obtain ⟨hfAt, hPf⟩ := hf
  rw [Bool.and_eq_true] at hPf
  obtain ⟨hfin, hP⟩ := hPf
  have hfg : f ∈ g.faces := minGraphProps5 mgp hv hfAt
  have hvf : v ∈ f.vertices := minGraphProps6 mgp hv hfAt
  have hfg' : f ∈ g'.faces :=
    (List.mem_filter.mp (next_plane0_finals_incr h (List.mem_filter.mpr ⟨hfg, hfin⟩))).1
  exact List.mem_filter.mpr ⟨minGraphProps7 mgp' hfg' hvf, by
    rw [Bool.and_eq_true]; exact ⟨hfin, hP⟩⟩

theorem rtrancl_vertices_subset {p : Nat} {g g' : Graph}
    (pl : inv g) (hr : RTranCl (next_plane0 p) g g') :
    ∀ v ∈ g.vertices, v ∈ g'.vertices := by
  induction hr with
  | refl => intro v hv; exact hv
  | succs hstep _ ih =>
    intro v hv
    exact ih (inv_inv_next_plane0 _ _ hstep pl) v (next_plane0_vertices_subset hstep (inv_mgp pl) v hv)

theorem rtrancl_countVertices_mono {p : Nat} {g g' : Graph}
    (pl : inv g) (hr : RTranCl (next_plane0 p) g g') :
    g.countVertices ≤ g'.countVertices := by
  cases h : g.countVertices with
  | zero => exact Nat.zero_le _
  | succ n =>
    have hmem : n ∈ g.vertices := List.mem_range.mpr (by omega)
    have hmem' : n ∈ g'.vertices := rtrancl_vertices_subset pl hr n hmem
    have hlt : n < g'.countVertices := List.mem_range.mp hmem'
    omega

theorem rtrancl_finals_subset {p : Nat} {g g' : Graph}
    (hr : RTranCl (next_plane0 p) g g') :
    ∀ f ∈ finals g, f ∈ finals g' := by
  induction hr with
  | refl => intro f hf; exact hf
  | succs hstep _ ih => intro f hf; exact ih f (next_plane0_finals_incr hstep hf)

theorem sum_map_eq_finset_sum {α : Type*} [DecidableEq α] {l : List α} (hd : l.Nodup)
    (f : α → Nat) : (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  rw [← ListSum_eq_sum_map, ListSum_conv_sum hd]

theorem rtrancl_faceSquander_mono {p : Nat} {g g' : Graph}
    (pl : inv g) (hr : RTranCl (next_plane0 p) g g') :
    faceSquanderLowerBound g ≤ faceSquanderLowerBound g' := by
  have pl' : inv g' := rtrancl_inv pl hr
  have hd : (finals g).Nodup := (minGraphProps11' (inv_mgp pl)).filter _
  have hd' : (finals g').Nodup := (minGraphProps11' (inv_mgp pl')).filter _
  unfold faceSquanderLowerBound
  rw [sum_map_eq_finset_sum hd, sum_map_eq_finset_sum hd']
  apply Finset.sum_le_sum_of_subset
  intro f hf
  exact List.mem_toFinset.mpr (rtrancl_finals_subset hr f (List.mem_toFinset.mp hf))

theorem rtrancl_degree_mono {p : Nat} {g g' : Graph} {v : Vertex}
    (pl : inv g) (hr : RTranCl (next_plane0 p) g g') (hv : v ∈ g.vertices) :
    degree g v ≤ degree g' v := by
  induction hr with
  | refl => exact le_refl _
  | succs hstep _ ih =>
    have h1 := next_plane0_incr_degree hstep (inv_mgp pl) hv
    have hv' := next_plane0_vertices_subset hstep (inv_mgp pl) v hv
    exact le_trans h1 (ih (inv_inv_next_plane0 _ _ hstep pl) hv')

theorem rtrancl_tri_mono {p : Nat} {g g' : Graph} {v : Vertex}
    (pl : inv g) (hr : RTranCl (next_plane0 p) g g') (hv : v ∈ g.vertices) :
    tri g v ≤ tri g' v := by
  induction hr with
  | refl => exact le_refl _
  | succs hstep _ ih =>
    have h1 := next_plane0_incr_filter_final (fun f => f.vertices.length == 3) hstep pl hv
    have hv' := next_plane0_vertices_subset hstep (inv_mgp pl) v hv
    exact le_trans h1 (ih (inv_inv_next_plane0 _ _ hstep pl) hv')

theorem rtrancl_quad_mono {p : Nat} {g g' : Graph} {v : Vertex}
    (pl : inv g) (hr : RTranCl (next_plane0 p) g g') (hv : v ∈ g.vertices) :
    quad g v ≤ quad g' v := by
  induction hr with
  | refl => exact le_refl _
  | succs hstep _ ih =>
    have h1 := next_plane0_incr_filter_final (fun f => f.vertices.length == 4) hstep pl hv
    have hv' := next_plane0_vertices_subset hstep (inv_mgp pl) v hv
    exact le_trans h1 (ih (inv_inv_next_plane0 _ _ hstep pl) hv')

theorem rtrancl_except_mono {p : Nat} {g g' : Graph} {v : Vertex}
    (pl : inv g) (hr : RTranCl (next_plane0 p) g g') (hv : v ∈ g.vertices) :
    except g v ≤ except g' v := by
  induction hr with
  | refl => exact le_refl _
  | succs hstep _ ih =>
    have h1 := next_plane0_incr_except hstep pl hv
    have hv' := next_plane0_vertices_subset hstep (inv_mgp pl) v hv
    exact le_trans h1 (ih (inv_inv_next_plane0 _ _ hstep pl) hv')

theorem rtrancl_finalVertex_mono {p : Nat} {g g' : Graph} {v : Vertex}
    (pl : inv g) (hr : RTranCl (next_plane0 p) g g') (hv : v ∈ g.vertices)
    (hfv : finalVertex g v = true) : finalVertex g' v = true := by
  induction hr with
  | refl => exact hfv
  | succs hstep _ ih =>
    have hfv' := next_plane0_finalVertex_mono hstep pl hv hfv
    have hv' := next_plane0_vertices_subset hstep (inv_mgp pl) v hv
    exact ih (inv_inv_next_plane0 _ _ hstep pl) hv' hfv'

theorem rtrancl_finalVertex_facesAt_eq {p : Nat} {g g' : Graph} {v : Vertex}
    (pl : inv g) (hr : RTranCl (next_plane0 p) g g') (hv : v ∈ g.vertices)
    (hfv : finalVertex g v = true) :
    {f | f ∈ g'.facesAt v} = {f | f ∈ g.facesAt v} := by
  induction hr with
  | refl => rfl
  | succs hstep _ ih =>
    have heq1 := next_plane0_finalVertex_facesAt_eq hstep pl hv hfv
    have hv' := next_plane0_vertices_subset hstep (inv_mgp pl) v hv
    have hfv' := next_plane0_finalVertex_mono hstep pl hv hfv
    exact (ih (inv_inv_next_plane0 _ _ hstep pl) hv' hfv').trans heq1

theorem rtrancl_finalVertex_stats_eq {p : Nat} {g g' : Graph} {v : Vertex}
    (pl : inv g) (hr : RTranCl (next_plane0 p) g g') (hv : v ∈ g.vertices)
    (hfv : finalVertex g v = true) :
    degree g' v = degree g v ∧ tri g' v = tri g v ∧
      quad g' v = quad g v ∧ except g' v = except g v := by
  have pl' : inv g' := rtrancl_inv pl hr
  have hv' : v ∈ g'.vertices := rtrancl_vertices_subset pl hr v hv
  have heq := rtrancl_finalVertex_facesAt_eq pl hr hv hfv
  have d1 : (g.facesAt v).Nodup := mgp_dist_facesAt (inv_mgp pl) hv
  have d2 : (g'.facesAt v).Nodup := mgp_dist_facesAt (inv_mgp pl') hv'
  have hts : (g'.facesAt v).toFinset = (g.facesAt v).toFinset := by
    ext f; simp only [List.mem_toFinset]; exact Set.ext_iff.mp heq f
  have hfilt : ∀ P : Face → Bool, ((g'.facesAt v).filter P).length = ((g.facesAt v).filter P).length := by
    intro P
    rw [← List.toFinset_card_of_nodup (d1.filter P),
      ← List.toFinset_card_of_nodup (d2.filter P),
      List.toFinset_filter, List.toFinset_filter, hts]
  refine ⟨?_, hfilt _, hfilt _, hfilt _⟩
  show (g'.facesAt v).length = (g.facesAt v).length
  rw [← List.toFinset_card_of_nodup d1, ← List.toFinset_card_of_nodup d2, hts]

/-! ### 4. Global Degree Bounds (B1++/B2++ Upgrades 1, 2) & Upgrade 4a -/

theorem finals_eq_faces_of_final {g : Graph} (hfin : g.final = true) :
    finals g = g.faces := by
  unfold finals
  rw [List.filter_eq_self]
  intro f hf
  exact finalGraph_face hfin hf

theorem faceSquander_le_total_weight {g : Graph} {w : Face → Nat}
    (hfin : g.final = true) (adm1 : admissible₁ w g) :
    faceSquanderLowerBound g ≤ (g.faces.map w).sum := by
  unfold faceSquanderLowerBound
  rw [finals_eq_faces_of_final hfin]
  have h : ∀ fs : List Face, (∀ f ∈ fs, squanderFace f.vertices.length ≤ w f) →
      (fs.map (fun f => squanderFace f.vertices.length)).sum ≤ (fs.map w).sum := by
    intro fs hle
    induction fs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx := hle x List.mem_cons_self
      have hxs := ih (fun y hy => hle y (List.mem_cons_of_mem _ hy))
      omega
  exact h g.faces adm1

theorem squanderFace_ge_4819 {n : Nat} (h : 5 ≤ n) : 4819 ≤ squanderFace n := by
  unfold squanderFace
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split
        · omega
        · unfold squanderTarget; omega

theorem tame11a_at {g : Graph} {v : Vertex} (ht : tame g) (hv : v ∈ g.vertices) :
    3 ≤ degree g v :=
  of_decide_eq_true (List.all_eq_true.mp ht.2.2.1 v hv)

theorem tame11b_at {g : Graph} {v : Vertex} (ht : tame g) (hv : v ∈ g.vertices) :
    degree g v ≤ if except g v = 0 then 7 else 6 :=
  of_decide_eq_true (List.all_eq_true.mp ht.2.2.2.1 v hv)

theorem tame12o_at {g : Graph} {v : Vertex} (ht : tame g) (hv : v ∈ g.vertices)
    (he : except g v ≠ 0) (hd : degree g v = 6) : vertextype g v = (5, 0, 1) := by
  have h := List.all_eq_true.mp ht.2.2.2.2.1 v hv
  rw [if_pos ⟨he, hd⟩] at h
  exact of_decide_eq_true h

/-- Helper: partition sum over a `Nodup` list `g.faces` by a subset `S ⊆ g.faces.toFinset`. -/
theorem total_weight_ge_excess_plus_fsq {g : Graph} {w : Face → Nat}
    (pl : inv g) (hfin : g.final = true) (adm1 : admissible₁ w g)
    (S : Finset Face) (hS : S ⊆ g.faces.toFinset)
    (extra : Nat) (hSbound : (∑ f ∈ S, squanderFace f.vertices.length) + extra ≤ ∑ f ∈ S, w f) :
    faceSquanderLowerBound g + extra ≤ (g.faces.map w).sum := by
  have hd : g.faces.Nodup := minGraphProps11' (inv_mgp pl)
  unfold faceSquanderLowerBound
  rw [finals_eq_faces_of_final hfin, sum_map_eq_finset_sum hd, sum_map_eq_finset_sum hd]
  have hpart1 : ∑ f ∈ g.faces.toFinset, squanderFace f.vertices.length =
      (∑ f ∈ S, squanderFace f.vertices.length) +
      (∑ f ∈ g.faces.toFinset \ S, squanderFace f.vertices.length) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS]
  have hpart2 : ∑ f ∈ g.faces.toFinset, w f =
      (∑ f ∈ S, w f) + (∑ f ∈ g.faces.toFinset \ S, w f) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS]
  have hrest : ∑ f ∈ g.faces.toFinset \ S, squanderFace f.vertices.length ≤
      ∑ f ∈ g.faces.toFinset \ S, w f := by
    apply Finset.sum_le_sum
    intro f hf
    exact adm1 f (List.mem_toFinset.mp (Finset.mem_sdiff.mp hf).1)
  omega

/-- Sum of `squanderFace` over faces at a non-exceptional vertex in a final graph equals `2058 * quad`. -/
theorem sum_squanderFace_at_nonexc {g : Graph} {v : Vertex}
    (pl : inv g) (hfin : g.final = true) (hv : v ∈ g.vertices) (he : except g v = 0) :
    ∑ f ∈ (g.facesAt v).toFinset, squanderFace f.vertices.length = 2058 * quad g v := by
  have hnoex : exceptionalVertex g v = false := by simp [exceptionalVertex, he]
  have hd : (g.facesAt v).Nodup := mgp_dist_facesAt (inv_mgp pl) hv
  rw [← sum_map_eq_finset_sum hd]
  have hq : quad g v = ((g.facesAt v).filter (fun f => f.vertices.length == 4)).length := by
    unfold quad; congr 1
    apply List.filter_congr
    intro f hf
    rw [plane_final_facesAt pl hfin hv hf, Bool.true_and]
  rw [hq]
  have h34 : ∀ f ∈ g.facesAt v, f.vertices.length = 3 ∨ f.vertices.length = 4 := by
    intro f hf
    have hge := planeN4 pl (minGraphProps5 (inv_mgp pl) hv hf)
    have hle := not_exceptional pl hfin hv hf hnoex
    omega
  clear hq hnoex hd he
  generalize g.facesAt v = l at h34 ⊢
  induction l with
  | nil => simp
  | cons f fs ih =>
    have hf := h34 f List.mem_cons_self
    have hih := ih (fun x hx => h34 x (List.mem_cons_of_mem _ hx))
    rcases hf with h3 | h4
    · have hb4 : (f.vertices.length == 4) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [List.map_cons, List.sum_cons, List.filter_cons, hb4, Bool.false_eq_true, ↓reduceIte]
      rw [h3]
      have hsq3 : squanderFace 3 = 0 := rfl
      omega
    · have hb4 : (f.vertices.length == 4) = true := beq_iff_eq.mpr h4
      simp only [List.map_cons, List.sum_cons, List.filter_cons, hb4, ↓reduceIte, List.length_cons]
      rw [h4]
      have hsq4 : squanderFace 4 = 2058 := rfl
      omega

private theorem squanderVertex_deg7_ne0 {t q : Nat} (h7 : t + q = 7) (hq : q ≠ 0) :
    squanderVertex t q = squanderTarget := by
  unfold squanderVertex
  have hne : ∀ a b : Nat, (a + b ≠ 7 ∨ b = 0) → ¬ (t = a ∧ q = b) := fun _ _ h ⟨h1, h2⟩ => by
    subst h1; subst h2; rcases h with h | h <;> omega
  simp [hne 0 3 (by omega), hne 0 4 (by omega), hne 1 2 (by omega), hne 1 3 (by omega),
    hne 2 1 (by omega), hne 2 2 (by omega), hne 2 3 (by omega), hne 3 1 (by omega),
    hne 3 2 (by omega), hne 4 0 (by omega), hne 4 1 (by omega), hne 5 0 (by omega),
    hne 5 1 (by omega), hne 6 0 (by omega), hne 7 0 (by omega)]

private theorem squanderVertex_deg6_excess {t q : Nat} (h6 : t + q = 6) :
    squanderVertex t q = squanderTarget ∨ 2058 * q + 6854 ≤ squanderVertex t q := by
  have hcases : (t = 6 ∧ q = 0) ∨ (t = 5 ∧ q = 1) ∨ (t = 4 ∧ q = 2) ∨ (t = 3 ∧ q = 3) ∨
      (t = 2 ∧ q = 4) ∨ (t = 1 ∧ q = 5) ∨ (t = 0 ∧ q = 6) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · right; decide
  · right; decide
  · left; rfl
  · left; rfl
  · left; rfl
  · left; rfl
  · left; rfl

private theorem squanderVertex_gt7 {t q : Nat} (h7 : 7 < t + q) :
    squanderVertex t q = squanderTarget := by
  unfold squanderVertex
  have hne : ∀ a b : Nat, a + b ≤ 7 → ¬ (t = a ∧ q = b) := fun _ _ h ⟨h1, h2⟩ => by omega
  simp [hne 0 3 (by omega), hne 0 4 (by omega), hne 1 2 (by omega), hne 1 3 (by omega),
    hne 2 1 (by omega), hne 2 2 (by omega), hne 2 3 (by omega), hne 3 1 (by omega),
    hne 3 2 (by omega), hne 4 0 (by omega), hne 4 1 (by omega), hne 5 0 (by omega),
    hne 5 1 (by omega), hne 6 0 (by omega), hne 7 0 (by omega)]

/-- Global degree cap on a final tame graph: `fsq >= 917 => deg <= 6`, `fsq >= 9115 => deg <= 5`. -/
theorem tame_final_deg_le_maxDeg {g : Graph} {v : Vertex} {fsq : Nat}
    (pl : inv g) (hfin : g.final = true) (ht : tame g) (hv : v ∈ g.vertices)
    (hfsq : fsq ≤ faceSquanderLowerBound g) :
    degree g v ≤ maxDegOfFsq fsq := by
  obtain ⟨w, ⟨adm1, adm2, adm3⟩, hwsum⟩ := ht.2.2.2.2.2
  have h11b := tame11b_at ht hv
  have hdeg_eq := degree_eq pl hfin hv
  have hd_at : (g.facesAt v).Nodup := mgp_dist_facesAt (inv_mgp pl) hv
  have hsub_at : (g.facesAt v).toFinset ⊆ g.faces.toFinset := fun f hf =>
    List.mem_toFinset.mpr (minGraphProps5 (inv_mgp pl) hv (List.mem_toFinset.mp hf))
  have hdeg7 : degree g v = 7 → faceSquanderLowerBound g < 917 := by
    intro hd7
    have he0 : except g v = 0 := by
      by_contra hne
      rw [if_neg hne] at h11b; omega
    have htq : tri g v + quad g v = 7 := by omega
    have hsq_at := sum_squanderFace_at_nonexc pl hfin hv he0
    have hadm := adm2 v hv he0
    rw [sum_map_eq_finset_sum hd_at] at hadm
    by_cases hq0 : quad g v = 0
    · have ht7 : tri g v = 7 := by omega
      rw [ht7, hq0] at hadm
      have hval : squanderVertex 7 0 = 14493 := rfl
      rw [hval] at hadm
      have htot := total_weight_ge_excess_plus_fsq pl hfin adm1 (g.facesAt v).toFinset hsub_at 14493
        (by rw [hsq_at, hq0]; omega)
      unfold squanderTarget at hwsum; omega
    · have hval : squanderVertex (tri g v) (quad g v) = squanderTarget :=
        squanderVertex_deg7_ne0 htq hq0
      rw [hval] at hadm
      have hle_tot : ∑ f ∈ (g.facesAt v).toFinset, w f ≤ (g.faces.map w).sum := by
        rw [sum_map_eq_finset_sum (minGraphProps11' (inv_mgp pl))]
        exact Finset.sum_le_sum_of_subset hsub_at
      omega
  have hdeg6 : degree g v = 6 → faceSquanderLowerBound g < 9115 := by
    intro hd6
    by_cases he0 : except g v = 0
    · have htq : tri g v + quad g v = 6 := by omega
      have hsq_at := sum_squanderFace_at_nonexc pl hfin hv he0
      have hadm := adm2 v hv he0
      rw [sum_map_eq_finset_sum hd_at] at hadm
      rcases squanderVertex_deg6_excess htq with hsq_eq | hdiff
      · rw [hsq_eq] at hadm
        have hle_tot : ∑ f ∈ (g.facesAt v).toFinset, w f ≤ (g.faces.map w).sum := by
          rw [sum_map_eq_finset_sum (minGraphProps11' (inv_mgp pl))]
          exact Finset.sum_le_sum_of_subset hsub_at
        omega
      · have htot := total_weight_ge_excess_plus_fsq pl hfin adm1 (g.facesAt v).toFinset hsub_at 6854
          (by rw [hsq_at]; omega)
        unfold squanderTarget at hwsum; omega
    · have hvt := tame12o_at ht hv he0 hd6
      have hadm := adm3 v hv hvt
      set T := ((g.facesAt v).filter triangle).toFinset
      have hdT : ((g.facesAt v).filter triangle).Nodup := hd_at.filter _
      rw [sum_map_eq_finset_sum hdT] at hadm
      change excessTCount ≤ ∑ f ∈ T, w f at hadm
      have hTsub : T ⊆ g.faces.toFinset := fun f hf =>
        hsub_at (List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hf)).1)
      have hTzero : ∑ f ∈ T, squanderFace f.vertices.length = 0 := by
        apply Finset.sum_eq_zero
        intro f hf
        have htri : triangle f = true := (List.mem_filter.mp (List.mem_toFinset.mp hf)).2
        have h3 : f.vertices.length = 3 := beq_iff_eq.mp htri
        rw [h3]; rfl
      have htot := total_weight_ge_excess_plus_fsq pl hfin adm1 T hTsub excessTCount
        (by rw [hTzero, Nat.zero_add]; exact hadm)
      have h6295 : excessTCount = 6295 := rfl
      have h15410 : squanderTarget = 15410 := rfl
      omega
  have hdeg_le7 : degree g v ≤ 7 := by split at h11b <;> omega
  unfold maxDegOfFsq
  by_cases h9115 : 9115 ≤ fsq
  · have hb : Nat.ble 9115 fsq = true := Nat.ble_eq.mpr h9115
    rw [if_pos hb]
    by_contra hgt
    have h67 : degree g v = 6 ∨ degree g v = 7 := by omega
    rcases h67 with h6 | h7
    · have := hdeg6 h6; omega
    · have := hdeg7 h7; omega
  · have hb1 : Nat.ble 9115 fsq = false := by
      cases h : Nat.ble 9115 fsq with
      | false => rfl
      | true => exact absurd (Nat.ble_eq.mp h) h9115
    rw [if_neg (by simp [hb1])]
    by_cases h917 : 917 ≤ fsq
    · have hb2 : Nat.ble 917 fsq = true := Nat.ble_eq.mpr h917
      rw [if_pos hb2]
      by_contra hgt
      have h7 : degree g v = 7 := by omega
      have := hdeg7 h7; omega
    · have hb2 : Nat.ble 917 fsq = false := by
        cases h : Nat.ble 917 fsq with
        | false => rfl
        | true => exact absurd (Nat.ble_eq.mp h) h917
      rw [if_neg (by simp [hb2])]
      exact hdeg_le7

/-- Upgrade 4a + seed bound: if `p ≤ 1` or `10591 ≤ fsq g`, a vertex with `except g v = 0`
cannot acquire any exceptional face in a final tame descendant `g'`. -/
theorem tame_final_no_new_exc {p : Nat} {g g' : Graph} {v : Vertex}
    (pl : inv g) (hm : maxFinalLen p g) (hr : RTranCl (next_plane0 p) g g')
    (hfin : g'.final = true) (ht : tame g') (hv : v ∈ g.vertices)
    (he0 : except g v = 0)
    (hno : (Nat.ble p 1 || Nat.ble 10591 (faceSquanderLowerBound g)) = true) :
    except g' v = 0 := by
  have pl' : inv g' := rtrancl_inv pl hr
  have hv' : v ∈ g'.vertices := rtrancl_vertices_subset pl hr v hv
  have hm' : maxFinalLen p g' := rtrancl_maxFinalLen pl hr hm
  rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at hno
  by_contra hne
  have hpos : 0 < ((g'.facesAt v).filter (fun f => f.final && decide (5 ≤ f.vertices.length))).length :=
    Nat.pos_of_ne_zero hne
  obtain ⟨f, hf⟩ := List.exists_mem_of_length_pos hpos
  rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨hfAt, hffin, hf5⟩ := hf
  have hfg' : f ∈ g'.faces := minGraphProps5 (inv_mgp pl') hv' hfAt
  have hvf : v ∈ f.vertices := minGraphProps6 (inv_mgp pl') hv' hfAt
  have hffin' : f ∈ finals g' := List.mem_filter.mpr ⟨hfg', hffin⟩
  rcases hno with hp1 | hfsq
  · have hle := hm' f hffin'
    unfold maxGon at hle
    omega
  · have hnotg : f ∉ finals g := by
      intro hfg
      have hfg0 : f ∈ g.faces := (List.mem_filter.mp hfg).1
      have hfAt0 : f ∈ g.facesAt v := minGraphProps7 (inv_mgp pl) hfg0 hvf
      have hmem0 : f ∈ (g.facesAt v).filter (fun f => f.final && decide (5 ≤ f.vertices.length)) :=
        List.mem_filter.mpr ⟨hfAt0, by rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hffin, hf5⟩⟩
      have hpos0 : 0 < except g v := List.length_pos_of_mem hmem0
      omega
    have hd : (finals g).Nodup := (minGraphProps11' (inv_mgp pl)).filter _
    have hd' : (finals g').Nodup := (minGraphProps11' (inv_mgp pl')).filter _
    have hsub : insert f (finals g).toFinset ⊆ (finals g').toFinset := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact List.mem_toFinset.mpr hffin'
      · exact List.mem_toFinset.mpr (rtrancl_finals_subset hr x (List.mem_toFinset.mp hx))
    have hlb : faceSquanderLowerBound g + squanderFace f.vertices.length ≤ faceSquanderLowerBound g' := by
      unfold faceSquanderLowerBound
      rw [sum_map_eq_finset_sum hd, sum_map_eq_finset_sum hd']
      calc ∑ x ∈ (finals g).toFinset, squanderFace x.vertices.length + squanderFace f.vertices.length
          = ∑ x ∈ insert f (finals g).toFinset, squanderFace x.vertices.length := by
            rw [Finset.sum_insert (by rw [List.mem_toFinset]; exact hnotg), Nat.add_comm]
        _ ≤ ∑ x ∈ (finals g').toFinset, squanderFace x.vertices.length :=
            Finset.sum_le_sum_of_subset hsub
    have h4819 := squanderFace_ge_4819 hf5
    obtain ⟨w, ⟨adm1, _, _⟩, hwsum⟩ := ht.2.2.2.2.2
    have hfw := faceSquander_le_total_weight hfin adm1
    unfold squanderTarget at hwsum
    omega

/-! ### 5. Backward Weight Pullback (`weight_pullback_rtrancl`) -/

theorem sum_map_replace_singleton {α : Type*} [BEq α] [LawfulBEq α]
    {x y : α} {xs : List α} (hd : xs.Nodup) (hx : x ∈ xs)
    (W W' : α → Nat) (extra : Nat)
    (hx_eq : W' y + extra = W x)
    (hne : ∀ z ∈ xs, z ≠ x → W' z = W z) :
    ((replace x [y] xs).map W').sum + extra = (xs.map W).sum := by
  induction xs with
  | nil => exact absurd hx List.not_mem_nil
  | cons a as ih =>
    obtain ⟨hanin, hdas⟩ := List.nodup_cons.mp hd
    by_cases hax : a = x
    · subst hax
      simp only [replace, beq_self_eq_true, ↓reduceIte, List.singleton_append,
        List.map_cons, List.sum_cons]
      have hmap : as.map W' = as.map W := by
        apply List.map_congr_left
        intro z hz
        exact hne z (List.mem_cons_of_mem _ hz) (fun e => hanin (e ▸ hz))
      rw [hmap]; omega
    · have hb : (a == x) = false := beq_eq_false_iff_ne.mpr hax
      simp only [replace, hb, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      have hxas : x ∈ as := (List.mem_cons.mp hx).resolve_left (fun e => hax e.symm)
      have hih := ih hdas hxas (fun z hz hzx => hne z (List.mem_cons_of_mem _ hz) hzx)
      have ha_eq : W' a = W a := hne a List.mem_cons_self hax
      omega

/-- Inductive pullback relation lifted through `next_plane0_incr` and `RTranCl`. -/
def PullbackRel (g g' : Graph) : Prop :=
  minGraphProps g →
    minGraphProps g' ∧
    ∀ W' : Face → Nat, ∃ W : Face → Nat,
      (g.faces.map W).sum = (g'.faces.map W').sum ∧
      (∀ f ∈ g.faces, f.final = true → f ∈ g'.faces ∧ W f = W' f) ∧
      (∀ v ∈ g.vertices,
        v ∈ g'.vertices ∧
        ((g'.facesAt v).map W').sum ≤ ((g.facesAt v).map W).sum ∧
        (((g'.facesAt v).filter isTriOrNf).map W').sum ≤
          (((g.facesAt v).filter isTriOrNf).map W).sum)

theorem PullbackRel_trans {x y z : Graph} (hxy : PullbackRel x y) (hyz : PullbackRel y z) :
    PullbackRel x z := by
  intro mgpx
  obtain ⟨mgpy, pxy⟩ := hxy mgpx
  obtain ⟨mgpz, pyz⟩ := hyz mgpy
  refine ⟨mgpz, fun Wz => ?_⟩
  obtain ⟨Wy, hsum_yz, hfin_yz, hv_yz⟩ := pyz Wz
  obtain ⟨Wx, hsum_xy, hfin_xy, hv_xy⟩ := pxy Wy
  refine ⟨Wx, hsum_xy.trans hsum_yz, ?_, ?_⟩
  · intro f hf hfin
    obtain ⟨hfy, hWxy⟩ := hfin_xy f hf hfin
    obtain ⟨hfz, hWyz⟩ := hfin_yz f hfy hfin
    exact ⟨hfz, hWxy.trans hWyz⟩
  · intro v hv
    obtain ⟨hvy, h1xy, h2xy⟩ := hv_xy v hv
    obtain ⟨hvz, h1yz, h2yz⟩ := hv_yz v hvy
    exact ⟨hvz, le_trans h1yz h1xy, le_trans h2yz h2xy⟩

theorem PullbackRel_makeFaceFinal {f : Face} {g : Graph}
    (hf : f ∈ g.faces) (hfin : f.final = false) :
    PullbackRel g (makeFaceFinal f g) := by
  intro mgp
  have mgp' : minGraphProps (makeFaceFinal f g) := MakeFaceFinal_minGraphProps hf mgp
  refine ⟨mgp', fun W' => ?_⟩
  let W : Face → Nat := fun x => if x == f then W' (setFinal f) else W' x
  have hWf : W f = W' (setFinal f) := by simp [W]
  have hWne : ∀ z, z ≠ f → W' z = W z := fun z hne => by simp [W, hne]
  refine ⟨W, ?_, ?_, ?_⟩
  · have hsum := sum_map_replace_singleton (y := setFinal f) (minGraphProps11' mgp) hf W W' 0
      (by rw [hWf, Nat.add_zero]) (fun z _ hne => hWne z hne)
    simpa [makeFaceFinal, makeFaceFinalFaceList] using hsum.symm
  · intro x hx hxfin
    have hne : x ≠ f := fun e => by subst e; rw [hfin] at hxfin; cases hxfin
    exact ⟨in_set_repl_setFin hx hxfin, (hWne x hne).symm⟩
  · intro v hv
    have hlen : v < g.faceListAt.length := minGraphProps4 mgp ▸ List.mem_range.mp hv
    have hd_v : (g.facesAt v).Nodup := mgp_dist_facesAt mgp hv
    have h1 : (makeFaceFinal f g).facesAt v = replace f [setFinal f] (g.facesAt v) := by
      have hlen2 : v < (g.faceListAt.map (makeFaceFinalFaceList f)).length := by
        rw [List.length_map]; exact hlen
      show (g.faceListAt.map (makeFaceFinalFaceList f)).getD v [] = _
      rw [← List.getElem_eq_getD ([] : List Face) (h := hlen2), List.getElem_map,
        List.getElem_eq_getD ([] : List Face)]
      rfl
    refine ⟨hv, ?_, ?_⟩
    · rw [h1]
      by_cases hfv : f ∈ g.facesAt v
      · have hsum := sum_map_replace_singleton (y := setFinal f) hd_v hfv W W' 0
          (by rw [hWf, Nat.add_zero]) (fun z _ hne => hWne z hne)
        omega
      · rw [replace2 hfv]
        have hmap : (g.facesAt v).map W' = (g.facesAt v).map W := by
          apply List.map_congr_left
          intro z hz
          exact hWne z (fun e => hfv (e ▸ hz))
        rw [hmap]
    · rw [h1]
      have haux : ∀ fs : List Face, fs.Nodup →
          (((replace f [setFinal f] fs).filter isTriOrNf).map W').sum ≤
            ((fs.filter isTriOrNf).map W).sum := by
        intro fs hfs
        induction fs with
        | nil => simp [replace]
        | cons a as ih =>
          obtain ⟨hanin, hdas⟩ := List.nodup_cons.mp hfs
          by_cases hax : a = f
          · subst hax
            have hP : isTriOrNf a = true := by simp [isTriOrNf, show a.isFinal = false from hfin]
            simp only [replace, beq_self_eq_true, ↓reduceIte, List.singleton_append,
              List.filter_cons, hP, List.map_cons, List.sum_cons]
            have hmap : (as.filter isTriOrNf).map W' = (as.filter isTriOrNf).map W := by
              apply List.map_congr_left
              intro z hz
              exact hWne z (fun e => hanin (e ▸ (List.mem_filter.mp hz).1))
            cases isTriOrNf (setFinal a) with
            | true =>
              simp only [↓reduceIte, List.map_cons, List.sum_cons, hmap, hWf]
              exact le_refl _
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, hmap, hWf]
              exact Nat.le_add_left _ _
          · have hb : (a == f) = false := beq_eq_false_iff_ne.mpr hax
            simp only [replace, hb, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
            have hih := ih hdas
            cases isTriOrNf a with
            | false => exact hih
            | true =>
              simp only [↓reduceIte, List.map_cons, List.sum_cons, hWne a hax]
              omega
      exact haux (g.facesAt v) hd_v

theorem PullbackRel_splitFace {g : Graph} {u v : Vertex} {f : Face} {n : Nat}
    (hpre : pre_splitFace g u v f (List.range' g.countVertices n)) :
    PullbackRel g (splitFace g u v f (List.range' g.countVertices n)).2.2 := by
  intro mgp
  set vs := List.range' g.countVertices n
  set f₁ := (split_face f u v vs).1
  set f₂ := (split_face f u v vs).2
  set g' := (splitFace g u v f vs).2.2
  have mgp' : minGraphProps g' := splitFace_holds_minGraphProps hpre mgp
  obtain ⟨hfg, hfin, -, -, hgnin, -, hu, hv', -, -⟩ := hpre
  refine ⟨mgp', fun W' => ?_⟩
  let W : Face → Nat := fun x => if x == f then W' f₁ + W' f₂ else W' x
  have hWf : W f = W' f₁ + W' f₂ := by simp [W]
  have hWne : ∀ z, z ≠ f → W' z = W z := fun z hne => by simp [W, hne]
  have hfaces : g'.faces = replace f [f₂] g.faces ++ [f₁] := rfl
  refine ⟨W, ?_, ?_, ?_⟩
  · rw [hfaces, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hsum := sum_map_replace_singleton (y := f₂) (minGraphProps11' mgp) hfg W W' (W' f₁)
      (by rw [hWf]; omega) (fun z _ hne => hWne z hne)
    exact hsum.symm
  · intro x hx hxfin
    have hne : x ≠ f := fun e => by subst e; rw [hfin] at hxfin; cases hxfin
    refine ⟨?_, (hWne x hne).symm⟩
    rw [hfaces]
    exact List.mem_append_left _ (in_set_repl hx hne)
  · intro w hw
    have hwg' : w ∈ g'.vertices := by
      show w ∈ List.range (g.countVertices + vs.length)
      exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hw) (Nat.le_add_right _ _))
    have hgen : ∀ (P : Face → Bool), P f = true →
        (((g'.facesAt w).filter P).map W').sum ≤ (((g.facesAt w).filter P).map W).sum := by
      intro P hPf
      have hd_g : ((g.facesAt w).filter P).Nodup := (mgp_dist_facesAt mgp hw).filter P
      have hd_g' : ((g'.facesAt w).filter P).Nodup := (mgp_dist_facesAt mgp' hwg').filter P
      rw [sum_map_eq_finset_sum hd_g', sum_map_eq_finset_sum hd_g]
      set A := ((g'.facesAt w).filter P).toFinset
      set B := ((g.facesAt w).filter P).toFinset
      have hmemA : ∀ x ∈ A, (x = f₁ ∨ x = f₂ ∨ (x ∈ B ∧ x ≠ f)) := by
        intro x hx
        have hx' := List.mem_filter.mp (List.mem_toFinset.mp hx)
        have hxfg' : x ∈ g'.faces := minGraphProps5 mgp' hwg' hx'.1
        have hwx : w ∈ x.vertices := minGraphProps6 mgp' hwg' hx'.1
        rw [hfaces, List.mem_append] at hxfg'
        rcases hxfg' with h1 | h1
        · rw [mem_replace_singleton_of_nodup (minGraphProps11' mgp) hfg] at h1
          rcases h1 with rfl | ⟨hxg, hxne⟩
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨List.mem_toFinset.mpr
              (List.mem_filter.mpr ⟨minGraphProps7 mgp hxg hwx, hx'.2⟩), hxne⟩)
        · rw [List.mem_singleton] at h1
          exact Or.inl h1
      by_cases hwf : w ∈ f.vertices
      · have hfB : f ∈ B := List.mem_toFinset.mpr
          (List.mem_filter.mpr ⟨minGraphProps7 mgp hfg hwf, hPf⟩)
        have hsub : A ⊆ B.erase f ∪ {f₁, f₂} := by
          intro x hx
          rcases hmemA x hx with rfl | rfl | ⟨hxB, hxne⟩
          · exact Finset.mem_union_right _ (by simp)
          · exact Finset.mem_union_right _ (by simp)
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxne, hxB⟩)
        have hsum_pair : ∑ x ∈ ({f₁, f₂} : Finset Face), W' x ≤ W' f₁ + W' f₂ := by
          by_cases h12 : f₁ = f₂
          · rw [h12]; simp
          · rw [Finset.sum_pair h12]
        have hsum_eq : ∑ x ∈ B.erase f, W' x = ∑ x ∈ B.erase f, W x := by
          apply Finset.sum_congr rfl
          intro x hx
          exact hWne x (Finset.mem_erase.mp hx).1
        have hunion : ∑ x ∈ B.erase f ∪ {f₁, f₂}, W' x ≤
            (∑ x ∈ B.erase f, W' x) + ∑ x ∈ ({f₁, f₂} : Finset Face), W' x := by
          have h := Finset.sum_union_inter (s₁ := B.erase f) (s₂ := ({f₁, f₂} : Finset Face)) (f := W')
          omega
        calc ∑ x ∈ A, W' x
            ≤ ∑ x ∈ B.erase f ∪ {f₁, f₂}, W' x := Finset.sum_le_sum_of_subset hsub
          _ ≤ (∑ x ∈ B.erase f, W' x) + ∑ x ∈ ({f₁, f₂} : Finset Face), W' x := hunion
          _ ≤ (∑ x ∈ B.erase f, W x) + (W' f₁ + W' f₂) := by rw [hsum_eq]; omega
          _ = (∑ x ∈ B.erase f, W x) + W f := by rw [hWf]
          _ = ∑ x ∈ B, W x := Finset.sum_erase_add B W hfB
      · have hnotvs : w ∉ vs := hgnin w hw
        have hnot1 : w ∉ f₁.vertices := by
          intro hm
          have hv1 : f₁.vertices = vs.reverse ++ ([u] ++ between f.vertices u v ++ [v]) := rfl
          rw [hv1] at hm
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_reverse] at hm
          rcases hm with hvs | ((rfl | hb) | rfl)
          · exact hnotvs hvs
          · exact hwf hu
          · exact hwf (inbetween_inset hb)
          · exact hwf hv'
        have hnot2 : w ∉ f₂.vertices := by
          intro hm
          have hv2 : f₂.vertices = ([v] ++ between f.vertices v u ++ [u]) ++ vs := rfl
          rw [hv2] at hm
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with ((rfl | hb) | rfl) | hvs
          · exact hwf hv'
          · exact hwf (inbetween_inset hb)
          · exact hwf hu
          · exact hnotvs hvs
        have hsub : A ⊆ B := by
          intro x hx
          have hwx : w ∈ x.vertices :=
            minGraphProps6 mgp' hwg' (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
          rcases hmemA x hx with rfl | rfl | ⟨hxB, _⟩
          · exact absurd hwx hnot1
          · exact absurd hwx hnot2
          · exact hxB
        have hcong : ∑ x ∈ A, W' x = ∑ x ∈ A, W x := by
          apply Finset.sum_congr rfl
          intro x hx
          have hwx : w ∈ x.vertices :=
            minGraphProps6 mgp' hwg' (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
          exact hWne x (fun e => hwf (e ▸ hwx))
        rw [hcong]
        exact Finset.sum_le_sum_of_subset hsub
    refine ⟨hwg', ?_, hgen isTriOrNf (by simp [isTriOrNf, show f.isFinal = false from hfin])⟩
    simpa using hgen (fun _ => true) rfl

theorem PullbackRel_subdivFace' {v' : Vertex} :
    ∀ {g : Graph} {f : Face} {v : Vertex} {n : Nat} {ovl : List (Option Vertex)},
      pre_subdivFace' g f v' v n ovl → f ∈ g.faces →
        PullbackRel g (subdivFace' g f v n ovl) := by
  intro g f v n ovl
  induction ovl generalizing g f v n with
  | nil =>
    intro hpre hf
    rw [subdivFace'_nil]
    exact PullbackRel_makeFaceFinal hf hpre.1
  | cons ov ovl ih =>
    intro hpre hf
    cases ov with
    | none =>
      rw [subdivFace'_cons_none]
      exact ih (pre_subdivFace'_None hpre) hf
    | some w =>
      rw [subdivFace'_cons_some]
      by_cases h : (f.nextVertex v == w && n == 0) = true
      · rw [if_pos h]
        have h2 : n = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
        subst h2
        exact ih (pre_subdivFace'_Some2 hpre) hf
      · rw [if_neg h]
        intro mgp
        have hnext : f.nextVertex v = w → n ≠ 0 := by
          intro h1 h2; apply h; rw [h1, h2]; simp
        have hsubg : ∀ x ∈ f.vertices, x ∈ g.vertices :=
          fun x hx => minGraphProps9 mgp hf hx
        have pre_fdg := pre_subdivFace'_preFaceDiv hpre hf hnext hsubg
        have f2inF := splitFace_add_f21' (v := v) (a := w)
          (nvl := List.range' g.countVertices n) hf
        have pre' := pre_subdivFace'_Some1 hpre hf hnext hsubg rfl rfl
        exact PullbackRel_trans (PullbackRel_splitFace pre_fdg) (ih pre' f2inF) mgp

theorem weight_pullback_next_plane0 {p : Nat} {g g' : Graph}
    (mgp : minGraphProps g) (h : g' ∈ next_plane0 p g) : PullbackRel g g' :=
  next_plane0_via_subdivFace' mgp h fun _ _ _ _ _ _ _ hpre hf =>
    PullbackRel_subdivFace' hpre hf

theorem weight_pullback_rtrancl {p : Nat} {g g' : Graph}
    (pl : inv g) (hr : RTranCl (next_plane0 p) g g') (W' : Face → Nat) :
    ∃ W : Face → Nat,
      (g.faces.map W).sum = (g'.faces.map W').sum ∧
      (∀ f ∈ g.faces, f.final = true → f ∈ g'.faces ∧ W f = W' f) ∧
      (∀ v ∈ g.vertices,
        ((g'.facesAt v).map W').sum ≤ ((g.facesAt v).map W).sum ∧
        (((g'.facesAt v).filter isTriOrNf).map W').sum ≤
          (((g.facesAt v).filter isTriOrNf).map W).sum) := by
  have hrel : PullbackRel g g' := by
    induction hr with
    | refl =>
      intro mgp
      exact ⟨mgp, fun W' => ⟨W', rfl, fun f hf _ => ⟨hf, rfl⟩,
        fun v hv => ⟨hv, le_refl _, le_refl _⟩⟩⟩
    | succs hstep _ ih =>
      exact PullbackRel_trans (weight_pullback_next_plane0 (inv_mgp pl) hstep)
        (ih (inv_inv_next_plane0 _ _ hstep pl))
  obtain ⟨_, hpull⟩ := hrel (inv_mgp pl)
  obtain ⟨W, hsum, hfin, hvs⟩ := hpull W'
  exact ⟨W, hsum, hfin, fun v hv => ⟨(hvs v hv).2.1, (hvs v hv).2.2⟩⟩

/-! ### 6. `b2RowInfo_sound` & `b2FarkasCheck_sound` -/

theorem minBGen_le_squanderTarget (t q d : Nat) : minBGen t q d ≤ squanderTarget := by
  unfold minBGen minBTri squanderTarget
  repeat (split <;> try omega)

private theorem minBGen_le_of_val {t q d t' q' : Nat}
    (ht : t ≤ t') (hq : q ≤ q') (hd : d ≤ t' + q') :
    minBGen t q d ≤ squanderVertex t' q' := by
  by_cases hgt : 7 < t' + q'
  · rw [squanderVertex_gt7 hgt]; exact minBGen_le_squanderTarget t q d
  · have hcases :
        (t' = 0 ∧ q' = 3) ∨ (t' = 0 ∧ q' = 4) ∨ (t' = 1 ∧ q' = 2) ∨ (t' = 1 ∧ q' = 3) ∨
        (t' = 2 ∧ q' = 1) ∨ (t' = 2 ∧ q' = 2) ∨ (t' = 2 ∧ q' = 3) ∨ (t' = 3 ∧ q' = 1) ∨
        (t' = 3 ∧ q' = 2) ∨ (t' = 4 ∧ q' = 0) ∨ (t' = 4 ∧ q' = 1) ∨ (t' = 5 ∧ q' = 0) ∨
        (t' = 5 ∧ q' = 1) ∨ (t' = 6 ∧ q' = 0) ∨ (t' = 7 ∧ q' = 0) ∨
        squanderVertex t' q' = squanderTarget := by
      unfold squanderVertex
      by_cases h1 : t' = 0 ∧ q' = 3; · exact Or.inl h1
      rw [if_neg h1]
      by_cases h2 : t' = 0 ∧ q' = 4; · exact Or.inr (Or.inl h2)
      rw [if_neg h2]
      by_cases h3 : t' = 1 ∧ q' = 2; · exact Or.inr (Or.inr (Or.inl h3))
      rw [if_neg h3]
      by_cases h4 : t' = 1 ∧ q' = 3; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      rw [if_neg h4]
      by_cases h5 : t' = 2 ∧ q' = 1; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
      rw [if_neg h5]
      by_cases h6 : t' = 2 ∧ q' = 2; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
      rw [if_neg h6]
      by_cases h7 : t' = 2 ∧ q' = 3; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))
      rw [if_neg h7]
      by_cases h8 : t' = 3 ∧ q' = 1; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8)))))))
      rw [if_neg h8]
      by_cases h9 : t' = 3 ∧ q' = 2; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))))))
      rw [if_neg h9]
      by_cases h10 : t' = 4 ∧ q' = 0; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10)))))))))
      rw [if_neg h10]
      by_cases h11 : t' = 4 ∧ q' = 1; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11))))))))))
      rw [if_neg h11]
      by_cases h12 : t' = 5 ∧ q' = 0; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12)))))))))))
      rw [if_neg h12]
      by_cases h13 : t' = 5 ∧ q' = 1; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))))))))))
      rw [if_neg h13]
      by_cases h14 : t' = 6 ∧ q' = 0; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14)))))))))))))
      rw [if_neg h14]
      by_cases h15 : t' = 7 ∧ q' = 0; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))))))))))))
      rw [if_neg h15]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))))))
    have hdec : (List.range 8).all (fun a => (List.range 8).all (fun b =>
        (List.range (a + 1)).all (fun x => (List.range (b + 1)).all (fun y =>
          (List.range (a + b + 1)).all (fun z =>
            Nat.ble (minBGen x y z) (squanderVertex a b)))))) = true := by decide
    have hall : ∀ a b : Nat, a < 8 → b < 8 → t' = a ∧ q' = b →
        minBGen t q d ≤ squanderVertex t' q' := by
      rintro a b ha hb ⟨rfl, rfl⟩
      have h1 := List.all_eq_true.mp hdec t' (List.mem_range.mpr ha)
      have h2 := List.all_eq_true.mp h1 q' (List.mem_range.mpr hb)
      have h3 := List.all_eq_true.mp h2 t (List.mem_range.mpr (by omega))
      have h4 := List.all_eq_true.mp h3 q (List.mem_range.mpr (by omega))
      have h5 := List.all_eq_true.mp h4 d (List.mem_range.mpr (by omega))
      exact Nat.ble_eq.mp h5
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact hall 0 3 (by omega) (by omega) h
    · exact hall 0 4 (by omega) (by omega) h
    · exact hall 1 2 (by omega) (by omega) h
    · exact hall 1 3 (by omega) (by omega) h
    · exact hall 2 1 (by omega) (by omega) h
    · exact hall 2 2 (by omega) (by omega) h
    · exact hall 2 3 (by omega) (by omega) h
    · exact hall 3 1 (by omega) (by omega) h
    · exact hall 3 2 (by omega) (by omega) h
    · exact hall 4 0 (by omega) (by omega) h
    · exact hall 4 1 (by omega) (by omega) h
    · exact hall 5 0 (by omega) (by omega) h
    · exact hall 5 1 (by omega) (by omega) h
    · exact hall 6 0 (by omega) (by omega) h
    · exact hall 7 0 (by omega) (by omega) h
    · rw [h]; exact minBGen_le_squanderTarget t q d

theorem minBGen_le {t q d t' q' : Nat}
    (ht : t ≤ t') (hq : q ≤ q') (hd : d ≤ t' + q') (_h3 : 3 ≤ t' + q') :
    minBGen t q d ≤ squanderVertex t' q' :=
  minBGen_le_of_val ht hq hd

theorem filter_isTriOrNf_eq_triangle_of_final {g : Graph} {v : Vertex}
    (pl : inv g) (hfin : g.final = true) (hv : v ∈ g.vertices) :
    (g.facesAt v).filter isTriOrNf = (g.facesAt v).filter triangle := by
  apply List.filter_congr
  intro f hf
  have hff : f.isFinal = true := plane_final_facesAt pl hfin hv hf
  simp [isTriOrNf, triangle, hff]

theorem sum_map_ge_quad_exc_lower {g : Graph} {v : Vertex} {w : Face → Nat}
    (pl : inv g) (hfin : g.final = true) (hv : v ∈ g.vertices) (adm1 : admissible₁ w g) :
    2058 * quad g v + 4819 * except g v ≤ ((g.facesAt v).map w).sum := by
  have hq : quad g v = ((g.facesAt v).filter (fun f => f.vertices.length == 4)).length := by
    unfold quad; congr 1; apply List.filter_congr
    intro f hf; rw [plane_final_facesAt pl hfin hv hf, Bool.true_and]
  have he : except g v = ((g.facesAt v).filter (fun f => decide (5 ≤ f.vertices.length))).length := by
    unfold except; congr 1; apply List.filter_congr
    intro f hf; rw [plane_final_facesAt pl hfin hv hf, Bool.true_and]
  rw [hq, he]
  have hw : ∀ f ∈ g.facesAt v, squanderFace f.vertices.length ≤ w f :=
    fun f hf => adm1 f (minGraphProps5 (inv_mgp pl) hv hf)
  clear hq he
  generalize g.facesAt v = l at hw ⊢
  induction l with
  | nil => simp
  | cons f fs ih =>
    have hf := hw f List.mem_cons_self
    have hih := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    by_cases h4 : f.vertices.length = 4
    · have hb4 : (f.vertices.length == 4) = true := beq_iff_eq.mpr h4
      have h5 : ¬ (5 ≤ f.vertices.length) := by omega
      simp only [List.filter_cons, hb4, ↓reduceIte, decide_eq_false h5, Bool.false_eq_true,
        List.length_cons, List.map_cons, List.sum_cons]
      have hsq : squanderFace f.vertices.length = 2058 := by rw [h4]; rfl
      omega
    · have hb4 : (f.vertices.length == 4) = false := beq_eq_false_iff_ne.mpr h4
      by_cases h5 : 5 ≤ f.vertices.length
      · simp only [List.filter_cons, hb4, Bool.false_eq_true, ↓reduceIte, decide_eq_true h5,
          List.length_cons, List.map_cons, List.sum_cons]
        have h4819 : 4819 ≤ w f := le_trans (squanderFace_ge_4819 h5) hf
        rw [Nat.mul_add, Nat.mul_one]
        calc 2058 * (List.filter (fun f => f.vertices.length == 4) fs).length +
              (4819 * (List.filter (fun f => decide (5 ≤ f.vertices.length)) fs).length + 4819)
            = 4819 + (2058 * (List.filter (fun f => f.vertices.length == 4) fs).length +
              4819 * (List.filter (fun f => decide (5 ≤ f.vertices.length)) fs).length) := by omega
          _ ≤ w f + (List.map w fs).sum := Nat.add_le_add h4819 hih
      · simp only [List.filter_cons, hb4, Bool.false_eq_true, ↓reduceIte, decide_eq_false h5,
          List.map_cons, List.sum_cons]
        omega

private theorem mem_le_list_sum {α : Type*} {xs : List α} {f : α → Nat} {x : α}
    (hx : x ∈ xs) : f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => exact absurd hx List.not_mem_nil
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := ih hx; omega

theorem b2RowInfo_sound {p : Nat} {g g' : Graph} {v : Vertex} {w : Face → Nat}
    (pl : inv g) (hm : maxFinalLen p g) (hr : RTranCl (next_plane0 p) g g')
    (hfin : g'.final = true) (ht : tame g') (adm : admissible w g')
    (_hwsum : (g'.faces.map w).sum < squanderTarget) (hv : v ∈ g.vertices) :
    let fsq := faceSquanderLowerBound g
    let maxDeg := maxDegOfFsq fsq
    let noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    let (mode, rhs) := b2RowInfo maxDeg noNewExc (degree g v) (finalVertex g v)
      (tri g v) (quad g v) (except g v)
    (mode = 1 → rhs ≤ ((g'.facesAt v).map w).sum) ∧
    (mode = 2 → rhs ≤ (((g'.facesAt v).filter isTriOrNf).map w).sum) := by
  have pl' : inv g' := rtrancl_inv pl hr
  have hv' : v ∈ g'.vertices := rtrancl_vertices_subset pl hr v hv
  have hfsq_le : faceSquanderLowerBound g ≤ faceSquanderLowerBound g' :=
    rtrancl_faceSquander_mono pl hr
  have hdeg_le_max : degree g' v ≤ maxDegOfFsq (faceSquanderLowerBound g) :=
    tame_final_deg_le_maxDeg pl' hfin ht hv' hfsq_le
  have hdeg_mono : degree g v ≤ degree g' v := rtrancl_degree_mono pl hr hv
  have ht_mono : tri g v ≤ tri g' v := rtrancl_tri_mono pl hr hv
  have hq_mono : quad g v ≤ quad g' v := rtrancl_quad_mono pl hr hv
  have he_mono : except g v ≤ except g' v := rtrancl_except_mono pl hr hv
  have hdeg_eq' : degree g' v = tri g' v + quad g' v + except g' v := degree_eq pl' hfin hv'
  have h3' : 3 ≤ degree g' v := tame11a_at ht hv'
  have h11b' := tame11b_at ht hv'
  obtain ⟨adm1, adm2, adm3⟩ := adm
  dsimp only
  unfold b2RowInfo
  cases hfv : finalVertex g v with
  | true =>
    obtain ⟨hdeq, hteq, hqeq, heeq⟩ := rtrancl_finalVertex_stats_eq pl hr hv hfv
    simp only [↓reduceIte]
    by_cases he0 : except g v = 0
    · have hb : (except g v == 0) = true := beq_iff_eq.mpr he0
      rw [if_pos hb]
      constructor
      · intro _
        have he0' : except g' v = 0 := heeq.trans he0
        have h := adm2 v hv' he0'
        rw [hteq, hqeq] at h
        exact h
      · intro h; cases h
    · have hb : (except g v == 0) = false := beq_eq_false_iff_ne.mpr he0
      rw [if_neg (by simp [hb])]
      by_cases hcond : (degree g v == 6 && tri g v == 5 && quad g v == 0 && except g v == 1) = true
      · rw [if_pos hcond]
        constructor
        · intro h; cases h
        · intro _
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          have hvt' : vertextype g' v = (5, 0, 1) := by
            unfold vertextype; rw [hteq, hqeq, heeq, hcond.1.1.2, hcond.1.2, hcond.2]
          rw [filter_isTriOrNf_eq_triangle_of_final pl' hfin hv']
          exact adm3 v hv' hvt'
      · rw [if_neg hcond]
        exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases he0 : except g v = 0
    · have hb : (except g v == 0) = true := beq_iff_eq.mpr he0
      rw [if_pos hb]
      constructor
      · intro _
        set maxDeg := maxDegOfFsq (faceSquanderLowerBound g)
        set noNewExc := Nat.ble p 1 || Nat.ble 10591 (faceSquanderLowerBound g)
        have hdeg_le_max0 : degree g v ≤ maxDeg := le_trans hdeg_mono hdeg_le_max
        have hblt_false : Nat.blt maxDeg (degree g v) = false := by
          cases h : Nat.blt maxDeg (degree g v) with
          | false => rfl
          | true => have := Nat.blt_eq.mp h; omega
        have hble_true : Nat.ble (degree g v) maxDeg = true := Nat.ble_eq.mpr hdeg_le_max0
        by_cases he0' : except g' v = 0
        · have hmn : minBGen (tri g v) (quad g v) (degree g v) ≤ squanderVertex (tri g' v) (quad g' v) :=
            minBGen_le ht_mono hq_mono (by omega) (by omega)
          have hadm := adm2 v hv' he0'
          have hmn_w : (if Nat.blt maxDeg (degree g v) = true then squanderTarget
              else minBGen (tri g v) (quad g v) (degree g v)) ≤ ((g'.facesAt v).map w).sum := by
            rw [hblt_false]; simp only [Bool.false_eq_true, ↓reduceIte]; exact le_trans hmn hadm
          dsimp only
          split
          · exact le_trans (Nat.min_le_left _ _) hmn_w
          · exact hmn_w
        · have hno_false : noNewExc = false := by
            cases h : noNewExc with
            | false => rfl
            | true => exact absurd (tame_final_no_new_exc pl hm hr hfin ht hv he0 h) he0'
          have hdeg_le6' : degree g' v ≤ 6 := by rw [if_neg he0'] at h11b'; exact h11b'
          have hdeg_le6 : degree g v ≤ 6 := le_trans hdeg_mono hdeg_le6'
          by_cases hd6 : degree g v = 6
          · have hd6' : degree g' v = 6 := by omega
            have hvt' := tame12o_at ht hv' he0' hd6'
            have hq0' : quad g' v = 0 := congrArg (fun x => x.2.1) hvt'
            have hq0 : quad g v = 0 := by omega
            have he1' : except g' v = 1 := congrArg (fun x => x.2.2) hvt'
            have hcan : (!noNewExc && Nat.ble (degree g v) maxDeg &&
                (Nat.ble (degree g v) 5 || (degree g v == 6 && quad g v == 0))) = true := by
              rw [hno_false, hble_true]
              simp [hd6, hq0]
            dsimp only
            rw [if_pos hcan]
            have hcond60 : (degree g v == 6 && quad g v == 0) = true := by simp [hd6, hq0]
            rw [if_pos hcond60]
            refine le_trans (Nat.min_le_right _ _) ?_
            have hadm3 := adm3 v hv' hvt'
            have hsplit : ((g'.facesAt v).map w).sum =
                (((g'.facesAt v).filter triangle).map w).sum +
                (((g'.facesAt v).filter (fun f => !triangle f)).map w).sum := by
              rw [← ListSum_eq_sum_map, ← ListSum_eq_sum_map, ← ListSum_eq_sum_map]
              exact (ListSum_compl2 triangle w (g'.facesAt v)).symm
            have hex_pos : 0 < ((g'.facesAt v).filter (fun f => f.final && decide (5 ≤ f.vertices.length))).length := by
              change 0 < except g' v; omega
            obtain ⟨fe, hfe⟩ := List.exists_mem_of_length_pos hex_pos
            rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hfe
            have hfe_nt : fe ∈ (g'.facesAt v).filter (fun f => !triangle f) := by
              refine List.mem_filter.mpr ⟨hfe.1, ?_⟩
              unfold triangle
              have hne3 : fe.vertices.length ≠ 3 := by omega
              simp [beq_eq_false_iff_ne.mpr hne3]
            have hfe_le : w fe ≤ (((g'.facesAt v).filter (fun f => !triangle f)).map w).sum :=
              mem_le_list_sum hfe_nt
            have h4819 : 4819 ≤ w fe :=
              le_trans (squanderFace_ge_4819 hfe.2.2) (adm1 fe (minGraphProps5 (inv_mgp pl') hv' hfe.1))
            rw [hsplit]
            exact Nat.add_le_add hadm3 (le_trans h4819 hfe_le)
          · have hd5 : degree g v ≤ 5 := by omega
            have hcan : (!noNewExc && Nat.ble (degree g v) maxDeg &&
                (Nat.ble (degree g v) 5 || (degree g v == 6 && quad g v == 0))) = true := by
              rw [hno_false, hble_true]
              simp [Nat.ble_eq.mpr hd5]
            dsimp only
            rw [if_pos hcan]
            have hcond60 : (degree g v == 6 && quad g v == 0) = false := by
              simp [beq_eq_false_iff_ne.mpr hd6]
            have hif60 : (if (degree g v == 6 && quad g v == 0) = true then excessTCount + 4819
                else 2058 * quad g v + 4819) = 2058 * quad g v + 4819 :=
              if_neg (by simp [hcond60])
            rw [hif60]
            refine le_trans (Nat.min_le_right _ _) ?_
            have hqe := sum_map_ge_quad_exc_lower pl' hfin hv' adm1
            have h1 : 1 ≤ except g' v := by omega
            have h2 : 2058 * quad g v ≤ 2058 * quad g' v := Nat.mul_le_mul_left 2058 hq_mono
            have h3 : 4819 ≤ 4819 * except g' v := by
              calc 4819 = 4819 * 1 := (Nat.mul_one _).symm
                _ ≤ 4819 * except g' v := Nat.mul_le_mul_left 4819 h1
            exact le_trans (Nat.add_le_add h2 h3) hqe
      · intro h; cases h
    · have hb : (except g v == 0) = false := beq_eq_false_iff_ne.mpr he0
      rw [if_neg (by simp [hb])]
      by_cases hcond : (degree g v == 6 && quad g v == 0 && except g v == 1) = true
      · rw [if_pos hcond]
        constructor
        · intro h; cases h
        · intro _
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          have he_ne' : except g' v ≠ 0 := by omega
          have hdeg_le6' : degree g' v ≤ 6 := by rw [if_neg he_ne'] at h11b'; exact h11b'
          have hd6' : degree g' v = 6 := by omega
          have hvt' := tame12o_at ht hv' he_ne' hd6'
          rw [filter_isTriOrNf_eq_triangle_of_final pl' hfin hv']
          exact adm3 v hv' hvt'
      · rw [if_neg hcond]
        exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

theorem faceDualSum_acc (vs : List Nat) (triOrNf : Bool)
    (active : List (Nat × Nat × Bool)) (acc : Nat) :
    faceDualSum vs triOrNf active acc = acc + faceDualSum vs triOrNf active 0 := by
  induction active generalizing acc with
  | nil => simp [faceDualSum]
  | cons a rest ih =>
    obtain ⟨v, y, isTriOnly⟩ := a
    simp only [faceDualSum, Nat.zero_add]
    rw [ih, ih (if (!isTriOnly || triOrNf) && containsNat v vs then y else 0)]
    omega

private theorem nat_mul_finset_sum {α : Type*} [DecidableEq α] (s : Finset α) (y : Nat)
    (f : α → Nat) : y * ∑ x ∈ s, f x = ∑ x ∈ s, y * f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.mul_add, ih]

theorem active_row_sum_eq_faces_sum {g : Graph} (mgp : minGraphProps g) (W : Face → Nat)
    {v : Vertex} (hv : v ∈ g.vertices) (y : Nat) (isTriOnly : Bool) :
    y * ((if isTriOnly then (g.facesAt v).filter isTriOrNf else g.facesAt v).map W).sum =
      (g.faces.map (fun f =>
        (if (!isTriOnly || isTriOrNf f) && containsNat v f.vertices then y else 0) * W f)).sum := by
  have hd_g : g.faces.Nodup := minGraphProps11' mgp
  have hd_v : (g.facesAt v).Nodup := mgp_dist_facesAt mgp hv
  rw [sum_map_eq_finset_sum hd_g]
  set P : Face → Bool := fun f => (!isTriOnly || isTriOrNf f) && containsNat v f.vertices
  have hsub : (if isTriOnly then (g.facesAt v).filter isTriOrNf else g.facesAt v).toFinset =
      g.faces.toFinset.filter (fun f => P f = true) := by
    ext f
    simp only [Finset.mem_filter, List.mem_toFinset, P, Bool.and_eq_true, containsNat_iff]
    cases isTriOnly with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or, true_and]
      exact mgp.2.1 v hv f
    | true =>
      simp only [↓reduceIte, List.mem_filter, Bool.not_true, Bool.false_or]
      rw [mgp.2.1 v hv f]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  have hhd : (if isTriOnly then (g.facesAt v).filter isTriOrNf else g.facesAt v).Nodup := by
    cases isTriOnly
    · exact hd_v
    · exact hd_v.filter _
  rw [sum_map_eq_finset_sum hhd, hsub, nat_mul_finset_sum]
  rw [← Finset.sum_filter_add_sum_filter_not g.faces.toFinset (fun f => P f = true)]
  have hzero : ∑ f ∈ g.faces.toFinset.filter (fun f => ¬ P f = true),
      (if P f = true then y else 0) * W f = 0 := by
    apply Finset.sum_eq_zero
    intro f hf
    have hnp := (Finset.mem_filter.mp hf).2
    simp [hnp]
  rw [hzero, Nat.add_zero]
  apply Finset.sum_congr rfl
  intro f hf
  have hp : P f = true := (Finset.mem_filter.mp hf).2
  show y * W f = (if P f = true then y else 0) * W f
  rw [if_pos hp]

theorem double_sum_active_eq {g : Graph} (mgp : minGraphProps g) (W : Face → Nat)
    (active : List (Nat × Nat × Bool))
    (hverts : ∀ x ∈ active, x.1 ∈ g.vertices) :
    (active.map (fun x =>
      x.2.1 * ((if x.2.2 then (g.facesAt x.1).filter isTriOrNf else g.facesAt x.1).map W).sum)).sum =
      (g.faces.map (fun f => faceDualSum f.vertices (isTriOrNf f) active 0 * W f)).sum := by
  induction active with
  | nil =>
    simp only [List.map_nil, List.sum_nil, faceDualSum, Nat.zero_mul]
    have h0 : ∀ fs : List Face, (fs.map (fun _ => 0)).sum = 0 := by
      intro fs; induction fs with | nil => rfl | cons _ _ _ => simp [List.map_cons]
    exact (h0 g.faces).symm
  | cons a rest ih =>
    obtain ⟨v, y, isTriOnly⟩ := a
    have hv : v ∈ g.vertices := hverts (v, y, isTriOnly) List.mem_cons_self
    have hrest := ih (fun x hx => hverts x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons]
    rw [hrest, active_row_sum_eq_faces_sum mgp W hv y isTriOnly]
    have hadd : ∀ (fs : List Face) (F1 F2 : Face → Nat),
        (fs.map F1).sum + (fs.map F2).sum = (fs.map (fun f => F1 f + F2 f)).sum := by
      intro fs F1 F2
      induction fs with
      | nil => simp
      | cons x xs ih2 => simp only [List.map_cons, List.sum_cons]; omega
    rw [hadd]
    congr 1
    apply List.map_congr_left
    intro f _
    simp only [faceDualSum, Nat.zero_add]
    rw [faceDualSum_acc f.vertices (isTriOrNf f) rest
      (if ((!isTriOnly || isTriOrNf f) && containsNat v f.vertices) = true then y else 0),
      Nat.add_mul]

theorem buildActiveDuals_sound {maxDeg : Nat} {noNewExc : Bool} {g : Graph} {W : Face → Nat}
    (hrow : ∀ v ∈ g.vertices,
      let (deg, finV, t, q, e) := faceStats (g.facesAt v)
      let (mode, rhs) := b2RowInfo maxDeg noNewExc deg finV t q e
      (mode = 1 → rhs ≤ ((g.facesAt v).map W).sum) ∧
      (mode = 2 → rhs ≤ (((g.facesAt v).filter isTriOrNf).map W).sum))
    (duals : List (Nat × Nat)) (acc : List (Nat × Nat × Bool)) (lhs : Nat)
    (active : List (Nat × Nat × Bool)) (lhsOut : Nat)
    (hacc_v : ∀ x ∈ acc, x.1 ∈ g.vertices)
    (hacc_le : lhs ≤ (acc.map (fun x =>
      x.2.1 * ((if x.2.2 then (g.facesAt x.1).filter isTriOrNf else g.facesAt x.1).map W).sum)).sum)
    (hres : buildActiveDuals maxDeg noNewExc g duals acc lhs = some (active, lhsOut)) :
    (∀ x ∈ active, x.1 ∈ g.vertices) ∧
    lhsOut ≤ (active.map (fun x =>
      x.2.1 * ((if x.2.2 then (g.facesAt x.1).filter isTriOrNf else g.facesAt x.1).map W).sum)).sum := by
  induction duals generalizing acc lhs with
  | nil =>
    simp only [buildActiveDuals, Option.some.injEq, Prod.mk.injEq] at hres
    obtain ⟨rfl, rfl⟩ := hres
    exact ⟨hacc_v, hacc_le⟩
  | cons d rest ih =>
    obtain ⟨v, y⟩ := d
    unfold buildActiveDuals at hres
    cases hge : Nat.ble g.countVertices v with
    | true => rw [hge] at hres; simp at hres
    | false =>
      rw [hge] at hres
      simp only [Bool.false_eq_true, ↓reduceIte] at hres
      have hv : v ∈ g.vertices := by
        refine List.mem_range.mpr ?_
        by_contra hnot
        have hle : g.countVertices ≤ v := by omega
        have ht := Nat.ble_eq.mpr hle
        rw [hge] at ht; cases ht
      have hrv := hrow v hv
      set st := faceStats (g.facesAt v)
      set ri := b2RowInfo maxDeg noNewExc st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2
      have hrv' : (ri.1 = 1 → ri.2 ≤ ((g.facesAt v).map W).sum) ∧
          (ri.1 = 2 → ri.2 ≤ (((g.facesAt v).filter isTriOrNf).map W).sum) := hrv
      change (if ri.1 == 1 then
          buildActiveDuals maxDeg noNewExc g rest ((v, y, false) :: acc) (lhs + y * ri.2)
        else if ri.1 == 2 then
          buildActiveDuals maxDeg noNewExc g rest ((v, y, true) :: acc) (lhs + y * ri.2)
        else
          buildActiveDuals maxDeg noNewExc g rest acc lhs) = some (active, lhsOut) at hres
      by_cases hm1 : ri.1 = 1
      · rw [if_pos (beq_iff_eq.mpr hm1)] at hres
        refine ih ((v, y, false) :: acc) (lhs + y * ri.2) ?_ ?_ hres
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hv
          · exact hacc_v x hx
        · simp only [List.map_cons, List.sum_cons, Bool.false_eq_true, ↓reduceIte]
          have hle1 := Nat.mul_le_mul_left y (hrv'.1 hm1)
          omega
      · rw [if_neg (by simp [beq_eq_false_iff_ne.mpr hm1])] at hres
        by_cases hm2 : ri.1 = 2
        · rw [if_pos (beq_iff_eq.mpr hm2)] at hres
          refine ih ((v, y, true) :: acc) (lhs + y * ri.2) ?_ ?_ hres
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hv
            · exact hacc_v x hx
          · simp only [List.map_cons, List.sum_cons, ↓reduceIte]
            have hle2 := Nat.mul_le_mul_left y (hrv'.2 hm2)
            omega
        · rw [if_neg (by simp [beq_eq_false_iff_ne.mpr hm2])] at hres
          exact ih acc lhs hacc_v hacc_le hres

theorem checkFacesDual_sound (D : Nat) (active : List (Nat × Nat × Bool))
    (fs : List Face) (lhs0 lhsOut : Nat)
    (hres : checkFacesDual D active fs lhs0 = some lhsOut) :
    (∀ f ∈ fs, faceDualSum f.vertices (isTriOrNf f) active 0 ≤ D) ∧
    lhsOut = lhs0 + (fs.map (fun f =>
      (D - faceDualSum f.vertices (isTriOrNf f) active 0) *
      (if f.isFinal then squanderFace f.vertices.length else 0))).sum := by
  induction fs generalizing lhs0 with
  | nil =>
    simp only [checkFacesDual, Option.some.injEq] at hres
    exact ⟨by simp, by simp [hres]⟩
  | cons f rest ih =>
    unfold checkFacesDual at hres
    dsimp only at hres
    cases hgt : Nat.blt D (faceDualSum f.vertices (!f.isFinal || f.vertices.length == 3) active 0) with
    | true => rw [hgt] at hres; simp at hres
    | false =>
      rw [hgt] at hres
      simp only [Bool.false_eq_true, ↓reduceIte] at hres
      have hle : faceDualSum f.vertices (isTriOrNf f) active 0 ≤ D := by
        by_contra hnot
        have hlt : D < faceDualSum f.vertices (isTriOrNf f) active 0 := by omega
        have ht : Nat.blt D (faceDualSum f.vertices (!f.isFinal || f.vertices.length == 3) active 0) = true :=
          Nat.blt_eq.mpr hlt
        rw [hgt] at ht; cases ht
      obtain ⟨hrest_le, hrest_eq⟩ := ih _ hres
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hle
        · exact hrest_le x hx
      · simp only [List.map_cons, List.sum_cons]
        cases hff : f.isFinal with
        | true =>
          have h1 : (if f.isFinal = true then
              lhs0 + (D - faceDualSum f.vertices (!f.isFinal || f.vertices.length == 3) active 0) *
                squanderFace f.vertices.length
            else lhs0) =
            lhs0 + (D - faceDualSum f.vertices (isTriOrNf f) active 0) *
              squanderFace f.vertices.length := by
            rw [if_pos hff]; rfl
          rw [h1] at hrest_eq
          simp only [↓reduceIte]
          rw [hrest_eq]; omega
        | false =>
          have h1 : (if f.isFinal = true then
              lhs0 + (D - faceDualSum f.vertices (!f.isFinal || f.vertices.length == 3) active 0) *
                squanderFace f.vertices.length
            else lhs0) = lhs0 := if_neg (by simp [hff])
          rw [h1] at hrest_eq
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
          exact hrest_eq

theorem b2FarkasCheck_sound {p : Nat} {g : Graph} {D : Nat} {duals : List (Nat × Nat)}
    (pl : inv g) (hm : maxFinalLen p g)
    (hchk : b2FarkasCheck p g D duals = true) :
    ∀ g', RTranCl (next_tame p) g g' → g'.final = true → ¬ tame g' := by
  intro g' hr_tame hfin ht
  have hr : RTranCl (next_plane0 p) g g' := rtrancl_next_tame_to_plane0 pl hr_tame
  obtain ⟨w, adm, hwsum⟩ := ht.2.2.2.2.2
  obtain ⟨W, hW_sum, hW_fin, hW_at⟩ := weight_pullback_rtrancl pl hr w
  unfold b2FarkasCheck at hchk
  cases hD0 : (D == 0) with
  | true => simp [hD0] at hchk
  | false =>
    have hDpos : 0 < D := by
      have hne : D ≠ 0 := beq_eq_false_iff_ne.mp hD0
      omega
    simp only [hD0, Bool.false_eq_true, ↓reduceIte] at hchk
    rw [faceSquanderFast_graph] at hchk
    set fsq := faceSquanderLowerBound g
    set maxDeg := maxDegOfFsq fsq
    set noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    cases hbuild : buildActiveDuals maxDeg noNewExc g duals [] 0 with
    | none => rw [hbuild] at hchk; simp at hchk
    | some pair =>
      obtain ⟨active, lhs0⟩ := pair
      rw [hbuild] at hchk
      dsimp only at hchk
      cases hfaces : checkFacesDual D active g.faces lhs0 with
      | none => rw [hfaces] at hchk; simp at hchk
      | some lhs =>
        rw [hfaces] at hchk
        dsimp only at hchk
        have hbound : squanderTarget * D ≤ lhs := Nat.ble_eq.mp hchk
        have hrow : ∀ v ∈ g.vertices,
            let (deg, finV, t, q, e) := faceStats (g.facesAt v)
            let (mode, rhs) := b2RowInfo maxDeg noNewExc deg finV t q e
            (mode = 1 → rhs ≤ ((g.facesAt v).map W).sum) ∧
            (mode = 2 → rhs ≤ (((g.facesAt v).filter isTriOrNf).map W).sum) := by
          intro v hv
          rw [faceStats_graph]
          have hri := b2RowInfo_sound pl hm hr hfin ht adm hwsum hv
          have hat := hW_at v hv
          exact ⟨fun h1 => le_trans (hri.1 h1) hat.1, fun h2 => le_trans (hri.2 h2) hat.2⟩
        obtain ⟨hact_v, hlhs0_le⟩ := buildActiveDuals_sound hrow duals [] 0 active lhs0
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
            rw [hWf]
            exact adm.1 f hfg'
        have htarget : squanderTarget ≤ (g.faces.map W).sum :=
          farkas_algebra_sound hDpos hc_le hd_le hvert (hlhs_eq ▸ hbound)
        omega

/-! ### 7. `pruneB1_sound` -/

theorem pruneB1Verts_sound {p : Nat} {g g' : Graph}
    (pl : inv g) (hr : RTranCl (next_plane0 p) g g')
    (hfin : g'.final = true) (ht : tame g')
    (fs : List (List Face))
    (hmem : ∀ l ∈ fs, ∃ v ∈ g.vertices, l = g.facesAt v)
    (hchk : pruneB1Verts (maxDegOfFsq (faceSquanderLowerBound g)) fs = true) :
    False := by
  have pl' : inv g' := rtrancl_inv pl hr
  have hfsq_le : faceSquanderLowerBound g ≤ faceSquanderLowerBound g' :=
    rtrancl_faceSquander_mono pl hr
  induction fs with
  | nil => simp [pruneB1Verts] at hchk
  | cons l rest ih =>
    obtain ⟨v, hv, rfl⟩ := hmem l List.mem_cons_self
    unfold pruneB1Verts at hchk
    rw [faceStats_graph] at hchk
    dsimp only at hchk
    have hv' : v ∈ g'.vertices := rtrancl_vertices_subset pl hr v hv
    have hdeg_mono := rtrancl_degree_mono pl hr hv
    have hq_mono := rtrancl_quad_mono pl hr hv
    have he_mono := rtrancl_except_mono pl hr hv
    have h11a' := tame11a_at ht hv'
    have h11b' := tame11b_at ht hv'
    have hdeg_max := tame_final_deg_le_maxDeg pl' hfin ht hv' hfsq_le
    set lim := min (if except g v == 0 then 7 else 6) (maxDegOfFsq (faceSquanderLowerBound g))
    by_cases hgt : Nat.blt lim (degree g v) = true
    · have hgt' := Nat.blt_eq.mp hgt
      have hlim_le : degree g' v ≤ lim := by
        apply Nat.le_min.mpr
        refine ⟨?_, hdeg_max⟩
        by_cases he0 : except g v = 0
        · simp only [beq_iff_eq.mpr he0, ↓reduceIte]
          split at h11b' <;> omega
        · simp only [beq_eq_false_iff_ne.mpr he0, Bool.false_eq_true, ↓reduceIte]
          have he0' : except g' v ≠ 0 := by omega
          rw [if_neg he0'] at h11b'; exact h11b'
      omega
    · rw [if_neg hgt] at hchk
      by_cases hcond2 : ((except g v != 0) && (degree g v == 6) &&
          ((quad g v != 0) || Nat.ble 2 (except g v))) = true
      · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.or_eq_true, Nat.ble_eq] at hcond2
        obtain ⟨⟨he0, hd6⟩, hqe⟩ := hcond2
        have he0' : except g' v ≠ 0 := by omega
        have hdeg_le6' : degree g' v ≤ 6 := by rw [if_neg he0'] at h11b'; exact h11b'
        have hd6' : degree g' v = 6 := by omega
        have hvt' := tame12o_at ht hv' he0' hd6'
        have hq0' : quad g' v = 0 := congrArg (fun x => x.2.1) hvt'
        have he1' : except g' v = 1 := congrArg (fun x => x.2.2) hvt'
        rcases hqe with hqne | he2 <;> omega
      · rw [if_neg hcond2] at hchk
        by_cases hcond3 : (finalVertex g v && (Nat.blt (degree g v) 3 ||
            (except g v == 0 && Nat.ble squanderTarget (squanderVertex (tri g v) (quad g v))) ||
            (except g v != 0 && degree g v == 6 && !(tri g v == 5 && quad g v == 0 && except g v == 1)))) = true
        · simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, beq_iff_eq, Nat.ble_eq,
            bne_iff_ne, Bool.not_eq_true'] at hcond3
          obtain ⟨hfv, hbad⟩ := hcond3
          obtain ⟨hdeq, hteq, hqeq, heeq⟩ := rtrancl_finalVertex_stats_eq pl hr hv hfv
          rcases hbad with (hd3 | ⟨he0, hsq⟩) | ⟨⟨he0, hd6⟩, hnot501⟩
          · omega
          · obtain ⟨w, ⟨_, adm2, _⟩, hwsum⟩ := ht.2.2.2.2.2
            have he0' : except g' v = 0 := heeq.trans he0
            have hadm := adm2 v hv' he0'
            rw [hteq, hqeq] at hadm
            have hle_tot : ((g'.facesAt v).map w).sum ≤ (g'.faces.map w).sum := by
              rw [sum_map_eq_finset_sum (mgp_dist_facesAt (inv_mgp pl') hv'),
                sum_map_eq_finset_sum (minGraphProps11' (inv_mgp pl'))]
              apply Finset.sum_le_sum_of_subset
              intro f hf
              exact List.mem_toFinset.mpr (minGraphProps5 (inv_mgp pl') hv' (List.mem_toFinset.mp hf))
            omega
          · have he0' : except g' v ≠ 0 := by omega
            have hd6' : degree g' v = 6 := by omega
            have hvt' := tame12o_at ht hv' he0' hd6'
            have ht5 : tri g v = 5 := by rw [← hteq]; exact congrArg Prod.fst hvt'
            have hq0 : quad g v = 0 := by rw [← hqeq]; exact congrArg (fun x => x.2.1) hvt'
            have he1 : except g v = 1 := by rw [← heeq]; exact congrArg (fun x => x.2.2) hvt'
            simp [ht5, hq0, he1] at hnot501
        · rw [if_neg hcond3] at hchk
          exact ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) hchk

theorem pruneB1_sound {p : Nat} {g : Graph} (pl : inv g) (hchk : pruneB1 g = true) :
    ∀ g', RTranCl (next_tame p) g g' → g'.final = true → ¬ tame g' := by
  intro g' hr_tame hfin ht
  have hr : RTranCl (next_plane0 p) g g' := rtrancl_next_tame_to_plane0 pl hr_tame
  unfold pruneB1 at hchk
  by_cases h15 : 15 < g.countVertices
  · have hmono := rtrancl_countVertices_mono pl hr
    have h10 : 13 ≤ g'.countVertices ∧ g'.countVertices ≤ 15 := of_decide_eq_true ht.2.1
    omega
  · have hb15 : Nat.blt 15 g.countVertices = false := by
      cases h : Nat.blt 15 g.countVertices with
      | false => rfl
      | true => exact absurd (Nat.blt_eq.mp h) h15
    rw [hb15] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, faceSquanderFast_graph] at hchk
    by_cases hfsq : squanderTarget ≤ faceSquanderLowerBound g
    · have hmono := rtrancl_faceSquander_mono pl hr
      obtain ⟨w, ⟨adm1, _, _⟩, hwsum⟩ := ht.2.2.2.2.2
      have hfw := faceSquander_le_total_weight hfin adm1
      omega
    · have hbf : Nat.ble squanderTarget (faceSquanderLowerBound g) = false := by
        cases h : Nat.ble squanderTarget (faceSquanderLowerBound g) with
        | false => rfl
        | true => exact absurd (Nat.ble_eq.mp h) hfsq
      rw [hbf] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hmem : ∀ l ∈ g.faceListAt, ∃ v ∈ g.vertices, l = g.facesAt v := by
        intro l hl
        obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hl
        have hvg : v ∈ g.vertices := by
          rw [minGraphProps4 (inv_mgp pl)] at hv
          exact List.mem_range.mpr hv
        exact ⟨v, hvg, List.getElem_eq_getD ([] : List Face)⟩
      exact pruneB1Verts_sound pl hr hfin ht g.faceListAt hmem hchk

/-! ### 8. `next_tame_subset_v2b` -/

def countNones {α : Type*} : List (Option α) → Nat
  | [] => 0
  | none :: xs => 1 + countNones xs
  | some _ :: xs => countNones xs

theorem countAdjDupsAux_le_countNones (f : Face) (v : Vertex) (a : Nat) (bs : List Nat) :
    countAdjDupsAux a bs ≤
      countNones (hideDupsRec (f.nextVertices a v) (bs.map (fun k => f.nextVertices k v))) := by
  induction bs generalizing a with
  | nil => simp [countAdjDupsAux, hideDupsRec, countNones]
  | cons b rest ih =>
    simp only [countAdjDupsAux, List.map_cons, hideDupsRec]
    have hih := ih b
    by_cases hab : a = b
    · subst hab
      simp only [beq_self_eq_true, ↓reduceIte, countNones]
      omega
    · have hb : (a == b) = false := beq_eq_false_iff_ne.mpr hab
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      split <;> simp only [countNones] <;> omega

theorem countAdjDups_le_countNones_tail (f : Face) (v : Vertex) (is : List Nat) :
    countAdjDups is ≤ countNones (indexToVertexList f v is).tail := by
  cases is with
  | nil => simp [countAdjDups, indexToVertexList, hideDups, countNones]
  | cons a bs =>
    simp only [countAdjDups, indexToVertexList, List.map_cons, hideDups, List.tail_cons]
    exact countAdjDupsAux_le_countNones f v a bs

theorem countVertices_subdivFace' (g : Graph) (f : Face) (u : Vertex) (n : Nat)
    (ovs : List (Option Vertex))
    (hnil : ovs = [] → n = 0)
    (hlast : ovs.getLast? ≠ some none) :
    (subdivFace' g f u n ovs).countVertices = g.countVertices + n + countNones ovs := by
  induction ovs generalizing g f u n with
  | nil =>
    have hn0 := hnil rfl
    subst hn0
    simp [subdivFace', makeFaceFinal, countNones]
  | cons vo rest ih =>
    cases vo with
    | none =>
      have hne : rest ≠ [] := by
        intro e; subst e; simp at hlast
      have hlast' : rest.getLast? ≠ some none := by
        rwa [List.getLast?_cons_of_ne_nil hne] at hlast
      simp only [subdivFace', countNones]
      rw [ih g f u (n + 1) (fun e => absurd e hne) hlast']
      omega
    | some w =>
      have hlast' : rest.getLast? ≠ some none := by
        cases rest with
        | nil => simp
        | cons x xs =>
          rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at hlast
          exact hlast
      simp only [subdivFace', countNones]
      split
      · rename_i hcond
        have hn0 : n = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hcond).2
        subst hn0
        rw [ih g f w 0 (fun _ => rfl) hlast']
      · have hcv : (splitFace g u w f (List.range' g.countVertices n)).2.2.countVertices =
            g.countVertices + n := by
          simp [splitFace, List.length_range']
        rw [ih _ _ w 0 (fun _ => rfl) hlast', hcv]
        omega

theorem countVertices_subdivFace_ge {g : Graph} {f : Face} {v : Vertex} {n : Nat} {is : List Nat}
    (mgp : minGraphProps g) (hf : f ∈ g.faces) (hv : v ∈ f.vertices)
    (hn : 2 < n) (his : is ∈ enumerator n f.vertices.length) :
    g.countVertices + countAdjDups is ≤ (subdivFace g f (indexToVertexList f v is)).countVertices := by
  have hlen : is.length = n := enumerator_length2 his hn
  have hf2 : 2 < f.vertices.length := minGraphProps2 mgp hf
  have hincr : incrIndexList is is.length f.vertices.length := by
    have h := enumerator_correctness hn (by omega) his
    rwa [← hlen] at h
  have hlast_full := indexToVertexList_last (minGraphProps3 mgp hf) hv hincr
  have hlen_ivl : (indexToVertexList f v is).length = n := by
    rw [length_indexToVertexList, hlen]
  have htail_ne : (indexToVertexList f v is).tail ≠ [] := by
    have htlen : (indexToVertexList f v is).tail.length = n - 1 := by
      rw [List.length_tail, hlen_ivl]
    exact List.ne_nil_of_length_pos (by omega)
  have hne : indexToVertexList f v is ≠ [] :=
    List.ne_nil_of_length_pos (by omega)
  have hlast_tail : (indexToVertexList f v is).tail.getLast? ≠ some none := by
    rw [List.getLast?_eq_some_getLast htail_ne]
    intro heq
    have hgl : (indexToVertexList f v is).tail.getLast htail_ne = none := Option.some.inj heq
    have hgl' : (indexToVertexList f v is).tail.getLast! = none := by
      rw [List.getLast!_of_getLast? (List.getLast?_eq_some_getLast htail_ne), hgl]
    have hcons := List.cons_head!_tail hne
    have hgl_eq : (indexToVertexList f v is).getLast! = (indexToVertexList f v is).tail.getLast! := by
      conv_lhs => rw [← hcons]
      exact getLast!_cons_of_ne_nil htail_ne
    rw [hgl_eq, hgl'] at hlast_full
    cases hlast_full
  unfold subdivFace
  rw [countVertices_subdivFace' _ _ _ 0 _ (fun _ => rfl) hlast_tail]
  have hle := countAdjDups_le_countNones_tail f v is
  omega

theorem tame11bFastAux_iff {fs : List (List Face)} :
    tame11bFastAux fs = true ↔
      ∀ l ∈ fs, (faceStats l).1 ≤ if (faceStats l).2.2.2.2 = 0 then 7 else 6 := by
  induction fs with
  | nil => simp [tame11bFastAux]
  | cons l rest ih =>
    unfold tame11bFastAux
    dsimp only
    constructor
    · intro h x hx
      set lim := if (faceStats l).2.2.2.2 == 0 then 7 else 6
      by_cases hgt : Nat.blt lim (faceStats l).1 = true
      · rw [if_pos hgt] at h; cases h
      · rw [if_neg hgt] at h
        have hle : (faceStats l).1 ≤ if (faceStats l).2.2.2.2 = 0 then 7 else 6 := by
          by_contra hc
          apply hgt
          apply Nat.blt_eq.mpr
          by_cases he : (faceStats l).2.2.2.2 = 0
          · simp only [lim, beq_iff_eq.mpr he, ↓reduceIte]
            rw [if_pos he] at hc; omega
          · simp only [lim, beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, ↓reduceIte]
            rw [if_neg he] at hc; omega
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hle
        · exact ih.mp h x hx
    · intro h
      have hl := h l List.mem_cons_self
      have hnot : ¬ Nat.blt (if (faceStats l).2.2.2.2 == 0 then 7 else 6) (faceStats l).1 = true := by
        intro hlt
        have hlt' := Nat.blt_eq.mp hlt
        by_cases he : (faceStats l).2.2.2.2 = 0
        · simp only [beq_iff_eq.mpr he, ↓reduceIte] at hlt'
          rw [if_pos he] at hl; omega
        · simp only [beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, ↓reduceIte] at hlt'
          rw [if_neg he] at hl; omega
      rw [if_neg hnot]
      exact ih.mpr (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem notameFast_eq {g : Graph} (hlen : g.faceListAt.length = g.countVertices) :
    notameFast g = notame g := by
  have ht11b : tame11bFastAux g.faceListAt = tame11b g := by
    apply Bool.eq_iff_iff.mpr
    rw [tame11bFastAux_iff]
    unfold tame11b
    rw [List.all_eq_true]
    constructor
    · intro h v hv
      have hv' : v < g.faceListAt.length := hlen ▸ List.mem_range.mp hv
      have hmem : g.facesAt v ∈ g.faceListAt := by
        show g.faceListAt.getD v [] ∈ g.faceListAt
        rw [← List.getElem_eq_getD (h := hv')]
        exact List.getElem_mem hv'
      have h1 := h (g.facesAt v) hmem
      rw [faceStats_graph] at h1
      exact decide_eq_true h1
    · intro h l hl
      obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hl
      have hvg : v ∈ g.vertices := List.mem_range.mpr (hlen ▸ hv)
      have h1 : degree g v ≤ if except g v = 0 then 7 else 6 := of_decide_eq_true (h v hvg)
      have heq : g.faceListAt[v] = g.facesAt v := (List.getElem_eq_getD ([] : List Face))
      rw [heq, faceStats_graph]
      exact h1
  unfold notameFast notame tame10ub
  rw [ht11b]
  cases h15 : Nat.blt 15 g.countVertices with
  | true =>
    have hlt := Nat.blt_eq.mp h15
    have hf : decide (g.countVertices ≤ 15) = false := decide_eq_false (by omega)
    simp [hf]
  | false =>
    have hle : g.countVertices ≤ 15 := by
      by_contra hc
      have ht := Nat.blt_eq.mpr (show 15 < g.countVertices by omega)
      rw [h15] at ht; cases ht
    have ht : decide (g.countVertices ≤ 15) = true := decide_eq_true hle
    simp [ht]

theorem tame11a12oFastAux_of {g : Graph} (hlen : g.faceListAt.length = g.countVertices)
    (h11a : tame11a g = true) (h12o : tame12o g = true) :
    tame11a12oFastAux g.faceListAt = true := by
  have haux : ∀ fs : List (List Face),
      (∀ l ∈ fs, ∃ v ∈ g.vertices, l = g.facesAt v) → tame11a12oFastAux fs = true := by
    intro fs hmem
    induction fs with
    | nil => rfl
    | cons l rest ih =>
      obtain ⟨v, hv, rfl⟩ := hmem l List.mem_cons_self
      unfold tame11a12oFastAux
      rw [faceStats_graph]
      dsimp only
      have hd3 : 3 ≤ degree g v := of_decide_eq_true (List.all_eq_true.mp h11a v hv)
      have hnot3 : ¬ Nat.blt (degree g v) 3 = true := fun h => by
        have := Nat.blt_eq.mp h; omega
      rw [if_neg hnot3]
      have hnot6 : ¬ ((except g v != 0) && (degree g v == 6) &&
          !(tri g v == 5 && quad g v == 0 && except g v == 1)) = true := by
        intro hc
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.not_eq_true'] at hc
        obtain ⟨⟨he0, hd6⟩, hbad⟩ := hc
        have h12 := List.all_eq_true.mp h12o v hv
        rw [if_pos ⟨he0, hd6⟩] at h12
        have hvt : vertextype g v = (5, 0, 1) := of_decide_eq_true h12
        have ht5 : tri g v = 5 := congrArg Prod.fst hvt
        have hq0 : quad g v = 0 := congrArg (fun x => x.2.1) hvt
        have he1 : except g v = 1 := congrArg (fun x => x.2.2) hvt
        simp [ht5, hq0, he1] at hbad
      rw [if_neg hnot6]
      exact ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
  apply haux
  intro l hl
  obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hl
  exact ⟨v, List.mem_range.mpr (hlen ▸ hv), (List.getElem_eq_getD ([] : List Face))⟩

theorem isTameFastV2b_of_is_tame {g : Graph} (hlen : g.faceListAt.length = g.countVertices)
    (ht : is_tame g = true) : isTameFastV2b g = true := by
  simp only [is_tame, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨h10, h11a⟩, h12o⟩, _⟩ := ht
  have h10' : 13 ≤ g.countVertices ∧ g.countVertices ≤ 15 := of_decide_eq_true h10
  unfold isTameFastV2b
  simp only [Bool.and_eq_true, Nat.ble_eq]
  exact ⟨⟨h10'.1, h10'.2⟩, tame11a12oFastAux_of hlen h11a h12o⟩

theorem polysizes_subset_v2b {p n : Nat} {g : Graph} (h : n ∈ polysizes p g) :
    n ∈ polysizesFastV2b p g := by
  obtain ⟨hr, hlt⟩ := mem_polysizes.mp h
  unfold polysizesFastV2b
  rw [faceSquanderFast_graph, List.mem_filter, Nat.blt_eq]
  have hle : faceSquanderLowerBound g ≤ squanderLowerBound g := Nat.le_add_right _ _
  exact ⟨hr, by omega⟩

theorem mem_generatePolygonTameFastGo {v : Vertex} {f : Face} {g g' : Graph} {maxAdd : Nat}
    {xs : List (List Nat × Nat)} {is : List Nat} {add : Nat}
    (hmem : (is, add) ∈ xs)
    (hadd : add ≤ maxAdd)
    (hdup : containsDuplicateEdge g f v is = false)
    (heq : g' = subdivFace g f (indexToVertexList f v is))
    (hnt : notameFast g' = false) :
    g' ∈ generatePolygonTameFastGo v f g maxAdd xs := by
  induction xs with
  | nil => exact absurd hmem List.not_mem_nil
  | cons x rest ih =>
    obtain ⟨is0, add0⟩ := x
    unfold generatePolygonTameFastGo
    rcases List.mem_cons.mp hmem with h1 | hrest
    · injection h1 with h1a h1b
      subst h1a; subst h1b
      have hblt : Nat.blt maxAdd add = false := by
        cases h : Nat.blt maxAdd add with
        | false => rfl
        | true => have := Nat.blt_eq.mp h; omega
      rw [hblt, hdup]
      dsimp only
      rw [← heq, hnt]
      simp
    · have hih := ih hrest
      dsimp only
      split
      · exact hih
      · split
        · exact hih
        · split
          · exact hih
          · exact List.mem_cons_of_mem _ hih

theorem next_tame_subset_v2b {p : Nat} {g c : Graph} (pl : inv g)
    (hc : c ∈ next_tame p g) : c ∈ next_tame_v2b p g := by
  have pl' : inv c := inv_inv_next_tame hc pl
  rw [next_tame, List.mem_filter] at hc
  obtain ⟨hc0, hcfin⟩ := hc
  unfold next_tame0 at hc0
  unfold next_tame_v2b
  dsimp only at hc0 ⊢
  cases hnf : (nonFinals g).isEmpty with
  | true => rw [hnf] at hc0; simp at hc0
  | false =>
    rw [hnf] at hc0
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_filter] at hc0 ⊢
    obtain ⟨i, hi, hcg⟩ := hc0
    have hnf_ne : nonFinals g ≠ [] := by
      intro e; rw [e] at hnf; simp at hnf
    set f := minimalFace (nonFinals g)
    set v := minimalVertex g f
    have hf_nf : f ∈ nonFinals g := minimal_in_set _ hnf_ne
    have hfg : f ∈ g.faces := (List.mem_filter.mp hf_nf).1
    have hfv : v ∈ f.vertices := minimal_in_set _ (mgp_vertices_nonempty (inv_mgp pl) hfg)
    have hi3 : 2 < i := by
      have hr := (mem_polysizes.mp hi).1
      rw [List.mem_range'] at hr; omega
    rw [genPolyTame_spec, List.mem_filter] at hcg
    obtain ⟨hgen, hnt⟩ := hcg
    simp only [generatePolygon, List.mem_map, List.mem_filter] at hgen
    obtain ⟨_, ⟨is, ⟨his, hndup⟩, rfl⟩, hsub⟩ := hgen
    have hnt_false : notame c = false := by
      cases h : notame c with
      | false => rfl
      | true => rw [h] at hnt; simp at hnt
    have hcv_le15 : c.countVertices ≤ 15 := by
      unfold notame tame10ub at hnt_false
      cases h15 : decide (c.countVertices ≤ 15) with
      | true => exact of_decide_eq_true h15
      | false => rw [h15] at hnt_false; simp at hnt_false
    have hcv_ge : g.countVertices + countAdjDups is ≤ c.countVertices := by
      rw [← hsub]
      exact countVertices_subdivFace_ge (inv_mgp pl) hfg hfv hi3 his
    have hg_le15 : g.countVertices ≤ 15 := by omega
    have hadd_le : countAdjDups is ≤ 15 - g.countVertices := by omega
    have hdup_false : containsDuplicateEdge g f v is = false := by
      cases h : containsDuplicateEdge g f v is with
      | false => rfl
      | true => rw [h] at hndup; simp at hndup
    have hntFast_false : notameFast c = false := by
      rw [notameFast_eq (minGraphProps4 (inv_mgp pl')), hnt_false]
    refine ⟨⟨i, polysizes_subset_v2b hi, ?_⟩, ?_⟩
    · unfold generatePolygonTameFast
      have hb15 : Nat.blt 15 g.countVertices = false := by
        cases h : Nat.blt 15 g.countVertices with
        | false => rfl
        | true => have := Nat.blt_eq.mp h; omega
      rw [hb15]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have his_fast : (is, countAdjDups is) ∈ enumFast i f.vertices.length := by
        rw [enumFast_eq]
        exact List.mem_map.mpr ⟨is, his, rfl⟩
      exact mem_generatePolygonTameFastGo his_fast hadd_le hdup_false hsub.symm hntFast_false
    · cases hcf : c.final with
      | false => simp
      | true =>
        simp only [hcf, Bool.not_true, Bool.false_or] at hcfin ⊢
        exact isTameFastV2b_of_is_tame (minGraphProps4 (inv_mgp pl')) hcfin

/-! ### 9. `runCert_sound`, `runCertChunk_sound`, `same_p_tame_of_cert`, & `completeness_tame` -/

theorem listGetOpt_mem {α : Type _} {xs : List α} {n : Nat} {a : α}
    (h : listGetOpt xs n = some a) : a ∈ xs := by
  induction xs generalizing n with
  | nil => simp [listGetOpt] at h
  | cons x xs ih =>
    cases n with
    | zero =>
      simp only [listGetOpt, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    | succ n =>
      exact List.mem_cons_of_mem _ (ih h)

theorem runCert_sound {p : Nat} {step : Nat → Graph → List Graph}
    {arch : List (fgraph Nat)}
    (harch : ∀ a ∈ arch, a ∈ Archive)
    (hsup : ∀ g c, inv g → c ∈ next_tame p g → c ∈ step p g)
    (cs : List CertStep) :
    ∀ gs, runCert step p arch cs gs = true →
      ∀ g ∈ gs, inv g → maxFinalLen p g →
        ∀ g', RTranCl (next_tame p) g g' → g'.final = true → tame g' →
          inIso g'.fgraph Archive := by
  induction cs with
  | nil =>
    intro gs hchk g hg
    cases gs with
    | nil => cases hg
    | cons _ _ => simp [runCert] at hchk
  | cons c cs ih =>
    intro gs hchk g hg pl hm g' hr hfin ht
    cases gs with
    | nil => cases c <;> simp [runCert] at hchk
    | cons x xs =>
      cases c with
      | prunedB1 =>
        simp only [runCert] at hchk
        cases hb : pruneB1 x with
        | false => simp [hb] at hchk
        | true =>
          simp only [hb, ↓reduceIte] at hchk
          rcases List.mem_cons.mp hg with rfl | hg
          · exact absurd ht (pruneB1_sound pl hb g' hr hfin)
          · exact ih xs hchk g hg pl hm g' hr hfin ht
      | prunedB2Greedy =>
        simp only [runCert] at hchk
        cases hb : b2FarkasCheck p x 1 (greedyB2Duals p x) with
        | false => simp [hb] at hchk
        | true =>
          simp only [hb, ↓reduceIte] at hchk
          rcases List.mem_cons.mp hg with rfl | hg
          · exact absurd ht (b2FarkasCheck_sound pl hm hb g' hr hfin)
          · exact ih xs hchk g hg pl hm g' hr hfin ht
      | prunedB2 D duals =>
        simp only [runCert] at hchk
        cases hb : b2FarkasCheck p x D duals with
        | false => simp [hb] at hchk
        | true =>
          simp only [hb, ↓reduceIte] at hchk
          rcases List.mem_cons.mp hg with rfl | hg
          · exact absurd ht (b2FarkasCheck_sound pl hm hb g' hr hfin)
          · exact ih xs hchk g hg pl hm g' hr hfin ht
      | final idx perm mir =>
        simp only [runCert] at hchk
        cases hxf : x.final with
        | false => simp [hxf] at hchk
        | true =>
          simp only [hxf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          cases hget : listGetOpt arch idx with
          | none => rw [hget] at hchk; simp at hchk
          | some a =>
            rw [hget] at hchk
            cases hiso : checkIsoWitness (x.faces.map Face.vertices) a perm mir with
            | false => simp [hiso] at hchk
            | true =>
              simp only [hiso, ↓reduceIte] at hchk
              rcases List.mem_cons.mp hg with rfl | hg
              · have heq : g' = g := by
                  cases hr with
                  | refl => rfl
                  | succs hstep _ =>
                    have hnf : (nonFinals g).isEmpty = true := hxf
                    simp [next_tame, next_tame0, hnf] at hstep
                subst heq
                exact ⟨a, harch a (listGetOpt_mem hget), checkIsoWitness_sound hiso⟩
              · exact ih xs hchk g hg pl hm g' hr hfin ht
      | split =>
        simp only [runCert] at hchk
        cases hxf : x.final with
        | true => simp [hxf] at hchk
        | false =>
          simp only [hxf, Bool.false_eq_true, ↓reduceIte] at hchk
          rcases List.mem_cons.mp hg with rfl | hg
          · cases hr with
            | refl => rw [hxf] at hfin; cases hfin
            | succs hstep hr' =>
              have plc := inv_inv_next_tame hstep pl
              have hmc := maxFinalLen_next_plane0 pl (next_tame_subset_next_plane0 pl hstep) hm
              exact ih (step p g ++ xs) hchk _
                (List.mem_append_left xs (hsup g _ pl hstep)) plc hmc g' hr' hfin ht
          · exact ih (step p x ++ xs) hchk g
              (List.mem_append_right (step p x) hg) pl hm g' hr hfin ht

theorem runCertChunk_sound {p : Nat} {step : Nat → Graph → List Graph}
    {arch : List (fgraph Nat)}
    (harch : ∀ a ∈ arch, a ∈ Archive)
    (hsup : ∀ g c, inv g → c ∈ next_tame p g → c ∈ step p g)
    {cs : List CertStep} {gs : List Graph}
    (hchk : runCertChunk step p arch cs gs = some []) :
    ∀ g ∈ gs, inv g → maxFinalLen p g →
      ∀ g', RTranCl (next_tame p) g g' → g'.final = true → tame g' →
        inIso g'.fgraph Archive :=
  runCert_sound harch hsup cs gs (runCert_of_runCertChunk step p arch cs gs hchk)

/-- Direct certificate soundness from `Seed p` using `next_tame_v2b`. -/
theorem same_p_tame_of_cert {p : Nat} {arch : List (fgraph Nat)} {cs : List CertStep}
    (harch : ∀ a ∈ arch, a ∈ Archive)
    (hchk : runCertChunk next_tame_v2b p arch cs [Seed p] = some []) :
    ∀ g, TameEnumP p g → tame g → inIso g.fgraph Archive := by
  intro g ⟨hr, hfin⟩ ht
  exact runCertChunk_sound harch (fun _ _ pl h => next_tame_subset_v2b pl h)
    hchk (Seed p) List.mem_cons_self inv_Seed (maxFinalLen_Seed p) g hr hfin ht

/-- Frontier-root certificate soundness: for any root `r` reachable from `Seed p`
(e.g. `TriFrontier[i]`), a `runCertChunk` certificate for `[r]` certifies all final
tame descendants of `r`. -/
theorem same_p_tame_of_cert_root {p : Nat} {arch : List (fgraph Nat)} {r : Graph}
    {cs : List CertStep}
    (harch : ∀ a ∈ arch, a ∈ Archive)
    (hr_seed : RTranCl (next_tame p) (Seed p) r)
    (hchk : runCertChunk next_tame_v2b p arch cs [r] = some []) :
    ∀ g, RTranCl (next_tame p) r g → g.final = true → tame g → inIso g.fgraph Archive := by
  intro g hr hfin ht
  have plr : inv r := rtrancl_inv_next_tame inv_Seed hr_seed
  have hmr : maxFinalLen p r := rtrancl_maxFinalLen_next_tame inv_Seed hr_seed (maxFinalLen_Seed p)
  exact runCertChunk_sound harch (fun _ _ pl h => next_tame_subset_v2b pl h)
    hchk r List.mem_cons_self plr hmr g hr hfin ht

/-- Drop-in completeness assembly taking tame-guarded per-seed certificates `same0..same3`.
Existing unconditional `same_p : ∀ g, TameEnumP p g → inIso g.fgraph Archive` plug in via
`fun g h _ => same_p g h`. -/
theorem completeness_tame
    (same0 : ∀ g : Graph, TameEnumP 0 g → tame g → inIso g.fgraph Archive)
    (same1 : ∀ g : Graph, TameEnumP 1 g → tame g → inIso g.fgraph Archive)
    (same2 : ∀ g : Graph, TameEnumP 2 g → tame g → inIso g.fgraph Archive)
    (same3 : ∀ g : Graph, TameEnumP 3 g → tame g → inIso g.fgraph Archive)
    {g : Graph} (hpg : PlaneGraphs g) (ht : tame g) :
    inIso g.fgraph Archive := by
  obtain ⟨p, hr, hfin⟩ := hpg
  have hinv : ∀ g', RTranCl (next_plane p) (Seed p) g' → inv g' :=
    fun g' hg' =>
      RTranCl_induct hg' inv_Seed (fun a b hab ha => inv_inv_next_plane a b hab ha)
  have hr0 : RTranCl (next_plane0 p) (Seed p) g :=
    RTranCl_subset2 hr
      (fun g' hg' x hx => mgp_next_plane0_if_next_plane (inv_mgp (hinv g' hg')) hx)
  have hp : p ≤ 3 := tame5 hr0 hfin ht
  have htep : TameEnumP p g := ⟨TameEnum_comp hr hfin ht, hfin⟩
  have hc : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact same0 g htep ht
  · exact same1 g htep ht
  · exact same2 g htep ht
  · exact same3 g htep ht

end Kepler.Graphs.KernCert
