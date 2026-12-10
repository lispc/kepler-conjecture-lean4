/-
End-to-end zero-sorry, pure standard-three soundness for the Iso-DAG certificate checker
(`Kepler.Graphs.IsoDagChecker`).

Combines:
- Part 1 (`IsoDagPartialIso`): `PartialIso` equivalence, `checkPartialIsoWitness_sound`,
  `tame`/`final`/`maxFinalLen`/`inIso Archive` invariance.
- Part 2a (`IsoDagSubdivSpec`): Property (P1) — `PartialIso_rtrancl_next_plane0`
  (single-step and multi-step `next_plane0` simulation for BOTH `mirror = false` and `mirror = true`).
- Part 2b (`IsoDagPeel` + `IsoDagPeelNested`): Property (P2) — `peel_any_edge_complete`
  (unrestricted single-`(f, v)` peeling completeness purely inside `Kepler/Graphs/`).
- Part 3 (this file):
  - `b2FarkasCheck_sound_plane0`, `pruneB1_sound_plane0`
  - `next_tame_v2b_subset_next_plane0`, `next_tame_v2b_complete_plane0`
  - `Safe`, `Safe_of_PartialIso`, `Safe_of_children_v2b`
  - `CertMap.All`, `StackOk`, `checkIsoDagChunk_sound`, `checkIsoDag_sound`
  - `same_p_tame_of_isodag`, `same_p_tame_of_isodag_root`, and `completeness_isodag`
    (drop-in for `Kepler.Graphs.tame_classification` with ZERO statement change).

Zero `sorry`, zero `admit`, zero `Lean.ofReduceBool` / `native_decide`.
-/
import Kepler.Graphs.IsoDagPeelNested

namespace Kepler.Graphs.IsoDag
open Kepler.Graphs
open Kepler.Graphs.KernCert
open Classical

/-! ### 1. `next_plane0` Versions of B1 and B2 Farkas Pruning Soundness -/

theorem b2FarkasCheck_sound_plane0 {p : Nat} {g : Graph} {D : Nat} {duals : List (Nat × Nat)}
    (pl : inv g) (hm : maxFinalLen p g)
    (hchk : b2FarkasCheck p g D duals = true) :
    ∀ g', RTranCl (next_plane0 p) g g' → g'.final = true → ¬ tame g' := by
  intro g' hr hfin ht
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

theorem pruneB1_sound_plane0 {p : Nat} {g : Graph} (pl : inv g) (hchk : pruneB1 g = true) :
    ∀ g', RTranCl (next_plane0 p) g g' → g'.final = true → ¬ tame g' := by
  intro g' hr hfin ht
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

/-! ### 2. `next_tame_v2b` Soundness and Completeness over `next_plane0` -/

theorem generatePolygonTameFastGo_subset {v : Vertex} {f : Face} {g c : Graph} {maxAdd : Nat}
    {xs : List (List Nat × Nat)}
    (hc : c ∈ generatePolygonTameFastGo v f g maxAdd xs) :
    ∃ is add, (is, add) ∈ xs ∧ containsDuplicateEdge g f v is = false ∧
      c = subdivFace g f (indexToVertexList f v is) := by
  induction xs with
  | nil => simp [generatePolygonTameFastGo] at hc
  | cons x rest ih =>
    obtain ⟨is0, add0⟩ := x
    unfold generatePolygonTameFastGo at hc
    dsimp only at hc
    split at hc
    · obtain ⟨is, add, hm, hd, heq⟩ := ih hc
      exact ⟨is, add, List.mem_cons_of_mem _ hm, hd, heq⟩
    · split at hc
      · obtain ⟨is, add, hm, hd, heq⟩ := ih hc
        exact ⟨is, add, List.mem_cons_of_mem _ hm, hd, heq⟩
      · rename_i hdup_neg
        have hdup_f : containsDuplicateEdge g f v is0 = false := by
          cases h : containsDuplicateEdge g f v is0 with
          | false => rfl
          | true => exact absurd h hdup_neg
        split at hc
        · obtain ⟨is, add, hm, hd, heq⟩ := ih hc
          exact ⟨is, add, List.mem_cons_of_mem _ hm, hd, heq⟩
        · rcases List.mem_cons.mp hc with rfl | hc'
          · exact ⟨is0, add0, List.mem_cons_self, hdup_f, rfl⟩
          · obtain ⟨is, add, hm, hd, heq⟩ := ih hc'
            exact ⟨is, add, List.mem_cons_of_mem _ hm, hd, heq⟩

/-- Every child emitted by `next_tame_v2b p g` is a valid `next_plane0 p` successor of `g`. -/
theorem next_tame_v2b_subset_next_plane0 {p : Nat} {g c : Graph} (pl : inv g)
    (hc : c ∈ next_tame_v2b p g) : c ∈ next_plane0 p g := by
  unfold next_tame_v2b at hc
  dsimp only at hc
  cases hnf : (nonFinals g).isEmpty with
  | true => rw [hnf] at hc; simp at hc
  | false =>
    rw [hnf] at hc
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filter, List.mem_flatMap] at hc
    obtain ⟨⟨i, hi, hcg⟩, _⟩ := hc
    have hnf_ne : nonFinals g ≠ [] := fun e => by rw [e] at hnf; simp at hnf
    set f := minimalFace (nonFinals g)
    set v := minimalVertex g f
    have hf_nf : f ∈ nonFinals g := minimal_in_set _ hnf_ne
    have hfg : f ∈ g.faces := (List.mem_filter.mp hf_nf).1
    have hfv : v ∈ f.vertices := minimal_in_set _ (mgp_vertices_nonempty (inv_mgp pl) hfg)
    unfold polysizesFastV2b at hi
    rw [List.mem_filter] at hi
    have hi_rng := List.mem_range'.mp hi.1
    have hi3 : 3 ≤ i := by omega
    have hi_ub : i < 4 + p := by unfold maxGon at hi_rng; omega
    unfold generatePolygonTameFast at hcg
    split at hcg
    · simp at hcg
    · obtain ⟨is, add, hmem_ef, hdup_f, rfl⟩ := generatePolygonTameFastGo_subset hcg
      rw [enumFast_eq, List.mem_map] at hmem_ef
      obtain ⟨is', his', heqp⟩ := hmem_ef
      obtain ⟨rfl, _⟩ := Prod.mk.inj heqp
      have hgen : subdivFace g f (indexToVertexList f v is') ∈ generatePolygon i v f g := by
        unfold generatePolygon
        simp only [List.mem_map, List.mem_filter]
        exact ⟨indexToVertexList f v is', ⟨is', ⟨his', by simp [hdup_f]⟩, rfl⟩, rfl⟩
      exact in_next_plane0I hgen hf_nf hfv hi3 hi_ub

/-- **Completeness of `next_tame_v2b` modulo `PartialIso` over `next_plane0`**.
If `H` is a reachable non-final graph that completes to a final tame graph `G` via `next_plane0 p`,
then `next_tame_v2b p H` contains a child `C` that completes to a final graph `G'` partially
isomorphic to `G`. -/
theorem next_tame_v2b_complete_plane0 {p : Nat} {H G : Graph}
    (pl : inv H) (hnotfin : H.final = false)
    (hr : RTranCl (next_plane0 p) H G) (hfin : G.final = true) (ht : tame G) :
    ∃ C ∈ next_tame_v2b p H, ∃ G',
      RTranCl (next_plane0 p) C G' ∧ G'.final = true ∧ PartialIso G' G := by
  have hnf_empty : (nonFinals H).isEmpty = false := by
    unfold Graph.final at hnotfin; exact hnotfin
  have hnf_ne : nonFinals H ≠ [] := fun e => by rw [e] at hnf_empty; simp at hnf_empty
  set f := minimalFace (nonFinals H)
  set v := minimalVertex H f
  have hf_nf : f ∈ nonFinals H := minimal_in_set _ hnf_ne
  have hfg : f ∈ H.faces := (List.mem_filter.mp hf_nf).1
  have hv_f : v ∈ f.vertices := minimal_in_set _ (mgp_vertices_nonempty (inv_mgp pl) hfg)
  -- Apply Property (P2) `peel_any_edge_complete` to `(f, v)`!
  obtain ⟨i, hi3, hi_ub, C, hC_gen, G', hr', hfin', hiso⟩ :=
    peel_any_edge_complete pl hr hfin f hf_nf v hv_f
  have hstepC : C ∈ next_plane0 p H := in_next_plane0I hC_gen hf_nf hv_f hi3 hi_ub
  have plC : inv C := inv_inv_next_plane0 H C hstepC pl
  have plG : inv G := rtrancl_inv pl hr
  have plG' : inv G' := rtrancl_inv plC hr'
  have ht' : tame G' := PartialIso_tame (PartialIso_symm hiso) plG plG' ht
  -- 1. `i ∈ polysizesFastV2b p H` via `genPoly_incr_facesquander_lb` + monotonicity + admissibility!
  have hi_poly : i ∈ polysizesFastV2b p H := by
    unfold polysizesFastV2b
    rw [faceSquanderFast_graph, List.mem_filter, Nat.blt_eq]
    refine ⟨List.mem_range'.mpr ⟨i - 3, by unfold maxGon; omega, by omega⟩, ?_⟩
    have hlb1 : faceSquanderLowerBound H + squanderFace i ≤ faceSquanderLowerBound C :=
      genPoly_incr_facesquander_lb hC_gen pl hf_nf hv_f hi3
    have hlb2 : faceSquanderLowerBound C ≤ faceSquanderLowerBound G' :=
      rtrancl_faceSquander_mono plC hr'
    obtain ⟨w, ⟨adm1, _, _⟩, hwsum⟩ := ht'.2.2.2.2.2
    have hlb3 : faceSquanderLowerBound G' ≤ (G'.faces.map w).sum :=
      faceSquander_le_total_weight hfin' adm1
    omega
  -- 2. Unpack `C = subdivFace H f (indexToVertexList f v is)` and verify `generatePolygonTameFast`!
  unfold generatePolygon at hC_gen
  simp only [List.mem_map, List.mem_filter] at hC_gen
  obtain ⟨_, ⟨is, ⟨his, hndup_b⟩, rfl⟩, hC_eq⟩ := hC_gen
  have hdup_f : containsDuplicateEdge H f v is = false := by
    cases h : containsDuplicateEdge H f v is with
    | false => rfl
    | true => rw [h] at hndup_b; simp at hndup_b
  have h10G' : 13 ≤ G'.countVertices ∧ G'.countVertices ≤ 15 := of_decide_eq_true ht'.2.1
  have hcv_C_le15 : C.countVertices ≤ 15 :=
    le_trans (rtrancl_countVertices_mono plC hr') h10G'.2
  have hcv_ge : H.countVertices + countAdjDups is ≤ C.countVertices := by
    rw [← hC_eq]
    exact countVertices_subdivFace_ge (inv_mgp pl) hfg hv_f (by omega) his
  have hcv_H_le15 : H.countVertices ≤ 15 := by omega
  have hadd_le : countAdjDups is ≤ 15 - H.countVertices := by omega
  -- 3. Prove `notameFast C = false` (from `C.countVertices ≤ 15` and `tame11b` monotonicity from `G'`)!
  have hnt_C : notame C = false := by
    unfold notame tame10ub
    have h15b : decide (C.countVertices ≤ 15) = true := decide_eq_true hcv_C_le15
    have h11b : tame11b C = true := by
      unfold tame11b
      rw [List.all_eq_true]
      intro x hx
      have hx' : x ∈ G'.vertices := rtrancl_vertices_subset plC hr' x hx
      have hdeg_le := rtrancl_degree_mono plC hr' hx
      have hexc_le := rtrancl_except_mono plC hr' hx
      have h11b' := tame11b_at ht' hx'
      apply decide_eq_true
      split at h11b'
      · rename_i he0'
        have he0 : except C x = 0 := by omega
        rw [if_pos he0]; omega
      · split <;> omega
    simp [h15b, h11b]
  have hntFast_C : notameFast C = false := by
    rw [notameFast_eq (minGraphProps4 (inv_mgp plC)), hnt_C]
  have hC_fast : C ∈ generatePolygonTameFast i v f H := by
    unfold generatePolygonTameFast
    have hb15 : Nat.blt 15 H.countVertices = false := by
      cases h : Nat.blt 15 H.countVertices with
      | false => rfl
      | true => have := Nat.blt_eq.mp h; omega
    rw [hb15]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have his_fast : (is, countAdjDups is) ∈ enumFast i f.vertices.length := by
      rw [enumFast_eq]; exact List.mem_map.mpr ⟨is, his, rfl⟩
    exact mem_generatePolygonTameFastGo his_fast hadd_le hdup_f hC_eq.symm hntFast_C
  -- 4. Prove `!C.final || isTameFastV2b C = true` (if `C.final = true`, then `C = G'`, so `tame C`)!
  have hC_fin_ok : (!C.final || isTameFastV2b C) = true := by
    cases hcf : C.final with
    | false => simp
    | true =>
      have hCG' : G' = C := by
        cases hr' with
        | refl => rfl
        | succs hst _ =>
          unfold next_plane0 at hst
          have hnfC : (nonFinals C).isEmpty = true := hcf
          have hnf_nil : nonFinals C = [] := List.isEmpty_iff.mp hnfC
          simp [hnf_nil] at hst
      subst hCG'
      simp only [Bool.not_true, Bool.false_or]
      unfold isTameFastV2b
      simp only [Bool.and_eq_true, Nat.ble_eq]
      exact ⟨⟨h10G'.1, h10G'.2⟩,
        tame11a12oFastAux_of (minGraphProps4 (inv_mgp plC)) ht'.2.2.1 ht'.2.2.2.2.1⟩
  refine ⟨C, ?_, G', hr', hfin', hiso⟩
  unfold next_tame_v2b
  dsimp only
  rw [hnf_empty]
  simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filter, List.mem_flatMap]
  exact ⟨⟨i, hi_poly, hC_fast⟩, hC_fin_ok⟩

/-! ### 3. Semantic Safety Invariant (`ValidNode`, `Safe`, `CachedSafe`) -/

/-- Reachability-preserved structural preconditions of a node in the Iso-DAG. -/
def ValidNode (p : Nat) (g : Graph) : Prop :=
  inv g ∧ maxFinalLen p g

/-- A graph `g` is `Safe p` if every final tame graph reachable from `g` via `next_plane0 p`
is isomorphic to an entry in `Archive`. -/
def Safe (p : Nat) (g : Graph) : Prop :=
  ∀ G, RTranCl (next_plane0 p) g G → G.final = true → tame G → inIso G.fgraph Archive

/-- Cached table entries carry both `ValidNode` and `Safe`. -/
def CachedSafe (p : Nat) (g : Graph) : Prop :=
  ValidNode p g ∧ Safe p g

theorem ValidNode_Seed (p : Nat) : ValidNode p (Seed p) :=
  ⟨inv_Seed, maxFinalLen_Seed p⟩

theorem ValidNode_next_plane0 {p : Nat} {g c : Graph} (hv : ValidNode p g)
    (hstep : c ∈ next_plane0 p g) : ValidNode p c :=
  ⟨inv_inv_next_plane0 g c hstep hv.1, maxFinalLen_next_plane0 hv.1 hstep hv.2⟩

theorem ValidNode_next_tame_v2b {p : Nat} {g c : Graph} (hv : ValidNode p g)
    (hc : c ∈ next_tame_v2b p g) : ValidNode p c :=
  ValidNode_next_plane0 hv (next_tame_v2b_subset_next_plane0 hv.1 hc)

/-- **`PartialIso` Safety Transfer**: if `g₁` and `g₂` are partially isomorphic (oriented OR
mirrored!) and both satisfy `inv`, then `Safe p g₂ → Safe p g₁`. -/
theorem Safe_of_PartialIso {p : Nat} {g₁ g₂ : Graph}
    (pl₁ : inv g₁) (pl₂ : inv g₂)
    (hiso : PartialIso g₁ g₂) (hsafe₂ : Safe p g₂) : Safe p g₁ := by
  intro G₁ hr₁ hfin₁ ht₁
  obtain ⟨G₂, hr₂, hisoG⟩ := PartialIso_rtrancl_next_plane0 pl₁ pl₂ hiso hr₁
  have hfin₂ : G₂.final = true := (PartialIso_final hisoG).symm.trans hfin₁
  have ht₂ : tame G₂ := PartialIso_tame hisoG (rtrancl_inv pl₁ hr₁) (rtrancl_inv pl₂ hr₂) ht₁
  exact PartialIso_inIso_Archive (PartialIso_symm hisoG) (hsafe₂ G₂ hr₂ hfin₂ ht₂)

/-- **`next_tame_v2b` Child-to-Parent Safety Step**: if every child `c ∈ next_tame_v2b p H` is
`Safe p`, then `H` itself is `Safe p`. -/
theorem Safe_of_children_v2b {p : Nat} {H : Graph}
    (pl : inv H) (hnotfin : H.final = false)
    (hch : ∀ c ∈ next_tame_v2b p H, Safe p c) : Safe p H := by
  intro G hr hfin ht
  obtain ⟨C, hC_mem, G', hr', hfin', hiso⟩ := next_tame_v2b_complete_plane0 pl hnotfin hr hfin ht
  have plC : inv C := inv_inv_next_plane0 H C (next_tame_v2b_subset_next_plane0 pl hC_mem) pl
  have plG : inv G := rtrancl_inv pl hr
  have plG' : inv G' := rtrancl_inv plC hr'
  have ht' : tame G' := PartialIso_tame (PartialIso_symm hiso) plG plG' ht
  exact PartialIso_inIso_Archive hiso (hch C hC_mem G' hr' hfin' ht')

/-! ### 4. `CertMap` Soundness Invariant -/

/-- Every graph stored anywhere in `CertMap` satisfies `P`. -/
def CertMap.All (P : Graph → Prop) : CertMap → Prop
  | .empty => True
  | .node v l r => (∀ g, v = some g → P g) ∧ l.All P ∧ r.All P

theorem CertMap.All_empty (P : Graph → Prop) : CertMap.empty.All P := trivial

theorem CertMap.getAux_all {P : Graph → Prop} :
    ∀ (fuel : Nat) (m : CertMap) (k : Nat) (g : Graph),
      m.All P → m.getAux fuel k = some g → P g
  | 0, _, _, _, _, h => by simp [CertMap.getAux] at h
  | _ + 1, .empty, _, _, _, h => by simp [CertMap.getAux] at h
  | fuel + 1, .node v l r, k, g, ⟨hv, hl, hr⟩, h => by
    unfold CertMap.getAux at h
    split at h
    · exact hv g h
    · split at h
      · exact CertMap.getAux_all fuel l ((k - 1) / 2) g hl h
      · exact CertMap.getAux_all fuel r ((k - 1) / 2) g hr h

theorem CertMap.get_all {P : Graph → Prop} {m : CertMap} {k : Nat} {g : Graph}
    (hm : m.All P) (h : m.get k = some g) : P g :=
  CertMap.getAux_all certMapFuel m k g hm h

theorem CertMap.setAux_all {P : Graph → Prop} :
    ∀ (fuel : Nat) (m : CertMap) (k : Nat) (g : Graph),
      m.All P → P g → (m.setAux fuel k g).All P
  | 0, m, _, _, hm, _ => hm
  | fuel + 1, .empty, k, g, _, hg => by
    unfold CertMap.setAux
    split
    · exact ⟨fun _ heq => Option.some.inj heq ▸ hg, trivial, trivial⟩
    · split
      · exact ⟨(fun _ h => nomatch h), CertMap.setAux_all fuel .empty _ g trivial hg, trivial⟩
      · exact ⟨(fun _ h => nomatch h), trivial, CertMap.setAux_all fuel .empty _ g trivial hg⟩
  | fuel + 1, .node v l r, k, g, ⟨hv, hl, hr⟩, hg => by
    unfold CertMap.setAux
    split
    · exact ⟨fun _ heq => Option.some.inj heq ▸ hg, hl, hr⟩
    · split
      · exact ⟨hv, CertMap.setAux_all fuel l _ g hl hg, hr⟩
      · exact ⟨hv, hl, CertMap.setAux_all fuel r _ g hr hg⟩

theorem CertMap.set_all {P : Graph → Prop} {m : CertMap} {k : Nat} {g : Graph}
    (hm : m.All P) (hg : P g) : (m.set k g).All P :=
  CertMap.setAux_all certMapFuel m k g hm hg

theorem CertMap.ofList_all {P : Graph → Prop} :
    ∀ (entries : List (Nat × Graph)),
      (∀ e ∈ entries, P e.2) → (CertMap.ofList entries).All P
  | [], _ => trivial
  | (k, g) :: rest, hall =>
    CertMap.set_all
      (CertMap.ofList_all rest (fun e he => hall e (List.mem_cons_of_mem _ he)))
      (hall (k, g) List.mem_cons_self)

/-! ### 5. Stack-Machine Soundness (`checkIsoDagChunk_sound`, `checkIsoDag_sound`) -/

/-- Continuation-passing stack invariant for `checkIsoDagChunk`:
- `[]` asserts the final postcondition `Q` (e.g. `True`, or `tbl'.All (CachedSafe p)` for
  cross-module table export!).
- `.todo g :: rest` transforms `ValidNode p g` into `Safe p g ∧ StackOk p Q rest`.
- `.commit _ g :: rest` consumes `CachedSafe p g` (supplied by `.splitCache` once all children of
  `g` are certified) and yields `StackOk p Q rest`. -/
def StackOk (p : Nat) (Q : Prop) : List DagFrame → Prop
  | [] => Q
  | .todo g :: rest => ValidNode p g → Safe p g ∧ StackOk p Q rest
  | .commit _ g :: rest => CachedSafe p g → StackOk p Q rest

theorem StackOk_map_todo_append {p : Nat} {Q : Prop} {gs : List Graph} {rest : List DagFrame}
    (hvalid : ∀ c ∈ gs, ValidNode p c)
    (hok : StackOk p Q (gs.map DagFrame.todo ++ rest)) :
    (∀ c ∈ gs, Safe p c) ∧ StackOk p Q rest := by
  induction gs with
  | nil => exact ⟨(fun _ h => nomatch h), hok⟩
  | cons c cs ih =>
    simp only [List.map_cons, List.cons_append, StackOk] at hok
    obtain ⟨hc_safe, hrest_ok⟩ := hok (hvalid c List.mem_cons_self)
    obtain ⟨hcs_safe, htail_ok⟩ := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) hrest_ok
    exact ⟨fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hc_safe
      · exact hcs_safe x hx', htail_ok⟩

/-- **Core Chunked Iso-DAG Soundness Theorem**.
Supports arbitrary chunking across modules (`checkIsoDagChunk_append` / `checkIsoDagChunk_chain`),
arbitrary `.splitCache` / `.commit` / `.isoMerge` (oriented and mirrored), AND exporting
`tbl'.All (CachedSafe p)` via `Q := tbl'.All (CachedSafe p)` for downstream chunks/modules! -/
theorem checkIsoDagChunk_sound {p : Nat} {arch : List (fgraph Nat)}
    (harch : ∀ a ∈ arch, a ∈ Archive)
    (cs : List IsoDagStep) :
    ∀ (st st' : List DagFrame) (tbl tbl' : CertMap) (Q : Prop),
      checkIsoDagChunk next_tame_v2b p arch cs (st, tbl) = some (st', tbl') →
      tbl.All (CachedSafe p) →
      (tbl'.All (CachedSafe p) → StackOk p Q st') →
      StackOk p Q st := by
  induction cs with
  | nil =>
    intro st st' tbl tbl' Q hchk htbl hcont
    simp only [checkIsoDagChunk, Option.some.injEq, Prod.mk.injEq] at hchk
    obtain ⟨rfl, rfl⟩ := hchk
    exact hcont htbl
  | cons c cs ih =>
    intro st st' tbl tbl' Q hchk htbl hcont
    cases st with
    | nil => cases c <;> simp [checkIsoDagChunk] at hchk
    | cons fr rest =>
      cases fr with
      | todo g =>
        cases c with
        | prunedB1 =>
          simp only [checkIsoDagChunk] at hchk
          cases hb : pruneB1 g with
          | false => simp [hb] at hchk
          | true =>
            simp only [hb, ↓reduceIte] at hchk
            intro hvg
            exact ⟨fun G hr hfin ht => absurd ht (pruneB1_sound_plane0 hvg.1 hb G hr hfin),
              ih rest st' tbl tbl' Q hchk htbl hcont⟩
        | prunedB2Greedy =>
          simp only [checkIsoDagChunk] at hchk
          cases hb : b2FarkasCheck p g 1 (greedyB2Duals p g) with
          | false => simp [hb] at hchk
          | true =>
            simp only [hb, ↓reduceIte] at hchk
            intro hvg
            exact ⟨fun G hr hfin ht => absurd ht (b2FarkasCheck_sound_plane0 hvg.1 hvg.2 hb G hr hfin),
              ih rest st' tbl tbl' Q hchk htbl hcont⟩
        | prunedB2 D duals =>
          simp only [checkIsoDagChunk] at hchk
          cases hb : b2FarkasCheck p g D duals with
          | false => simp [hb] at hchk
          | true =>
            simp only [hb, ↓reduceIte] at hchk
            intro hvg
            exact ⟨fun G hr hfin ht => absurd ht (b2FarkasCheck_sound_plane0 hvg.1 hvg.2 hb G hr hfin),
              ih rest st' tbl tbl' Q hchk htbl hcont⟩
        | final idx perm mir =>
          simp only [checkIsoDagChunk] at hchk
          cases hgf : g.final with
          | false => simp [hgf] at hchk
          | true =>
            simp only [hgf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
            cases hget : listGetOpt arch idx with
            | none => rw [hget] at hchk; simp at hchk
            | some a =>
              rw [hget] at hchk
              cases hiso : checkIsoWitness (g.faces.map Face.vertices) a perm mir with
              | false => simp [hiso] at hchk
              | true =>
                simp only [hiso, ↓reduceIte] at hchk
                intro hvg
                refine ⟨fun G hr _ _ => ?_, ih rest st' tbl tbl' Q hchk htbl hcont⟩
                have hGg : G = g := by
                  cases hr with
                  | refl => rfl
                  | succs hst _ =>
                    unfold next_plane0 at hst
                    have hnf_nil : nonFinals g = [] := List.isEmpty_iff.mp hgf
                    simp [hnf_nil] at hst
                subst hGg
                exact ⟨a, harch a (listGetOpt_mem hget), checkIsoWitness_sound hiso⟩
        | isoMerge targetSlot perm faceMap mir =>
          simp only [checkIsoDagChunk] at hchk
          cases hget : tbl.get targetSlot with
          | none => rw [hget] at hchk; simp at hchk
          | some target =>
            rw [hget] at hchk
            cases hiso : checkPartialIsoWitness g target perm faceMap mir with
            | false => simp [hiso] at hchk
            | true =>
              simp only [hiso, ↓reduceIte] at hchk
              have htarget : CachedSafe p target := CertMap.get_all htbl hget
              have hpiso : PartialIso g target := checkPartialIsoWitness_sound hiso
              intro hvg
              exact ⟨Safe_of_PartialIso hvg.1 htarget.1.1 hpiso htarget.2,
                ih rest st' tbl tbl' Q hchk htbl hcont⟩
        | split =>
          simp only [checkIsoDagChunk] at hchk
          cases hgf : g.final with
          | true => simp [hgf] at hchk
          | false =>
            simp only [hgf, Bool.false_eq_true, ↓reduceIte] at hchk
            intro hvg
            have hok := ih ((next_tame_v2b p g).map DagFrame.todo ++ rest) st' tbl tbl' Q hchk htbl hcont
            obtain ⟨hch_safe, hrest_ok⟩ :=
              StackOk_map_todo_append (fun c hc => ValidNode_next_tame_v2b hvg hc) hok
            exact ⟨Safe_of_children_v2b hvg.1 hgf hch_safe, hrest_ok⟩
        | splitCache slot =>
          simp only [checkIsoDagChunk] at hchk
          cases hgf : g.final with
          | true => simp [hgf] at hchk
          | false =>
            simp only [hgf, Bool.false_eq_true, ↓reduceIte] at hchk
            intro hvg
            have hok := ih ((next_tame_v2b p g).map DagFrame.todo ++ (DagFrame.commit slot g :: rest))
              st' tbl tbl' Q hchk htbl hcont
            obtain ⟨hch_safe, hcommit_ok⟩ :=
              StackOk_map_todo_append (fun c hc => ValidNode_next_tame_v2b hvg hc) hok
            have hg_safe : Safe p g := Safe_of_children_v2b hvg.1 hgf hch_safe
            exact ⟨hg_safe, hcommit_ok ⟨hvg, hg_safe⟩⟩
        | commit => simp [checkIsoDagChunk] at hchk
      | commit slot g =>
        cases c with
        | commit =>
          simp only [checkIsoDagChunk] at hchk
          intro hcached
          exact ih rest st' (tbl.set slot g) tbl' Q hchk (CertMap.set_all htbl hcached) hcont
        | prunedB1 => simp [checkIsoDagChunk] at hchk
        | prunedB2Greedy => simp [checkIsoDagChunk] at hchk
        | prunedB2 _ _ => simp [checkIsoDagChunk] at hchk
        | final _ _ _ => simp [checkIsoDagChunk] at hchk
        | isoMerge _ _ _ _ => simp [checkIsoDagChunk] at hchk
        | split => simp [checkIsoDagChunk] at hchk
        | splitCache _ => simp [checkIsoDagChunk] at hchk

/-- Single-shot Iso-DAG soundness (with optional pre-seeded `tbl`, returning `Safe p g` AND
`tbl'.All (CachedSafe p)` when `checkIsoDagChunk` returns `some ([], tbl')`). -/
theorem checkIsoDagChunk_root_sound {p : Nat} {arch : List (fgraph Nat)} {g : Graph}
    {tbl tbl' : CertMap} {cs : List IsoDagStep}
    (harch : ∀ a ∈ arch, a ∈ Archive)
    (htbl : tbl.All (CachedSafe p))
    (hvg : ValidNode p g)
    (hchk : checkIsoDagChunk next_tame_v2b p arch cs ([DagFrame.todo g], tbl) = some ([], tbl')) :
    Safe p g ∧ tbl'.All (CachedSafe p) :=
  checkIsoDagChunk_sound harch cs [DagFrame.todo g] [] tbl tbl' (tbl'.All (CachedSafe p))
    hchk htbl (fun h => h) hvg

/-- Soundness of the Boolean top-level `checkIsoDag`. -/
theorem checkIsoDag_sound {p : Nat} {arch : List (fgraph Nat)} {g : Graph}
    {tbl : CertMap} {cs : List IsoDagStep}
    (harch : ∀ a ∈ arch, a ∈ Archive)
    (htbl : tbl.All (CachedSafe p))
    (hvg : ValidNode p g)
    (hchk : checkIsoDag next_tame_v2b p arch tbl g cs = true) :
    Safe p g := by
  unfold checkIsoDag at hchk
  cases hres : checkIsoDagChunk next_tame_v2b p arch cs ([DagFrame.todo g], tbl) with
  | none => rw [hres] at hchk; simp at hchk
  | some pair =>
    obtain ⟨st', tbl'⟩ := pair
    cases st' with
    | nil => exact (checkIsoDagChunk_root_sound harch htbl hvg hres).1
    | cons _ _ => rw [hres] at hchk; simp at hchk

/-! ### 6. Drop-In `TameEnumP` & `tame_classification` Assembly -/

/-- Direct `TameEnumP p` soundness from an Iso-DAG certificate rooted at `Seed p`.
Matches the exact signature required by `KernCert.completeness_tame` (so Iso-DAG seeds and
Pure-Tree seeds compose freely!). -/
theorem same_p_tame_of_isodag {p : Nat} {arch : List (fgraph Nat)} {cs : List IsoDagStep}
    (harch : ∀ a ∈ arch, a ∈ Archive)
    (hchk : checkIsoDag next_tame_v2b p arch .empty (Seed p) cs = true) :
    ∀ g, TameEnumP p g → tame g → inIso g.fgraph Archive := by
  have hsafe := checkIsoDag_sound harch (CertMap.All_empty _) (ValidNode_Seed p) hchk
  intro g ⟨hr_tame, hfin⟩ ht
  exact hsafe g (rtrancl_next_tame_to_plane0 inv_Seed hr_tame) hfin ht

/-- Frontier-root Iso-DAG soundness: for any root `r` reachable from `Seed p` via `next_plane0 p`
(or `next_tame p`), an Iso-DAG certificate for `r` certifies all final tame descendants of `r`. -/
theorem same_p_tame_of_isodag_root {p : Nat} {arch : List (fgraph Nat)} {r : Graph}
    {tbl : CertMap} {cs : List IsoDagStep}
    (harch : ∀ a ∈ arch, a ∈ Archive)
    (htbl : tbl.All (CachedSafe p))
    (hr_seed : RTranCl (next_plane0 p) (Seed p) r)
    (hchk : checkIsoDag next_tame_v2b p arch tbl r cs = true) :
    Safe p r :=
  checkIsoDag_sound harch htbl
    ⟨rtrancl_inv inv_Seed hr_seed, rtrancl_maxFinalLen inv_Seed hr_seed (maxFinalLen_Seed p)⟩
    hchk

/-- **Drop-in `tame_classification` Completeness Assembly via Iso-DAG** (ZERO change to
`Kepler.Graphs.tame_classification`'s statement!). Takes per-seed `Safe p (Seed p)` certificates
for `p = 0, 1, 2, 3` (Tri, Quad, Hex, Pent). -/
theorem completeness_isodag
    (safe0 : Safe 0 (Seed 0))
    (safe1 : Safe 1 (Seed 1))
    (safe2 : Safe 2 (Seed 2))
    (safe3 : Safe 3 (Seed 3))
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
  have hc : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact safe0 g hr0 hfin ht
  · exact safe1 g hr0 hfin ht
  · exact safe2 g hr0 hfin ht
  · exact safe3 g hr0 hfin ht

end Kepler.Graphs.IsoDag
