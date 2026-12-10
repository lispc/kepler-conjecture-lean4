/-
Part 1 of the Iso-DAG soundness foundation:
- `FaceRel`, `PartialIsoWit`, `PartialIso` (using `Equiv.Perm Vertex` + `mirror : Bool`)
- Equivalence relation (`PartialIso_refl`, `PartialIso_symm`, `PartialIso_trans`)
- Preservation of `final`, `maxFinalLen`, `fgraph ≃`, `inIso _ Archive`, `degree`/`tri`/`quad`/`except`,
  `tame`, `Face.edges`, `directedLength`, and `neighbors`
- Soundness of the fast executable witness checker: `checkPartialIsoWitness_sound`.

Zero `sorry`, pure standard-three.
-/
import Kepler.Graphs.IsoDagChecker
import Kepler.Graphs.KernCertSound

namespace Kepler.Graphs.IsoDag
open Kepler.Graphs
open Kepler.Graphs.KernCert
open Classical

/-! ### Core `PartialIso` Definition -/

/-- Oriented or mirrored cyclic face equivalence preserving `isFinal`. -/
def FaceRel (φ : Vertex → Vertex) (m : Bool) (f₁ f₂ : Face) : Prop :=
  f₁.isFinal = f₂.isFinal ∧
    cong (if m then (f₁.vertices.map φ).reverse else f₁.vertices.map φ) f₂.vertices

/-- Explicit witness for partial-graph isomorphism `H₁ ≅ H₂`. -/
structure PartialIsoWit (φ : Equiv.Perm Vertex) (m : Bool) (H₁ H₂ : Graph) : Prop where
  count_eq : H₁.countVertices = H₂.countVertices
  maps_lt : ∀ v, v < H₁.countVertices → φ v < H₂.countVertices
  fwd : ∀ f₁ ∈ H₁.faces, ∃ f₂ ∈ H₂.faces, FaceRel φ m f₁ f₂
  bwd : ∀ f₂ ∈ H₂.faces, ∃ f₁ ∈ H₁.faces, FaceRel φ m f₁ f₂

/-- Partial-graph isomorphism (unrestricted vertex bijection + optional mirror). -/
def PartialIso (H₁ H₂ : Graph) : Prop :=
  ∃ (φ : Equiv.Perm Vertex) (m : Bool), PartialIsoWit φ m H₁ H₂

/-! ### `FaceRel` Algebra & `PartialIso` Equivalence Relation -/

theorem FaceRel_refl (f : Face) : FaceRel (Equiv.refl Vertex) false f f := by
  refine ⟨rfl, ?_⟩
  simp [cong_refl]

theorem FaceRel_symm {φ : Equiv.Perm Vertex} {m : Bool} {f₁ f₂ : Face}
    (h : FaceRel φ m f₁ f₂) : FaceRel φ.symm m f₂ f₁ := by
  obtain ⟨hfin, hcong⟩ := h
  refine ⟨hfin.symm, ?_⟩
  have hmap_inv : ∀ xs : List Vertex, (xs.map φ).map φ.symm = xs := by
    intro xs
    rw [List.map_map]
    simp
  cases m with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hcong ⊢
    have h1 := cong_map φ.symm (cong_sym hcong)
    rwa [hmap_inv] at h1
  | true =>
    simp only [↓reduceIte] at hcong ⊢
    have h1 := cong_map φ.symm (cong_sym hcong)
    rw [List.map_reverse, hmap_inv] at h1
    exact list_cong_rev_iff.mp (by simpa using h1)

theorem FaceRel_trans {φ₁ φ₂ : Equiv.Perm Vertex} {m₁ m₂ : Bool} {f₁ f₂ f₃ : Face}
    (h1 : FaceRel φ₁ m₁ f₁ f₂) (h2 : FaceRel φ₂ m₂ f₂ f₃) :
    FaceRel (φ₁.trans φ₂) (xor m₁ m₂) f₁ f₃ := by
  obtain ⟨hf1, hc1⟩ := h1
  obtain ⟨hf2, hc2⟩ := h2
  refine ⟨hf1.trans hf2, ?_⟩
  have hcomp : f₁.vertices.map (φ₁.trans φ₂) = (f₁.vertices.map φ₁).map φ₂ := by
    rw [List.map_map]; rfl
  cases m₁ <;> cases m₂
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false] at hc1 hc2 ⊢
    rw [hcomp]
    exact cong_trans (cong_map φ₂ hc1) hc2
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_true] at hc1 hc2 ⊢
    rw [hcomp]
    exact cong_trans (list_cong_rev_iff.mpr (cong_map φ₂ hc1)) hc2
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false] at hc1 hc2 ⊢
    rw [hcomp]
    have h := cong_map φ₂ hc1
    rw [List.map_reverse] at h
    exact cong_trans h hc2
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_self] at hc1 hc2 ⊢
    rw [hcomp]
    have h := cong_map φ₂ hc1
    rw [List.map_reverse] at h
    have hr := list_cong_rev_iff.mpr h
    rw [List.reverse_reverse] at hr
    exact cong_trans hr hc2

theorem FaceRel_length {φ : Vertex → Vertex} {m : Bool} {f₁ f₂ : Face}
    (h : FaceRel φ m f₁ f₂) : f₁.vertices.length = f₂.vertices.length := by
  have hl := cong_length h.2
  cases m <;> simpa using hl

theorem FaceRel_mem_iff {φ : Equiv.Perm Vertex} {m : Bool} {f₁ f₂ : Face}
    (h : FaceRel φ m f₁ f₂) (v : Vertex) :
    v ∈ f₁.vertices ↔ φ v ∈ f₂.vertices := by
  have hm := cong_mem h.2 (a := φ v)
  cases m with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_map] at hm
    constructor
    · intro hv; exact hm.mp ⟨v, hv, rfl⟩
    · intro hv
      obtain ⟨w, hw, heq⟩ := hm.mpr hv
      exact φ.injective heq ▸ hw
  | true =>
    simp only [↓reduceIte, List.mem_reverse, List.mem_map] at hm
    constructor
    · intro hv; exact hm.mp ⟨v, hv, rfl⟩
    · intro hv
      obtain ⟨w, hw, heq⟩ := hm.mpr hv
      exact φ.injective heq ▸ hw

/-- Any injective map from `[0 ..< n]` into `[0 ..< n]` is surjective onto `[0 ..< n]`. -/
theorem surj_range_of_inj {n : Nat} {f : Nat → Nat}
    (hmaps : ∀ v < n, f v < n)
    (hinj : Set.InjOn f {v | v < n}) :
    ∀ w < n, ∃ v < n, f v = w := by
  have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range n) (t := Finset.range n)
    (fun a _ => f a)
    (fun a ha => Finset.mem_range.mpr (hmaps a (Finset.mem_range.mp ha)))
    (fun a₁ a₂ ha₁ ha₂ hab => hinj (Finset.mem_range.mp ha₁) (Finset.mem_range.mp ha₂) hab)
    (le_refl _)
  intro w hw
  obtain ⟨v, hv, hfv⟩ := hsurj w (Finset.mem_range.mpr hw)
  exact ⟨v, Finset.mem_range.mp hv, hfv.symm⟩

theorem PartialIsoWit.maps_lt_symm {φ : Equiv.Perm Vertex} {m : Bool} {H₁ H₂ : Graph}
    (h : PartialIsoWit φ m H₁ H₂) :
    ∀ w, w < H₂.countVertices → φ.symm w < H₁.countVertices := by
  have hsurj := surj_range_of_inj (n := H₁.countVertices) (f := φ)
    (fun v hv => h.count_eq ▸ h.maps_lt v hv)
    (fun a _ b _ hab => φ.injective hab)
  intro w hw
  have hw1 : w < H₁.countVertices := h.count_eq ▸ hw
  obtain ⟨v, hv, hfv⟩ := hsurj w hw1
  rw [← hfv, Equiv.symm_apply_apply]
  exact hv

theorem PartialIsoWit.symm {φ : Equiv.Perm Vertex} {m : Bool} {H₁ H₂ : Graph}
    (h : PartialIsoWit φ m H₁ H₂) : PartialIsoWit φ.symm m H₂ H₁ where
  count_eq := h.count_eq.symm
  maps_lt := h.maps_lt_symm
  fwd := fun f₂ hf₂ => by
    obtain ⟨f₁, hf₁, hr⟩ := h.bwd f₂ hf₂
    exact ⟨f₁, hf₁, FaceRel_symm hr⟩
  bwd := fun f₁ hf₁ => by
    obtain ⟨f₂, hf₂, hr⟩ := h.fwd f₁ hf₁
    exact ⟨f₂, hf₂, FaceRel_symm hr⟩

theorem PartialIsoWit.trans {φ₁ φ₂ : Equiv.Perm Vertex} {m₁ m₂ : Bool} {H₁ H₂ H₃ : Graph}
    (h1 : PartialIsoWit φ₁ m₁ H₁ H₂) (h2 : PartialIsoWit φ₂ m₂ H₂ H₃) :
    PartialIsoWit (φ₁.trans φ₂) (xor m₁ m₂) H₁ H₃ where
  count_eq := h1.count_eq.trans h2.count_eq
  maps_lt := fun v hv => h2.maps_lt (φ₁ v) (h1.maps_lt v hv)
  fwd := fun f₁ hf₁ => by
    obtain ⟨f₂, hf₂, hr1⟩ := h1.fwd f₁ hf₁
    obtain ⟨f₃, hf₃, hr2⟩ := h2.fwd f₂ hf₂
    exact ⟨f₃, hf₃, FaceRel_trans hr1 hr2⟩
  bwd := fun f₃ hf₃ => by
    obtain ⟨f₂, hf₂, hr2⟩ := h2.bwd f₃ hf₃
    obtain ⟨f₁, hf₁, hr1⟩ := h1.bwd f₂ hf₂
    exact ⟨f₁, hf₁, FaceRel_trans hr1 hr2⟩

theorem PartialIso_refl (H : Graph) : PartialIso H H :=
  ⟨Equiv.refl Vertex, false,
    ⟨rfl, fun _ hv => hv,
     fun f hf => ⟨f, hf, FaceRel_refl f⟩,
     fun f hf => ⟨f, hf, FaceRel_refl f⟩⟩⟩

theorem PartialIso_symm {H₁ H₂ : Graph} (h : PartialIso H₁ H₂) : PartialIso H₂ H₁ := by
  obtain ⟨φ, m, hw⟩ := h
  exact ⟨φ.symm, m, hw.symm⟩

theorem PartialIso_trans {H₁ H₂ H₃ : Graph}
    (h1 : PartialIso H₁ H₂) (h2 : PartialIso H₂ H₃) : PartialIso H₁ H₃ := by
  obtain ⟨φ₁, m₁, hw1⟩ := h1
  obtain ⟨φ₂, m₂, hw2⟩ := h2
  exact ⟨φ₁.trans φ₂, xor m₁ m₂, hw1.trans hw2⟩

/-! ### Preservation of `final`, `maxFinalLen`, and `fgraph ≃` -/

theorem PartialIso_final {H₁ H₂ : Graph} (h : PartialIso H₁ H₂) :
    H₁.final = H₂.final := by
  obtain ⟨φ, m, hw⟩ := h
  suffices hiff : H₁.final = true ↔ H₂.final = true by
    cases h1 : H₁.final <;> cases h2 : H₂.final <;> simp_all
  have hchar : ∀ g : Graph, g.final = true ↔ ∀ f ∈ g.faces, f.isFinal = true := by
    intro g
    unfold Graph.final nonFinals
    rw [List.isEmpty_iff, List.filter_eq_nil_iff]
    constructor
    · intro h f hf
      have := h f hf
      simpa [Face.final] using this
    · intro h f hf
      have := h f hf
      simpa [Face.final] using this
  rw [hchar, hchar]
  constructor
  · intro h1 f₂ hf₂
    obtain ⟨f₁, hf₁, hfin, _⟩ := hw.bwd f₂ hf₂
    rw [← hfin]; exact h1 f₁ hf₁
  · intro h2 f₁ hf₁
    obtain ⟨f₂, hf₂, hfin, _⟩ := hw.fwd f₁ hf₁
    rw [hfin]; exact h2 f₂ hf₂

theorem PartialIso_maxFinalLen {p : Nat} {H₁ H₂ : Graph}
    (h : PartialIso H₁ H₂) (hm : maxFinalLen p H₁) : maxFinalLen p H₂ := by
  obtain ⟨φ, m, hw⟩ := h
  intro f₂ hf₂
  obtain ⟨hf₂m, hfin₂⟩ := List.mem_filter.mp hf₂
  obtain ⟨f₁, hf₁, hr⟩ := hw.bwd f₂ hf₂m
  rw [← FaceRel_length hr]
  exact hm f₁ (List.mem_filter.mpr ⟨hf₁, hr.1.trans hfin₂⟩)

theorem PartialIso_fgraph_iso {G₁ G₂ : Graph} (h : PartialIso G₁ G₂) :
    G₁.fgraph ≃ G₂.fgraph := by
  obtain ⟨φ, m, hw⟩ := h
  refine ⟨φ, ?_⟩
  have hinj : Set.InjOn φ (⋃ F ∈ {F | F ∈ G₁.fgraph}, {v | v ∈ F}) :=
    fun _ _ _ _ heq => φ.injective heq
  cases m with
  | false =>
    left
    refine ⟨⟨?_, ?_⟩, hinj⟩
    · intro F hF
      obtain ⟨f₁, hf₁, rfl⟩ := List.mem_map.mp hF
      obtain ⟨f₂, hf₂, _, hcong⟩ := hw.fwd f₁ hf₁
      simp only [Bool.false_eq_true, ↓reduceIte] at hcong
      exact ⟨f₂.vertices, List.mem_map_of_mem hf₂, hcong⟩
    · intro F' hF'
      obtain ⟨f₂, hf₂, rfl⟩ := List.mem_map.mp hF'
      obtain ⟨f₁, hf₁, _, hcong⟩ := hw.bwd f₂ hf₂
      simp only [Bool.false_eq_true, ↓reduceIte] at hcong
      exact ⟨f₁.vertices, List.mem_map_of_mem hf₁, hcong⟩
  | true =>
    right
    refine ⟨⟨?_, ?_⟩, hinj⟩
    · intro F hF
      obtain ⟨f₁, hf₁, rfl⟩ := List.mem_map.mp hF
      obtain ⟨f₂, hf₂, _, hcong⟩ := hw.fwd f₁ hf₁
      simp only [↓reduceIte] at hcong
      refine ⟨f₂.vertices.reverse, ⟨f₂.vertices, List.mem_map_of_mem hf₂, rfl⟩, ?_⟩
      exact list_cong_rev_iff.mp (by simpa using hcong)
    · rintro F' ⟨F'₀, hF'₀, rfl⟩
      obtain ⟨f₂, hf₂, rfl⟩ := List.mem_map.mp hF'₀
      obtain ⟨f₁, hf₁, _, hcong⟩ := hw.bwd f₂ hf₂
      simp only [↓reduceIte] at hcong
      refine ⟨f₁.vertices, List.mem_map_of_mem hf₁, ?_⟩
      exact list_cong_rev_iff.mp (by simpa using hcong)

theorem PartialIso_inIso_Archive {G₁ G₂ : Graph}
    (h : PartialIso G₁ G₂) (harch : inIso G₁.fgraph Archive) :
    inIso G₂.fgraph Archive := by
  obtain ⟨a, ha, hiso⟩ := harch
  exact ⟨a, ha, iso_fgraph_trans (PartialIso_fgraph_iso (PartialIso_symm h)) hiso⟩

/-! ### Face Uniqueness & `tame` Preservation under `inv` -/

theorem FaceRel_unique_right {φ : Equiv.Perm Vertex} {m : Bool} {H₂ : Graph}
    (pl₂ : inv H₂) {f₁ f₂ f₂' : Face}
    (hf₂ : f₂ ∈ H₂.faces) (hf₂' : f₂' ∈ H₂.faces)
    (hr : FaceRel φ m f₁ f₂) (hr' : FaceRel φ m f₁ f₂') : f₂ = f₂' := by
  have hc : cong f₂.vertices f₂'.vertices := cong_trans (cong_sym hr.2) hr'.2
  have hmgp := inv_mgp pl₂
  have hnorm : normFace f₂ = normFace f₂' :=
    norm_eq_if_face_cong hc (minGraphProps3 hmgp hf₂) (mgp_vertices_nonempty hmgp hf₂)
  have hd : (normFaces H₂.faces).Nodup := minGraphProps11 hmgp
  -- Injectivity of `normFace` on `H₂.faces`
  have hinj : ∀ (fs : List Face), (normFaces fs).Nodup →
      ∀ a ∈ fs, ∀ b ∈ fs, normFace a = normFace b → a = b := by
    intro fs hds
    induction fs with
    | nil => simp
    | cons x xs ih =>
      simp only [normFaces, List.map_cons, List.nodup_cons] at hds
      intro a ha b hb hab
      rcases List.mem_cons.mp ha with hax | ha'
      · rcases List.mem_cons.mp hb with hbx | hb'
        · rw [hax, hbx]
        · subst hax; exact (hds.1 (List.mem_map.mpr ⟨b, hb', hab.symm⟩)).elim
      · rcases List.mem_cons.mp hb with hbx | hb'
        · subst hbx; exact (hds.1 (List.mem_map.mpr ⟨a, ha', hab⟩)).elim
        · exact ih hds.2 a ha' b hb' hab
  exact hinj H₂.faces hd f₂ hf₂ f₂' hf₂' hnorm

theorem FaceRel_unique_left {φ : Equiv.Perm Vertex} {m : Bool} {H₁ : Graph}
    (pl₁ : inv H₁) {f₁ f₁' f₂ : Face}
    (hf₁ : f₁ ∈ H₁.faces) (hf₁' : f₁' ∈ H₁.faces)
    (hr : FaceRel φ m f₁ f₂) (hr' : FaceRel φ m f₁' f₂) : f₁ = f₁' :=
  FaceRel_unique_right pl₁ hf₁ hf₁' (FaceRel_symm hr) (FaceRel_symm hr')

/-- Bijection of filtered `facesAt` lists via `PartialIsoWit`. -/
theorem PartialIsoWit.facesAt_filter_length_eq {φ : Equiv.Perm Vertex} {m : Bool}
    {H₁ H₂ : Graph} (hw : PartialIsoWit φ m H₁ H₂) (pl₁ : inv H₁) (pl₂ : inv H₂)
    (P : Bool → Nat → Bool) {v : Vertex} (hv : v ∈ H₁.vertices) :
    ((H₂.facesAt (φ v)).filter (fun f => P f.isFinal f.vertices.length)).length =
    ((H₁.facesAt v).filter (fun f => P f.isFinal f.vertices.length)).length := by
  have hvlt : v < H₁.countVertices := List.mem_range.mp hv
  have hφv : φ v ∈ H₂.vertices := List.mem_range.mpr (hw.maps_lt v hvlt)
  have hnd1 : ((H₁.facesAt v).filter (fun f => P f.isFinal f.vertices.length)).Nodup :=
    (mgp_dist_facesAt (inv_mgp pl₁) hv).filter _
  have hnd2 : ((H₂.facesAt (φ v)).filter (fun f => P f.isFinal f.vertices.length)).Nodup :=
    (mgp_dist_facesAt (inv_mgp pl₂) hφv).filter _
  rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
  symm
  refine Finset.card_bij (fun f₁ _ =>
    if h : ∃ f₂ ∈ H₂.faces, FaceRel φ m f₁ f₂ then Classical.choose h else default) ?_ ?_ ?_
  · intro f₁ hf₁
    simp only [List.mem_toFinset, List.mem_filter] at hf₁ ⊢
    have hfg1 : f₁ ∈ H₁.faces := minGraphProps5 (inv_mgp pl₁) hv hf₁.1
    have hvf1 : v ∈ f₁.vertices := minGraphProps6 (inv_mgp pl₁) hv hf₁.1
    have hex : ∃ f₂ ∈ H₂.faces, FaceRel φ m f₁ f₂ := hw.fwd f₁ hfg1
    rw [dif_pos hex]
    obtain ⟨hf2, hr⟩ := Classical.choose_spec hex
    refine ⟨minGraphProps7 (inv_mgp pl₂) hf2 ((FaceRel_mem_iff hr v).mp hvf1), ?_⟩
    rw [← hr.1, ← FaceRel_length hr]
    exact hf₁.2
  · intro a ha b hb heq
    simp only [List.mem_toFinset, List.mem_filter] at ha hb
    have hfa : a ∈ H₁.faces := minGraphProps5 (inv_mgp pl₁) hv ha.1
    have hfb : b ∈ H₁.faces := minGraphProps5 (inv_mgp pl₁) hv hb.1
    have hexa : ∃ f₂ ∈ H₂.faces, FaceRel φ m a f₂ := hw.fwd a hfa
    have hexb : ∃ f₂ ∈ H₂.faces, FaceRel φ m b f₂ := hw.fwd b hfb
    rw [dif_pos hexa, dif_pos hexb] at heq
    obtain ⟨_, hra⟩ := Classical.choose_spec hexa
    obtain ⟨_, hrb⟩ := Classical.choose_spec hexb
    rw [← heq] at hrb
    exact FaceRel_unique_left pl₁ hfa hfb hra hrb
  · intro f₂ hf₂
    simp only [List.mem_toFinset, List.mem_filter] at hf₂
    have hfg2 : f₂ ∈ H₂.faces := minGraphProps5 (inv_mgp pl₂) hφv hf₂.1
    have hvf2 : φ v ∈ f₂.vertices := minGraphProps6 (inv_mgp pl₂) hφv hf₂.1
    obtain ⟨f₁, hf₁, hr⟩ := hw.bwd f₂ hfg2
    have hvf1 : v ∈ f₁.vertices := (FaceRel_mem_iff hr v).mpr hvf2
    have hf1_mem : f₁ ∈ ((H₁.facesAt v).filter (fun f => P f.isFinal f.vertices.length)).toFinset := by
      simp only [List.mem_toFinset, List.mem_filter]
      refine ⟨minGraphProps7 (inv_mgp pl₁) hf₁ hvf1, ?_⟩
      rw [hr.1, FaceRel_length hr]
      exact hf₂.2
    refine ⟨f₁, hf1_mem, ?_⟩
    have hex : ∃ f₂' ∈ H₂.faces, FaceRel φ m f₁ f₂' := ⟨f₂, hfg2, hr⟩
    rw [dif_pos hex]
    obtain ⟨hf2', hr'⟩ := Classical.choose_spec hex
    exact FaceRel_unique_right pl₂ hf2' hfg2 hr' hr

theorem PartialIsoWit.degree_eq {φ : Equiv.Perm Vertex} {m : Bool} {H₁ H₂ : Graph}
    (hw : PartialIsoWit φ m H₁ H₂) (pl₁ : inv H₁) (pl₂ : inv H₂)
    {v : Vertex} (hv : v ∈ H₁.vertices) :
    degree H₂ (φ v) = degree H₁ v := by
  have h := hw.facesAt_filter_length_eq pl₁ pl₂ (fun _ _ => true) hv
  simpa [degree] using h

theorem PartialIsoWit.tri_eq {φ : Equiv.Perm Vertex} {m : Bool} {H₁ H₂ : Graph}
    (hw : PartialIsoWit φ m H₁ H₂) (pl₁ : inv H₁) (pl₂ : inv H₂)
    {v : Vertex} (hv : v ∈ H₁.vertices) :
    tri H₂ (φ v) = tri H₁ v :=
  hw.facesAt_filter_length_eq pl₁ pl₂ (fun fin len => fin && (len == 3)) hv

theorem PartialIsoWit.quad_eq {φ : Equiv.Perm Vertex} {m : Bool} {H₁ H₂ : Graph}
    (hw : PartialIsoWit φ m H₁ H₂) (pl₁ : inv H₁) (pl₂ : inv H₂)
    {v : Vertex} (hv : v ∈ H₁.vertices) :
    quad H₂ (φ v) = quad H₁ v :=
  hw.facesAt_filter_length_eq pl₁ pl₂ (fun fin len => fin && (len == 4)) hv

theorem PartialIsoWit.except_eq {φ : Equiv.Perm Vertex} {m : Bool} {H₁ H₂ : Graph}
    (hw : PartialIsoWit φ m H₁ H₂) (pl₁ : inv H₁) (pl₂ : inv H₂)
    {v : Vertex} (hv : v ∈ H₁.vertices) :
    except H₂ (φ v) = except H₁ v :=
  hw.facesAt_filter_length_eq pl₁ pl₂ (fun fin len => fin && decide (5 ≤ len)) hv

theorem PartialIsoWit.vertextype_eq {φ : Equiv.Perm Vertex} {m : Bool} {H₁ H₂ : Graph}
    (hw : PartialIsoWit φ m H₁ H₂) (pl₁ : inv H₁) (pl₂ : inv H₂)
    {v : Vertex} (hv : v ∈ H₁.vertices) :
    vertextype H₂ (φ v) = vertextype H₁ v := by
  simp only [vertextype, hw.tri_eq pl₁ pl₂ hv, hw.quad_eq pl₁ pl₂ hv, hw.except_eq pl₁ pl₂ hv]

theorem PartialIso_tame {G₁ G₂ : Graph}
    (h : PartialIso G₁ G₂) (pl₁ : inv G₁) (pl₂ : inv G₂) (ht : tame G₁) :
    tame G₂ := by
  obtain ⟨φ, m, hw⟩ := h
  obtain ⟨h9, h10, h11a, h11b, h12o, w₁, ⟨hadm1, hadm2, hadm3⟩, hwsum⟩ := ht
  -- Construct transported weight function `w₂`
  let w₂ : Face → Nat := fun f₂ =>
    if hex : ∃ f₁ ∈ G₁.faces, FaceRel φ m f₁ f₂ then w₁ (Classical.choose hex) else 0
  have hw2_eq : ∀ f₁ ∈ G₁.faces, ∀ f₂, FaceRel φ m f₁ f₂ → w₂ f₂ = w₁ f₁ := by
    intro f₁ hf₁ f₂ hr
    have hex : ∃ f₁' ∈ G₁.faces, FaceRel φ m f₁' f₂ := ⟨f₁, hf₁, hr⟩
    show (if h : ∃ f₁' ∈ G₁.faces, FaceRel φ m f₁' f₂ then w₁ (Classical.choose h) else 0) = w₁ f₁
    rw [dif_pos hex]
    obtain ⟨hf1', hr'⟩ := Classical.choose_spec hex
    rw [FaceRel_unique_left pl₁ hf1' hf₁ hr' hr]
  -- Helper for vertex stats on G₂ via φ.symm
  have hpre : ∀ u ∈ G₂.vertices, φ.symm u ∈ G₁.vertices ∧ φ (φ.symm u) = u := by
    intro u hu
    exact ⟨List.mem_range.mpr (hw.maps_lt_symm u (List.mem_range.mp hu)), φ.apply_symm_apply u⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- tame9a
    unfold tame9a at h9 ⊢
    rw [List.all_eq_true] at h9 ⊢
    intro f₂ hf₂
    obtain ⟨f₁, hf₁, hr⟩ := hw.bwd f₂ hf₂
    rw [← FaceRel_length hr]
    exact h9 f₁ hf₁
  · -- tame10
    unfold tame10 at h10 ⊢
    rwa [← hw.count_eq]
  · -- tame11a
    unfold tame11a at h11a ⊢
    rw [List.all_eq_true] at h11a ⊢
    intro u hu
    obtain ⟨hv, hφv⟩ := hpre u hu
    rw [← hφv, hw.degree_eq pl₁ pl₂ hv]
    exact h11a (φ.symm u) hv
  · -- tame11b
    unfold tame11b at h11b ⊢
    rw [List.all_eq_true] at h11b ⊢
    intro u hu
    obtain ⟨hv, hφv⟩ := hpre u hu
    rw [← hφv, hw.degree_eq pl₁ pl₂ hv, hw.except_eq pl₁ pl₂ hv]
    exact h11b (φ.symm u) hv
  · -- tame12o
    unfold tame12o at h12o ⊢
    rw [List.all_eq_true] at h12o ⊢
    intro u hu
    obtain ⟨hv, hφv⟩ := hpre u hu
    have h1 := h12o (φ.symm u) hv
    rw [← hφv, hw.degree_eq pl₁ pl₂ hv, hw.except_eq pl₁ pl₂ hv, hw.vertextype_eq pl₁ pl₂ hv]
    exact h1
  · -- tame13a
    refine ⟨w₂, ⟨?_, ?_, ?_⟩, ?_⟩
    · -- admissible₁
      intro f₂ hf₂
      obtain ⟨f₁, hf₁, hr⟩ := hw.bwd f₂ hf₂
      rw [hw2_eq f₁ hf₁ f₂ hr, ← FaceRel_length hr]
      exact hadm1 f₁ hf₁
    · -- admissible₂
      intro u hu he0
      obtain ⟨hv, hφv⟩ := hpre u hu
      have he0' : except G₁ (φ.symm u) = 0 := by
        rw [← hw.except_eq pl₁ pl₂ hv, hφv]; exact he0
      have h2 := hadm2 (φ.symm u) hv he0'
      rw [← hφv, hw.tri_eq pl₁ pl₂ hv, hw.quad_eq pl₁ pl₂ hv]
      have hsum_eq : ((G₂.facesAt (φ (φ.symm u))).map w₂).sum =
          ((G₁.facesAt (φ.symm u)).map w₁).sum := by
        rw [sum_map_eq_finset_sum (mgp_dist_facesAt (inv_mgp pl₂) (hφv.symm ▸ hu)),
            sum_map_eq_finset_sum (mgp_dist_facesAt (inv_mgp pl₁) hv)]
        symm
        refine Finset.sum_bij (fun f₁ _ =>
          if h : ∃ f₂ ∈ G₂.faces, FaceRel φ m f₁ f₂ then Classical.choose h else default)
          ?_ ?_ ?_ ?_
        · intro f₁ hf₁
          have hf1' := List.mem_toFinset.mp hf₁
          have hfg1 := minGraphProps5 (inv_mgp pl₁) hv hf1'
          have hvf1 := minGraphProps6 (inv_mgp pl₁) hv hf1'
          have hex := hw.fwd f₁ hfg1
          rw [dif_pos hex]
          obtain ⟨hf2, hr⟩ := Classical.choose_spec hex
          exact List.mem_toFinset.mpr
            (minGraphProps7 (inv_mgp pl₂) hf2 ((FaceRel_mem_iff hr _).mp hvf1))
        · intro a ha b hb heq
          have hfa := minGraphProps5 (inv_mgp pl₁) hv (List.mem_toFinset.mp ha)
          have hfb := minGraphProps5 (inv_mgp pl₁) hv (List.mem_toFinset.mp hb)
          have hexa := hw.fwd a hfa
          have hexb := hw.fwd b hfb
          rw [dif_pos hexa, dif_pos hexb] at heq
          obtain ⟨_, hra⟩ := Classical.choose_spec hexa
          obtain ⟨_, hrb⟩ := Classical.choose_spec hexb
          rw [← heq] at hrb
          exact FaceRel_unique_left pl₁ hfa hfb hra hrb
        · intro f₂ hf₂
          have hf2' := List.mem_toFinset.mp hf₂
          have hfg2 := minGraphProps5 (inv_mgp pl₂) (hφv.symm ▸ hu) hf2'
          have hvf2 := minGraphProps6 (inv_mgp pl₂) (hφv.symm ▸ hu) hf2'
          obtain ⟨f₁, hf₁, hr⟩ := hw.bwd f₂ hfg2
          refine ⟨f₁, List.mem_toFinset.mpr
            (minGraphProps7 (inv_mgp pl₁) hf₁ ((FaceRel_mem_iff hr _).mpr hvf2)), ?_⟩
          have hex : ∃ f₂' ∈ G₂.faces, FaceRel φ m f₁ f₂' := ⟨f₂, hfg2, hr⟩
          rw [dif_pos hex]
          obtain ⟨hf2'', hr'⟩ := Classical.choose_spec hex
          exact FaceRel_unique_right pl₂ hf2'' hfg2 hr' hr
        · intro f₁ hf₁
          have hfg1 := minGraphProps5 (inv_mgp pl₁) hv (List.mem_toFinset.mp hf₁)
          have hex := hw.fwd f₁ hfg1
          rw [dif_pos hex]
          obtain ⟨_, hr⟩ := Classical.choose_spec hex
          exact (hw2_eq f₁ hfg1 _ hr).symm
      rw [hsum_eq]
      exact h2
    · -- admissible₃
      intro u hu hvt
      obtain ⟨hv, hφv⟩ := hpre u hu
      have hvt' : vertextype G₁ (φ.symm u) = (5, 0, 1) := by
        rw [← hw.vertextype_eq pl₁ pl₂ hv, hφv]; exact hvt
      have h3 := hadm3 (φ.symm u) hv hvt'
      have hsum_eq : (((G₂.facesAt u).filter triangle).map w₂).sum =
          (((G₁.facesAt (φ.symm u)).filter triangle).map w₁).sum := by
        rw [sum_map_eq_finset_sum ((mgp_dist_facesAt (inv_mgp pl₂) hu).filter _),
            sum_map_eq_finset_sum ((mgp_dist_facesAt (inv_mgp pl₁) hv).filter _)]
        symm
        refine Finset.sum_bij (fun f₁ _ =>
          if h : ∃ f₂ ∈ G₂.faces, FaceRel φ m f₁ f₂ then Classical.choose h else default)
          ?_ ?_ ?_ ?_
        · intro f₁ hf₁
          obtain ⟨hf1', htri⟩ := List.mem_filter.mp (List.mem_toFinset.mp hf₁)
          have hfg1 := minGraphProps5 (inv_mgp pl₁) hv hf1'
          have hvf1 := minGraphProps6 (inv_mgp pl₁) hv hf1'
          have hex := hw.fwd f₁ hfg1
          rw [dif_pos hex]
          obtain ⟨hf2, hr⟩ := Classical.choose_spec hex
          refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_, ?_⟩)
          · rw [← hφv]
            exact minGraphProps7 (inv_mgp pl₂) hf2 ((FaceRel_mem_iff hr _).mp hvf1)
          · unfold triangle at htri ⊢
            rw [← FaceRel_length hr]; exact htri
        · intro a ha b hb heq
          have hfa := minGraphProps5 (inv_mgp pl₁) hv (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
          have hfb := minGraphProps5 (inv_mgp pl₁) hv (List.mem_filter.mp (List.mem_toFinset.mp hb)).1
          have hexa := hw.fwd a hfa
          have hexb := hw.fwd b hfb
          rw [dif_pos hexa, dif_pos hexb] at heq
          obtain ⟨_, hra⟩ := Classical.choose_spec hexa
          obtain ⟨_, hrb⟩ := Classical.choose_spec hexb
          rw [← heq] at hrb
          exact FaceRel_unique_left pl₁ hfa hfb hra hrb
        · intro f₂ hf₂
          obtain ⟨hf2', htri⟩ := List.mem_filter.mp (List.mem_toFinset.mp hf₂)
          have hfg2 := minGraphProps5 (inv_mgp pl₂) hu hf2'
          have hvf2 : φ (φ.symm u) ∈ f₂.vertices := by rw [hφv]; exact minGraphProps6 (inv_mgp pl₂) hu hf2'
          obtain ⟨f₁, hf₁, hr⟩ := hw.bwd f₂ hfg2
          refine ⟨f₁, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨
            minGraphProps7 (inv_mgp pl₁) hf₁ ((FaceRel_mem_iff hr _).mpr hvf2), ?_⟩), ?_⟩
          · unfold triangle at htri ⊢
            rw [FaceRel_length hr]; exact htri
          · have hex : ∃ f₂' ∈ G₂.faces, FaceRel φ m f₁ f₂' := ⟨f₂, hfg2, hr⟩
            rw [dif_pos hex]
            obtain ⟨hf2'', hr'⟩ := Classical.choose_spec hex
            exact FaceRel_unique_right pl₂ hf2'' hfg2 hr' hr
        · intro f₁ hf₁
          have hfg1 := minGraphProps5 (inv_mgp pl₁) hv (List.mem_filter.mp (List.mem_toFinset.mp hf₁)).1
          have hex := hw.fwd f₁ hfg1
          rw [dif_pos hex]
          obtain ⟨_, hr⟩ := Classical.choose_spec hex
          exact (hw2_eq f₁ hfg1 _ hr).symm
      rw [hsum_eq]
      exact h3
    · -- total weight < squanderTarget
      have htot : (G₂.faces.map w₂).sum = (G₁.faces.map w₁).sum := by
        rw [sum_map_eq_finset_sum (minGraphProps11' (inv_mgp pl₂)),
            sum_map_eq_finset_sum (minGraphProps11' (inv_mgp pl₁))]
        symm
        refine Finset.sum_bij (fun f₁ _ =>
          if h : ∃ f₂ ∈ G₂.faces, FaceRel φ m f₁ f₂ then Classical.choose h else default)
          ?_ ?_ ?_ ?_
        · intro f₁ hf₁
          have hfg1 := List.mem_toFinset.mp hf₁
          have hex := hw.fwd f₁ hfg1
          rw [dif_pos hex]
          exact List.mem_toFinset.mpr (Classical.choose_spec hex).1
        · intro a ha b hb heq
          have hfa := List.mem_toFinset.mp ha
          have hfb := List.mem_toFinset.mp hb
          have hexa := hw.fwd a hfa
          have hexb := hw.fwd b hfb
          rw [dif_pos hexa, dif_pos hexb] at heq
          obtain ⟨_, hra⟩ := Classical.choose_spec hexa
          obtain ⟨_, hrb⟩ := Classical.choose_spec hexb
          rw [← heq] at hrb
          exact FaceRel_unique_left pl₁ hfa hfb hra hrb
        · intro f₂ hf₂
          have hfg2 := List.mem_toFinset.mp hf₂
          obtain ⟨f₁, hf₁, hr⟩ := hw.bwd f₂ hfg2
          refine ⟨f₁, List.mem_toFinset.mpr hf₁, ?_⟩
          have hex : ∃ f₂' ∈ G₂.faces, FaceRel φ m f₁ f₂' := ⟨f₂, hfg2, hr⟩
          rw [dif_pos hex]
          obtain ⟨hf2'', hr'⟩ := Classical.choose_spec hex
          exact FaceRel_unique_right pl₂ hf2'' hfg2 hr' hr
        · intro f₁ hf₁
          have hfg1 := List.mem_toFinset.mp hf₁
          have hex := hw.fwd f₁ hfg1
          rw [dif_pos hex]
          obtain ⟨_, hr⟩ := Classical.choose_spec hex
          exact (hw2_eq f₁ hfg1 _ hr).symm
      rw [htot]
      exact hwsum

theorem PartialIso_tame_iff {G₁ G₂ : Graph}
    (h : PartialIso G₁ G₂) (pl₁ : inv G₁) (pl₂ : inv G₂) :
    tame G₁ ↔ tame G₂ :=
  ⟨PartialIso_tame h pl₁ pl₂, PartialIso_tame (PartialIso_symm h) pl₂ pl₁⟩

/-! ### Edge, `nextVertex`, `directedLength`, and `neighbors` Preservation -/

/-- `nextVertex` on a rotated `Nodup` face is unchanged for vertices in the face. -/
theorem nextVertex_of_cong {f₁ f₂ : Face}
    (hd₁ : f₁.vertices.Nodup) (hc : cong f₁.vertices f₂.vertices)
    {a : Vertex} (ha : a ∈ f₁.vertices) :
    f₂.nextVertex a = f₁.nextVertex a := by
  obtain ⟨n, hrot⟩ := hc
  have hmem2 : a ∈ f₂.vertices := hrot ▸ List.mem_rotate.mpr ha
  have hd2 : f₂.vertices.Nodup := hrot ▸ List.nodup_rotate.mpr hd₁
  have hrot_eq : rotate_to f₂.vertices a = rotate_to f₁.vertices a := by
    have hc2 : cong f₁.vertices (rotate_to f₂.vertices a) :=
      cong_trans ⟨n, hrot⟩ (cong_rotate_to hmem2)
    obtain ⟨k, hk⟩ := hc2
    have hhead : f₁.vertices.rotate k =
        a :: ((splitAt a f₂.vertices).2 ++ (splitAt a f₂.vertices).1) := by
      rw [← hk]; rfl
    rw [hk]
    exact rotate_eq_rotate_to_of_cons hd₁ ha hhead
  have hnv : ∀ (f : Face), f.vertices.Nodup → a ∈ f.vertices →
      f.nextVertex a = nextElem (rotate_to f.vertices a) (rotate_to f.vertices a).head! a := by
    intro f hdf haf
    obtain ⟨p, q, hpq⟩ : ∃ p q, (p, q) = splitAt a f.vertices := ⟨_, _, rfl⟩
    have h1' : (splitAt a f.vertices).1 = p := congrArg Prod.fst hpq.symm
    have h2' : (splitAt a f.vertices).2 = q := congrArg Prod.snd hpq.symm
    have hsplit : f.vertices = p ++ a :: q := splitAt_split haf hpq
    have hna : a ∉ p := by
      rw [hsplit] at hdf
      intro hm
      exact (List.nodup_append.mp hdf).2.2 a hm a List.mem_cons_self rfl
    show nextElem f.vertices f.vertices.head! a = _
    rw [show rotate_to f.vertices a = a :: q ++ p by unfold rotate_to; rw [h1', h2']]
    rw [hsplit, nextElem_append hna]
    cases q with
    | nil =>
      cases p with
      | nil => simp [nextElem]
      | cons x xs => simp [nextElem]
    | cons y ys =>
      simp [nextElem]
  rw [hnv f₂ hd2 hmem2, hnv f₁ hd₁ ha, hrot_eq]

/-- `nextElem` commutes with an injective map. -/
theorem nextElem_map_inj {α β : Type _} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {φ : α → β} (hinj : Function.Injective φ) (xs : List α) (b a : α) :
    nextElem (xs.map φ) (φ b) (φ a) = φ (nextElem xs b a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, nextElem]
    by_cases hax : a = x
    · subst hax
      simp only [beq_self_eq_true, ↓reduceIte]
      cases xs <;> rfl
    · have h1 : (a == x) = false := beq_eq_false_iff_ne.mpr hax
      have h2 : (φ a == φ x) = false := beq_eq_false_iff_ne.mpr (fun e => hax (hinj e))
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem nextVertex_map_perm {φ : Equiv.Perm Vertex} {vs : List Vertex} (hne : vs ≠ [])
    (a : Vertex) :
    (Face.mk (vs.map φ) false).nextVertex (φ a) = φ ((Face.mk vs false).nextVertex a) := by
  show nextElem (vs.map φ) (vs.map φ).head! (φ a) = φ (nextElem vs vs.head! a)
  cases vs with
  | nil => exact absurd rfl hne
  | cons x xs =>
    simp only [List.map_cons, List.head!_cons]
    exact nextElem_map_inj φ.injective (x :: xs) x a

theorem nextVertex_reverse_eq_prev {vs : List Vertex} (a : Vertex) :
    (Face.mk vs.reverse false).nextVertex a = (Face.mk vs false).prevVertex a := by
  show nextElem vs.reverse vs.reverse.head! a = nextElem vs.reverse vs.getLast! a
  rw [head!_reverse]

theorem FaceRel_nextVertex_false {φ : Equiv.Perm Vertex} {f₁ f₂ : Face}
    (hd₁ : f₁.vertices.Nodup) (hr : FaceRel φ false f₁ f₂)
    {a : Vertex} (ha : a ∈ f₁.vertices) :
    f₂.nextVertex (φ a) = φ (f₁.nextVertex a) := by
  have hne : f₁.vertices ≠ [] := List.ne_nil_of_mem ha
  have hd_map : (f₁.vertices.map φ).Nodup := hd₁.map φ.injective
  have hc : cong (f₁.vertices.map φ) f₂.vertices := by simpa [FaceRel] using hr.2
  have h1 := nextVertex_of_cong (f₁ := Face.mk (f₁.vertices.map φ) false) (f₂ := f₂)
    hd_map hc (List.mem_map_of_mem ha)
  rw [h1]
  exact nextVertex_map_perm hne a

theorem FaceRel_nextVertex_true {φ : Equiv.Perm Vertex} {f₁ f₂ : Face}
    (hd₁ : f₁.vertices.Nodup) (hr : FaceRel φ true f₁ f₂)
    {a : Vertex} (ha : a ∈ f₁.vertices) :
    f₂.nextVertex (φ a) = φ (f₁.prevVertex a) := by
  have hne : f₁.vertices ≠ [] := List.ne_nil_of_mem ha
  have hd_rev : (f₁.vertices.map φ).reverse.Nodup :=
    List.nodup_reverse.mpr (hd₁.map φ.injective)
  have hc : cong (f₁.vertices.map φ).reverse f₂.vertices := by simpa [FaceRel] using hr.2
  have h1 := nextVertex_of_cong (f₁ := Face.mk (f₁.vertices.map φ).reverse false) (f₂ := f₂)
    hd_rev hc (List.mem_reverse.mpr (List.mem_map_of_mem ha))
  rw [h1, nextVertex_reverse_eq_prev]
  show nextElem (f₁.vertices.map φ).reverse (f₁.vertices.map φ).getLast! (φ a) =
       φ (nextElem f₁.vertices.reverse f₁.vertices.getLast! a)
  rw [← List.map_reverse]
  have hgl : (f₁.vertices.map φ).getLast! = φ f₁.vertices.getLast! := by
    rw [List.getLast!_eq_getLast?_getD, List.getLast!_eq_getLast?_getD,
        List.getLast?_eq_some_getLast (by intro e; exact hne (List.map_eq_nil_iff.mp e)),
        List.getLast?_eq_some_getLast hne, Option.getD_some, Option.getD_some,
        List.getLast_map]
  rw [hgl]
  exact nextElem_map_inj φ.injective f₁.vertices.reverse f₁.vertices.getLast! a

theorem FaceRel_nextVertices_false {φ : Equiv.Perm Vertex} {f₁ f₂ : Face}
    (hd₁ : f₁.vertices.Nodup) (hr : FaceRel φ false f₁ f₂)
    {v : Vertex} (hv : v ∈ f₁.vertices) :
    ∀ k : Nat, f₂.nextVertices k (φ v) = φ (f₁.nextVertices k v)
  | 0 => rfl
  | k + 1 => by
    simp only [Face.nextVertices]
    rw [FaceRel_nextVertices_false hd₁ hr hv k]
    have hmem : f₁.nextVertices k v ∈ f₁.vertices := by
      induction k with
      | zero => exact hv
      | succ j ih =>
        simp only [Face.nextVertices]
        exact nextVertex_in_face ih
    exact FaceRel_nextVertex_false hd₁ hr hmem

theorem FaceRel_edges_false {φ : Equiv.Perm Vertex} {f₁ f₂ : Face}
    (hd₁ : f₁.vertices.Nodup) (hr : FaceRel φ false f₁ f₂) (a b : Vertex) :
    (a, b) ∈ f₁.edges ↔ (φ a, φ b) ∈ f₂.edges := by
  simp only [Face.edges, Set.mem_setOf_eq]
  constructor
  · rintro ⟨ha, hnv⟩
    refine ⟨(FaceRel_mem_iff hr a).mp ha, ?_⟩
    rw [FaceRel_nextVertex_false hd₁ hr ha, hnv]
  · rintro ⟨ha2, hnv2⟩
    have ha1 : a ∈ f₁.vertices := (FaceRel_mem_iff hr a).mpr ha2
    refine ⟨ha1, ?_⟩
    rw [FaceRel_nextVertex_false hd₁ hr ha1] at hnv2
    exact φ.injective hnv2

theorem FaceRel_edges_true {φ : Equiv.Perm Vertex} {f₁ f₂ : Face}
    (hd₁ : f₁.vertices.Nodup) (hr : FaceRel φ true f₁ f₂) (a b : Vertex) :
    (a, b) ∈ f₁.edges ↔ (φ b, φ a) ∈ f₂.edges := by
  simp only [Face.edges, Set.mem_setOf_eq]
  constructor
  · rintro ⟨ha, hnv⟩
    have hb : b ∈ f₁.vertices := hnv ▸ nextVertex_in_face ha
    refine ⟨(FaceRel_mem_iff hr b).mp hb, ?_⟩
    rw [FaceRel_nextVertex_true hd₁ hr hb]
    have hp : f₁.prevVertex b = a := by
      rw [← hnv]; exact prevElem_nextElem hd₁ ha
    rw [hp]
  · rintro ⟨hb2, hnv2⟩
    have hb1 : b ∈ f₁.vertices := (FaceRel_mem_iff hr b).mpr hb2
    rw [FaceRel_nextVertex_true hd₁ hr hb1] at hnv2
    have hp : f₁.prevVertex b = a := φ.injective hnv2
    have ha1 : a ∈ f₁.vertices := by
      rw [← hp]
      have hne : f₁.vertices ≠ [] := List.ne_nil_of_mem hb1
      have h1 : f₁.prevVertex b ∈ f₁.vertices.getLast! :: f₁.vertices.reverse := nextElem_in
      rcases List.mem_cons.mp h1 with hgl | hrev
      · rw [hgl]; exact getLast!_mem hne
      · exact List.mem_reverse.mp hrev
    refine ⟨ha1, ?_⟩
    rw [← hp]
    exact nextElem_prevElem hd₁ hb1

/-- `PartialIsoWit` preserves graph edges (up to reversal when `m = true`, and
undirectedly in both cases thanks to `edges_sym`). -/
theorem PartialIsoWit.edges_iff {φ : Equiv.Perm Vertex} {m : Bool} {H₁ H₂ : Graph}
    (hw : PartialIsoWit φ m H₁ H₂) (pl₁ : inv H₁) (pl₂ : inv H₂) (a b : Vertex) :
    (a, b) ∈ H₁.edges ↔ (φ a, φ b) ∈ H₂.edges := by
  have h1 : ∀ g : Graph, ∀ x y, (x, y) ∈ g.edges ↔ ∃ f ∈ g.faces, (x, y) ∈ f.edges := by
    intro g x y; simp [Graph.edges]
  rw [h1, h1]
  cases m with
  | false =>
    constructor
    · rintro ⟨f₁, hf₁, he⟩
      obtain ⟨f₂, hf₂, hr⟩ := hw.fwd f₁ hf₁
      exact ⟨f₂, hf₂, (FaceRel_edges_false (minGraphProps3 (inv_mgp pl₁) hf₁) hr a b).mp he⟩
    · rintro ⟨f₂, hf₂, he⟩
      obtain ⟨f₁, hf₁, hr⟩ := hw.bwd f₂ hf₂
      exact ⟨f₁, hf₁, (FaceRel_edges_false (minGraphProps3 (inv_mgp pl₁) hf₁) hr a b).mpr he⟩
  | true =>
    constructor
    · rintro ⟨f₁, hf₁, he⟩
      obtain ⟨f₂, hf₂, hr⟩ := hw.fwd f₁ hf₁
      have hba : (φ b, φ a) ∈ H₂.edges :=
        (h1 H₂ _ _).mpr ⟨f₂, hf₂,
          (FaceRel_edges_true (minGraphProps3 (inv_mgp pl₁) hf₁) hr a b).mp he⟩
      exact (h1 H₂ _ _).mp (minGraphProps10 (inv_mgp pl₂) hba)
    · rintro ⟨f₂, hf₂, he⟩
      have hba : (φ b, φ a) ∈ H₂.edges :=
        minGraphProps10 (inv_mgp pl₂) ((h1 H₂ _ _).mpr ⟨f₂, hf₂, he⟩)
      obtain ⟨f₂', hf₂', he'⟩ := (h1 H₂ _ _).mp hba
      obtain ⟨f₁, hf₁, hr⟩ := hw.bwd f₂' hf₂'
      exact ⟨f₁, hf₁, (FaceRel_edges_true (minGraphProps3 (inv_mgp pl₁) hf₁) hr a b).mpr he'⟩

theorem PartialIsoWit.neighbors_iff {φ : Equiv.Perm Vertex} {m : Bool} {H₁ H₂ : Graph}
    (hw : PartialIsoWit φ m H₁ H₂) (pl₁ : inv H₁) (pl₂ : inv H₂)
    {a : Vertex} (ha : a ∈ H₁.vertices) (b : Vertex) :
    b ∈ neighbors H₁ a ↔ φ b ∈ neighbors H₂ (φ a) := by
  have ha2 : φ a ∈ H₂.vertices := List.mem_range.mpr (hw.maps_lt a (List.mem_range.mp ha))
  rw [neighbors_edges (inv_mgp pl₁) ha, neighbors_edges (inv_mgp pl₂) ha2]
  exact hw.edges_iff pl₁ pl₂ a b

/-- `between` on a `Nodup` list is invariant under `rotate_to` to `a`, and commutes with
injective maps and reversal. -/
theorem between_eq_of_cong {vs₁ vs₂ : List Vertex} (hd₁ : vs₁.Nodup)
    (hc : cong vs₁ vs₂) {a b : Vertex} (ha : a ∈ vs₁) (hb : b ∈ vs₁) :
    between vs₂ a b = between vs₁ a b := by
  have hmem2a : a ∈ vs₂ := (cong_mem hc).mp ha
  have hmem2b : b ∈ vs₂ := (cong_mem hc).mp hb
  have hd2 : vs₂.Nodup := (cong_distinct hc).mp hd₁
  have hrot_eq : rotate_to vs₂ a = rotate_to vs₁ a := by
    have hc2 : cong vs₁ (rotate_to vs₂ a) := cong_trans hc (cong_rotate_to hmem2a)
    obtain ⟨k, hk⟩ := hc2
    have hhead : vs₁.rotate k = a :: ((splitAt a vs₂).2 ++ (splitAt a vs₂).1) := by
      rw [← hk]; rfl
    rw [hk]
    exact rotate_eq_rotate_to_of_cons hd₁ ha hhead
  -- `between vs a b` equals `(splitAt b (rotate_to vs a).tail).1`!
  have hsp_eq : ∀ (b : Vertex) (u w : List Vertex), b ∉ u → (splitAt b (u ++ b :: w)).1 = u := by
    intro b u w hnu
    unfold splitAt
    have aux : ∀ acc l, b ∉ l → (splitAtRec b acc (l ++ b :: w)).1 = acc ++ l := by
      intro acc l hnl
      induction l generalizing acc with
      | nil => simp [splitAtRec]
      | cons z zs ih =>
        simp only [List.cons_append, splitAtRec]
        have hzb : z ≠ b := fun e => hnl (e ▸ List.mem_cons_self)
        rw [if_neg (beq_ne_true_of_ne hzb)]
        rw [ih (acc ++ [z]) (fun hm => hnl (List.mem_cons_of_mem _ hm))]
        simp
    simpa using aux [] u hnu
  have hsp_not_mem : ∀ (b : Vertex) (l : List Vertex), b ∈ l → b ∉ (splitAt b l).1 := by
    intro b l hl
    unfold splitAt
    have aux : ∀ acc rest, b ∉ acc → b ∈ rest → b ∉ (splitAtRec b acc rest).1 := by
      intro acc rest hna hbr
      induction rest generalizing acc with
      | nil => simp at hbr
      | cons z zs ih =>
        unfold splitAtRec
        by_cases hzb : z = b
        · subst hzb; simp [hna]
        · rw [if_neg (beq_ne_true_of_ne hzb)]
          have hbr' : b ∈ zs := (List.mem_cons.mp hbr).resolve_left (Ne.symm hzb)
          exact ih (acc ++ [z]) (by simp [hna, Ne.symm hzb]) hbr'
    exact aux [] l (by simp) hl
  have hbet : ∀ (vs : List Vertex), vs.Nodup → a ∈ vs → b ∈ vs →
      between vs a b = (splitAt b ((splitAt a vs).2 ++ (splitAt a vs).1)).1 := by
    intro vs hd hav hbv
    unfold between
    obtain ⟨p, q, hpq⟩ : ∃ p q, (p, q) = splitAt a vs := ⟨_, _, rfl⟩
    have h1 : (splitAt a vs).1 = p := congrArg Prod.fst hpq.symm
    have h2 : (splitAt a vs).2 = q := congrArg Prod.snd hpq.symm
    have hsplit_app : ∀ (xs ys : List Vertex),
        (splitAt b (xs ++ ys)).1 =
          if b ∈ xs then (splitAt b xs).1 else xs ++ (splitAt b ys).1 := by
      intro xs ys
      by_cases hbx : b ∈ xs
      · rw [if_pos hbx]
        obtain ⟨u, v, huv⟩ : ∃ u v, (u, v) = splitAt b xs := ⟨_, _, rfl⟩
        have hu1 : (splitAt b xs).1 = u := congrArg Prod.fst huv.symm
        have hxs : xs = u ++ b :: v := splitAt_split hbx huv
        have hnbu : b ∉ u := hu1 ▸ hsp_not_mem b xs hbx
        rw [hu1]
        have htot : xs ++ ys = u ++ b :: (v ++ ys) := by rw [hxs]; simp
        rw [htot, hsp_eq b u (v ++ ys) hnbu]
      · rw [if_neg hbx]
        unfold splitAt
        have aux : ∀ acc l, b ∉ l →
            (splitAtRec b acc (l ++ ys)).1 = acc ++ l ++ (splitAtRec b [] ys).1 := by
          intro acc l hnl
          induction l generalizing acc with
          | nil =>
            simp only [List.nil_append, List.append_nil]
            have aux2 : ∀ a1 r, (splitAtRec b a1 r).1 = a1 ++ (splitAtRec b [] r).1 := by
              intro a1 r
              induction r generalizing a1 with
              | nil => simp [splitAtRec]
              | cons z zs ih2 =>
                simp only [splitAtRec]
                split
                · simp
                · rw [ih2 (a1 ++ [z]), List.nil_append, ih2 [z]]; simp
            exact aux2 acc ys
          | cons z zs ih =>
            simp only [List.cons_append, splitAtRec]
            have hzb : z ≠ b := fun e => hnl (e ▸ List.mem_cons_self)
            rw [if_neg (beq_ne_true_of_ne hzb)]
            rw [ih (acc ++ [z]) (fun hm => hnl (List.mem_cons_of_mem _ hm))]
            simp
        simpa using aux [] xs hbx
    rw [h1, h2, hsplit_app q p, ← hpq]
    by_cases hbq : b ∈ q
    · simp [hbq]
    · simp [hbq]
  rw [hbet vs₂ hd2 hmem2a hmem2b, hbet vs₁ hd₁ ha hb]
  have htail : (rotate_to vs₂ a).tail = (rotate_to vs₁ a).tail := congrArg List.tail hrot_eq
  simpa [rotate_to] using congrArg (fun l => (splitAt b l).1) htail

theorem between_map_inj {φ : Equiv.Perm Vertex} {vs : List Vertex} (a b : Vertex) :
    between (vs.map φ) (φ a) (φ b) = (between vs a b).map φ := by
  have hsp : ∀ (x : Vertex) (l : List Vertex),
      splitAt (φ x) (l.map φ) = ((splitAt x l).1.map φ, (splitAt x l).2.map φ) := by
    intro x l
    unfold splitAt
    have aux : ∀ acc rest,
        splitAtRec (φ x) (acc.map φ) (rest.map φ) =
          ((splitAtRec x acc rest).1.map φ, (splitAtRec x acc rest).2.map φ) := by
      intro acc rest
      induction rest generalizing acc with
      | nil => simp [splitAtRec]
      | cons z zs ih =>
        simp only [List.map_cons, splitAtRec]
        by_cases hzx : z = x
        · subst hzx; simp
        · have h1 : (z == x) = false := beq_eq_false_iff_ne.mpr hzx
          have h2 : (φ z == φ x) = false := beq_eq_false_iff_ne.mpr (fun e => hzx (φ.injective e))
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
          have := ih (acc ++ [z])
          simpa [List.map_append] using this
    simpa using aux [] l
  unfold between
  rw [hsp a vs]
  simp only []
  by_cases hmem : b ∈ (splitAt a vs).2
  · simp [hmem, hsp b]
  · simp [hmem, hsp b]

theorem between_reverse_eq {vs : List Vertex} (hd : vs.Nodup)
    {a b : Vertex} (ha : a ∈ vs) (hb : b ∈ vs) (hab : a ≠ b) :
    between vs.reverse b a = (between vs a b).reverse := by
  have hrot : cong vs (rotate_to vs a) := cong_rotate_to ha
  have hmem_b : b ∈ (splitAt a vs).2 ++ (splitAt a vs).1 := by
    have hb' := (cong_mem hrot).mp hb
    rw [rotate_to] at hb'
    exact (List.mem_cons.mp hb').resolve_left hab.symm
  obtain ⟨u, v, huv⟩ : ∃ u v, (u, v) = splitAt b ((splitAt a vs).2 ++ (splitAt a vs).1) := ⟨_, _, rfl⟩
  have hsp : (splitAt a vs).2 ++ (splitAt a vs).1 = u ++ b :: v := splitAt_split hmem_b huv
  have hr_eq : rotate_to vs a = a :: (u ++ b :: v) := by
    unfold rotate_to
    show a :: ((splitAt a vs).2 ++ (splitAt a vs).1) = a :: (u ++ b :: v)
    rw [hsp]
  have hc1 : cong vs (a :: (u ++ b :: v)) := hr_eq ▸ hrot
  have hc2 : cong vs.reverse (a :: (u ++ b :: v)).reverse := list_cong_rev_iff.mpr hc1
  have hrev_form : (a :: (u ++ b :: v)).reverse = v.reverse ++ [b] ++ u.reverse ++ [a] := by
    simp [List.reverse_append]
  have hd_form : (a :: (u ++ b :: v)).Nodup := (cong_distinct hc1).mp hd
  have hsp_eq : ∀ (x : Vertex) (l w : List Vertex), x ∉ l → (splitAt x (l ++ x :: w)).1 = l := by
    intro x l w hnl
    unfold splitAt
    have aux : ∀ acc r, x ∉ r → (splitAtRec x acc (r ++ x :: w)).1 = acc ++ r := by
      intro acc r hnr
      induction r generalizing acc with
      | nil => simp [splitAtRec]
      | cons z zs ih =>
        simp only [List.cons_append, splitAtRec]
        have hzx : z ≠ x := fun e => hnr (e ▸ List.mem_cons_self)
        rw [if_neg (beq_ne_true_of_ne hzx)]
        rw [ih (acc ++ [z]) (fun hm => hnr (List.mem_cons_of_mem _ hm))]
        simp
    simpa using aux [] l hnl
  have hbet1 : between vs a b = u := by
    rw [← between_eq_of_cong hd hc1 ha hb]
    have hnb : b ∉ u := by
      intro hm
      have h1 := (List.nodup_cons.mp hd_form).2
      exact (List.nodup_append.mp h1).2.2 b hm b List.mem_cons_self rfl
    unfold between
    rw [splitAt_self_cons]
    have hbu : (u ++ b :: v).contains b = true := List.contains_iff_mem.mpr (by simp)
    simp only [hbu, ↓reduceIte]
    exact hsp_eq b u v hnb
  have hbet2 : between vs.reverse b a = u.reverse := by
    have hc3 : cong vs.reverse (b :: (u.reverse ++ a :: v.reverse)) := by
      refine cong_trans hc2 ?_
      rw [hrev_form]
      refine ⟨v.reverse.length, ?_⟩
      have hlen : v.reverse.length ≤ (v.reverse ++ [b] ++ u.reverse ++ [a]).length := by simp
      rw [List.rotate_eq_drop_append_take hlen]
      simp
    rw [← between_eq_of_cong (List.nodup_reverse.mpr hd) hc3
      (List.mem_reverse.mpr hb) (List.mem_reverse.mpr ha)]
    have hna : a ∉ u.reverse := by
      intro hm
      have hm' : a ∈ u := List.mem_reverse.mp hm
      exact (List.nodup_cons.mp hd_form).1 (List.mem_append_left _ hm')
    unfold between
    rw [splitAt_self_cons]
    have hau : (u.reverse ++ a :: v.reverse).contains a = true := List.contains_iff_mem.mpr (by simp)
    simp only [hau, ↓reduceIte]
    exact hsp_eq a u.reverse v.reverse hna
  rw [hbet1, hbet2]

theorem FaceRel_directedLength_false {φ : Equiv.Perm Vertex} {f₁ f₂ : Face}
    (hd₁ : f₁.vertices.Nodup) (hr : FaceRel φ false f₁ f₂)
    {a b : Vertex} (ha : a ∈ f₁.vertices) (hb : b ∈ f₁.vertices) :
    directedLength f₂ (φ a) (φ b) = directedLength f₁ a b := by
  unfold directedLength
  by_cases hab : a = b
  · subst hab; simp
  · have hne1 : (a == b) = false := beq_eq_false_iff_ne.mpr hab
    have hne2 : (φ a == φ b) = false := beq_eq_false_iff_ne.mpr (fun e => hab (φ.injective e))
    simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
    have hc : cong (f₁.vertices.map φ) f₂.vertices := by simpa [FaceRel] using hr.2
    rw [between_eq_of_cong (hd₁.map φ.injective) hc
      (List.mem_map_of_mem ha) (List.mem_map_of_mem hb),
      between_map_inj, List.length_map]

theorem FaceRel_directedLength_true {φ : Equiv.Perm Vertex} {f₁ f₂ : Face}
    (hd₁ : f₁.vertices.Nodup) (hr : FaceRel φ true f₁ f₂)
    {a b : Vertex} (ha : a ∈ f₁.vertices) (hb : b ∈ f₁.vertices) :
    directedLength f₂ (φ b) (φ a) = directedLength f₁ a b := by
  unfold directedLength
  by_cases hab : a = b
  · subst hab; simp
  · have hne1 : (a == b) = false := beq_eq_false_iff_ne.mpr hab
    have hne2 : (φ b == φ a) = false := beq_eq_false_iff_ne.mpr (fun e => hab (φ.injective e).symm)
    simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
    have hc : cong (f₁.vertices.map φ).reverse f₂.vertices := by simpa [FaceRel] using hr.2
    rw [between_eq_of_cong (List.nodup_reverse.mpr (hd₁.map φ.injective)) hc
      (List.mem_reverse.mpr (List.mem_map_of_mem hb))
      (List.mem_reverse.mpr (List.mem_map_of_mem ha)),
      between_reverse_eq (hd₁.map φ.injective)
      (List.mem_map_of_mem ha) (List.mem_map_of_mem hb)
      (fun e => hab (φ.injective e)),
      between_map_inj, List.length_reverse, List.length_map]

/-! ### Soundness of `checkPartialIsoWitness` -/

theorem rotateList_eq_rotate {α : Type _} (xs : List α) (n : Nat) :
    rotateList xs n = xs.rotate n := by
  unfold rotateList
  cases xs with
  | nil => simp
  | cons x xs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact List.rotate_eq_drop_append_take_mod.symm

theorem allLt_iff {bound : Nat} {xs : List Nat} :
    allLt bound xs = true ↔ ∀ x ∈ xs, x < bound := by
  induction xs with
  | nil => simp [allLt]
  | cons x xs ih =>
    simp only [allLt, Bool.and_eq_true, Nat.blt_eq, ih, List.mem_cons]
    constructor
    · rintro ⟨hx, hxs⟩ y (rfl | hy)
      · exact hx
      · exact hxs y hy
    · intro h
      exact ⟨h x (Or.inl rfl), fun y hy => h y (Or.inr hy)⟩

/-- Construct an `Equiv.Perm Nat` from a permutation list `perm` of `[0 ..< perm.length]`. -/
noncomputable def permOfList (perm : List Nat) (hnd : perm.Nodup)
    (hlt : ∀ x ∈ perm, x < perm.length) : Equiv.Perm Nat := by
  let f : Nat → Nat := fun v => if v < perm.length then perm.getD v 0 else v
  have hmaps : ∀ v < perm.length, f v < perm.length := by
    intro v hv
    simp only [f, if_pos hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
    exact hlt _ (List.getElem_mem hv)
  have hinj_range : Set.InjOn f {v | v < perm.length} := by
    intro a ha b hb hab
    simp only [Set.mem_setOf_eq] at ha hb
    simp only [f, if_pos ha, if_pos hb] at hab
    exact injOn_getD_of_nodup hnd ha hb hab
  have hsurj_range := surj_range_of_inj hmaps hinj_range
  have hinj : Function.Injective f := by
    intro a b hab
    by_cases ha : a < perm.length <;> by_cases hb : b < perm.length
    · exact hinj_range ha hb hab
    · have hfa := hmaps a ha
      have hfb : f b = b := if_neg hb
      rw [hfb] at hab
      omega
    · have hfb := hmaps b hb
      have hfa : f a = a := if_neg ha
      rw [hfa] at hab
      omega
    · simp only [f, if_neg ha, if_neg hb] at hab
      exact hab
  have hsurj : Function.Surjective f := by
    intro w
    by_cases hw : w < perm.length
    · obtain ⟨v, _, hv⟩ := hsurj_range w hw
      exact ⟨v, hv⟩
    · exact ⟨w, by simp [f, hw]⟩
  exact Equiv.ofBijective f ⟨hinj, hsurj⟩

theorem permOfList_apply_lt {perm : List Nat} (hnd : perm.Nodup)
    (hlt : ∀ x ∈ perm, x < perm.length) {v : Nat} (hv : v < perm.length) :
    permOfList perm hnd hlt v = perm.getD v 0 := by
  simp [permOfList, hv]

theorem checkFaceMapAux_sound {n₁ : Nat} {perm : List Nat} {mirror : Bool}
    {fs₂ fs₁ : List Face} {fmap : List (Nat × Nat)}
    {φ : Equiv.Perm Vertex}
    (hφ : ∀ v < n₁, φ v = perm.getD v 0)
    (h : checkFaceMapAux n₁ perm mirror fs₂ fs₁ fmap = true) :
    ∃ hlen : fs₁.length = fmap.length,
    ∀ (i : Nat) (hi : i < fs₁.length),
      let (j, _) := fmap[i]'(hlen ▸ hi)
      ∃ (hj : j < fs₂.length), FaceRel φ mirror (fs₁[i]'hi) (fs₂[j]'hj) := by
  induction fs₁ generalizing fmap with
  | nil =>
    cases fmap with
    | nil => exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | cons _ _ => simp [checkFaceMapAux] at h
  | cons f₁ rest₁ ih =>
    cases fmap with
    | nil => simp [checkFaceMapAux] at h
    | cons p restMap =>
      obtain ⟨j, rot⟩ := p
      simp only [checkFaceMapAux] at h
      cases hget : listGetOpt fs₂ j with
      | none => rw [hget] at h; simp at h
      | some f₂ =>
        rw [hget] at h
        dsimp only at h
        cases hfin : (f₁.isFinal != f₂.isFinal) with
        | true => rw [hfin] at h; simp at h
        | false =>
          rw [hfin] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hfin_eq : f₁.isFinal = f₂.isFinal := by
            cases a : f₁.isFinal <;> cases b : f₂.isFinal <;> simp_all
          cases hm : mapFacePerm n₁ perm f₁.vertices with
          | none => rw [hm] at h; simp at h
          | some mapped =>
            rw [hm] at h
            dsimp only at h
            cases hreq : listNatEq (rotateList (if mirror then mapped.reverse else mapped) rot) f₂.vertices with
            | false => rw [hreq] at h; simp at h
            | true =>
              rw [hreq] at h
              simp only [↓reduceIte] at h
              obtain ⟨hlen, hrest⟩ := ih h
              obtain ⟨hvlt, hmap_eq⟩ := mapFacePerm_sound hm
              have hmap_φ : mapped = f₁.vertices.map φ := by
                rw [hmap_eq]
                refine List.map_congr_left ?_
                intro v hv
                exact (hφ v (hvlt v hv)).symm
              have hrot_eq : ((if mirror then (f₁.vertices.map φ).reverse else f₁.vertices.map φ).rotate rot) = f₂.vertices := by
                have h1 := (listNatEq_iff _ _).mp hreq
                rw [rotateList_eq_rotate, hmap_φ] at h1
                exact h1
              have hj_lt : j < fs₂.length ∧ fs₂[j]? = some f₂ := by
                clear h ih hrest
                induction fs₂ generalizing j with
                | nil => simp [listGetOpt] at hget
                | cons x xs ih2 =>
                  cases j with
                  | zero =>
                    simp only [listGetOpt, Option.some.injEq] at hget
                    subst hget
                    exact ⟨Nat.zero_lt_succ _, by simp⟩
                  | succ k =>
                    simp only [listGetOpt] at hget
                    obtain ⟨hk, heq⟩ := ih2 k hget
                    exact ⟨Nat.succ_lt_succ hk, by simpa using heq⟩
              refine ⟨by simp [hlen], ?_⟩
              intro i hi
              cases i with
              | zero =>
                refine ⟨hj_lt.1, ?_⟩
                have hf2_eq : fs₂[j]'hj_lt.1 = f₂ := by
                  have := hj_lt.2
                  rw [List.getElem?_eq_getElem hj_lt.1] at this
                  exact Option.some.inj this
                rw [hf2_eq]
                exact ⟨hfin_eq, ⟨rot, hrot_eq.symm⟩⟩
              | succ k =>
                exact hrest k (Nat.lt_of_succ_lt_succ hi)

theorem checkPartialIsoWitness_sound {H₁ H₂ : Graph} {perm : List Nat}
    {faceMap : List (Nat × Nat)} {mirror : Bool}
    (h : checkPartialIsoWitness H₁ H₂ perm faceMap mirror = true) :
    PartialIso H₁ H₂ := by
  unfold checkPartialIsoWitness at h
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hcnt, hplen⟩, hpnd⟩, hplt⟩, hflen⟩, hfmlen⟩, ⟨⟨hfind, hfilt⟩, hfmap⟩⟩ := h
  have hnd_perm : perm.Nodup := nodupNat_sound hpnd
  have hlt_perm : ∀ x ∈ perm, x < perm.length := by
    intro x hx
    rw [hplen, hcnt]
    exact allLt_iff.mp hplt x hx
  let φ : Equiv.Perm Vertex := permOfList perm hnd_perm hlt_perm
  have hφ_lt : ∀ v < H₁.countVertices, φ v = perm.getD v 0 := fun v hv =>
    permOfList_apply_lt hnd_perm hlt_perm (hplen.symm ▸ hv)
  have hmaps_lt : ∀ v < H₁.countVertices, φ v < H₂.countVertices := by
    intro v hv
    rw [hφ_lt v hv]
    have hv' : v < perm.length := hplen.symm ▸ hv
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv', Option.getD_some]
    exact allLt_iff.mp hplt _ (List.getElem_mem hv')
  obtain ⟨hlen_eq, hcheck⟩ := checkFaceMapAux_sound hφ_lt hfmap
  -- `faceMap.map Prod.fst` is a permutation of `[0 ..< H₂.faces.length]`
  have hnd_fi : (faceMap.map Prod.fst).Nodup := nodupNat_sound hfind
  have hlt_fi : ∀ j ∈ faceMap.map Prod.fst, j < H₂.faces.length := allLt_iff.mp hfilt
  have hsurj_fi : ∀ j < H₂.faces.length, ∃ (i : Nat) (_hi : i < H₁.faces.length),
      (faceMap[i]'(by omega)).1 = j := by
    let idxFn : Nat → Nat := fun i => (faceMap.map Prod.fst).getD i 0
    have hm : ∀ i < H₂.faces.length, idxFn i < H₂.faces.length := by
      intro i hi
      have hi' : i < (faceMap.map Prod.fst).length := by simp [hfmlen, hflen, hi]
      simp only [idxFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      exact hlt_fi _ (List.getElem_mem hi')
    have hi_inj : Set.InjOn idxFn {i | i < H₂.faces.length} := by
      intro a ha b hb hab
      have ha' : a < (faceMap.map Prod.fst).length := by simp only [Set.mem_setOf_eq] at ha; simp [hfmlen, hflen, ha]
      have hb' : b < (faceMap.map Prod.fst).length := by simp only [Set.mem_setOf_eq] at hb; simp [hfmlen, hflen, hb]
      exact injOn_getD_of_nodup hnd_fi ha' hb' hab
    intro j hj
    obtain ⟨i, hi, hidx⟩ := surj_range_of_inj hm hi_inj j hj
    refine ⟨i, by omega, ?_⟩
    have hi' : i < (faceMap.map Prod.fst).length := by simp [hfmlen, hflen, hi]
    simp only [idxFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
      Option.getD_some, List.getElem_map] at hidx
    exact hidx
  refine ⟨φ, mirror, ⟨hcnt, hmaps_lt, ?_, ?_⟩⟩
  · intro f₁ hf₁
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf₁
    obtain ⟨hj, hrel⟩ := hcheck i hi
    exact ⟨H₂.faces[(faceMap[i]'(by omega)).1]'hj, List.getElem_mem hj, hrel⟩
  · intro f₂ hf₂
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf₂
    obtain ⟨i, hi, hij⟩ := hsurj_fi j hj
    obtain ⟨hj', hrel⟩ := hcheck i hi
    refine ⟨H₁.faces[i]'hi, List.getElem_mem hi, ?_⟩
    have hfeq : H₂.faces[(faceMap[i]'(by omega)).1]'hj' = H₂.faces[j]'hj := by
      congr 1
    rwa [← hfeq]

end Kepler.Graphs.IsoDag

