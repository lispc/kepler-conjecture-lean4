/-
  Part 2/2 of `Kepler.Text.Hypermap`, split verbatim from
  `Kepler/Text/Hypermap.lean` @ HEAD 004237b6 (module refactor lane refactor-c1b).
  No statement, definition or proof body was edited; only file layout.  Imports Part01.
-/
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Card.Arithmetic

import Kepler.Text.Hypermap.Part01

namespace Kepler.Text

/-! ## 面集合（`hypermap.hl`:10003–10276） -/

namespace Loop

/-- `Loop` 的外延性：dart 集合与环映射决定环（证明字段由 `Subsingleton` 闭合）。 -/
theorem ext {α : Type*} [DecidableEq α] {L1 L2 : Loop α}
    (hd : L1.darts = L2.darts) (hm : L1.map = L2.map) : L1 = L2 := by
  obtain ⟨d1, m1, p1, c1⟩ := L1
  obtain ⟨d2, m2, p2, c2⟩ := L2
  subst hd
  subst hm
  congr 1

end Loop

/-- `res`（限制）的置换版：`p` 在 `s` 上封闭（双向）时 `res p s` 是置换。
（`hypermap.hl`:10007 `face_map_restrict` 的 `Equiv.Perm` 形式。） -/
def resPerm {α : Type*} [DecidableEq α] (p : Equiv.Perm α) (s : Finset α)
    (hcl : ∀ x ∈ s, p x ∈ s) (hcl' : ∀ x ∈ s, p.symm x ∈ s) : Equiv.Perm α where
  toFun := res p s
  invFun := res p.symm s
  left_inv x := by
    by_cases hx : x ∈ s
    · rw [res_apply_of_mem hx, res_apply_of_mem (hcl x hx), Equiv.symm_apply_apply]
    · rw [res_apply_of_not_mem hx, res_apply_of_not_mem hx]
  right_inv y := by
    by_cases hy : y ∈ s
    · rw [res_apply_of_mem hy, res_apply_of_mem (hcl' y hy), Equiv.apply_symm_apply]
    · rw [res_apply_of_not_mem hy, res_apply_of_not_mem hy]

namespace Hypermap

variable {α : Type*} [DecidableEq α] {x y z : α}

/-- 面作为 Finset（`Set.Finite.toFinset`）。 -/
noncomputable def faceFinset (H : Hypermap α) (x : α) : Finset α :=
  (orbitMap_finite H.faceMap_permutes x).toFinset

theorem mem_faceFinset (H : Hypermap α) (x y : α) :
    y ∈ H.faceFinset x ↔ y ∈ H.face x :=
  Set.Finite.mem_toFinset _

theorem faceFinset_coe (H : Hypermap α) (x : α) :
    ↑(H.faceFinset x) = H.face x :=
  Set.Finite.coe_toFinset _

theorem faceMap_mem_faceFinset (H : Hypermap α) (x : α) :
    ∀ y ∈ H.faceFinset x, H.faceMap y ∈ H.faceFinset x := by
  intro y hy
  rw [H.mem_faceFinset] at hy ⊢
  have h1 : H.faceMap y ∈ orbitMap H.faceMap y := apply_mem_orbitMap _ _
  rwa [orbitMap_eq_of_mem H.faceMap_permutes hy] at h1

theorem faceMap_symm_mem_faceFinset (H : Hypermap α) (x : α) :
    ∀ y ∈ H.faceFinset x, H.faceMap.symm y ∈ H.faceFinset x := by
  intro y hy
  rw [H.mem_faceFinset] at hy ⊢
  have h1 : H.faceMap.symm y ∈ orbitMap H.faceMap.symm y := apply_mem_orbitMap _ _
  rwa [PermutesOn.orbitMap_symm H.faceMap_permutes,
    orbitMap_eq_of_mem H.faceMap_permutes hy] at h1

/-- `hypermap.hl`:10053 `loop_of_face`。 -/
noncomputable def loopOfFace (H : Hypermap α) (x : α) : Loop α where
  darts := H.faceFinset x
  map := resPerm H.faceMap (H.faceFinset x) (H.faceMap_mem_faceFinset x)
    (H.faceMap_symm_mem_faceFinset x)
  map_permutes := fun y hy => res_apply_of_not_mem hy
  cyclic := by
    refine ⟨x, (H.mem_faceFinset x x).mpr (mem_orbitMap_self _ _), ?_⟩
    have hpow : ∀ n : ℕ, ((resPerm H.faceMap (H.faceFinset x)
        (H.faceMap_mem_faceFinset x) (H.faceMap_symm_mem_faceFinset x)) ^ n) x =
        (H.faceMap ^ n) x := by
      intro n
      induction n with
      | zero => rw [pow_zero, pow_zero]
      | succ k ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
        show res H.faceMap (H.faceFinset x) ((H.faceMap ^ k) x) =
          H.faceMap ((H.faceMap ^ k) x)
        exact res_apply_of_mem ((H.mem_faceFinset x _).mpr (pow_apply_mem_orbitMap _ _ _))
    rw [orbitMap_eq_of_pow_apply_eq _ _ x hpow]
    exact (Set.Finite.coe_toFinset (orbitMap_finite H.faceMap_permutes x)).symm

/-- `hypermap.hl`:10057 `loop_of_face_rep`。 -/
theorem loopOfFace_darts (H : Hypermap α) (x : α) :
    ↑(H.loopOfFace x).darts = H.face x := by
  show ↑(H.faceFinset x) = H.face x
  exact Set.Finite.coe_toFinset _

/-- `hypermap.hl`:10065 `lemma_inverse_res`。 -/
theorem loopOfFace_invMap_apply (H : Hypermap α) {x y : α} (hy : y ∈ H.face x) :
    (H.loopOfFace x).invMap y = H.faceMap.symm y := by
  show res H.faceMap.symm (H.faceFinset x) y = H.faceMap.symm y
  exact res_apply_of_mem ((H.mem_faceFinset x y).mpr hy)

/-- `hypermap.hl`:10043 `power_res_face_map`（归纳证明已含于 `loopOfFace` 的
`cyclic` 字段；此处单列备用）。 -/
theorem loopOfFace_map_pow_apply (H : Hypermap α) {x y : α} (hy : y ∈ H.face x)
    (n : ℕ) : ((H.loopOfFace x).map ^ n) y = (H.faceMap ^ n) y := by
  induction n with
  | zero => rw [pow_zero, pow_zero]
  | succ k ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    show res H.faceMap (H.faceFinset x) ((H.faceMap ^ k) y) =
      H.faceMap ((H.faceMap ^ k) y)
    have hmem : (H.faceMap ^ k) y ∈ H.faceFinset x := by
      rw [H.mem_faceFinset]
      have h1 : (H.faceMap ^ k) y ∈ orbitMap H.faceMap y := pow_apply_mem_orbitMap _ _ _
      rwa [orbitMap_eq_of_mem H.faceMap_permutes hy] at h1
    exact res_apply_of_mem hmem

/-- `hypermap.hl`:10096 `loop_of_face_lemma`。 -/
theorem loopOfFace_isLoop (H : Hypermap α) (x : α) :
    Loop.IsLoopOf H (H.loopOfFace x) := by
  intro y hy
  have h1 : (H.loopOfFace x).map y = H.faceMap y := by
    show res H.faceMap (H.faceFinset x) y = H.faceMap y
    exact res_apply_of_mem hy
  rw [h1]
  exact Or.inl rfl

/-- `hypermap.hl`:10103 `lemma_edge_nondegenerate`。 -/
theorem edgeNondegenerate_iff (H : Hypermap α) :
    H.EdgeNondegenerate ↔ ∀ x ∈ H.darts, H.faceMap x ≠ H.nodeMap.symm x := by
  have hE : ∀ x, H.edgeMap x = ((H.nodeMap * H.faceMap)⁻¹) x := by
    intro x
    rw [show H.edgeMap = (H.nodeMap * H.faceMap)⁻¹ from by
      rw [← H.inverse_hypermap_maps.1, inv_inv]]
  have key : ∀ x, H.edgeMap x = x ↔ H.faceMap x = H.nodeMap.symm x := by
    intro x
    rw [hE]
    constructor
    · intro h
      have h2 : (H.nodeMap * H.faceMap) x = x := by
        have e2 : (H.nodeMap * H.faceMap) (((H.nodeMap * H.faceMap)⁻¹) x) = x :=
          Equiv.apply_symm_apply _ _
        rw [h] at e2
        exact e2
      rw [Equiv.Perm.mul_apply] at h2
      exact (H.nodeMap_inverse_representation (H.faceMap x) x).mp h2.symm
    · intro h
      have h2 : (H.nodeMap * H.faceMap) x = x := by
        rw [Equiv.Perm.mul_apply, h]
        exact Equiv.apply_symm_apply _ _
      calc ((H.nodeMap * H.faceMap)⁻¹) x
          = ((H.nodeMap * H.faceMap)⁻¹) ((H.nodeMap * H.faceMap) x) := by rw [h2]
        _ = x := Equiv.symm_apply_apply _ _
  constructor
  · intro h x' hx hcon
    exact h x' hx ((key x').mpr hcon)
  · intro h x' hx hcon
    exact h x' hx ((key x').mp hcon)

/-- `loopOfFace` 在同一张面上不变（`lemma_face_identity` 的提升版）。 -/
theorem loopOfFace_congr (H : Hypermap α) {x y : α} (h : H.face x = H.face y) :
    H.loopOfFace x = H.loopOfFace y := by
  apply Loop.ext
  · show H.faceFinset x = H.faceFinset y
    apply Finset.coe_inj.mp
    rw [H.faceFinset_coe, H.faceFinset_coe, h]
  · apply Equiv.ext_iff.mpr
    intro z
    show res H.faceMap (H.faceFinset x) z = res H.faceMap (H.faceFinset y) z
    by_cases hz : z ∈ H.faceFinset x
    · have hz' : z ∈ H.faceFinset y := by
        rw [H.mem_faceFinset] at hz ⊢
        rwa [h] at hz
      rw [res_apply_of_mem hz, res_apply_of_mem hz']
    · have hz' : z ∉ H.faceFinset y := by
        rw [H.mem_faceFinset] at hz ⊢
        rwa [h] at hz
      rw [res_apply_of_not_mem hz, res_apply_of_not_mem hz']

/-- `hypermap.hl`:10055 `face_collection`。 -/
def faceCollection (H : Hypermap α) : Set (Loop α) :=
  {L | ∃ x ∈ H.darts, L = H.loopOfFace x}

/-- `hypermap.hl`:10106 `normal_face_collection`。 -/
theorem isNormalFamily_faceCollection (H : Hypermap α)
    (h2 : ∀ x ∈ H.darts, ∃ y ∈ H.darts, y ∈ H.face x ∧ H.node x ≠ H.node y) :
    H.IsNormalFamily (H.faceCollection) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L hL
    obtain ⟨x, hx, rfl⟩ := hL
    refine ⟨H.loopOfFace_isLoop x, x, hx, ?_⟩
    exact (H.mem_faceFinset x x).mpr (mem_orbitMap_self _ _)
  · intro L hL
    obtain ⟨x, hx, rfl⟩ := hL
    obtain ⟨y, hyd, hyf, hne⟩ := h2 x hx
    refine ⟨x, (H.mem_faceFinset x x).mpr (mem_orbitMap_self _ _), y,
      (H.mem_faceFinset x y).mpr hyf, hne⟩
  · -- 共享 dart 的面环相等
    intro L1 h1 L2 h2' x' hx1 hx2
    obtain ⟨y, hy, rfl⟩ := h1
    obtain ⟨z, hz, rfl⟩ := h2'
    have hfy : x' ∈ H.face y := (H.mem_faceFinset y x').mp hx1
    have hfz : x' ∈ H.face z := (H.mem_faceFinset z x').mp hx2
    have hf : H.face y = H.face z :=
      (H.face_eq_of_mem hfy).trans (H.face_eq_of_mem hfz).symm
    exact H.loopOfFace_congr hf
  · -- node 闭包
    intro L hL x' y' hx' hy'
    obtain ⟨z, hz, rfl⟩ := hL
    have hx'd : x' ∈ H.darts :=
      H.face_subset_darts hz ((H.mem_faceFinset z x').mp hx')
    have hy'd : y' ∈ H.darts := H.node_subset_darts hx'd hy'
    refine ⟨H.loopOfFace y', ⟨y', hy'd, rfl⟩, ?_⟩
    exact (H.mem_faceFinset y' y').mpr (mem_orbitMap_self _ _)

/-- `hypermap.hl`:10160 `lemma_support_face_collection`。 -/
theorem dartsOfFamily_faceCollection (H : Hypermap α) :
    dartsOfFamily (H.faceCollection) = ↑H.darts := by
  ext y
  constructor
  · rintro ⟨L, hL, hy⟩
    obtain ⟨x, hx, rfl⟩ := hL
    exact H.face_subset_darts hx ((H.mem_faceFinset x y).mp hy)
  · intro hy
    exact ⟨H.loopOfFace y, ⟨y, Finset.mem_coe.mp hy, rfl⟩,
      (H.mem_faceFinset y y).mpr (mem_orbitMap_self _ _)⟩

/-- `hypermap.hl`:10179 `lemma_card_face_collection`。 -/
theorem faceCollection_finite_card (H : Hypermap α) :
    (H.faceCollection).Finite ∧ (H.faceCollection).ncard = H.numberOfFaces := by
  classical
  have key : ∀ s ∈ H.faceSet, ∃ x ∈ H.darts, s = H.face x := by
    rintro s ⟨x, hx, rfl⟩
    exact ⟨x, Finset.mem_coe.mp hx, rfl⟩
  set t : ↥H.faceSet → Loop α := fun s =>
    H.loopOfFace (Classical.choose (key s.1 s.2)) with ht
  have htspec : ∀ s : ↥H.faceSet, t s = H.loopOfFace (Classical.choose (key s.1 s.2)) :=
    fun _ => rfl
  have hspec : ∀ s : ↥H.faceSet, (Classical.choose (key s.1 s.2)) ∈ H.darts ∧
      s.1 = H.face (Classical.choose (key s.1 s.2)) :=
    fun s => Classical.choose_spec (key s.1 s.2)
  have hrange : Set.range t = H.faceCollection := by
    ext L
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨Classical.choose (key s.1 s.2), (hspec s).1, htspec s⟩
    · rintro ⟨x', hx', rfl⟩
      have hmem : H.face x' ∈ H.faceSet := ⟨x', Finset.mem_coe.mpr hx', rfl⟩
      refine ⟨⟨H.face x', hmem⟩, ?_⟩
      have hseq := (hspec ⟨H.face x', hmem⟩).2
      rw [htspec]
      apply H.loopOfFace_congr
      exact hseq.symm
  haveI : Finite ↥H.faceSet := Set.finite_coe_iff.mpr H.faceSet_finite
  have hinj : Function.Injective t := by
    intro s1 s2 h12
    apply Subtype.ext
    have h1 := (hspec s1).2
    have h2 := (hspec s2).2
    have hdeq' : (↑(t s1).darts : Set α) = ↑(t s2).darts := by rw [h12]
    rw [htspec, H.loopOfFace_darts, htspec, H.loopOfFace_darts] at hdeq'
    exact h1.trans (hdeq'.trans h2.symm)
  refine ⟨?_, ?_⟩
  · rw [← hrange]
    exact Set.finite_range t
  · rw [← hrange, ← Set.image_univ, Set.InjOn.ncard_image (Set.injOn_univ.mpr hinj)]
    rw [Set.ncard_univ, Nat.card_coe_set_eq]
    rfl

omit [DecidableEq α] in
/-- `hypermap.hl`:10233–10252 的公共形式。 -/
theorem symm_pow_mem_orbitMap' {p : Equiv.Perm α} {s : Finset α}
    (hp : PermutesOn p s) (hy : y ∈ orbitMap p x) (n : ℕ) :
    (p.symm ^ n) y ∈ orbitMap p x := by
  have h1 : orbitMap p x = orbitMap p y := (orbitMap_eq_of_mem hp hy).symm
  have h2 : orbitMap p.symm y = orbitMap p y := hp.orbitMap_symm y
  have h3 : (p.symm ^ n) y ∈ orbitMap p.symm y := pow_apply_mem_orbitMap _ _ _
  rwa [h2, ← h1] at h3

/-- `hypermap.hl`:10233 `lemma_inverse_in_face`。 -/
theorem faceMap_symm_mem_face (H : Hypermap α) {x y : α} (hy : y ∈ H.face x) :
    H.faceMap.symm y ∈ H.face x := by
  have h := symm_pow_mem_orbitMap' H.faceMap_permutes hy 1
  rwa [pow_one] at h

/-- `hypermap.hl`:10241 `lemma_power_inverse_in_face`。 -/
theorem faceMap_symm_pow_mem_face (H : Hypermap α) {x y : α} (hy : y ∈ H.face x)
    (n : ℕ) : (H.faceMap.symm ^ n) y ∈ H.face x :=
  symm_pow_mem_orbitMap' H.faceMap_permutes hy n

/-- `hypermap.hl`:10248 `lemma_power_inverse_in_face2`。 -/
theorem faceMap_symm_pow_mem_face_self (H : Hypermap α) (x : α) (n : ℕ) :
    (H.faceMap.symm ^ n) x ∈ H.face x :=
  symm_pow_mem_orbitMap' H.faceMap_permutes (mem_orbitMap_self _ _) n

/-- `hypermap.hl`:10254 `lemma_inverse_in_node`。 -/
theorem nodeMap_symm_mem_node (H : Hypermap α) {x y : α} (hy : y ∈ H.node x) :
    H.nodeMap.symm y ∈ H.node x := by
  have h := symm_pow_mem_orbitMap' H.nodeMap_permutes hy 1
  rwa [pow_one] at h

/-- `hypermap.hl`:10262 `lemma_power_inverse_in_node`。 -/
theorem nodeMap_symm_pow_mem_node (H : Hypermap α) {x y : α} (hy : y ∈ H.node x)
    (n : ℕ) : (H.nodeMap.symm ^ n) y ∈ H.node x :=
  symm_pow_mem_orbitMap' H.nodeMap_permutes hy n

/-- `hypermap.hl`:10269 `lemma_power_inverse_in_node2`。 -/
theorem nodeMap_symm_pow_mem_node_self (H : Hypermap α) (x : α) (n : ℕ) :
    (H.nodeMap.symm ^ n) x ∈ H.node x :=
  symm_pow_mem_orbitMap' H.nodeMap_permutes (mem_orbitMap_self _ _) n

/-- `hypermap.hl`:10278 `face_quotient_lemma`（即 `XWCNBMA`）：
edge 非退化且每张面都被 node 分裂时，`atomChoice` 全是单点且 `H` 与其面商同构。 -/
theorem iso_quotientHypermap_faceCollection (H : Hypermap α)
    (hne : H.EdgeNondegenerate)
    (h2 : ∀ x ∈ H.darts, ∃ y ∈ H.darts, y ∈ H.face x ∧ H.node x ≠ H.node y) :
    (∀ x : α, H.atomChoice (H.faceCollection) x = {x}) ∧
    H.Iso (H.quotientHypermap (H.isNormalFamily_faceCollection h2)) := by
  classical
  have hnf := H.isNormalFamily_faceCollection h2
  have hsupp : dartsOfFamily (H.faceCollection) = ↑H.darts :=
    H.dartsOfFamily_faceCollection
  -- F4：所有 atomChoice 都是单点
  have hchoice : ∀ x : α, H.atomChoice (H.faceCollection) x = {x} := by
    intro x
    by_cases hx : x ∈ H.darts
    · have hx' : x ∈ dartsOfFamily (H.faceCollection) := by
        rw [hsupp]; exact Finset.mem_coe.mpr hx
      have hmem : H.atomChoice (H.faceCollection) x ∈
          H.atomsOfFamily (H.faceCollection) :=
        (H.atomChoice_mem_atomsOfFamily_iff hnf x).mpr hx'
      obtain ⟨L, hL, y, hy, hLx⟩ := hmem
      obtain ⟨z, hz, rfl⟩ := hL
      have hyface : y ∈ H.face z := (H.mem_faceFinset z y).mp hy
      have hyd : y ∈ H.darts := H.face_subset_darts hz hyface
      have hxatom : x ∈ H.atom (H.loopOfFace z) y := by
        have hself := H.atomChoice_self_mem hnf x
        rw [hLx] at hself
        exact hself
      -- head/tail 都是不动点
      have hne1 : (H.loopOfFace z).map y ≠ H.nodeMap.symm y := by
        show res H.faceMap (H.faceFinset z) y ≠ H.nodeMap.symm y
        rw [res_apply_of_mem (s := H.faceFinset z) ((H.mem_faceFinset z y).mpr hyface)]
        exact H.edgeNondegenerate_iff.mp hne y hyd
      have hhead : H.headOfAtom (H.faceCollection) y = y :=
        H.headOfAtom_eq hnf ⟨z, hz, rfl⟩ hy (H.atom_reflect _ _) hne1
      have hne2 : y ≠ H.nodeMap.symm ((H.loopOfFace z).invMap y) := by
        rw [H.loopOfFace_invMap_apply hyface]
        intro hcon
        have ht : H.faceMap.symm y ∈ H.darts :=
          H.face_subset_darts hz (H.faceMap_symm_mem_face hyface)
        exact H.edgeNondegenerate_iff.mp hne (H.faceMap.symm y) ht (by
          rw [Equiv.apply_symm_apply]
          exact hcon)
      have htail : H.tailOfAtom (H.faceCollection) y = y :=
        H.tailOfAtom_eq hnf ⟨z, hz, rfl⟩ hy (H.atom_reflect _ _) hne2
      have hatom : H.atom (H.loopOfFace z) y = {y} :=
        H.atom_one_point hnf ⟨z, hz, rfl⟩ hy (hhead.trans htail.symm)
      have hxy : x = y := by
        have hself := hxatom
        rw [hatom] at hself
        exact Set.mem_singleton_iff.mp hself
      rw [hLx, hatom, hxy]
    · have hx' : x ∉ dartsOfFamily (H.faceCollection) := by
        rw [hsupp]
        exact fun h => hx (Finset.mem_coe.mp h)
      exact H.atomChoice_of_not_mem hx'
  refine ⟨hchoice, ?_⟩
  -- 商映射在单点上的求值
  have hF6 : ∀ x ∈ H.darts,
      H.fQuotient (H.faceCollection) {x} = {H.faceMap x} := by
    intro x hx
    have hx' : x ∈ dartsOfFamily (H.faceCollection) := by
      rw [hsupp]; exact Finset.mem_coe.mpr hx
    have hhead : H.headOfAtom (H.faceCollection) x = x := by
      have h1 := (H.atomChoice_at_margin hnf x).2
      rw [hchoice x, hchoice (H.headOfAtom _ x)] at h1
      exact (Set.singleton_eq_singleton_iff.mp h1).symm
    rw [← hchoice x, (H.fQuotient_via_atomChoice hnf hx').2.2, hhead, hchoice]
  have hF5 : ∀ x ∈ H.darts,
      H.nQuotient (H.faceCollection) {x} = {H.nodeMap x} := by
    intro x hx
    have hx' : x ∈ dartsOfFamily (H.faceCollection) := by
      rw [hsupp]; exact Finset.mem_coe.mpr hx
    have htail : H.tailOfAtom (H.faceCollection) x = x := by
      have h1 := (H.atomChoice_at_margin hnf x).1
      rw [hchoice x, hchoice (H.tailOfAtom _ x)] at h1
      exact (Set.singleton_eq_singleton_iff.mp h1).symm
    rw [← hchoice x, (H.nQuotient_via_atomChoice hnf hx').2.2, htail, hchoice]
  refine ⟨fun x => {x}, ?_, ?_⟩
  · -- BijOn singleton
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have h1 : ({x} : Set α) ∈ H.atomsOfFamily (H.faceCollection) := by
        have hx' : x ∈ dartsOfFamily (H.faceCollection) := by
          rw [hsupp]; exact Finset.mem_coe.mpr hx
        rw [← hchoice x]
        exact (H.atomChoice_mem_atomsOfFamily_iff hnf x).mpr hx'
      exact (H.atomsOfFamily_finite hnf).mem_toFinset.mpr h1
    · intro x' hx' y' hy' h
      exact Set.singleton_eq_singleton_iff.mp h
    · intro a ha
      rw [(H.quotientHypermap_spec hnf).1] at ha
      obtain ⟨x, hx, rfl⟩ := (H.atom_iff_eq_atomChoice hnf a).mp ha
      have hxd : x ∈ H.darts := by
        rw [hsupp] at hx
        exact Finset.mem_coe.mp hx
      exact ⟨x, hxd, (hchoice x).symm⟩
  · -- 三条交换律
    intro x hx
    refine ⟨?_, ?_, ?_⟩
    · -- edge：(fP⁻¹ * nP⁻¹) {x} = {f.symm (n.symm x)} = {e x}
      show ((H.fQuotientPerm hnf)⁻¹ * (H.nQuotientPerm hnf)⁻¹) {x} = {H.edgeMap x}
      rw [Equiv.Perm.mul_apply]
      have hn : (H.nQuotientPerm hnf)⁻¹ {x} = {H.nodeMap.symm x} := by
        show (H.nQuotientPerm hnf).symm {x} = {H.nodeMap.symm x}
        rw [Equiv.symm_apply_eq, H.nQuotientPerm_apply,
          hF5 _ (H.nodeMap_symm_apply_mem hx), Equiv.apply_symm_apply]
      have hf : (H.fQuotientPerm hnf)⁻¹ {H.nodeMap.symm x} =
          {H.faceMap.symm (H.nodeMap.symm x)} := by
        show (H.fQuotientPerm hnf).symm {H.nodeMap.symm x} =
          {H.faceMap.symm (H.nodeMap.symm x)}
        rw [Equiv.symm_apply_eq, H.fQuotientPerm_apply,
          hF6 _ (H.faceMap_symm_apply_mem (H.nodeMap_symm_apply_mem hx)),
          Equiv.apply_symm_apply]
      rw [hn, hf]
      have hedge : H.edgeMap x = H.faceMap.symm (H.nodeMap.symm x) := by
        rw [H.inverse2_hypermap_maps.1, Equiv.Perm.mul_apply]
        rfl
      rw [hedge]
    · -- node：nP {x} = {n x}
      show (H.nQuotientPerm hnf) {x} = {H.nodeMap x}
      rw [H.nQuotientPerm_apply, hF5 x hx]
    · -- face：fP {x} = {f x}
      show (H.fQuotientPerm hnf) {x} = {H.faceMap x}
      rw [H.fQuotientPerm_apply, hF6 x hx]

/-- `hypermap.hl`:10412 `final_quotient_faces`：商的面中所有原子均为单点者。 -/
noncomputable def finalQuotientFaces (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) : Set (Set (Set α)) :=
  {qf | qf ∈ (H.quotientHypermap hnf).faceSet ∧ ∀ s ∈ qf, s.ncard = 1}

omit [DecidableEq α] in
/-- `hypermap.hl`:10414 `set_one_point`（`FINITE` 假设由 `ncard = 1` 蕴含，省去）。 -/
theorem eq_singleton_of_ncard_eq_one {s : Set α} (h1 : s.ncard = 1) (hx : x ∈ s) :
    s = {x} := by
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
  rw [ha] at hx ⊢
  rw [Set.mem_singleton_iff] at hx
  rw [hx]

/-- `hypermap.hl`:10427 `lemma_canonical_function`。 -/
theorem finalQuotientFaces_iff (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (t : Set (Set α)) :
    t ∈ H.finalQuotientFaces hnf ↔ ∃ L ∈ NF, t = H.atomsOfLoop L ∧
      (∀ x ∈ L.darts, L = H.loopOfFace x ∧ H.atom L x = {x}) := by
  constructor
  · rintro ⟨ht, hcard⟩
    rw [H.faceSet_quotient hnf] at ht
    obtain ⟨L, hL, rfl⟩ := ht
    refine ⟨L, hL, rfl, ?_⟩
    -- 所有原子都是单点
    have hatom : ∀ y ∈ L.darts, H.atom L y = {y} := fun y hy =>
      eq_singleton_of_ncard_eq_one (hcard _ (H.atom_mem_atomsOfLoop L hy))
        (H.atom_reflect L y)
    intro x hx
    refine ⟨?_, hatom x hx⟩
    -- F5：环映射幂与 faceMap 幂一致
    have hpow : ∀ z ∈ L.darts, ∀ n : ℕ, (L.map ^ n) z = (H.faceMap ^ n) z := by
      intro z hz n
      induction n with
      | zero => rw [pow_zero, pow_zero]
      | succ k ih =>
        have ha : (L.map ^ k) z ∈ L.darts := L.pow_map_mem hz k
        have hhead : H.headOfAtom NF ((L.map ^ k) z) = (L.map ^ k) z := by
          have h1 := (H.headOfAtom_mem_atom hnf hL ha).1
          rw [hatom _ ha] at h1
          exact Set.mem_singleton_iff.mp h1
        have hval := H.map_headOfAtom_eq_faceMap hnf hL ha
        rw [hhead] at hval
        rw [pow_succ', Equiv.Perm.mul_apply, hval, ih, pow_succ', Equiv.Perm.mul_apply]
    -- dart L = face x
    have hdart : (↑L.darts : Set α) = H.face x := by
      rw [L.eq_orbitMap_of_mem hx,
        orbitMap_eq_of_pow_apply_eq L.map H.faceMap x (fun n => hpow x hx n)]
      rfl
    -- Loop.ext
    apply Loop.ext
    · show L.darts = H.faceFinset x
      apply Finset.coe_inj.mp
      rw [hdart, H.faceFinset_coe]
    · apply Equiv.ext_iff.mpr
      intro y
      show L.map y = res H.faceMap (H.faceFinset x) y
      by_cases hy : y ∈ L.darts
      · have h1 := hpow y hy 1
        rw [pow_one, pow_one] at h1
        have hy' : y ∈ H.faceFinset x := by
          rw [H.mem_faceFinset, ← hdart]
          exact Finset.mem_coe.mpr hy
        rw [res_apply_of_mem hy']
        exact h1
      · have hy' : y ∉ H.faceFinset x := by
          rw [H.mem_faceFinset, ← hdart]
          exact fun h => hy (Finset.mem_coe.mp h)
        rw [L.map_permutes y hy, res_apply_of_not_mem hy']
  · rintro ⟨L, hL, rfl, hcanon⟩
    constructor
    · rw [H.faceSet_quotient hnf]
      exact ⟨L, hL, rfl⟩
    · intro s hs
      obtain ⟨x, hx, rfl⟩ := hs
      rw [(hcanon x hx).2]
      exact Set.ncard_singleton x

/-- `hypermap.hl`:10498 `lemmaSTKBEPH`：正规环族的商面数不少于面数时，
它正是面集族且商与超图同构。 -/
theorem faceCollection_eq_and_iso_of_card_le (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF)
    (hcard : H.numberOfFaces ≤ (H.finalQuotientFaces hnf).ncard) :
    NF = H.faceCollection ∧ H.Iso (H.quotientHypermap hnf) := by
  classical
  set S : Set (Loop α) := {L | L ∈ NF ∧ H.atomsOfLoop L ∈ H.finalQuotientFaces hnf}
    with hS
  have himg : H.atomsOfLoop '' S = H.finalQuotientFaces hnf := by
    ext t
    constructor
    · rintro ⟨L, ⟨hL, hfin⟩, rfl⟩
      exact hfin
    · intro ht
      rw [H.finalQuotientFaces_iff hnf] at ht
      obtain ⟨L', hL', rfl, hcanon⟩ := ht
      refine ⟨L', ⟨hL', ?_⟩, rfl⟩
      rw [H.finalQuotientFaces_iff hnf]
      exact ⟨L', hL', rfl, hcanon⟩
  have hsub : S ⊆ H.faceCollection := by
    intro L hLS
    have hfin : H.atomsOfLoop L ∈ H.finalQuotientFaces hnf := hLS.2
    rw [H.finalQuotientFaces_iff hnf] at hfin
    obtain ⟨L', hL', heq, hcanon⟩ := hfin
    have hLL : L = L' := H.atomsOfLoop_inj hnf hLS.1 hL' heq
    subst L'
    obtain ⟨-, x, hxH, hxL'⟩ := hnf.1 L hL'
    rw [(hcanon x hxL').1]
    exact ⟨x, hxH, rfl⟩
  have hfc := H.faceCollection_finite_card
  have hSfin : S.Finite := hfc.1.subset hsub
  have hle1 : (H.finalQuotientFaces hnf).ncard ≤ S.ncard := by
    rw [← himg]
    exact Set.ncard_image_le hSfin
  have heqS : S = H.faceCollection := by
    apply Set.eq_of_subset_of_ncard_le hsub _ hfc.1
    have hle2 : S.ncard ≤ H.faceCollection.ncard := Set.ncard_le_ncard hsub hfc.1
    omega
  have hSNF : S = NF := by
    ext L
    constructor
    · intro h; exact h.1
    · intro hL
      obtain ⟨-, y, hyH, hyL⟩ := hnf.1 L hL
      have h1 : H.loopOfFace y ∈ H.faceCollection := ⟨y, hyH, rfl⟩
      rw [← heqS] at h1
      have h2 : L = H.loopOfFace y :=
        hnf.eq_of_mem_of_mem hL h1.1 hyL ((H.mem_faceFinset y y).mpr (mem_orbitMap_self _ _))
      rw [h2]
      exact h1
  -- NF = faceCollection，归结为 face_quotient_lemma
  have hNF : NF = H.faceCollection := by rw [← hSNF, heqS]
  refine ⟨hNF, ?_⟩
  subst hNF
  refine (H.iso_quotientHypermap_faceCollection ?_ ?_).2
  · -- EdgeNondegenerate
    rw [H.edgeNondegenerate_iff]
    intro x hx hcon
    have hLmem : H.loopOfFace x ∈ H.faceCollection := ⟨x, hx, rfl⟩
    rw [← heqS] at hLmem
    have hLNF : H.loopOfFace x ∈ H.faceCollection := hLmem.1
    have hfin : H.atomsOfLoop (H.loopOfFace x) ∈ H.finalQuotientFaces hnf := hLmem.2
    rw [H.finalQuotientFaces_iff hnf] at hfin
    obtain ⟨L', hL', heq, hcanon⟩ := hfin
    have hLL : L' = H.loopOfFace x := H.atomsOfLoop_inj hnf hL' hLNF heq.symm
    subst L'
    have hxx : x ∈ (H.loopOfFace x).darts :=
      (H.mem_faceFinset x x).mpr (mem_orbitMap_self _ _)
    have hhead : H.headOfAtom H.faceCollection x = x := by
      have h1 := (H.headOfAtom_mem_atom hnf hLNF hxx).1
      rw [(hcanon x hxx).2] at h1
      exact Set.mem_singleton_iff.mp h1
    have hval := H.map_headOfAtom_eq_faceMap hnf hLNF hxx
    rw [hhead] at hval
    have hne2 := (H.headOfAtom_mem_atom hnf hLNF hxx).2
    rw [hhead] at hne2
    exact hne2 (hval.trans hcon)
  · -- 面被 node 分裂
    intro x hx
    have hLmem : H.loopOfFace x ∈ H.faceCollection := ⟨x, hx, rfl⟩
    rw [← heqS] at hLmem
    obtain ⟨y, hy, z, hz, hne⟩ := hnf.2.1 _ hLmem.1
    have hyd : y ∈ H.darts := H.mem_darts_of_isNormalFamily hnf hLmem.1 hy
    have hzd : z ∈ H.darts := H.mem_darts_of_isNormalFamily hnf hLmem.1 hz
    have hyf : y ∈ H.face x := (H.mem_faceFinset x y).mp hy
    have hzf : z ∈ H.face x := (H.mem_faceFinset x z).mp hz
    by_cases hyx : H.node x = H.node y
    · exact ⟨z, hzd, hzf, fun hzx => hne (hyx.symm.trans hzx)⟩
    · exact ⟨y, hyd, hyf, hyx⟩

end Hypermap

/-! ## 严格递增序列的反射理论（`hypermap.hl`:10782–10918） -/

section StrictInc

variable {f : ℕ → ℕ} {i j : ℕ}

theorem strictInc_lt_iff (hf : ∀ i, f i < f (i + 1)) :
    i < j ↔ f i < f j := by
  have fwd : ∀ a b : ℕ, a < b → f a < f b := by
    intro a b
    induction b with
    | zero => intro h; exact absurd h (Nat.not_lt_zero a)
    | succ k ih =>
      intro h
      rcases Nat.lt_or_ge a k with hlt | hge
      · exact lt_trans (ih hlt) (hf k)
      · have hak : a = k := le_antisymm (Nat.le_of_lt_succ h) hge
        rw [hak]
        exact hf k
  constructor
  · exact fwd i j
  · intro h
    rcases lt_trichotomy i j with h1 | h2 | h3
    · exact h1
    · rw [h2] at h
      exact absurd h (Nat.lt_irrefl (f j))
    · exact absurd h (Nat.not_lt.2 (Nat.le_of_lt (fwd j i h3)))

theorem strictInc_eq_iff (hf : ∀ i, f i < f (i + 1)) :
    i = j ↔ f i = f j := by
  constructor
  · intro h; rw [h]
  · intro h
    rcases lt_trichotomy i j with h1 | h2 | h3
    · exfalso; have := (strictInc_lt_iff hf).mp h1; omega
    · exact h2
    · exfalso; have := (strictInc_lt_iff hf).mp h3; omega

theorem strictInc_le_iff (hf : ∀ i, f i < f (i + 1)) :
    i ≤ j ↔ f i ≤ f j := by
  constructor
  · intro h
    rcases lt_or_eq_of_le h with h1 | h2
    · exact ((strictInc_lt_iff hf).mp h1).le
    · rw [h2]
  · intro h
    by_contra hc
    have := (strictInc_lt_iff hf).mp (Nat.not_le.mp hc)
    omega

theorem strictInc_partition (hf0 : f 0 = 0) (hf : ∀ i, f i < f (i + 1)) (n : ℕ) :
    (∃ k, n = f k) ∨ ∃ j, f j < n ∧ n < f (j + 1) := by
  have hfle : ∀ k, k ≤ f k := by
    intro k
    induction k with
    | zero => rw [hf0]
    | succ l ih => have := hf l; omega
  have hex : ∃ k, n ≤ f k := ⟨n, hfle n⟩
  have hkspec : n ≤ f (Nat.find hex) := Nat.find_spec hex
  by_cases heq : n = f (Nat.find hex)
  · exact Or.inl ⟨Nat.find hex, heq⟩
  · right
    have hkpos : 0 < Nat.find hex := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with hc | hkpos
      · rw [hc, hf0] at hkspec heq
        omega
      · exact hkpos
    refine ⟨Nat.find hex - 1, ?_, ?_⟩
    · refine Nat.not_le.1 (Nat.find_min hex ?_)
      omega
    · rw [show Nat.find hex - 1 + 1 = Nat.find hex from by omega]
      omega

theorem exists_add_between {m n u : ℕ} (h1 : m < n) (h2 : n < u) :
    ∃ j, 1 ≤ j ∧ j < u - m ∧ n = m + j :=
  ⟨n - m, by omega⟩

theorem strictInc_partition₂ (hf0 : f 0 = 0) (hf : ∀ i, f i < f (i + 1)) (n : ℕ) :
    n = 0 ∨ ∃ p q, 1 ≤ q ∧ q ≤ f (p + 1) - f p ∧ n = f p + q := by
  rcases strictInc_partition hf0 hf n with h1 | h2
  · obtain ⟨k, hk⟩ := h1
    cases k with
    | zero => left; omega
    | succ l =>
      right
      refine ⟨l, f (l + 1) - f l, ?_, le_rfl, ?_⟩
      · have h2 := hf l; omega
      · rw [hk]
        have h2 := hf l
        omega
  · obtain ⟨j, hj1, hj2⟩ := h2
    right
    exact ⟨j, n - f j, by omega, by omega, by omega⟩

end StrictInc

/-! ## 置换幂的窗口单射与逆幂求值 -/

section PermWindow

variable {α : Type*} {p : Equiv.Perm α}

/-- `p ^ n x = x` 时末位逆幂求值：`(p.symm^(n-1)) x = p x`
（`LT_SUC_PRE` 类论证的置换形式）。 -/
theorem Perm.symm_pow_pred_apply {x : α} {n : ℕ} (hn : 0 < n) (h : (p ^ n) x = x) :
    (p.symm ^ (n - 1)) x = p x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hiff : p x = (p.symm ^ m) x ↔ x = (p ^ m) (p x) :=
    pow_apply_iff_inv_pow_apply p⁻¹ m x (p x)
  refine (hiff.mpr ?_).symm
  rw [show (p ^ m) (p x) = (p ^ (m + 1)) x from by
    rw [← Equiv.Perm.mul_apply, pow_succ]]
  exact h.symm

/-- 用逆幂消去正幂：`(p.symm^t)((p^s) w) = (p^(s-t)) w`（`t ≤ s`）。 -/
theorem perm_inv_pow_pow_apply {s t : ℕ} (hst : t ≤ s) (w : α) :
    (p.symm ^ t) ((p ^ s) w) = (p ^ (s - t)) w := by
  have hsplit : (p ^ s) w = (p ^ t) ((p ^ (s - t)) w) := by
    have hts : t + (s - t) = s := by omega
    rw [← Equiv.Perm.mul_apply, ← pow_add, hts]
  have hcanc : (p.symm ^ t) * (p ^ t) = 1 :=
    inv_mul_cancel (a := p ^ t)
  calc (p.symm ^ t) ((p ^ s) w) = (p.symm ^ t) ((p ^ t) ((p ^ (s - t)) w)) := by rw [hsplit]
    _ = ((p.symm ^ t) * (p ^ t)) ((p ^ (s - t)) w) := (Equiv.Perm.mul_apply _ _ _).symm
    _ = (p ^ (s - t)) w := by rw [hcanc, Equiv.Perm.one_apply]

/-- 用正幂消去逆幂（次数相同）：`(p^t)((p.symm^t) w) = w`。 -/
theorem perm_pow_inv_pow_apply {t : ℕ} (w : α) :
    (p ^ t) ((p.symm ^ t) w) = w := by
  have heq : (p ^ t) ((p.symm ^ t) w) = ((p ^ t) * (p.symm ^ t)) w :=
    (Equiv.Perm.mul_apply _ _ _).symm
  have hc : (p ^ t) * (p.symm ^ t) = 1 :=
    mul_inv_cancel (a := p ^ t)
  rw [heq, hc, Equiv.Perm.one_apply]

/-- 用正幂消去逆幂（逆向占优）：`(p^t)((p.symm^s) w) = (p.symm^(s-t)) w`。 -/
theorem perm_pow_symm_pow_apply_le {s t : ℕ} (hst : t ≤ s) (w : α) :
    (p ^ t) ((p.symm ^ s) w) = (p.symm ^ (s - t)) w := by
  have hsplit : (p.symm ^ s) w = (p.symm ^ t) ((p.symm ^ (s - t)) w) := by
    have hts : t + (s - t) = s := by omega
    rw [← Equiv.Perm.mul_apply, ← pow_add, hts]
  have hc : (p ^ t) * (p.symm ^ t) = 1 :=
    mul_inv_cancel (a := p ^ t)
  calc (p ^ t) ((p.symm ^ s) w) = (p ^ t) ((p.symm ^ t) ((p.symm ^ (s - t)) w)) := by rw [hsplit]
    _ = ((p ^ t) * (p.symm ^ t)) ((p.symm ^ (s - t)) w) := (Equiv.Perm.mul_apply _ _ _).symm
    _ = (p.symm ^ (s - t)) w := by rw [hc, Equiv.Perm.one_apply]

/-- 用正幂消去逆幂（正向占优）：`(p^t)((p.symm^s) w) = (p^(t-s)) w`。 -/
theorem perm_pow_symm_pow_apply_ge {s t : ℕ} (hst : s ≤ t) (w : α) :
    (p ^ t) ((p.symm ^ s) w) = (p ^ (t - s)) w := by
  have hsplit : (p ^ t) ((p.symm ^ s) w) = (p ^ (t - s)) ((p ^ s) ((p.symm ^ s) w)) := by
    have ht : t = (t - s) + s := by omega
    conv_lhs => rw [ht, pow_add, Equiv.Perm.mul_apply]
  rw [hsplit, perm_pow_inv_pow_apply]

/-- 轨道窗口内的幂单射：`a < b < |orbit|` 且 `(p^a) x = (p^b) x` 时矛盾。
（`lemma_segment_orbit` 的消耗端。） -/
theorem orbitMap_pow_inj {s : Finset α} (hp : PermutesOn p s)
    {x : α} {a b : ℕ} (hab : a < b) (hb : b < (orbitMap p x).ncard)
    (h : (p ^ a) x = (p ^ b) x) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, b = a + m := ⟨b - a, by omega⟩
  have hfix : (p ^ m) x = x := by
    have h2 : (p ^ (a + m)) x = (p ^ a) x := h.symm
    exact Perm.pow_apply_eq_pow_apply_cancel p h2
  rcases Nat.lt_or_ge m (orbitMap p x).ncard with hlt | hge
  · have hinj := (injOrbit_iff_pairwise p x m).mp (hp.injOrbit_of_lt_ncard hlt)
    have h0m : (0:ℕ) = m :=
      hinj 0 m (by omega) (by omega)
        (by show (p ^ 0) x = (p ^ m) x; simpa using hfix.symm)
    omega
  · omega

end PermWindow

/-! ## 补等值线：定义与单调性（`hypermap.hl`:10643–10781） -/

namespace Hypermap

variable {α : Type*} [DecidableEq α] {x y z w : α}

/-- `hypermap.hl`:10647 `is_no_double_joins`。restricted hypermap 的合取项；
其性质在后续块（restricted/tame 理论）中使用。 -/
def IsNoDoubleJoins (H : Hypermap α) : Prop :=
  ∀ u v : α, u ∈ H.darts → v ∈ H.node u → H.edgeMap v ∈ H.node (H.edgeMap u) → u = v

/-- 逆 face 幂保持 dart。 -/
theorem faceMap_symm_pow_mem_darts (H : Hypermap α) (hx : x ∈ H.darts) (k : ℕ) :
    (H.faceMap.symm ^ k) x ∈ H.darts :=
  H.faceMap_permutes.symm.pow_apply_mem k hx

/-- 逆 node 幂保持 dart。 -/
theorem nodeMap_symm_pow_mem_darts (H : Hypermap α) (hx : x ∈ H.darts) (k : ℕ) :
    (H.nodeMap.symm ^ k) x ∈ H.darts :=
  H.nodeMap_permutes.symm.pow_apply_mem k hx

/-- `hypermap.hl`:10664 `lemma_node_nondegenerate`：
node 非退化 ⟺ 每个 dart 的 node 至少二元。 -/
theorem nodeNondegenerate_two_le (H : Hypermap α) :
    H.NodeNondegenerate ↔ ∀ u ∈ H.darts, 2 ≤ (H.node u).ncard := by
  constructor
  · intro h u hu
    by_contra hcon
    push_neg at hcon
    have h1 : (H.node u).ncard = 1 :=
      le_antisymm (Nat.le_of_lt_succ hcon) (one_le_node_ncard H u)
    obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp h1
    have hx' : u ∈ H.node u := H.mem_node_self u
    have hy' : H.nodeMap u ∈ H.node u := H.pow_nodeMap_mem_node u 1
    rw [hv] at hx' hy'
    refine h u hu ?_
    have e1 := Set.mem_singleton_iff.1 hx'
    have e2 := Set.mem_singleton_iff.1 hy'
    rw [e2, ← e1]
  · intro h u hu hfix
    have hcard : (H.node u).ncard ≤ 1 := by
      have heq : H.node u = orbitMap H.nodeMap u := rfl
      rw [heq, orbitMap_eq_singleton hfix]
      simp
    have hge := h u hu
    omega

/-- `hypermap.hl`:10680 `lemma_in_node1`。 -/
theorem nodeMap_mem_node_of_mem_node (H : Hypermap α) (hy : y ∈ H.node x) :
    H.nodeMap y ∈ H.node x := by
  obtain ⟨k, rfl⟩ := (H.mem_node_iff x y).mp hy
  have heq : H.nodeMap ((H.nodeMap ^ k) x) = (H.nodeMap ^ (k + 1)) x := by
    rw [pow_succ']
    rfl
  rw [heq]
  exact H.pow_nodeMap_mem_node x (k + 1)

/-- 逆 face 幂所在点的 node 至少二元（补指数递增的来源）。 -/
theorem two_le_node_ncard_faceSymm (H : Hypermap α) (hnn : H.NodeNondegenerate)
    (hx : x ∈ H.darts) (k : ℕ) :
    2 ≤ (H.node ((H.faceMap.symm ^ k) x)).ncard :=
  H.nodeNondegenerate_two_le.mp hnn _ (H.faceMap_symm_pow_mem_darts hx k)

/-- `hypermap.hl`:10652 `complement_index`：第 `i` 个分段点 =
前 `i` 段的 `PRE(CARD(node ·))` 累加。 -/
noncomputable def complementIndex (H : Hypermap α) (x : α) : ℕ → ℕ
  | 0 => 0
  | n + 1 => complementIndex H x n + Nat.pred (H.node ((H.faceMap.symm ^ (n + 1)) x)).ncard

/-- `hypermap.hl`:10656 `complement0`：第 `n` 层补路径 =
前缀接上从 `invNode(invFace^(SUC n) x)` 出发的 node contour
（HOL 的 `join` 已移植为 `joinPaths`，中间不共享端点）。 -/
noncomputable def complementAux (H : Hypermap α) (x : α) : ℕ → ℕ → α
  | 0, j => (H.nodeMap.symm ^ j) (H.nodeMap x)
  | n + 1, j =>
      joinPaths (fun t => complementAux H x n t)
        (fun k => (H.nodeMap.symm ^ k)
          (H.nodeMap.symm ((H.faceMap.symm ^ (n + 1)) x)))
        (complementIndex H x n) j

/-- `hypermap.hl`:10662 `complement`：第 `n` 层补路径的第 `n` 个点。
补等值线即 `fun i => complementPt H x i`。 -/
noncomputable def complementPt (H : Hypermap α) (x : α) (n : ℕ) : α :=
  complementAux H x n n

theorem complementIndex_zero_eq (H : Hypermap α) (x : α) :
    H.complementIndex x 0 = 0 := rfl

theorem complementIndex_succ_eq (H : Hypermap α) (x : α) (n : ℕ) :
    H.complementIndex x (n + 1)
      = H.complementIndex x n
        + Nat.pred ((H.node ((H.faceMap.symm ^ (n + 1)) x)).ncard) :=
  rfl

/-- 递增步长的显式形式（`PRE` 已消去，供算术推理消费）。 -/
theorem complementIndex_succ_eq_sub (H : Hypermap α) (hnn : H.NodeNondegenerate)
    (hx : x ∈ H.darts) (n : ℕ) :
    H.complementIndex x (n + 1)
      = H.complementIndex x n + ((H.node ((H.faceMap.symm ^ (n + 1)) x)).ncard - 1) :=
  H.complementIndex_succ_eq x n


/-- `hypermap.hl`:10685 `lemma_increasing_index_one`。 -/
theorem complementIndex_lt_succ (H : Hypermap α) (hnn : H.NodeNondegenerate)
    (hx : x ∈ H.darts) (n : ℕ) :
    H.complementIndex x n < H.complementIndex x (n + 1) := by
  have hstep := H.complementIndex_succ_eq_sub hnn hx n
  have hN := H.two_le_node_ncard_faceSymm hnn hx (n + 1)
  omega

/-- `hypermap.hl`:10705 `lemma_increasing_index`。 -/
theorem complementIndex_lt_of_lt (H : Hypermap α) (hnn : H.NodeNondegenerate)
    (hx : x ∈ H.darts) {n m : ℕ} (h : n < m) :
    H.complementIndex x n < H.complementIndex x m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k + 1 := ⟨m - n - 1, by omega⟩
  induction k with
  | zero => simpa using H.complementIndex_lt_succ hnn hx n
  | succ l ih =>
    have hl : n < n + l + 1 := by omega
    exact lt_trans (ih hl) (H.complementIndex_lt_succ hnn hx _)

theorem complementIndex_le_of_le (H : Hypermap α) (hnn : H.NodeNondegenerate)
    (hx : x ∈ H.darts) {n m : ℕ} (h : n ≤ m) :
    H.complementIndex x n ≤ H.complementIndex x m := by
  rcases eq_or_lt_of_le h with h1 | h1
  · rw [h1]
  · exact (H.complementIndex_lt_of_lt hnn hx h1).le

/-- `hypermap.hl`:10718 `lemma_lower_bound_index`。 -/
theorem le_complementIndex (H : Hypermap α) (hnn : H.NodeNondegenerate)
    (hx : x ∈ H.darts) (n : ℕ) : n ≤ H.complementIndex x n := by
  induction n with
  | zero => rw [H.complementIndex_zero_eq]
  | succ k ih =>
    have hs := H.complementIndex_lt_succ hnn hx k
    have heq := H.complementIndex_succ_eq x k
    omega

/-- `hypermap.hl`:10725 `lemma_segment_complement`：短层是长层的前缀。
只需在分段点处用 `joinPaths_apply_le`。 -/
theorem complementAux_segment (H : Hypermap α) (hnn : H.NodeNondegenerate)
    (hx : x ∈ H.darts) :
    ∀ n i, i ≤ n → ∀ j, j ≤ H.complementIndex x i →
      complementAux H x i j = complementAux H x n j := by
  intro n
  induction n with
  | zero =>
    intro i hi j _
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    exact rfl
  | succ k ih =>
    intro i hi j hj
    rcases Nat.lt_or_ge i (k + 1) with hlt | heq
    · have hik : H.complementIndex x i ≤ H.complementIndex x k :=
        H.complementIndex_le_of_le hnn hx (by omega)
      have hjk : j ≤ H.complementIndex x k := by omega
      have hstep : complementAux H x (k + 1) j
          = joinPaths (complementAux H x k)
              (fun t => (H.nodeMap.symm ^ t)
                (H.nodeMap.symm ((H.faceMap.symm ^ (k + 1)) x)))
              (H.complementIndex x k) j := rfl
      rw [hstep, joinPaths_apply_le hjk]
      exact ih i (by omega) j hj
    · obtain rfl : i = k + 1 := le_antisymm hi heq
      exact rfl

/-- 求值归约：下标 `n` 不超过某分段点时，层数可换成该分段点。
统一了 HOL 的 `lemma_indepentdent_complement` 与 `lemma_evaluation_complement`。 -/
theorem complementPath_eq_aux_of_le_ci (H : Hypermap α) (hnn : H.NodeNondegenerate)
    (hx : x ∈ H.darts) {n i : ℕ} (h : n ≤ H.complementIndex x i) :
    complementAux H x n n = complementAux H x i n := by
  rcases le_total i n with hin | hin
  · have hseg := H.complementAux_segment hnn hx n i hin n h
    exact hseg.symm
  · have h1 := H.le_complementIndex hnn hx n
    exact H.complementAux_segment hnn hx i n hin n h1

end Hypermap

/-! ## 补等值线的求值公式与单射性（`hypermap.hl`:10920–11172） -/

namespace Hypermap

variable {α : Type*} [DecidableEq α] {x y z w : α}

/-- 合并相邻逆幂的辅助等式。 -/
private theorem symm_pow_succ_symm_apply (H : Hypermap α) (r : ℕ) (v : α) :
    (H.nodeMap.symm ^ r) (H.nodeMap.symm v) = (H.nodeMap.symm ^ (r + 1)) v := by
  rw [← Equiv.Perm.mul_apply, ← pow_succ]

/-- 层 `i+1` 的补路径在分段点后第 `j` 步（`1 ≤ j`）沿 `invNode` 前进。 -/
theorem complementAux_succ_add_eval (H : Hypermap α) (hnn : H.NodeNondegenerate)
    (hx : x ∈ H.darts) (i j : ℕ) (hj : 1 ≤ j) :
    complementAux H x (i + 1) (H.complementIndex x i + j)
      = (H.nodeMap.symm ^ j) ((H.faceMap.symm ^ (i + 1)) x) := by
  obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
  show joinPaths (complementAux H x i)
    (fun r => (H.nodeMap.symm ^ r)
      (H.nodeMap.symm ((H.faceMap.symm ^ (i + 1)) x)))
    (H.complementIndex x i) (H.complementIndex x i + (t + 1)) = _
  rw [joinPaths_apply_add, H.symm_pow_succ_symm_apply]

/-- 结论四（10920 结论中第四条）：段内求值。 -/
theorem complementPt_add_eval (H : Hypermap α) (hnn : H.NodeNondegenerate)
    (hx : x ∈ H.darts) (i j : ℕ) (hj : 1 ≤ j)
    (hlt : j < (H.node ((H.faceMap.symm ^ (i + 1)) x)).ncard) :
    complementPt H x (H.complementIndex x i + j)
      = (H.nodeMap.symm ^ j) ((H.faceMap.symm ^ (i + 1)) x) := by
  have hev : complementAux H x (H.complementIndex x i + j) (H.complementIndex x i + j)
      = complementAux H x (i + 1) (H.complementIndex x i + j) :=
    H.complementPath_eq_aux_of_le_ci hnn hx (by
      have hs := H.complementIndex_succ_eq_sub hnn hx i
      omega)
  show complementAux H x _ _ = _
  rw [hev, H.complementAux_succ_add_eval hnn hx i j hj]

/-- 结论二（10920 第二条）：分段点后一步。 -/
theorem complementPt_compIndex_succ_eval (H : Hypermap α) (hnn : H.NodeNondegenerate)
    (hx : x ∈ H.darts) (i : ℕ) :
    complementPt H x (H.complementIndex x i + 1)
      = H.nodeMap.symm ((H.faceMap.symm ^ (i + 1)) x) :=
  H.complementPt_add_eval hnn hx i 1 (by omega) (by
    have := H.two_le_node_ncard_faceSymm hnn hx (i + 1)
    omega)

/-- Plain hypermap 的恒等式：`nodeMap = edgeMap ∘ faceMap⁻¹`。 -/
theorem nodeMap_eq_edgeMap_mul_faceMap_symm (H : Hypermap α) (hplain : H.Plain) :
    H.nodeMap = H.edgeMap * H.faceMap.symm := by
  apply Equiv.Perm.ext
  intro v
  have hnf : ∀ u, H.nodeMap (H.faceMap u) = H.edgeMap u := by
    intro u
    have hs := congrArg (fun q : Equiv.Perm α => q u) H.comp_eq_one
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at hs
    have hee : ∀ w, H.edgeMap (H.edgeMap w) = w := fun w => by
      have h := congrArg (fun q : Equiv.Perm α => q w) hplain
      simpa using h
    have h2 := congrArg H.edgeMap hs
    rw [hee] at h2
    exact h2
  show H.nodeMap v = H.edgeMap (H.faceMap.symm v)
  have h6 := hnf (H.faceMap.symm v)
  rwa [Equiv.apply_symm_apply] at h6

/-- 结论一（10920 第一条）：分段点处的求值。 -/
theorem complementPt_compIndex_eval (H : Hypermap α) (hnn : H.NodeNondegenerate)
    (hx : x ∈ H.darts) (i : ℕ) :
    complementPt H x (H.complementIndex x i) = H.nodeMap ((H.faceMap.symm ^ i) x) := by
  induction i with
  | zero => rfl
  | succ k ih =>
    have hN2 : 2 ≤ (H.node ((H.faceMap.symm ^ (k + 1)) x)).ncard :=
      H.two_le_node_ncard_faceSymm hnn hx (k + 1)
    have hfix : (H.nodeMap ^ (H.node ((H.faceMap.symm ^ (k + 1)) x)).ncard)
        ((H.faceMap.symm ^ (k + 1)) x) = (H.faceMap.symm ^ (k + 1)) x :=
      H.pow_card_node_apply_self _
    have hfin : (H.nodeMap.symm ^ ((H.node ((H.faceMap.symm ^ (k + 1)) x)).ncard - 1))
        ((H.faceMap.symm ^ (k + 1)) x)
        = H.nodeMap ((H.faceMap.symm ^ (k + 1)) x) :=
      Perm.symm_pow_pred_apply (p := H.nodeMap) (x := _) (by omega) hfix
    have hlast : complementPt H x (H.complementIndex x (k + 1))
        = (H.nodeMap.symm ^ ((H.node ((H.faceMap.symm ^ (k + 1)) x)).ncard - 1))
            ((H.faceMap.symm ^ (k + 1)) x) := by
      have hsub := H.complementIndex_succ_eq_sub hnn hx k
      show complementAux H x
        (H.complementIndex x k +
          ((H.node ((H.faceMap.symm ^ (k + 1)) x)).ncard - 1))
        (H.complementIndex x k +
          ((H.node ((H.faceMap.symm ^ (k + 1)) x)).ncard - 1)) = _
      have hev : complementAux H x (H.complementIndex x k +
          ((H.node ((H.faceMap.symm ^ (k + 1)) x)).ncard - 1))
          (H.complementIndex x k +
            ((H.node ((H.faceMap.symm ^ (k + 1)) x)).ncard - 1))
          = complementAux H x (k + 1) (H.complementIndex x k +
              ((H.node ((H.faceMap.symm ^ (k + 1)) x)).ncard - 1)) :=
        H.complementPath_eq_aux_of_le_ci hnn hx (by omega)
      rw [hev]
      exact H.complementAux_succ_add_eval hnn hx k
        ((H.node ((H.faceMap.symm ^ (k + 1)) x)).ncard - 1) (by omega)
    rw [hlast, hfin]

/-- 结论三（10920 第三条）：跨分段点是 `faceMap` 步。 -/
theorem faceMap_complementPt_pivot (H : Hypermap α) (hplain : H.Plain)
    (hnn : H.NodeNondegenerate) (hx : x ∈ H.darts) (i : ℕ) :
    H.faceMap (complementPt H x (H.complementIndex x i))
      = complementPt H x (H.complementIndex x i + 1) := by
  rw [H.complementPt_compIndex_eval hnn hx i,
      H.complementPt_compIndex_succ_eval hnn hx i]
  have hshift : (H.faceMap.symm ^ (i + 1)) x = H.faceMap.symm ((H.faceMap.symm ^ i) x) := by
    rw [pow_succ']; rfl
  rw [hshift]
  have hnpt : ∀ u, H.nodeMap u = H.edgeMap (H.faceMap.symm u) := fun u =>
    congrArg (fun q : Equiv.Perm α => q u)
      (H.nodeMap_eq_edgeMap_mul_faceMap_symm hplain)
  have hnspt : ∀ v, H.nodeMap.symm v = H.faceMap (H.edgeMap v) := by
    intro v
    have hev : H.edgeMap (H.edgeMap v) = v := by
      have h := congrArg (fun q : Equiv.Perm α => q v) hplain
      simpa using h
    have h1 := hnpt (H.faceMap (H.edgeMap v))
    rw [Equiv.symm_apply_apply, hev] at h1
    exact (Equiv.symm_apply_eq _).mpr h1.symm
  rw [hnpt, hnspt]

/-- 结论五（10920 第五条）：补等值线是 contour。 -/
theorem isContour_complementPt (H : Hypermap α) (hplain : H.Plain)
    (hnn : H.NodeNondegenerate) (hx : x ∈ H.darts) (n : ℕ) :
    H.isContour (fun t => complementPt H x t) n := by
  rw [H.isContour_iff]
  intro i hi
  rcases strictInc_partition (H.complementIndex_zero_eq x)
      (H.complementIndex_lt_succ hnn hx) i with ⟨k, hk⟩ | ⟨t, ht1, ht2⟩
  · subst hk
    exact Or.inl (H.faceMap_complementPt_pivot hplain hnn hx k).symm
  · obtain ⟨j', hj'1, hj'2, hj'3⟩ := exists_add_between ht1 ht2
    have hdiff : H.complementIndex x (t + 1) - H.complementIndex x t
        = (H.node ((H.faceMap.symm ^ (t + 1)) x)).ncard - 1 := by
      have hs := H.complementIndex_succ_eq_sub hnn hx t
      omega
    have hN2 : 2 ≤ (H.node ((H.faceMap.symm ^ (t + 1)) x)).ncard :=
      H.two_le_node_ncard_faceSymm hnn hx (t + 1)
    have hjN : j' < (H.node ((H.faceMap.symm ^ (t + 1)) x)).ncard := by omega
    have key1 := H.complementPt_add_eval hnn hx t j' hj'1 hjN
    have key2 := H.complementPt_add_eval hnn hx t (j' + 1) (by omega) (by omega)
    refine Or.inr ?_
    have hstep1 : complementPt H x (i + 1)
        = complementPt H x (H.complementIndex x t + (j' + 1)) := by
      rw [hj'3, Nat.add_assoc]
    have hstep2 : complementPt H x i
        = complementPt H x (H.complementIndex x t + j') := by
      rw [hj'3]
    rw [hstep1, hstep2, key1, key2, pow_succ']
    rfl

/-- `hypermap.hl`:11014 `lemma_inj_complement`：补等值线在
`PRE (complementIndex x (CARD (face x)))` 范围内单射。 -/
theorem isInjContour_complementPt (H : Hypermap α) (hplain : H.Plain) (hsimple : H.Simple)
    (hnn : H.NodeNondegenerate) (hx : x ∈ H.darts) :
    H.isInjContour (fun t => complementPt H x t)
      (Nat.pred (H.complementIndex x (H.face x).ncard)) := by
  have hF1 : 1 ≤ (H.face x).ncard := one_le_face_ncard H x
  have hKF : (H.face x).ncard ≤ H.complementIndex x (H.face x).ncard :=
    H.le_complementIndex hnn hx _
  have hKeq : Nat.pred (H.complementIndex x (H.face x).ncard) + 1
      = H.complementIndex x (H.face x).ncard := by
    obtain ⟨c, hc⟩ : ∃ c, H.complementIndex x (H.face x).ncard = c + 1 :=
      ⟨H.complementIndex x (H.face x).ncard - 1, by omega⟩
    rw [hc]; simp
  -- 主不相撞引理：范围内的两点重合必导致矛盾
  have main : ∀ a b : ℕ, a < b → b ≤ Nat.pred (H.complementIndex x (H.face x).ncard) →
      complementPt H x a ≠ complementPt H x b := by
    intro a b hab hbK heq
    have hbF : b < H.complementIndex x (H.face x).ncard := by omega
    have hb1 : b ≠ 0 := by omega
    rcases strictInc_partition₂ (H.complementIndex_zero_eq x)
        (H.complementIndex_lt_succ hnn hx) b with h0 | ⟨m, kp, hkp1, hkp2, hbrep⟩
    · exact absurd h0 hb1
    -- 记号：zM := invFace^(m+1) x，N_m := CARD(node zM) ≥ 2
    have hzmdart : (H.faceMap.symm ^ (m + 1)) x ∈ H.darts :=
      H.faceMap_symm_pow_mem_darts hx (m + 1)
    have hNm2 : 2 ≤ (H.node ((H.faceMap.symm ^ (m + 1)) x)).ncard :=
      H.two_le_node_ncard_faceSymm hnn hx (m + 1)
    have hkpNm : kp ≤ (H.node ((H.faceMap.symm ^ (m + 1)) x)).ncard - 1 := by
      have hs := H.complementIndex_succ_eq_sub hnn hx m
      omega
    have hbval : complementPt H x b = (H.nodeMap.symm ^ kp) ((H.faceMap.symm ^ (m + 1)) x) := by
      rw [hbrep]
      exact H.complementPt_add_eval hnn hx m kp hkp1 (by omega)
    rw [hbval] at heq
    rcases Nat.eq_zero_or_pos a with ha0 | hapos
    · -- 情形 a = 0：node(zM) 与 node(x) 相交、zM ∈ face x，简单性给出 zM = x
      subst ha0
      have hp0 : complementPt H x 0 = H.nodeMap x := rfl
      rw [hp0] at heq
      -- heq : nodeMap x = invN^kp zM
      have hm1 : (H.nodeMap.symm ^ kp) ((H.faceMap.symm ^ (m + 1)) x)
          ∈ H.node ((H.faceMap.symm ^ (m + 1)) x) :=
        H.nodeMap_symm_pow_mem_node_self _ kp
      have hm2 : H.nodeMap x ∈ H.node x := H.pow_nodeMap_mem_node x 1
      rw [← heq] at hm1
      have e1 := H.node_eq_of_mem hm1
      have e2 := H.node_eq_of_mem hm2
      have horb : H.node ((H.faceMap.symm ^ (m + 1)) x) = H.node x := e1.trans e2.symm
      have hzmNx : (H.faceMap.symm ^ (m + 1)) x ∈ H.node x := by
        rw [← horb]; exact H.mem_node_self _
      have hzmFx : (H.faceMap.symm ^ (m + 1)) x ∈ H.face x := by
        have hmem : (H.faceMap.symm ^ (m + 1)) x ∈ orbitMap H.faceMap.symm x :=
          ⟨m + 1, rfl⟩
        rwa [PermutesOn.orbitMap_symm H.faceMap_permutes x] at hmem
      have hzxRaw : (H.faceMap.symm ^ (m + 1)) x = x := by
        have hin : (H.faceMap.symm ^ (m + 1)) x ∈ H.node x ∩ H.face x :=
          ⟨hzmNx, hzmFx⟩
        rw [hsimple x hx] at hin
        exact Set.mem_singleton_iff.mp hin
      rw [hzxRaw] at heq
      -- heq : nodeMap x = invN^kp x；末端值强制 kp = N_x - 1，否则 node 窗口矛盾
      have hNx1 : 0 < (H.node x).ncard := one_le_node_ncard H x
      have hlast := Perm.symm_pow_pred_apply (p := H.nodeMap) (x := x)
        hNx1 (H.pow_card_node_apply_self x)
      rw [← hlast] at heq
      have hNeq : (H.node ((H.faceMap.symm ^ (m + 1)) x)).ncard = (H.node x).ncard := by
        rw [← horb]
      by_cases hkpeq : kp = (H.node x).ncard - 1
      · -- b = ci(m+1)，且 m+1 < F：面轨道窗口矛盾（invF^{m+1} x = x）
        have hbci : b = H.complementIndex x (m + 1) := by
          have hs := H.complementIndex_succ_eq_sub hnn hx m
          rw [hzxRaw] at hs
          omega
        have hltF : m + 1 < (H.face x).ncard := by
          have hsub2 : H.complementIndex x (m + 1)
              < H.complementIndex x (H.face x).ncard := by
            rw [← hbci]
            exact hbF
          exact (strictInc_lt_iff (H.complementIndex_lt_succ hnn hx)).mpr hsub2
        refine orbitMap_pow_inj (H.faceMap_permutes.symm) (x := x) (a := 0) (b := m + 1)
          (by omega)
          (by rw [PermutesOn.orbitMap_symm H.faceMap_permutes x]; exact hltF)
          (show x = (H.faceMap.symm ^ (m + 1)) x from hzxRaw.symm)
      · -- kp 未取到末端：node 轨道窗口矛盾
        refine orbitMap_pow_inj (H.nodeMap_permutes.symm) (x := x)
          (a := kp) (b := (H.node x).ncard - 1) (by omega)
          (by
            rw [PermutesOn.orbitMap_symm H.nodeMap_permutes x]
            have h2c : (orbitMap H.nodeMap x).ncard = (H.node x).ncard := rfl
            omega)
          heq.symm
    · -- 情形 0 < a：两侧分段表示
      rcases strictInc_partition₂ (H.complementIndex_zero_eq x)
          (H.complementIndex_lt_succ hnn hx) a with h0 | ⟨u, vp, hvp1, hvp2, harep⟩
      · exact absurd h0 (by omega)
      have hvpNu : vp ≤ (H.node ((H.faceMap.symm ^ (u + 1)) x)).ncard - 1 := by
        have hs := H.complementIndex_succ_eq_sub hnn hx u
        omega
      have haval : complementPt H x a =
          (H.nodeMap.symm ^ vp) ((H.faceMap.symm ^ (u + 1)) x) := by
        rw [harep]
        exact H.complementPt_add_eval hnn hx u vp hvp1 (by omega)
      rw [haval] at heq
      -- heq : invN^vp zU = invN^kp zM（zU := invFace^(u+1) x）
      -- 次序与界：u < F、m < F、u ≤ m
      have huF : u < (H.face x).ncard := by
        have h1 : H.complementIndex x u < a := by
          have h2 := H.le_complementIndex hnn hx u
          omega
        have h3 : H.complementIndex x u < H.complementIndex x (H.face x).ncard := by
          omega
        exact (strictInc_lt_iff (H.complementIndex_lt_succ hnn hx)).mpr h3
      have hmF : m < (H.face x).ncard := by
        have h1 : H.complementIndex x m < b := by
          have h2 := H.le_complementIndex hnn hx m
          omega
        have h3 : H.complementIndex x m < H.complementIndex x (H.face x).ncard := by
          omega
        exact (strictInc_lt_iff (H.complementIndex_lt_succ hnn hx)).mpr h3
      have hum : u ≤ m := by
        have h1 : H.complementIndex x u < a := by
          have h2 := H.le_complementIndex hnn hx u
          omega
        have h4 : b ≤ H.complementIndex x (m + 1) := by
          have hs := H.complementIndex_succ_eq_sub hnn hx m
          omega
        have h5 : H.complementIndex x u < H.complementIndex x (m + 1) := by omega
        have h6 := (strictInc_lt_iff (H.complementIndex_lt_succ hnn hx)).mpr h5
        omega
      -- z_U 落在 z_M 的 face 轨道与 node 轨道内
      have hzmu_face : (H.faceMap.symm ^ (u + 1)) x
          ∈ H.face ((H.faceMap.symm ^ (m + 1)) x) := by
        have hexp : (H.faceMap.symm ^ (m - u)) ((H.faceMap.symm ^ (u + 1)) x)
            = (H.faceMap.symm ^ (m + 1)) x := by
          have hex : (m + 1 : ℕ) = (m - u) + (u + 1) := by omega
          have hsplit : (H.faceMap.symm ^ ((m - u) + (u + 1))) x
              = (H.faceMap.symm ^ (m - u)) ((H.faceMap.symm ^ (u + 1)) x) := by
            rw [pow_add]
            rfl
          rw [hex, hsplit]
        have hzuF : (H.faceMap.symm ^ (u + 1)) x
            = (H.faceMap ^ (m - u)) ((H.faceMap.symm ^ (m + 1)) x) := by
          have happL := perm_pow_inv_pow_apply (p := H.faceMap) (t := m - u)
            ((H.faceMap.symm ^ (u + 1)) x)
          rw [hexp] at happL
          exact happL.symm
        rw [hzuF]
        exact H.pow_faceMap_mem_face _ (m - u)
      have hzmu_node : (H.faceMap.symm ^ (u + 1)) x
          ∈ H.node ((H.faceMap.symm ^ (m + 1)) x) := by
        rcases lt_trichotomy vp kp with h1 | h2 | h3
        · -- vp < kp：两侧同施 nodeMap^vp
          have hL := perm_pow_symm_pow_apply_le (p := H.nodeMap)
            (s := kp) (t := vp) (by omega) ((H.faceMap.symm ^ (m + 1)) x)
          have hR := perm_pow_inv_pow_apply (p := H.nodeMap) (t := vp)
            ((H.faceMap.symm ^ (u + 1)) x)
          have hfXY := congrArg (H.nodeMap ^ vp) heq
          rw [hR, hL] at hfXY
          rw [hfXY]
          exact H.nodeMap_symm_pow_mem_node_self _ (kp - vp)
        · -- vp = kp：幂单射给出 z_U = z_M
          rw [← h2] at heq
          have hzz0 : (H.faceMap.symm ^ (m + 1)) x
              = (H.faceMap.symm ^ (u + 1)) x :=
            (H.nodeMap.symm ^ vp).injective heq |>.symm
          rw [← hzz0]
          exact H.mem_node_self _
        · -- kp < vp：两侧同施 nodeMap^vp，右侧余量落在 z_M 的 node 轨道内
          have hL := perm_pow_symm_pow_apply_ge (p := H.nodeMap)
            (s := kp) (t := vp) (by omega) ((H.faceMap.symm ^ (m + 1)) x)
          have hR := perm_pow_inv_pow_apply (p := H.nodeMap) (t := vp)
            ((H.faceMap.symm ^ (u + 1)) x)
          have hfXY := congrArg (H.nodeMap ^ vp) heq
          rw [hR, hL] at hfXY
          -- hfXY : z_U = nodeMap^{vp-kp} z_M
          rw [hfXY]
          exact H.pow_nodeMap_mem_node _ (vp - kp)
      -- 简单性收口：z_U = z_M
      have hzz : (H.faceMap.symm ^ (u + 1)) x = (H.faceMap.symm ^ (m + 1)) x := by
        have hin : (H.faceMap.symm ^ (u + 1)) x
            ∈ H.node ((H.faceMap.symm ^ (m + 1)) x)
              ∩ H.face ((H.faceMap.symm ^ (m + 1)) x) :=
          ⟨hzmu_node, hzmu_face⟩
        rw [hsimple _ hzmdart] at hin
        exact Set.mem_singleton_iff.mp hin
      by_cases hum2 : u = m
      · -- 同段：u=m 后窗口单射强制 vp = kp，否则矛盾；相等则 a = b 矛盾
        rw [hum2] at heq harep
        -- heq : invN^vp (invF^(m+1) x) = invN^kp (invF^(m+1) x)
        rcases lt_trichotomy vp kp with h1 | h2 | h3
        · refine orbitMap_pow_inj (H.nodeMap_permutes.symm)
            (x := (H.faceMap.symm ^ (m + 1)) x) (a := vp) (b := kp) (by omega)
            (by
              rw [PermutesOn.orbitMap_symm H.nodeMap_permutes]
              have h2c : (orbitMap H.nodeMap ((H.faceMap.symm ^ (m + 1)) x)).ncard
                = (H.node ((H.faceMap.symm ^ (m + 1)) x)).ncard := rfl
              omega)
            heq
        · rw [h2] at harep
          omega
        · refine orbitMap_pow_inj (H.nodeMap_permutes.symm)
            (x := (H.faceMap.symm ^ (m + 1)) x) (a := kp) (b := vp) (by omega)
            (by
              rw [PermutesOn.orbitMap_symm H.nodeMap_permutes]
              have h2c : (orbitMap H.nodeMap ((H.faceMap.symm ^ (m + 1)) x)).ncard
                = (H.node ((H.faceMap.symm ^ (m + 1)) x)).ncard := rfl
              omega)
            heq.symm
      · -- u < m：面轨道窗口矛盾
        have hfeq : (H.faceMap.symm ^ (u + 1)) x = (H.faceMap.symm ^ (m + 1)) x := hzz
        rcases Nat.lt_or_ge (m + 1) (H.face x).ncard with hlt | hge
        · refine orbitMap_pow_inj (H.faceMap_permutes.symm) (x := x)
            (a := u + 1) (b := m + 1) (by omega)
            (by rw [PermutesOn.orbitMap_symm H.faceMap_permutes x]; exact hlt) hfeq
        · have hmeq : m + 1 = (H.face x).ncard := by omega
          have hFx : (H.faceMap.symm ^ (H.face x).ncard) x = x := by
            have hpc := H.pow_card_face_apply_self x
            have hstep2 : x = (H.faceMap.symm ^ (H.face x).ncard) x :=
              (pow_apply_iff_inv_pow_apply H.faceMap (H.face x).ncard x x).mp hpc.symm
            exact hstep2.symm
          rw [hmeq] at hfeq
          rw [hFx] at hfeq
          refine orbitMap_pow_inj (H.faceMap_permutes.symm) (x := x)
            (a := 0) (b := u + 1) (by omega)
            (by
              rw [PermutesOn.orbitMap_symm H.faceMap_permutes x]
              have h2c : (orbitMap H.faceMap x).ncard = (H.face x).ncard := rfl
              omega)
            (show x = (H.faceMap.symm ^ (u + 1)) x from hfeq.symm)
  rw [H.isInjContour_iff]
  refine ⟨H.isContour_complementPt hplain hnn hx _, ?_⟩
  intro i j hij hji hcontra
  exact main j i hji hij hcontra

/-! ## 受限 hypermap 与 final loops（`hypermap.hl`:11174–11408） -/

/-- `hypermap.hl`:11174 `is_restricted`。 -/
def IsRestricted (H : Hypermap α) : Prop :=
  H.darts ≠ ∅ ∧ H.Planar ∧ H.Plain ∧ H.Connected ∧ H.Simple ∧ H.IsNoDoubleJoins ∧
    H.EdgeNondegenerate ∧ H.NodeNondegenerate ∧
    ∀ x ∈ H.darts, 3 ≤ (H.face x).ncard

/-- HOL `GET_PLANAR_PROPERTY` 等拆解宏的访问引理。 -/
theorem IsRestricted.planar {H : Hypermap α} (h : H.IsRestricted) : H.Planar := h.2.1

theorem IsRestricted.plain {H : Hypermap α} (h : H.IsRestricted) : H.Plain := h.2.2.1

theorem IsRestricted.connected {H : Hypermap α} (h : H.IsRestricted) : H.Connected :=
  h.2.2.2.1

theorem IsRestricted.simple {H : Hypermap α} (h : H.IsRestricted) : H.Simple := h.2.2.2.2.1

theorem IsRestricted.noDoubleJoins {H : Hypermap α} (h : H.IsRestricted) :
    H.IsNoDoubleJoins := h.2.2.2.2.2.1

theorem IsRestricted.edgeNondegenerate {H : Hypermap α} (h : H.IsRestricted) :
    H.EdgeNondegenerate := h.2.2.2.2.2.2.1

theorem IsRestricted.nodeNondegenerate {H : Hypermap α} (h : H.IsRestricted) :
    H.NodeNondegenerate := h.2.2.2.2.2.2.2.1

theorem IsRestricted.three_le_ncard_face {H : Hypermap α} (h : H.IsRestricted)
    {x : α} (hx : x ∈ H.darts) : 3 ≤ (H.face x).ncard :=
  h.2.2.2.2.2.2.2.2 x hx

/-- `hypermap.hl`:11177 `final_loops`。 -/
def finalLoops (H : Hypermap α) (NF : Set (Loop α)) : Set (Loop α) :=
  {L | L ∈ NF ∧ ∃ x ∈ L.darts, L = H.loopOfFace x}

/-- `hypermap.hl`:11180 `darts_in_final_loops`。 -/
def dartsInFinalLoops (H : Hypermap α) (NF : Set (Loop α)) : Set α :=
  ⋃ L ∈ H.finalLoops NF, (L.darts : Set α)

/-- `hypermap.hl`:11184 `is_in_darts_in_final_loops`。 -/
theorem mem_dartsInFinalLoops (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {x : α}
    (hx : x ∈ L.darts) (hL : L ∈ H.finalLoops NF) :
    x ∈ H.dartsInFinalLoops NF :=
  Set.mem_iUnion₂.mpr ⟨L, hL, Finset.mem_coe.mpr hx⟩

/-- `hypermap.hl`:11187 `lemma_in_darts_in_final_loops`。 -/
theorem mem_dartsInFinalLoops_iff (H : Hypermap α) {NF : Set (Loop α)} {x : α} :
    x ∈ H.dartsInFinalLoops NF ↔ ∃ L ∈ H.finalLoops NF, x ∈ L.darts := by
  constructor
  · intro hmem
    rw [dartsInFinalLoops, Set.mem_iUnion₂] at hmem
    obtain ⟨L, hL, hx⟩ := hmem
    exact ⟨L, hL, Finset.mem_coe.mp hx⟩
  · rintro ⟨L, hL, hx⟩
    exact H.mem_dartsInFinalLoops hx hL

/-- `hypermap.hl`:11199 `lemma_not_in_darts_in_final_loops`。 -/
theorem not_mem_dartsInFinalLoops (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    {x : α} (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hLnot : L ∉ H.finalLoops NF)
    (hx : x ∈ L.darts) : x ∉ H.dartsInFinalLoops NF := by
  intro hmem
  obtain ⟨L', hL', hx'⟩ := H.mem_dartsInFinalLoops_iff.mp hmem
  have hL'NF : L' ∈ NF := by
    obtain ⟨h1, -⟩ := id hL'
    exact h1
  have hLL : L' = L := hnf.eq_of_mem_of_mem hL'NF hL hx' hx
  rw [hLL] at hL'
  exact hLnot hL'

/-- `hypermap.hl`:11215 `lemma_power_final_loops_loop_map`。 -/
theorem pow_faceMap_eq_pow_map_final (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    {x : α} (hL : L ∈ H.finalLoops NF) (hx : x ∈ L.darts) (n : ℕ) :
    (H.faceMap ^ n) x = (L.map ^ n) x := by
  obtain ⟨-, y, hy, rfl⟩ := hL
  have hxy : x ∈ H.face y := by
    rw [← H.loopOfFace_darts]
    exact Finset.mem_coe.mpr hx
  rw [H.loopOfFace_congr (H.face_eq_of_mem hxy)]
  exact (H.loopOfFace_map_pow_apply (mem_orbitMap_self _ _) n).symm

/-- `hypermap.hl`:11225 `lemma_true_loop1`。 -/
theorem mem_finalLoops_iff_pow_eq (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hres : H.IsRestricted) (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) :
    L ∈ H.finalLoops NF ↔
      ∃ x ∈ L.darts, ∀ n : ℕ, (H.faceMap ^ n) x = (L.map ^ n) x := by
  constructor
  · intro hfin
    obtain ⟨-, x, hx, -⟩ := id hfin
    exact ⟨x, hx, fun n => H.pow_faceMap_eq_pow_map_final hfin hx n⟩
  · rintro ⟨x, hx, hpow⟩
    refine ⟨hL, x, hx, ?_⟩
    have hco : ↑L.darts = H.face x := by
      rw [L.eq_orbitMap_of_mem hx]
      exact orbitMap_eq_of_pow_apply_eq L.map H.faceMap x (fun n => (hpow n).symm)
    apply Loop.ext
    · show L.darts = H.faceFinset x
      apply Finset.coe_inj.mp
      rw [hco]
      exact (H.faceFinset_coe x).symm
    · apply Equiv.ext_iff.mpr
      intro z
      by_cases hz : z ∈ L.darts
      · have hzf : z ∈ H.face x := by
          rw [← hco]; exact Finset.mem_coe.mpr hz
        obtain ⟨k, hk⟩ := id hzf
        have hzk : (L.map ^ k) x = z := by rw [← hk, hpow k]
        have h1 : (H.loopOfFace x).map z = H.faceMap z := by
          show res H.faceMap (H.faceFinset x) z = H.faceMap z
          exact res_apply_of_mem ((H.mem_faceFinset x z).mpr hzf)
        have h2 : L.map z = H.faceMap z := by
          have hiter : ∀ (f : Equiv.Perm α) (m : ℕ) (w : α), (f ^ (m + 1)) w = f ((f ^ m) w) :=
            fun f m w => by rw [pow_succ', Equiv.Perm.mul_apply]
          calc L.map z = (L.map ^ (k + 1)) x := by rw [← hzk, hiter]
            _ = (H.faceMap ^ (k + 1)) x := (hpow (k + 1)).symm
            _ = H.faceMap z := by rw [hiter, hk]
        rw [h1, h2]
      · have hzf : z ∉ H.faceFinset x := fun hc => hz (by
          have h1 : z ∈ H.face x := (H.mem_faceFinset x z).mp hc
          rw [← hco] at h1
          exact Finset.mem_coe.mp h1)
        have h1 : (H.loopOfFace x).map z = z := by
          show res H.faceMap (H.faceFinset x) z = z
          exact res_apply_of_not_mem hzf
        rw [h1, L.map_permutes z hz]

/-- `hypermap.hl`:11266 `lemma_true_loop`。 -/
theorem mem_finalLoops_iff_darts_eq_face (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hres : H.IsRestricted) (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) :
    L ∈ H.finalLoops NF ↔ ∃ x : α, ↑L.darts = H.face x := by
  constructor
  · intro hfin
    obtain ⟨x, hx, hpow⟩ := (H.mem_finalLoops_iff_pow_eq hres hnf hL).mp hfin
    refine ⟨x, ?_⟩
    rw [L.eq_orbitMap_of_mem hx]
    exact orbitMap_eq_of_pow_apply_eq L.map H.faceMap x (fun n => (hpow n).symm)
  · rintro ⟨x, hdarts⟩
    have hxd : x ∈ L.darts := by
      have hx1 : x ∈ H.face x := mem_orbitMap_self _ _
      rw [← hdarts] at hx1
      exact Finset.mem_coe.mp hx1
    refine (H.mem_finalLoops_iff_pow_eq hres hnf hL).mpr ⟨x, hxd, ?_⟩
    intro n
    induction n with
      | zero => rw [pow_zero, pow_zero]
      | succ k ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
        have hyd : (L.map ^ k) x ∈ L.darts := L.pow_map_mem hxd k
        have hydart : (L.map ^ k) x ∈ H.darts :=
          H.mem_darts_of_isNormalFamily hnf hL hyd
        have hyface : (L.map ^ k) x ∈ H.face x := by
          rw [← hdarts]; exact Finset.mem_coe.mpr hyd
        have hstep : L.map ((L.map ^ k) x) = H.faceMap ((L.map ^ k) x) ∨
            L.map ((L.map ^ k) x) = H.nodeMap.symm ((L.map ^ k) x) :=
          (hnf.1 L hL).1 _ hyd
        rcases hstep with hb | hb
        · exact hb.symm
        · exfalso
          have hzdart : L.map ((L.map ^ k) x) ∈ L.darts := L.map_permutes.apply_mem hyd
          have hzface : L.map ((L.map ^ k) x) ∈ H.face x := by
            rw [← hdarts]; exact Finset.mem_coe.mpr hzdart
          have hzface' : L.map ((L.map ^ k) x) ∈ H.face ((L.map ^ k) x) := by
            rw [← H.face_eq_of_mem hyface]
            exact hzface
          have hznode : L.map ((L.map ^ k) x) ∈ H.node ((L.map ^ k) x) := by
            rw [hb]
            exact H.nodeMap_symm_mem_node (mem_orbitMap_self _ _)
          have hsi : H.node ((L.map ^ k) x) ∩ H.face ((L.map ^ k) x) = {(L.map ^ k) x} :=
            Hypermap.Simple.apply H hres.simple ((L.map ^ k) x)
          have hzmem : L.map ((L.map ^ k) x) ∈
              H.node ((L.map ^ k) x) ∩ H.face ((L.map ^ k) x) := ⟨hznode, hzface'⟩
          rw [hsi] at hzmem
          have hz : L.map ((L.map ^ k) x) = (L.map ^ k) x :=
            Set.mem_singleton_iff.mp hzmem
          have hnsy : H.nodeMap.symm ((L.map ^ k) x) = (L.map ^ k) x := hb.symm.trans hz
          have e1 : H.nodeMap (H.nodeMap.symm ((L.map ^ k) x)) = (L.map ^ k) x :=
            Equiv.apply_symm_apply _ _
          rw [hnsy] at e1
          exact hres.nodeNondegenerate _ hydart e1

/-- `hypermap.hl`:11306 `lemma_loop_map_on_normal_loop`。 -/
theorem loopMap_eq_faceMap_or_nodeMap_symm (H : Hypermap α) {NF : Set (Loop α)}
    {L : Loop α} {x : α} (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    L.map x = H.faceMap x ∨ L.map x = H.nodeMap.symm x :=
  (hnf.1 L hL).1 x hx

/-- `hypermap.hl`:11314 `lemma_loop_map_exclusive`。 -/
theorem loopMap_eq_faceMap_iff (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {x : α}
    (hres : H.IsRestricted) (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    L.map x = H.faceMap x ↔ L.map x ≠ H.nodeMap.symm x := by
  have hEF : H.faceMap x ≠ H.nodeMap.symm x :=
    H.edgeNondegenerate_iff.mp hres.edgeNondegenerate x
      (H.mem_darts_of_isNormalFamily hnf hL hx)
  rcases H.loopMap_eq_faceMap_or_nodeMap_symm hnf hL hx with h | h
  · rw [h]
    exact ⟨fun _ => hEF, fun _ => rfl⟩
  · rw [h]
    exact ⟨fun hcon _ => hEF hcon.symm, fun hne => absurd rfl hne⟩

/-- `hypermap.hl`:11327 `lemma_head_of_atom_via_restricted`。 -/
theorem headOfAtom_eq_self_iff (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {x : α}
    (hres : H.IsRestricted) (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    H.headOfAtom NF x = x ↔ L.map x = H.faceMap x := by
  constructor
  · intro hh
    obtain ⟨-, hmap⟩ := H.headOfAtom_mem_atom hnf hL hx
    rw [hh] at hmap
    rcases H.loopMap_eq_faceMap_or_nodeMap_symm hnf hL hx with h | h
    · exact h
    · exact absurd h hmap
  · intro hmap
    exact H.headOfAtom_eq hnf hL hx (H.atom_reflect L x)
      ((H.loopMap_eq_faceMap_iff hres hnf hL hx).mp hmap)

/-- `hypermap.hl`:11340 `lemma_tail_of_atom_via_restricted`。 -/
theorem tailOfAtom_eq_self_iff (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {x : α}
    (hres : H.IsRestricted) (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    H.tailOfAtom NF x = x ↔ x = H.faceMap (L.invMap x) := by
  have hy : L.invMap x ∈ L.darts := L.map_permutes.symm_apply_mem hx
  constructor
  · intro ht
    obtain ⟨-, htne⟩ := H.tailOfAtom_mem_atom hnf hL hx
    rw [ht] at htne
    rcases H.loopMap_eq_faceMap_or_nodeMap_symm hnf hL hy with h | h
    · exact ((L.inverse_evaluation x).2.symm.trans h)
    · exact absurd ((L.inverse_evaluation x).2.symm.trans h) htne
  · intro hxfe
    have hne : x ≠ H.nodeMap.symm (L.invMap x) := by
      intro hcon
      exact (H.edgeNondegenerate_iff.mp hres.edgeNondegenerate (L.invMap x)
        (H.mem_darts_of_isNormalFamily hnf hL hy)) (hxfe.symm.trans hcon)
    exact H.tailOfAtom_eq hnf hL hx (H.atom_reflect L x) hne

/-- `hypermap.hl`:11373 `lemma_tail_of_atom`。 -/
theorem tailOfAtom_eq_iff_of_mem_atom (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    {x y : α} (hres : H.IsRestricted) (hnf : H.IsNormalFamily NF) (hL : L ∈ NF)
    (hx : x ∈ L.darts) (hy : y ∈ H.atom L x) :
    H.tailOfAtom NF x = y ↔ y = H.faceMap (L.invMap y) := by
  have hyd : y ∈ L.darts := H.mem_darts_of_mem_atom hx hy
  have hchg := H.headTailOfAtom_congr hnf hL hx hy
  constructor
  · intro ht
    have hty : H.tailOfAtom NF y = y := by
      rw [hchg.2]
      exact ht
    exact (H.tailOfAtom_eq_self_iff hres hnf hL hyd).mp hty
  · intro hyf
    have hty : H.tailOfAtom NF y = y :=
      (H.tailOfAtom_eq_self_iff hres hnf hL hyd).mpr hyf
    rw [← hchg.2]
    exact hty

/-- `hypermap.hl`:11381 `lemma_singleton_atom`。 -/
theorem atom_eq_singleton_iff (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {x : α}
    (hres : H.IsRestricted) (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    H.atom L x = {x} ↔ L.map x = H.faceMap x ∧ H.faceMap (L.invMap x) = x := by
  constructor
  · intro hatom
    obtain ⟨hhead, -⟩ := H.headOfAtom_mem_atom hnf hL hx
    rw [hatom] at hhead
    have hh := Set.mem_singleton_iff.mp hhead
    obtain ⟨htail, -⟩ := H.tailOfAtom_mem_atom hnf hL hx
    rw [hatom] at htail
    have ht := Set.mem_singleton_iff.mp htail
    exact ⟨(H.headOfAtom_eq_self_iff hres hnf hL hx).mp hh,
      ((H.tailOfAtom_eq_self_iff hres hnf hL hx).mp ht).symm⟩
  · rintro ⟨hmap, hinv⟩
    have hh : H.headOfAtom NF x = x := (H.headOfAtom_eq_self_iff hres hnf hL hx).mpr hmap
    have ht : H.tailOfAtom NF x = x :=
      (H.tailOfAtom_eq_self_iff hres hnf hL hx).mpr hinv.symm
    exact H.atom_one_point hnf hL hx (hh.trans ht.symm)

/-! ## split condition 与 hyp'm/S/y（`hypermap.hl`:11410–11556） -/

/-- `hypermap.hl`:11410 `is_split_condition`。 -/
def IsSplitCondition (H : Hypermap α) (NF : Set (Loop α)) (L : Loop α) (x : α) : Prop :=
  H.IsRestricted ∧ H.IsNormalFamily NF ∧ L ∈ NF ∧ L ∉ H.finalLoops NF ∧
    x ∈ L.darts ∧ H.headOfAtom NF x = x

/-- `hypermap.hl`:11413 `lemma_hyp_m_Exists`。 -/
theorem exists_hyp_m (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {x : α}
    (hsplit : H.IsSplitCondition NF L x) :
    ∃ m : ℕ, (∀ i ≤ m + 1, (L.map ^ i) x = (H.faceMap ^ i) x) ∧
      (L.map ^ (m + 2)) x ≠ (H.faceMap ^ (m + 2)) x := by
  obtain ⟨hres, hnf, hL, hLnot, hx, hhead⟩ := id hsplit
  by_contra hcon
  push_neg at hcon
  have base1 : (L.map ^ 1) x = (H.faceMap ^ 1) x := by
    rw [pow_one, pow_one]
    exact (H.headOfAtom_eq_self_iff hres hnf hL hx).mp hhead
  have hall : ∀ n : ℕ, ∀ m ≤ n, (L.map ^ m) x = (H.faceMap ^ m) x := by
    intro n
    induction n with
    | zero =>
      intro m hm
      have hm0 : m = 0 := Nat.le_zero.mp hm
      subst hm0
      rw [pow_zero, pow_zero]
    | succ k ih =>
      intro m hm
      rcases Nat.lt_or_ge m (k + 1) with hlt | hge
      · exact ih m (Nat.lt_succ_iff.mp hlt)
      · have hmK : m = k + 1 := Nat.le_antisymm hm hge
        subst hmK
        cases k with
        | zero => exact base1
        | succ k' =>
          exact hcon k' (fun i hi => ih i hi)
  exact hLnot ((H.mem_finalLoops_iff_pow_eq hres hnf hL).mpr
    ⟨x, hx, fun n => (hall n n le_rfl).symm⟩)

/-- `hypermap.hl`:11442 `hyp'm`（`new_specification` 的选择函数实现）。 -/
noncomputable def hypM (H : Hypermap α) (NF : Set (Loop α)) (L : Loop α) (x : α) : ℕ :=
  open Classical in
  if h : H.IsSplitCondition NF L x then Classical.choose (H.exists_hyp_m h) else 0

/-- `hyp'm` 的规范（`lemma_hyp_m` 的 specification 部分）。 -/
theorem hypM_spec (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {x : α}
    (hsplit : H.IsSplitCondition NF L x) :
    (∀ i ≤ H.hypM NF L x + 1, (L.map ^ i) x = (H.faceMap ^ i) x) ∧
      (L.map ^ (H.hypM NF L x + 2)) x ≠ (H.faceMap ^ (H.hypM NF L x + 2)) x := by
  have h := Classical.choose_spec (H.exists_hyp_m hsplit)
  rw [show H.hypM NF L x = Classical.choose (H.exists_hyp_m hsplit) from dif_pos hsplit]
  exact h

/-- `hypermap.hl`:11444 `lemma_bound_hyp_m`。 -/
theorem hypM_lt_face (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {x : α}
    (hsplit : H.IsSplitCondition NF L x) :
    H.hypM NF L x + 1 < (H.face x).ncard := by
  obtain ⟨hres, hnf, hL, hLnot, hx, -⟩ := id hsplit
  have hspec := H.hypM_spec hsplit
  by_contra hcon
  push_neg at hcon
  have hcpos : 0 < (H.face x).ncard := by
    have h1 : 0 < (orbitMap H.faceMap x).ncard := by
      rw [Set.ncard_pos (orbitMap_finite H.faceMap_permutes x)]
      exact ⟨x, mem_orbitMap_self _ _⟩
    exact h1
  have hall : ∀ n : ℕ, (L.map ^ n) x = (H.faceMap ^ n) x := by
    intro n
    obtain ⟨q, r, hqr, hr⟩ : ∃ q r : ℕ, n = r + q * (H.face x).ncard ∧ r < (H.face x).ncard :=
      ⟨n / (H.face x).ncard, n % (H.face x).ncard,
        by rw [Nat.mul_comm]; exact (Nat.mod_add_div n (H.face x).ncard).symm,
        Nat.mod_lt n hcpos⟩
    have hfixF : (H.faceMap ^ (q * (H.face x).ncard)) x = x := by
      rw [pow_mul']
      exact pow_fix_pow H.faceMap (H.pow_card_face_apply_self x) q
    have hfixL : (L.map ^ (q * (H.face x).ncard)) x = x := by
      have h1 : (L.map ^ (H.face x).ncard) x = (H.faceMap ^ (H.face x).ncard) x :=
        hspec.1 _ (by omega)
      rw [pow_mul']
      refine pow_fix_pow L.map ?_ q
      rw [h1]
      exact H.pow_card_face_apply_self x
    calc (L.map ^ n) x = (L.map ^ (r + q * (H.face x).ncard)) x := by rw [hqr]
      _ = (L.map ^ r) x := by rw [pow_add, Equiv.Perm.mul_apply, hfixL]
      _ = (H.faceMap ^ r) x := hspec.1 r (by omega)
      _ = (H.faceMap ^ (r + q * (H.face x).ncard)) x := by
          rw [pow_add, Equiv.Perm.mul_apply, hfixF]
      _ = (H.faceMap ^ n) x := by rw [hqr]
  exact hLnot ((H.mem_finalLoops_iff_pow_eq hres hnf hL).mpr
    ⟨x, hx, fun n => (hall n).symm⟩)

/-- `hypermap.hl`:11467 `lemma_congruence_on_face`。 -/
theorem exists_mul_ncard_add_of_pow_eq_face (H : Hypermap α) {x : α} {n m : ℕ}
    (hn : n < (H.face x).ncard) (h : (H.faceMap ^ n) x = (H.faceMap ^ m) x) :
    ∃ q : ℕ, m = q * (H.face x).ncard + n :=
  H.faceMap_permutes.exists_mul_ncard_add_of_pow_eq hn h

/-- `hypermap.hl`:11472 `hyp'S`。 -/
noncomputable def hypS (H : Hypermap α) (NF : Set (Loop α)) (L : Loop α) (x : α) : Set α :=
  (fun i : ℕ => (H.faceMap ^ i) x) '' Set.Icc 1 (H.hypM NF L x)

/-- `hypermap.hl`:11475 `lemma_hyp_S_sub_loop`。 -/
theorem hypS_subset_darts (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {x : α}
    (hsplit : H.IsSplitCondition NF L x) :
    H.hypS NF L x ⊆ ↑L.darts := by
  intro z hz
  rw [hypS, Set.mem_image] at hz
  obtain ⟨i, hi, rfl⟩ := hz
  rw [Set.mem_Icc] at hi
  have hP := (H.hypM_spec hsplit).1 i (by omega)
  rw [← hP]
  exact Finset.mem_coe.mpr (L.pow_map_mem hsplit.2.2.2.2.1 i)

/-- `hypermap.hl`:11488 `empty_flagged`（书中的 flag 定义在商 hypermap 上，
此处按覆盖 hypermap 表述）。 -/
def EmptyFlagged (H : Hypermap α) (NF : Set (Loop α)) : Prop :=
  (∀ x ∈ H.dartsInFinalLoops NF, ∀ y ∈ H.dartsInFinalLoops NF,
      ∃ p : ℕ → α, ∃ k : ℕ, p 0 = x ∧ p k = y ∧ H.isContour p k ∧
        ↑(Loop.pathSupport p k) ⊆ H.dartsInFinalLoops NF) ∧
  (∀ L ∈ NF, ∀ x ∈ L.darts, L ∉ H.finalLoops NF →
      H.edgeMap (H.headOfAtom NF x) ∈ H.dartsInFinalLoops NF)

/-- `hypermap.hl`:11496 `s_flagged`。 -/
def SFlagged (H : Hypermap α) (NF : Set (Loop α)) (L : Loop α) (x : α) : Prop :=
  (∀ u ∈ H.dartsInFinalLoops NF, ∀ v ∈ H.dartsInFinalLoops NF,
      ∃ p : ℕ → α, ∃ k : ℕ, p 0 = u ∧ p k = v ∧ H.isContour p k ∧
        ↑(Loop.pathSupport p k) ⊆ H.dartsInFinalLoops NF) ∧
  (∀ L' ∈ NF, ∀ y ∈ L'.darts, L' ∉ H.finalLoops NF →
      H.headOfAtom NF y ∉ H.hypS NF L x →
      H.edgeMap (H.headOfAtom NF y) ∈ H.dartsInFinalLoops NF ∪ H.hypS NF L x)

/-- `hypermap.hl`:11505 `hyp'y`。 -/
noncomputable def hypY (H : Hypermap α) (NF : Set (Loop α)) (L : Loop α) (x : α) : α :=
  (H.faceMap ^ (H.hypM NF L x + 1)) x

/-- `hypermap.hl`:11507 `lemma_loop_eq_face`。 -/
theorem darts_eq_face_of_period (H : Hypermap α) {L : Loop α} {x : α} {n : ℕ}
    (hn : 1 ≤ n) (hx : x ∈ L.darts)
    (hagree : ∀ i ≤ n, (L.map ^ i) x = (H.faceMap ^ i) x)
    (hfix : (L.map ^ n) x = x) :
    ↑L.darts = H.face x ∧ L.darts.card ≤ n := by
  have hnn : n ≠ 0 := by omega
  have hfacefix : (H.faceMap ^ n) x = x := (hagree n le_rfl).symm.trans hfix
  have hEqImg : (fun k : ℕ => (L.map ^ k) x) '' ↑(Finset.range n)
      = (fun k : ℕ => (H.faceMap ^ k) x) '' ↑(Finset.range n) :=
    Set.image_congr (fun k hk => hagree k (Nat.le_of_lt (Finset.mem_range.mp hk)))
  have hco : ↑L.darts = H.face x :=
    (L.eq_orbitMap_of_mem hx).trans
      ((orbit_cyclic L.map hnn hfix).trans
        (hEqImg.trans (orbit_cyclic H.faceMap hnn hfacefix).symm))
  refine ⟨hco, ?_⟩
  have himg : ((fun k : ℕ => (L.map ^ k) x) '' ↑(Finset.range n)) = H.face x :=
    hEqImg.trans (orbit_cyclic H.faceMap hnn hfacefix).symm
  have hf2 : L.darts = (Finset.range n).image (fun k : ℕ => (L.map ^ k) x) := by
    apply Finset.coe_inj.mp
    rw [Finset.coe_image, hco, himg]
  have hle := Finset.card_image_le (f := fun k : ℕ => (L.map ^ k) x) (s := Finset.range n)
  rw [Finset.card_range] at hle
  rw [hf2]
  exact hle

/-- `hypermap.hl`:11522 `lemma_on_hyp_y`。 -/
theorem on_hypY (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {x : α}
    (hsplit : H.IsSplitCondition NF L x) :
    H.hypY NF L x ∈ L.darts ∧
      L.map (H.hypY NF L x) = H.nodeMap.symm (H.hypY NF L x) ∧
      H.node (H.hypY NF L x) ≠ H.node x := by
  obtain ⟨hres, hnf, hL, -, hx, -⟩ := id hsplit
  have hspec := H.hypM_spec hsplit
  have hyy : H.hypY NF L x = (H.faceMap ^ (H.hypM NF L x + 1)) x := rfl
  rw [hyy]
  have hy1 : (L.map ^ (H.hypM NF L x + 1)) x = (H.faceMap ^ (H.hypM NF L x + 1)) x :=
    hspec.1 _ (by omega)
  have hyd : (H.faceMap ^ (H.hypM NF L x + 1)) x ∈ L.darts := by
    rw [← hy1]
    exact L.pow_map_mem hx _
  have hiter : ∀ (f : Equiv.Perm α) (k : ℕ) (w : α), (f ^ (k + 1)) w = f ((f ^ k) w) :=
    fun f k w => by rw [pow_succ', Equiv.Perm.mul_apply]
  have hnodesym : L.map ((H.faceMap ^ (H.hypM NF L x + 1)) x)
      = H.nodeMap.symm ((H.faceMap ^ (H.hypM NF L x + 1)) x) := by
    rcases H.loopMap_eq_faceMap_or_nodeMap_symm hnf hL hyd with h | h
    · exfalso
      refine hspec.2 ?_
      calc (L.map ^ (H.hypM NF L x + 2)) x
          = L.map ((L.map ^ (H.hypM NF L x + 1)) x) := hiter L.map _ x
        _ = L.map ((H.faceMap ^ (H.hypM NF L x + 1)) x) := by rw [hy1]
        _ = H.faceMap ((H.faceMap ^ (H.hypM NF L x + 1)) x) := h
        _ = (H.faceMap ^ (H.hypM NF L x + 2)) x := (hiter H.faceMap _ x).symm
    · exact h
  refine ⟨hyd, hnodesym, ?_⟩
  intro hnodeq
  have hfx : (H.faceMap ^ (H.hypM NF L x + 1)) x ∈ H.face x :=
    H.pow_faceMap_mem_face x _
  have hny : (H.faceMap ^ (H.hypM NF L x + 1)) x ∈ H.node ((H.faceMap ^ (H.hypM NF L x + 1)) x) :=
    mem_orbitMap_self _ _
  rw [hnodeq] at hny
  have hnx : (H.faceMap ^ (H.hypM NF L x + 1)) x ∈ H.node x := hny
  have hsi : H.node x ∩ H.face x = {x} := Hypermap.Simple.apply H hres.simple x
  have hmem : (H.faceMap ^ (H.hypM NF L x + 1)) x ∈ H.node x ∩ H.face x := ⟨hnx, hfx⟩
  rw [hsi] at hmem
  have hyx : (H.faceMap ^ (H.hypM NF L x + 1)) x = x := Set.mem_singleton_iff.mp hmem
  have hmapx : L.map x = H.nodeMap.symm x := by rw [← hyx]; exact hnodesym
  have hf1 := hspec.1 1 (by omega)
  rw [pow_one, pow_one] at hf1
  exact (H.edgeNondegenerate_iff.mp hres.edgeNondegenerate x
    (H.mem_darts_of_isNormalFamily hnf hL hx)) (hf1.symm.trans hmapx)

/-! ## 商面等值线与 hyp'm 的原子族上界（`hypermap.hl`:11562–11716） -/

/-- `hypermap.hl`:11562 `lemma_face_contour_on_loop`。 -/
theorem faceContour_on_loop (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {x : α}
    {m : ℕ} (hres : H.IsRestricted) (hnf : H.IsNormalFamily NF) (hL : L ∈ NF)
    (hx : x ∈ L.darts) (hhead : H.headOfAtom NF x = x)
    (hagree : ∀ i ≤ m + 1, (L.map ^ i) x = (H.faceMap ^ i) x) :
    (∀ i, 1 ≤ i → i ≤ m → H.atom L ((L.map ^ i) x) = {(H.faceMap ^ i) x}) ∧
    (∀ i, 1 ≤ i → i ≤ m →
      (H.fQuotientPerm hnf ^ i) (H.atom L x) = {(H.faceMap ^ i) x}) ∧
    (H.fQuotientPerm hnf ^ (m + 1)) (H.atom L x)
      = H.atom L ((H.faceMap ^ (m + 1)) x) := by
  have hiter : ∀ (f : Equiv.Perm α) (k : ℕ) (w : α),
      (f ^ (k + 1)) w = f ((f ^ k) w) := fun f k w => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have hiterS : ∀ (f : Equiv.Perm (Set α)) (k : ℕ) (w : Set α),
      (f ^ (k + 1)) w = f ((f ^ k) w) := fun f k w => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  -- 单点原子上的商面映射
  have hfq : ∀ u : α, u ∈ L.darts → H.atom L u = {u} →
      H.fQuotientPerm hnf (H.atom L u) = H.atom L (H.faceMap u) := by
    intro u hu hatom
    rw [H.fQuotientPerm_apply hnf, H.fQuotient_atom hnf hL hu]
    have hhh := (H.headOfAtom_mem_atom hnf hL hu).1
    rw [hatom] at hhh
    have huu : H.headOfAtom NF u = u := Set.mem_singleton_iff.mp hhh
    rw [huu]
  -- 第一部分
  have part1 : ∀ i, 1 ≤ i → i ≤ m → H.atom L ((L.map ^ i) x) = {(H.faceMap ^ i) x} := by
    intro i hi1 hi2
    obtain ⟨d, hd⟩ : ∃ d : ℕ, i = d + 1 := ⟨i - 1, by omega⟩
    subst hd
    have hye : (L.map ^ (d + 1)) x = (H.faceMap ^ (d + 1)) x :=
      hagree (d + 1) (by omega)
    have hyd : (H.faceMap ^ (d + 1)) x ∈ L.darts := by
      rw [← hye]
      exact L.pow_map_mem hx _
    rw [hye, H.atom_eq_singleton_iff hres hnf hL hyd]
    constructor
    · have e1 := hagree (d + 2) (by omega)
      have e2 := hiter L.map (d + 1) x
      have e3 := hiter H.faceMap (d + 1) x
      calc L.map ((H.faceMap ^ (d + 1)) x)
          = L.map ((L.map ^ (d + 1)) x) := by rw [hye]
        _ = (L.map ^ (d + 2)) x := e2.symm
        _ = (H.faceMap ^ (d + 2)) x := e1
        _ = H.faceMap ((H.faceMap ^ (d + 1)) x) := e3
    · have e0 : L.invMap ((H.faceMap ^ (d + 1)) x) = (L.map ^ d) x := by
        rw [← hye, hiter L.map d x]
        exact (L.inverse_evaluation _).1
      rw [e0]
      have e4 := hagree d (by omega)
      calc H.faceMap ((L.map ^ d) x)
          = H.faceMap ((H.faceMap ^ d) x) := by rw [e4]
        _ = (H.faceMap ^ (d + 1)) x := (hiter H.faceMap d x).symm
  -- 第二部分
  have part2 : ∀ i, 1 ≤ i → i ≤ m →
      (H.fQuotientPerm hnf ^ i) (H.atom L x) = {(H.faceMap ^ i) x} := by
    intro i hi1 hi2
    induction i with
    | zero => omega
    | succ d hd =>
      rcases Nat.eq_zero_or_pos d with rfl | hd0
      · show (H.fQuotientPerm hnf) (H.atom L x) = {H.faceMap x}
        rw [H.fQuotientPerm_apply hnf, H.fQuotient_atom hnf hL hx, hhead]
        have hmf1 : L.map x = H.faceMap x := by
          have h := hagree 1 (by omega)
          rw [pow_one, pow_one] at h
          exact h
        have h1 := part1 1 (by omega) (by omega)
        rw [pow_one, pow_one, hmf1] at h1
        exact h1
      · have hdIH := hd hd0 (by omega)
        have hdagree : (L.map ^ d) x = (H.faceMap ^ d) x := hagree d (by omega)
        have hud : (H.faceMap ^ d) x ∈ L.darts := by
          rw [← hdagree]
          exact L.pow_map_mem hx _
        have hu1 := part1 d hd0 (by omega)
        rw [hdagree] at hu1
        rw [hiterS (H.fQuotientPerm hnf) d (H.atom L x), hdIH, ← hu1,
          hfq _ hud hu1, ← hiter H.faceMap d x]
        have hp := part1 (d + 1) (by omega) (by omega)
        rw [hagree (d + 1) (by omega)] at hp
        exact hp
  refine ⟨part1, part2, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · show (H.fQuotientPerm hnf) (H.atom L x) = H.atom L (H.faceMap x)
    rw [H.fQuotientPerm_apply hnf, H.fQuotient_atom hnf hL hx, hhead]
  · have hmIH := part2 m (by omega) (by omega)
    have hdagree : (L.map ^ m) x = (H.faceMap ^ m) x := hagree m (by omega)
    have hud : (H.faceMap ^ m) x ∈ L.darts := by
      rw [← hdagree]
      exact L.pow_map_mem hx _
    have hu1 := part1 m (by omega) (by omega)
    rw [hdagree] at hu1
    rw [hiterS (H.fQuotientPerm hnf) m (H.atom L x), hmIH, ← hu1,
      hfq _ hud hu1, ← hiter H.faceMap m x]

/-- `hypermap.hl`:11654 `lemma_atom_on_inside_dart`。 -/
theorem atom_on_inside_dart (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {x : α}
    (hsplit : H.IsSplitCondition NF L x) :
    (∀ i, 1 ≤ i → i ≤ H.hypM NF L x →
      (H.fQuotientPerm hsplit.2.1 ^ i) (H.atom L x) = {(H.faceMap ^ i) x}) ∧
    (H.fQuotientPerm hsplit.2.1 ^ (H.hypM NF L x + 1)) (H.atom L x)
      = H.atom L (H.hypY NF L x) := by
  have hmain := H.faceContour_on_loop hsplit.1 hsplit.2.1 hsplit.2.2.1 hsplit.2.2.2.2.1
    hsplit.2.2.2.2.2 (H.hypM_spec hsplit).1
  exact ⟨hmain.2.1, hmain.2.2⟩

/-- `hypermap.hl`:11664 `lemma_hyp_m_and_length_atoms_of_loop`。 -/
theorem hypM_lt_atomsOfLoop (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {x : α}
    (hsplit : H.IsSplitCondition NF L x) :
    H.hypM NF L x + 1 < (H.atomsOfLoop L).ncard := by
  obtain ⟨hres, hnf, hL, hLnot, hx, hhead⟩ := id hsplit
  have hspec := H.hypM_spec hsplit
  have hiter : ∀ (f : Equiv.Perm α) (k : ℕ) (w : α),
      (f ^ (k + 1)) w = f ((f ^ k) w) := fun f k w => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have hagree : ∀ i ≤ H.hypM NF L x + 1, (L.map ^ i) x = (H.faceMap ^ i) x := hspec.1
  have hcpos : 1 ≤ (H.atomsOfLoop L).ncard := by
    have h1 : 0 < (H.atomsOfLoop L).ncard := by
      rw [Set.ncard_pos (H.atomsOfLoop_finite hnf hL)]
      exact ⟨H.atom L x, H.atom_mem_atomsOfLoop L hx⟩
    omega
  have hcycle : (H.fQuotientPerm hnf ^ (H.atomsOfLoop L).ncard) (H.atom L x)
      = H.atom L x := by
    have h1 := (H.quotientHypermap hnf).faceMap_permutes.pow_ncard_orbitMap_apply_self
      (H.atom L x)
    have hc2 : (orbitMap (H.quotientHypermap hnf).faceMap (H.atom L x)).ncard
        = (H.atomsOfLoop L).ncard := by
      rw [← H.face_quotient_atom hnf hL hx]
      rfl
    rw [hc2] at h1
    exact h1
  by_contra hcon
  push_neg at hcon
  have hmain := H.atom_on_inside_dart hsplit
  rcases Nat.lt_or_ge (H.atomsOfLoop L).ncard (H.hypM NF L x + 1) with hlt | hge
  · -- ncard ≤ hypM：原子退化为单点，与 hyp'y 的节点方向矛盾
    exfalso
    have hpart2C := hmain.1 (H.atomsOfLoop L).ncard hcpos (by omega)
    have hsingle : H.atom L x = {(H.faceMap ^ (H.atomsOfLoop L).ncard) x} := by
      rw [← hpart2C, hcycle]
    have hxm : x ∈ H.atom L x := H.atom_reflect L x
    rw [hsingle] at hxm
    obtain ⟨s, hseq, hs1, hsle⟩ : ∃ s : ℕ,
        H.hypM NF L x + 1 = s + (H.atomsOfLoop L).ncard ∧ 1 ≤ s ∧
        s ≤ H.hypM NF L x :=
      ⟨H.hypM NF L x + 1 - (H.atomsOfLoop L).ncard, by omega, by omega, by omega⟩
    have hpart3 := hmain.2
    have hpart2s := hmain.1 s hs1 hsle
    have hstep : (H.fQuotientPerm hsplit.2.1 ^ (H.hypM NF L x + 1)) (H.atom L x)
        = {(H.faceMap ^ s) x} := by
      rw [hseq, pow_add, Equiv.Perm.mul_apply, hcycle]
      exact hpart2s
    have hm : H.hypY NF L x ∈ H.atom L (H.hypY NF L x) := H.atom_reflect L _
    rw [← hpart3, hstep] at hm
    have hyx : H.hypY NF L x = (H.faceMap ^ s) x := Set.mem_singleton_iff.mp hm
    have hyin : H.hypY NF L x ∈ L.darts := (H.on_hypY hsplit).1
    have h1 := hagree s (by omega)
    have hf1 : H.faceMap (H.hypY NF L x) = (H.faceMap ^ (s + 1)) x := by
      rw [hyx]
      exact (hiter H.faceMap s x).symm
    have hm1 : L.map (H.hypY NF L x) = (H.faceMap ^ (s + 1)) x := by
      have e1 := hiter L.map s x
      have e2 := hiter H.faceMap s x
      calc L.map (H.hypY NF L x)
          = L.map ((H.faceMap ^ s) x) := by rw [hyx]
        _ = L.map ((L.map ^ s) x) := by rw [h1]
        _ = (L.map ^ (s + 1)) x := e1.symm
        _ = (H.faceMap ^ (s + 1)) x := hagree (s + 1) (by omega)
    have hfin : H.faceMap (H.hypY NF L x) = H.nodeMap.symm (H.hypY NF L x) := by
      rw [← (H.on_hypY hsplit).2.1, hm1, hf1]
    exact (H.edgeNondegenerate_iff.mp hres.edgeNondegenerate (H.hypY NF L x)
      (H.mem_darts_of_isNormalFamily hnf hL hyin)) hfin
  · -- ncard = hypM + 1：atom L hypY = atom L x，节点相同与 on_hypY 矛盾
    exfalso
    have hpart3 := hmain.2
    have hCe : (H.atomsOfLoop L).ncard = H.hypM NF L x + 1 := le_antisymm hcon hge
    rw [hCe] at hcycle
    rw [hcycle] at hpart3
    have hm : H.hypY NF L x ∈ H.atom L (H.hypY NF L x) := H.atom_reflect L _
    rw [← hpart3] at hm
    have hnx : H.hypY NF L x ∈ H.node x := H.atom_subset_node L x hm
    have hnodeeq : H.node (H.hypY NF L x) = H.node x :=
      orbitMap_eq_of_mem H.nodeMap_permutes hnx
    exact (H.on_hypY hsplit).2.2 hnodeeq

/-! ## hyp'p、标记与 hyp'z（`hypermap.hl`:11717–11858） -/

open Classical in
/-- `hypermap.hl`:11717 `lemma_hyp_p_Exists`。 -/
theorem exists_hyp_p (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {x : α}
    (hsplit : H.IsSplitCondition NF L x) :
    ∃ p : ℕ, (∀ i, 1 ≤ i → i ≤ p →
        (H.faceMap ^ i) (H.hypY NF L x) ∉ dartsOfFamily NF) ∧
      (H.faceMap ^ (p + 1)) (H.hypY NF L x) ∈ dartsOfFamily NF := by
  obtain ⟨hres, hnf, hL, hLnot, hx, -⟩ := id hsplit
  have hc := H.hypM_lt_face hsplit
  have hrex : ∃ r : ℕ, 1 ≤ r ∧ (H.faceMap ^ r) (H.hypY NF L x) = x := by
    refine ⟨(H.face x).ncard - (H.hypM NF L x + 1), by omega, ?_⟩
    have hy : H.hypY NF L x = (H.faceMap ^ (H.hypM NF L x + 1)) x := rfl
    have hcomp : (H.faceMap ^ ((H.face x).ncard - (H.hypM NF L x + 1)
          + (H.hypM NF L x + 1))) x
        = (H.faceMap ^ ((H.face x).ncard - (H.hypM NF L x + 1)))
          ((H.faceMap ^ (H.hypM NF L x + 1)) x) := by
      rw [pow_add, Equiv.Perm.mul_apply]
    have hsum : (H.face x).ncard - (H.hypM NF L x + 1) + (H.hypM NF L x + 1)
        = (H.face x).ncard := by omega
    rw [hy, ← hcomp, hsum]
    exact H.pow_card_face_apply_self x
  obtain ⟨r, hr1, hrx⟩ := hrex
  obtain ⟨n, ⟨hn1, hnmem⟩, hmin⟩ := Nat.findX
    (p := fun n => 1 ≤ n ∧ (H.faceMap ^ n) (H.hypY NF L x) ∈ dartsOfFamily NF)
    ⟨r, hr1, by rw [hrx]; exact mem_dartsOfFamily hL hx⟩
  refine ⟨n - 1, ?_, ?_⟩
  · intro i hi1 hi2 hcon
    exact hmin i (by omega) ⟨hi1, hcon⟩
  · have hn1' : n - 1 + 1 = n := by omega
    rw [hn1']
    exact hnmem

/-- `hypermap.hl`:11745 `hyp'p`（`new_specification` 的选择函数实现）。 -/
noncomputable def hypP (H : Hypermap α) (NF : Set (Loop α)) (L : Loop α) (x : α) : ℕ :=
  open Classical in
  if h : H.IsSplitCondition NF L x then Classical.choose (H.exists_hyp_p h) else 0

/-- `hyp'p` 的规范（`lemma_hyp_p` 的 specification 部分）。 -/
theorem hypP_spec (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {x : α}
    (hsplit : H.IsSplitCondition NF L x) :
    (∀ i, 1 ≤ i → i ≤ H.hypP NF L x →
        (H.faceMap ^ i) (H.hypY NF L x) ∉ dartsOfFamily NF) ∧
      (H.faceMap ^ (H.hypP NF L x + 1)) (H.hypY NF L x) ∈ dartsOfFamily NF := by
  have h := Classical.choose_spec (H.exists_hyp_p hsplit)
  rw [show H.hypP NF L x = Classical.choose (H.exists_hyp_p hsplit) from dif_pos hsplit]
  exact h

/-- `hypermap.hl`:11747 `is_marked`（商 hypermap 需要 `IsNormalFamily` 证明，
故将其提升为参数，合取项中不再重复）。 -/
def IsMarked (H : Hypermap α) (NF : Set (Loop α)) (hnf : H.IsNormalFamily NF)
    (L : Loop α) (x : α) : Prop :=
  H.IsRestricted ∧ L ∈ NF ∧ x ∈ L.darts ∧ L.map x = H.faceMap x ∧
    (H.quotientHypermap hnf).Simple ∧ (H.quotientHypermap hnf).NodeNondegenerate ∧
    H.edgeMap x ∈ H.dartsInFinalLoops NF ∧
    (L ∈ H.finalLoops NF → H.EmptyFlagged NF) ∧
    (L ∉ H.finalLoops NF → H.SFlagged NF L x)

/-- `hypermap.hl`:11755 `lemma_marked_dart`。 -/
theorem marked_dart (H : Hypermap α) {NF : Set (Loop α)} {hnf : H.IsNormalFamily NF}
    {L : Loop α} {x : α} (hmark : H.IsMarked NF hnf L x) :
    H.headOfAtom NF x = x ∧ H.nodeMap.symm x ∈ H.dartsInFinalLoops NF := by
  obtain ⟨hres, hL, hx, hmap, -, -, hedge, -, -⟩ := hmark
  refine ⟨(H.headOfAtom_eq_self_iff hres hnf hL hx).mpr hmap, ?_⟩
  obtain ⟨L', hL', hedL'⟩ := H.mem_dartsInFinalLoops_iff.mp hedge
  have h1 : (H.faceMap ^ 1) (H.edgeMap x) = (L'.map ^ 1) (H.edgeMap x) :=
    (H.pow_faceMap_eq_pow_map_final hL' hedL' 1)
  rw [pow_one, pow_one] at h1
  have h2 : H.nodeMap.symm x = H.faceMap (H.edgeMap x) := by
    have he : H.nodeMap⁻¹ = H.faceMap * H.edgeMap := (H.inverse_hypermap_maps).2.1
    calc H.nodeMap.symm x = H.nodeMap⁻¹ x := rfl
      _ = (H.faceMap * H.edgeMap) x := by rw [he]
      _ = H.faceMap (H.edgeMap x) := Equiv.Perm.mul_apply _ _ _
  rw [h2, h1]
  exact H.mem_dartsInFinalLoops (L'.pow_map_mem hedL' 1) hL'

/-- `hypermap.hl`:11772 `lemma_split_marked_loop`。 -/
theorem split_marked_loop (H : Hypermap α) {NF : Set (Loop α)}
    {hnf : H.IsNormalFamily NF} {L : Loop α} {x : α}
    (hmark : H.IsMarked NF hnf L x) (hLnot : L ∉ H.finalLoops NF) :
    H.IsSplitCondition NF L x := by
  obtain ⟨hres, hL, hx, -, -, -, -, -, -⟩ := id hmark
  exact ⟨hres, hnf, hL, hLnot, hx, (H.marked_dart hmark).1⟩

/-- `hypermap.hl`:11779 `hyp'z`。 -/
noncomputable def hypZ (H : Hypermap α) (NF : Set (Loop α)) (L : Loop α) (x : α) : α :=
  (H.faceMap ^ (H.hypP NF L x + 1)) (H.hypY NF L x)

/-- `hypermap.hl`:11782 `lemma_yz_in_face`。 -/
theorem hypY_hypZ_mem_face (H : Hypermap α) (NF : Set (Loop α)) (L : Loop α) (x : α) :
    H.hypY NF L x ∈ H.face x ∧ H.hypZ NF L x ∈ H.face x := by
  have h1 : H.hypY NF L x ∈ H.face x := H.pow_faceMap_mem_face x _
  have h2 : H.hypZ NF L x ∈ H.face (H.hypY NF L x) := by
    show (H.faceMap ^ (H.hypP NF L x + 1)) (H.hypY NF L x) ∈ _
    exact pow_apply_mem_orbitMap _ _ _
  rw [← H.face_eq_of_mem h1] at h2
  exact ⟨h1, h2⟩

/-- `hypermap.hl`:11785 `lemma_on_hyp_z`。 -/
theorem on_hypZ (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {x : α}
    (hsplit : H.IsSplitCondition NF L x) :
    H.node (H.hypY NF L x) ≠ H.node (H.hypZ NF L x) ∧
      H.hypP NF L x + 1 < (H.face x).ncard := by
  obtain ⟨hres, hnf, hL, hLnot, hx, -⟩ := id hsplit
  have hspec := H.hypM_spec hsplit
  have hpspec := H.hypP_spec hsplit
  have hagree : ∀ i ≤ H.hypM NF L x + 1, (L.map ^ i) x = (H.faceMap ^ i) x := hspec.1
  have hyin : H.hypY NF L x ∈ L.darts := (H.on_hypY hsplit).1
  have hyH : H.hypY NF L x ∈ H.darts := by
    have hxH : x ∈ H.darts := H.mem_darts_of_isNormalFamily hnf hL hx
    exact H.faceMap_permutes.pow_apply_mem _ hxH
  have hw : H.hypY NF L x = (H.faceMap ^ (H.hypM NF L x + 1)) x := rfl
  have hpow : ∀ (a b : ℕ) (w : α),
      (H.faceMap ^ a) ((H.faceMap ^ b) w) = (H.faceMap ^ (a + b)) w := by
    intro a b w
    rw [pow_add, Equiv.Perm.mul_apply]
  refine ⟨?_, ?_⟩
  · intro hnodeeq
    have hyzface : H.hypZ NF L x ∈ H.face (H.hypY NF L x) := by
      show (H.faceMap ^ (H.hypP NF L x + 1)) (H.hypY NF L x) ∈ _
      exact pow_apply_mem_orbitMap _ _ _
    have hzz : H.hypZ NF L x ∈ H.node (H.hypZ NF L x) := mem_orbitMap_self _ _
    rw [← hnodeeq] at hzz
    have hsi := Hypermap.Simple.apply H hres.simple (H.hypY NF L x)
    have hmem : H.hypZ NF L x ∈ H.node (H.hypY NF L x) ∩ H.face (H.hypY NF L x) :=
      ⟨hzz, hyzface⟩
    rw [hsi] at hmem
    have hzy : H.hypZ NF L x = H.hypY NF L x := Set.mem_singleton_iff.mp hmem
    rcases Nat.eq_zero_or_pos (H.hypP NF L x) with hp0 | hp1
    · exfalso
      have hfix : H.faceMap (H.hypY NF L x) = H.hypY NF L x := by
        have hh : (H.faceMap ^ (H.hypP NF L x + 1)) (H.hypY NF L x)
            = H.hypY NF L x := hzy
        rw [hp0, Nat.zero_add, pow_one] at hh
        exact hh
      have hsing : H.face (H.hypY NF L x) = {H.hypY NF L x} :=
        (orbitMap_singleton_iff _ _).mpr hfix
      have hc1 : (H.face (H.hypY NF L x)).ncard = 1 := by rw [hsing]; simp
      have h3 := hres.three_le_ncard_face hyH
      omega
    · exfalso
      have hp1eq : (H.faceMap ^ (H.hypP NF L x + 1)) (H.hypY NF L x) = H.hypY NF L x :=
        hzy
      -- faceMap 幂可交换且单射 ⟹ (faceMap^(p+1)) x = x
      have key : (H.faceMap ^ (H.hypP NF L x + 1)) x = x := by
        have hinj : (H.faceMap ^ (H.hypM NF L x + 1))
            ((H.faceMap ^ (H.hypP NF L x + 1)) x)
            = (H.faceMap ^ (H.hypM NF L x + 1)) x := by
          rw [hpow _ _ x, show H.hypM NF L x + 1 + (H.hypP NF L x + 1)
              = H.hypP NF L x + 1 + (H.hypM NF L x + 1) from by omega,
            ← hpow _ _ x, ← hw]
          exact hp1eq
        exact (H.faceMap ^ (H.hypM NF L x + 1)).injective hinj
      -- 违反 hyp'p 规范：(faceMap^p) hypY = (faceMap^m) x ∈ dartsOfFamily
      have hviol : (H.faceMap ^ H.hypP NF L x) (H.hypY NF L x)
          ∈ dartsOfFamily NF := by
        rw [hw, hpow _ _ x, show H.hypP NF L x + (H.hypM NF L x + 1)
            = H.hypM NF L x + (H.hypP NF L x + 1) from by omega, ← hpow _ _ x,
          key, ← hagree (H.hypM NF L x) (by omega)]
        exact mem_dartsOfFamily hL (L.pow_map_mem hx _)
      exact hpspec.1 (H.hypP NF L x) hp1 (Nat.le_refl _) hviol
  · by_contra hcon
    push_neg at hcon
    have hxH : x ∈ H.darts := H.mem_darts_of_isNormalFamily hnf hL hx
    have h3 : 3 ≤ (H.face x).ncard := hres.three_le_ncard_face hxH
    have hc1 : 1 ≤ (H.face x).ncard - 1 := by omega
    have hnotmem := hpspec.1 ((H.face x).ncard - 1) hc1 (by omega)
    have hstep : (H.faceMap ^ ((H.face x).ncard - 1))
        ((H.faceMap ^ (H.hypM NF L x + 1)) x)
        = (H.faceMap ^ H.hypM NF L x) x := by
      rw [hpow _ _ x, show (H.face x).ncard - 1 + (H.hypM NF L x + 1)
          = H.hypM NF L x + (H.face x).ncard from by omega, ← hpow _ _ x,
        H.pow_card_face_apply_self x]
    have hmem : (H.faceMap ^ ((H.face x).ncard - 1)) (H.hypY NF L x)
        ∈ dartsOfFamily NF := by
      rw [hw, hstep, ← hagree (H.hypM NF L x) (by omega)]
      exact mem_dartsOfFamily hL (L.pow_map_mem hx _)
    exact hnotmem hmem

/-! ## 环分离与 lemmaHQYMRTX（`hypermap.hl`:11854–12126） -/

/-- `hypermap.hl`:11854 `lemmaLoopSeparation`。 -/
theorem loopSeparation (H : Hypermap α) (L : Loop α) (p : ℕ → α) (k : ℕ)
    (hloop : Loop.IsLoopOf H L) (hk1 : 1 ≤ k) (hcont : H.isContour p k)
    (hp0 : p 0 ∈ L.darts) (hp1 : p 1 = H.faceMap (p 0))
    (hmid : ∀ i : ℕ, 1 ≤ i → i ≤ k → p i ∉ L.darts)
    (hne : H.node (p 0) ≠ H.node (p k))
    (hy : ∃ y : α, y ∈ H.node (p k) ∧ y ∈ L.darts) :
    ¬ H.Planar := by
  intro hplanar
  have hmoeb : ∀ (q : ℕ → α) (m : ℕ), ¬ H.IsMoebiusContour q m := fun q m hq =>
    H.not_exists_isMoebiusContour_of_planar hplanar ⟨q, m, hq⟩
  exact H.not_exists_face_step_contour_meeting_node L hloop hmoeb
    ⟨p, k, hk1, hcont, hp0, fun i hi0 hi => hmid i hi0 hi, hp1, hne, hy⟩

/-- `hypermap.hl`:11865 `lemmaHQYMRTX`。 -/
theorem hqymrtx (H : Hypermap α) {NF : Set (Loop α)} {hnf : H.IsNormalFamily NF}
    {L : Loop α} {x : α} (hmark : H.IsMarked NF hnf L x)
    (hLnot : L ∉ H.finalLoops NF) :
    H.hypZ NF L x ∈ L.darts ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ H.hypM NF L x + 1 →
        H.hypZ NF L x ≠ (H.faceMap ^ k) x := by
  have hsplit : H.IsSplitCondition NF L x := H.split_marked_loop hmark hLnot
  obtain ⟨hres, -, hL, hLnot, hx, -⟩ := id hsplit
  have hsflag : H.SFlagged NF L x := hmark.2.2.2.2.2.2.2.2 hLnot
  have hspec := H.hypM_spec hsplit
  have hpspec := H.hypP_spec hsplit
  have hF9 : ∀ i ≤ H.hypM NF L x + 1, (L.map ^ i) x = (H.faceMap ^ i) x := hspec.1
  have hF12 : H.hypZ NF L x ∈ dartsOfFamily NF := hpspec.2
  have hHD : H.hypY NF L x ∈ L.darts := (H.on_hypY hsplit).1
  have hiter : ∀ (f : Equiv.Perm α) (k : ℕ) (w : α), (f ^ (k + 1)) w = f ((f ^ k) w) :=
    fun f k w => by rw [pow_succ', Equiv.Perm.mul_apply]
  have hpow : ∀ (a b : ℕ) (w : α),
      (H.faceMap ^ a) ((H.faceMap ^ b) w) = (H.faceMap ^ (a + b)) w := by
    intro a b w
    rw [pow_add, Equiv.Perm.mul_apply]
  -- F16：z 与前 SUC m 个面迭代点不同
  have hF16 : ∀ k : ℕ, 1 ≤ k → k ≤ H.hypM NF L x + 1 →
      H.hypZ NF L x ≠ (H.faceMap ^ k) x := by
    intro k hk1 hk2 hcon
    rcases Nat.eq_zero_or_pos (H.hypP NF L x) with hp0 | hp1
    · exfalso
      have hzc := H.hypM_lt_face hsplit
      have hz : (H.faceMap ^ (H.hypP NF L x + 1)) (H.hypY NF L x) = (H.faceMap ^ k) x :=
        hcon
      rw [hp0, Nat.zero_add] at hz
      have hz2 : (H.faceMap ^ (H.hypM NF L x + 2)) x = (H.faceMap ^ k) x := by
        have hy : H.hypY NF L x = (H.faceMap ^ (H.hypM NF L x + 1)) x := rfl
        calc (H.faceMap ^ (H.hypM NF L x + 2)) x
            = H.faceMap ((H.faceMap ^ (H.hypM NF L x + 1)) x) := hiter H.faceMap _ x
          _ = H.faceMap (H.hypY NF L x) := by rw [hy]
          _ = (H.faceMap ^ k) x := hz
      obtain ⟨q, hq⟩ := H.exists_mul_ncard_add_of_pow_eq_face
        (n := k) (m := H.hypM NF L x + 2) (by omega) hz2.symm
      rcases Nat.eq_zero_or_pos q with rfl | hq1
      · omega
      · have hqc : (H.face x).ncard ≤ q * (H.face x).ncard :=
          Nat.le_mul_of_pos_left _ hq1
        omega
    · exfalso
      obtain ⟨d, hd⟩ : ∃ d : ℕ, k = d + 1 := ⟨k - 1, by omega⟩
      have hz : (H.faceMap ^ (H.hypP NF L x + 1)) (H.hypY NF L x)
          = (H.faceMap ^ (d + 1)) x := by
        rw [← hd]; exact hcon
      have key : (H.faceMap ^ H.hypP NF L x) (H.hypY NF L x) = (H.faceMap ^ d) x := by
        refine H.faceMap.injective ?_
        calc H.faceMap ((H.faceMap ^ H.hypP NF L x) (H.hypY NF L x))
            = (H.faceMap ^ (H.hypP NF L x + 1)) (H.hypY NF L x) := (hiter H.faceMap _ _).symm
          _ = (H.faceMap ^ (d + 1)) x := hz
          _ = H.faceMap ((H.faceMap ^ d) x) := hiter H.faceMap d x
      exact hpspec.1 (H.hypP NF L x) hp1 (Nat.le_refl _) (by
        rw [key, ← hF9 d (by omega)]
        exact mem_dartsOfFamily hL (L.pow_map_mem hx _))
  refine ⟨?_, hF16⟩
  -- F12 → L' ∈ NF, z ∈ darts L'
  obtain ⟨L', hL'NF, hzdarts⟩ := hF12
  rcases eq_or_ne L' L with rfl | hne
  · exact hzdarts
  · exfalso
    have huatom : H.headOfAtom NF (H.hypZ NF L x) ∈ H.atom L' (H.hypZ NF L x) :=
      (H.headOfAtom_mem_atom hnf hL'NF hzdarts).1
    have hudarts : H.headOfAtom NF (H.hypZ NF L x) ∈ L'.darts :=
      H.mem_darts_of_mem_atom hzdarts huatom
    rcases em (L' ∈ H.finalLoops NF) with hL'fin | hL'not
    · -- L' ∈ final：轨道对称把 x 拉回 L'，与 L ≠ L' 矛盾
      have hzorb : H.hypZ NF L x ∈ orbitMap H.faceMap x := by
        have hzK : H.hypZ NF L x
            = (H.faceMap ^ (H.hypP NF L x + 1 + (H.hypM NF L x + 1))) x := by
          show (H.faceMap ^ (H.hypP NF L x + 1)) (H.hypY NF L x) = _
          rw [show H.hypY NF L x = (H.faceMap ^ (H.hypM NF L x + 1)) x from rfl]
          exact hpow _ _ x
        rw [hzK]
        exact pow_apply_mem_orbitMap _ _ _
      have hsym : orbitMap H.faceMap (H.hypZ NF L x) = orbitMap H.faceMap x :=
        orbitMap_eq_of_mem H.faceMap_permutes hzorb
      have hxmem : x ∈ orbitMap H.faceMap (H.hypZ NF L x) := by
        rw [hsym]; exact mem_orbitMap_self _ _
      obtain ⟨j, hj⟩ : ∃ j : ℕ, (H.faceMap ^ j) (H.hypZ NF L x) = x := hxmem
      have hagree' := H.pow_faceMap_eq_pow_map_final hL'fin hzdarts j
      have hxL' : x ∈ L'.darts := by
        have hxeq : x = (L'.map ^ j) (H.hypZ NF L x) := hj.symm.trans hagree'
        rw [hxeq]
        exact L'.pow_map_mem hzdarts j
      exact hne (hnf.eq_of_mem_of_mem hL'NF hL hxL' hx)
    · -- L' ∉ final：s_flagged 第二部分
      have hu23 : H.headOfAtom NF (H.hypZ NF L x) ∉ H.hypS NF L x := by
        intro hcon
        exact hne (hnf.eq_of_mem_of_mem hL hL'NF
          (H.hypS_subset_darts hsplit hcon) hudarts).symm
      obtain ha | hb := hsflag.2 L' hL'NF (H.hypZ NF L x) hzdarts hL'not hu23
      · -- edgeMap head ∈ dartsInFinalLoops：拼接 contour → ¬planar
        obtain ⟨K, hKfin, hKmem⟩ := H.mem_dartsInFinalLoops_iff.mp ha
        have hident : H.faceMap (H.edgeMap (H.headOfAtom NF (H.hypZ NF L x)))
            = H.nodeMap.symm (H.headOfAtom NF (H.hypZ NF L x)) := by
          have he : H.nodeMap⁻¹ = H.faceMap * H.edgeMap := (H.inverse_hypermap_maps).2.1
          calc H.faceMap (H.edgeMap (H.headOfAtom NF (H.hypZ NF L x)))
              = (H.faceMap * H.edgeMap) (H.headOfAtom NF (H.hypZ NF L x)) :=
                (Equiv.Perm.mul_apply _ _ _).symm
            _ = H.nodeMap⁻¹ (H.headOfAtom NF (H.hypZ NF L x)) := by rw [he]
            _ = H.nodeMap.symm (H.headOfAtom NF (H.hypZ NF L x)) := rfl
        have hvin : H.nodeMap.symm (H.headOfAtom NF (H.hypZ NF L x))
            ∈ H.dartsInFinalLoops NF := by
          have h4 : (K.map ^ 1) (H.edgeMap (H.headOfAtom NF (H.hypZ NF L x)))
              = H.faceMap (H.edgeMap (H.headOfAtom NF (H.hypZ NF L x))) :=
            (H.pow_faceMap_eq_pow_map_final hKfin hKmem 1).symm
          rw [pow_one] at h4
          rw [← hident, ← h4]
          exact H.mem_dartsInFinalLoops (K.pow_map_mem hKmem 1) hKfin
        have hH5 : H.nodeMap.symm x ∈ H.dartsInFinalLoops NF := (H.marked_dart hmark).2
        obtain ⟨kb, -, hkbeq⟩ := L'.exists_pow_apply hzdarts hudarts
        have hHG : H.faceContour (H.hypY NF L x) (H.hypP NF L x + 1)
            = L'.pathOf (H.hypZ NF L x) 0 := rfl
        have hH8 : H.isContour (gluePaths (H.faceContour (H.hypY NF L x))
            (L'.pathOf (H.hypZ NF L x)) (H.hypP NF L x + 1))
            (H.hypP NF L x + 1 + kb) :=
          H.isContour_gluePaths (H.isContour_faceContour _ _)
            (L'.isContour_pathOf (hnf.1 L' hL'NF).1 hzdarts kb) hHG
        have hfwayend : gluePaths (H.faceContour (H.hypY NF L x))
            (L'.pathOf (H.hypZ NF L x)) (H.hypP NF L x + 1)
            (H.hypP NF L x + 1 + kb) = H.headOfAtom NF (H.hypZ NF L x) := by
          rw [gluePaths_apply_add hHG kb]
          show (L'.map ^ kb) (H.hypZ NF L x) = H.headOfAtom NF (H.hypZ NF L x)
          exact hkbeq.symm
        obtain ⟨sway, s, hs0, hss, hscont, hssup⟩ :=
          hsflag.1 (H.nodeMap.symm (H.headOfAtom NF (H.hypZ NF L x))) hvin
            (H.nodeMap.symm x) hH5
        have hH15 : H.isContour
            (joinPaths (gluePaths (H.faceContour (H.hypY NF L x))
              (L'.pathOf (H.hypZ NF L x)) (H.hypP NF L x + 1)) sway
              (H.hypP NF L x + 1 + kb))
            (H.hypP NF L x + 1 + kb + s + 1) :=
          H.isContour_joinPaths hH8 hscont (by
            rw [hfwayend, hs0]
            exact Or.inr rfl)
        refine absurd hres.planar (H.loopSeparation L
          (joinPaths (gluePaths (H.faceContour (H.hypY NF L x))
            (L'.pathOf (H.hypZ NF L x)) (H.hypP NF L x + 1)) sway
            (H.hypP NF L x + 1 + kb)) (H.hypP NF L x + 1 + kb + s + 1)
          (hnf.1 L hL).1 (by omega) hH15 ?_ ?_ ?_ ?_ ⟨x, ?_, hx⟩)
        · rw [joinPaths_apply_le (by omega), gluePaths_apply_le (by omega)]
          exact hHD
        · rw [joinPaths_apply_le (by omega), gluePaths_apply_le (by omega)]
          show (H.faceMap ^ 1) (H.hypY NF L x) = H.faceMap (H.hypY NF L x)
          rw [pow_one]
        · intro i hi1 hi2
          rcases Nat.lt_or_ge i (H.hypP NF L x + 1 + kb + 1) with hilt | hige
          · have hin : i ≤ H.hypP NF L x + 1 + kb := by omega
            rw [joinPaths_apply_le hin]
            rcases Nat.lt_or_ge i (H.hypP NF L x + 1) with hilt2 | hige2
            · rw [gluePaths_apply_le (by omega)]
              intro hcon
              have hmem : (H.faceMap ^ i) (H.hypY NF L x) ∈ dartsOfFamily NF :=
                mem_dartsOfFamily hL hcon
              exact hpspec.1 i hi1 (by omega) hmem
            · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = H.hypP NF L x + 1 + j :=
                ⟨i - (H.hypP NF L x + 1), by omega⟩
              rw [gluePaths_apply_add hHG j]
              intro hcon
              exact hne (hnf.eq_of_mem_of_mem hL'NF hL
                (L'.pow_map_mem hzdarts j) hcon)
          · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = H.hypP NF L x + 1 + kb + (j + 1) :=
              ⟨i - (H.hypP NF L x + 1 + kb) - 1, by omega⟩
            rw [joinPaths_apply_add j]
            intro hcon
            have hjdfl : sway j ∈ H.dartsInFinalLoops NF := by
              have hsup : sway j ∈ ↑(Loop.pathSupport sway s) :=
                (Loop.mem_pathSupport.mpr ⟨j, by omega, rfl⟩)
              exact hssup hsup
            exact H.not_mem_dartsInFinalLoops hnf hL hLnot hcon hjdfl
        · -- node hypY ≠ node（way 末点 = nodeMap.symm x）
          have hxnode : H.nodeMap.symm x ∈ H.node x :=
            H.nodeMap_symm_mem_node (mem_orbitMap_self _ _)
          have hwayend : (joinPaths (gluePaths (H.faceContour (H.hypY NF L x))
              (L'.pathOf (H.hypZ NF L x)) (H.hypP NF L x + 1)) sway
              (H.hypP NF L x + 1 + kb)) (H.hypP NF L x + 1 + kb + s + 1)
              = H.nodeMap.symm x := by
            rw [show H.hypP NF L x + 1 + kb + s + 1
                = (H.hypP NF L x + 1 + kb) + (s + 1) from by omega,
              joinPaths_apply_add s]
            exact hss
          rw [hwayend,
            show H.node (H.nodeMap.symm x) = H.node x from (H.node_eq_of_mem hxnode).symm]
          exact (H.on_hypY hsplit).2.2
        · rw [show (joinPaths (gluePaths (H.faceContour (H.hypY NF L x))
              (L'.pathOf (H.hypZ NF L x)) (H.hypP NF L x + 1)) sway
              (H.hypP NF L x + 1 + kb)) (H.hypP NF L x + 1 + kb + s + 1)
              = H.nodeMap.symm x from by
              rw [show H.hypP NF L x + 1 + kb + s + 1
                = (H.hypP NF L x + 1 + kb) + (s + 1) from by omega,
                joinPaths_apply_add s]
              exact hss,
            show H.node (H.nodeMap.symm x) = H.node x from (H.node_eq_of_mem
              (H.nodeMap_symm_mem_node (mem_orbitMap_self _ _))).symm]
          exact mem_orbitMap_self _ _
      · -- edgeMap head ∈ hypS：v := (map^(i+1)) x 落在 node z ∩ darts L → loopSeparation
        rw [hypS, Set.mem_image] at hb
        obtain ⟨i, hiIcc, hieu⟩ := hb
        rw [Set.mem_Icc] at hiIcc
        have hident : H.faceMap (H.edgeMap (H.headOfAtom NF (H.hypZ NF L x)))
            = H.nodeMap.symm (H.headOfAtom NF (H.hypZ NF L x)) := by
          have he : H.nodeMap⁻¹ = H.faceMap * H.edgeMap := (H.inverse_hypermap_maps).2.1
          calc H.faceMap (H.edgeMap (H.headOfAtom NF (H.hypZ NF L x)))
              = (H.faceMap * H.edgeMap) (H.headOfAtom NF (H.hypZ NF L x)) :=
                (Equiv.Perm.mul_apply _ _ _).symm
            _ = H.nodeMap⁻¹ (H.headOfAtom NF (H.hypZ NF L x)) := by rw [he]
            _ = H.nodeMap.symm (H.headOfAtom NF (H.hypZ NF L x)) := rfl
        have hu_z : H.headOfAtom NF (H.hypZ NF L x) ∈ H.node (H.hypZ NF L x) :=
          H.atom_subset_node L' (H.hypZ NF L x) huatom
        have hvnode : (L.map ^ (i + 1)) x ∈ H.node (H.hypZ NF L x) := by
          have hnu : H.node (H.headOfAtom NF (H.hypZ NF L x)) = H.node (H.hypZ NF L x) :=
            (H.node_eq_of_mem hu_z).symm
          have hval : (L.map ^ (i + 1)) x
              = H.nodeMap.symm (H.headOfAtom NF (H.hypZ NF L x)) := by
            calc (L.map ^ (i + 1)) x
                = (H.faceMap ^ (i + 1)) x := hF9 (i + 1) (by omega)
              _ = H.faceMap ((H.faceMap ^ i) x) := hiter H.faceMap i x
              _ = H.faceMap (H.edgeMap (H.headOfAtom NF (H.hypZ NF L x))) := by
                  rw [hieu]
              _ = H.nodeMap.symm (H.headOfAtom NF (H.hypZ NF L x)) := hident
          rw [hval, ← hnu]
          exact H.nodeMap_symm_mem_node (mem_orbitMap_self _ _)
        refine absurd hres.planar (H.loopSeparation L (H.faceContour (H.hypY NF L x))
          (H.hypP NF L x + 1)
          (hnf.1 L hL).1 (by omega) (H.isContour_faceContour _ _) ?_ ?_ ?_ ?_
          ⟨(L.map ^ (i + 1)) x, hvnode, L.pow_map_mem hx _⟩)
        · rw [show H.faceContour (H.hypY NF L x) 0 = H.hypY NF L x from rfl]
          exact hHD
        · show (H.faceMap ^ 1) (H.hypY NF L x) = H.faceMap (H.hypY NF L x)
          rw [pow_one]
        · intro i' hi1 hi2
          show (H.faceMap ^ i') (H.hypY NF L x) ∉ L.darts
          rcases Nat.eq_or_lt_of_le hi2 with hi' | hi'
          · -- i' = p + 1：即 z；z ∈ darts L 会迫使 L = L'
            rw [hi']
            intro hcon
            exact hne (hnf.eq_of_mem_of_mem hL'NF hL hzdarts hcon)
          · -- i' < p + 1
            intro hcon
            exact hpspec.1 i' hi1 (by omega) (mem_dartsOfFamily hL hcon)
        · rw [show H.faceContour (H.hypY NF L x) 0 = H.hypY NF L x from rfl,
            show H.faceContour (H.hypY NF L x) (H.hypP NF L x + 1)
              = H.hypZ NF L x from rfl]
          exact (H.on_hypZ hsplit).1

/-! ## hyp'q 与参数约束（`hypermap.hl`:12127–12307） -/

/-- `hypermap.hl`:12127 `lemma_hyp_q_exists`。 -/
theorem exists_hyp_q (H : Hypermap α) {NF : Set (Loop α)} {hnf : H.IsNormalFamily NF}
    {L : Loop α} {x : α} (hmark : H.IsMarked NF hnf L x)
    (hLnot : L ∉ H.finalLoops NF) :
    ∃ q : ℕ, H.hypM NF L x < q ∧ q < (H.atomsOfLoop L).ncard ∧
      (H.fQuotientPerm hnf ^ (q + 1)) (H.atom L x) = H.atom L (H.hypZ NF L x) := by
  have hsplit : H.IsSplitCondition NF L x := H.split_marked_loop hmark hLnot
  obtain ⟨hres, -, hL, hLnot, hx, -⟩ := id hsplit
  have hHQ := H.hqymrtx hmark hLnot
  have hzL := hHQ.1
  have hyL : H.hypY NF L x ∈ L.darts := (H.on_hypY hsplit).1
  -- 2 ≤ |atomsOfLoop L|：atom L y 与 atom L z 不同
  have hne : H.atom L (H.hypY NF L x) ≠ H.atom L (H.hypZ NF L x) := by
    intro hcon
    have hzm : H.hypZ NF L x ∈ H.atom L (H.hypY NF L x) :=
      hcon ▸ H.atom_reflect L (H.hypZ NF L x)
    have h1 : H.node (H.hypY NF L x) = H.node (H.hypZ NF L x) :=
      H.node_eq_of_mem (H.atom_subset_node L (H.hypY NF L x) hzm)
    exact (H.on_hypZ hsplit).1 h1
  have hcard2 : 2 ≤ (H.atomsOfLoop L).ncard := by
    have hfin := H.atomsOfLoop_finite hnf hL
    have h1 : H.atom L (H.hypY NF L x) ∈ H.atomsOfLoop L :=
      H.atom_mem_atomsOfLoop L hyL
    have h2 : H.atom L (H.hypZ NF L x) ∈ H.atomsOfLoop L :=
      H.atom_mem_atomsOfLoop L hzL
    have hpos : 0 < (H.atomsOfLoop L).ncard := by
      rw [Set.ncard_pos hfin]; exact ⟨H.atom L (H.hypY NF L x), h1⟩
    have h2le : 2 ≤ (H.atomsOfLoop L).ncard := by
      by_contra hcon
      push_neg at hcon
      have hone : (H.atomsOfLoop L).ncard = 1 := by omega
      obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hone
      have e1 : H.atom L (H.hypY NF L x) = a :=
        Set.mem_singleton_iff.mp (ha ▸ h1)
      have e2 : H.atom L (H.hypZ NF L x) = a :=
        Set.mem_singleton_iff.mp (ha ▸ h2)
      exact hne (e1.trans e2.symm)
    omega
  have horb := H.atomsOfLoop_eq_orbitMap_fQuotientPerm hnf hL hx
  have hzorb : H.atom L (H.hypZ NF L x)
      ∈ orbitMap (H.fQuotientPerm hnf) (H.atom L x) := by
    rw [← horb]; exact H.atom_mem_atomsOfLoop L hzL
  obtain ⟨n, hnC, hneq⟩ :=
    (H.quotientHypermap hnf).faceMap_permutes.exists_lt_ncard_pow_apply hzorb
  have hneq' : H.atom L (H.hypZ NF L x) = (H.fQuotientPerm hnf ^ n) (H.atom L x) := hneq
  have hmlt := H.hypM_lt_atomsOfLoop hsplit
  have hnC' : n < (H.atomsOfLoop L).ncard := by
    rw [horb]
    exact hnC
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · refine ⟨(H.atomsOfLoop L).ncard - 1, by omega, by omega, ?_⟩
    have hC1 : (H.atomsOfLoop L).ncard - 1 + 1 = (H.atomsOfLoop L).ncard := by omega
    have hcycle : (H.fQuotientPerm hnf ^ (H.atomsOfLoop L).ncard) (H.atom L x)
        = H.atom L x := by
      rw [horb]
      exact PermutesOn.pow_ncard_orbitMap_apply_self
        (H.quotientHypermap hnf).faceMap_permutes (H.atom L x)
    rw [hC1, hcycle]
    -- n = 0：atom L x = atom L z
    have : H.atom L x = H.atom L (H.hypZ NF L x) := by
      rw [hneq', pow_zero, Equiv.Perm.one_apply]
    exact this
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := ⟨n - 1, by omega⟩
    have hnC2 : d < (H.atomsOfLoop L).ncard := by omega
    refine ⟨d, ?_, hnC2, ?_⟩
    · -- m < d
      by_contra hcon
      push_neg at hcon
      rcases Nat.lt_or_eq_of_le hcon with hlt | heq
      · exfalso
        have hp2 := (H.atom_on_inside_dart hsplit).1 (d + 1) (by omega) (by omega)
        have hzm : H.hypZ NF L x ∈ H.atom L (H.hypZ NF L x) := H.atom_reflect L _
        rw [hneq', hp2, Set.mem_singleton_iff] at hzm
        exact hHQ.2 (d + 1) (by omega) (by omega) hzm
      · exfalso
        have hp3 := (H.atom_on_inside_dart hsplit).2
        have heqz : H.atom L (H.hypZ NF L x) = H.atom L (H.hypY NF L x) := by
          rw [hneq', show d + 1 = H.hypM NF L x + 1 from by omega]
          exact hp3
        have hzm : H.hypZ NF L x ∈ H.atom L (H.hypZ NF L x) := H.atom_reflect L _
        rw [heqz] at hzm
        have h1 : H.node (H.hypY NF L x) = H.node (H.hypZ NF L x) :=
          H.node_eq_of_mem (H.atom_subset_node L (H.hypY NF L x) hzm)
        exact (H.on_hypZ hsplit).1 h1
    · exact hneq'.symm

/-- `hypermap.hl`:12215 `hyp'q`（`new_specification` 的选择函数实现）。 -/
noncomputable def hypQ (H : Hypermap α) {NF : Set (Loop α)} {hnf : H.IsNormalFamily NF}
    {L : Loop α} {x : α} (hmark : H.IsMarked NF hnf L x)
    (hLnot : L ∉ H.finalLoops NF) : ℕ :=
  Classical.choose (H.exists_hyp_q hmark hLnot)

/-- `hyp'q` 的规范（`lemma_hyp_q` 的 specification 部分）。 -/
theorem hypQ_spec (H : Hypermap α) {NF : Set (Loop α)} {hnf : H.IsNormalFamily NF}
    {L : Loop α} {x : α} (hmark : H.IsMarked NF hnf L x)
    (hLnot : L ∉ H.finalLoops NF) :
    H.hypM NF L x < H.hypQ hmark hLnot ∧
      H.hypQ hmark hLnot < (H.atomsOfLoop L).ncard ∧
      (H.fQuotientPerm hnf ^ (H.hypQ hmark hLnot + 1)) (H.atom L x)
        = H.atom L (H.hypZ NF L x) :=
  Classical.choose_spec (H.exists_hyp_q hmark hLnot)

/-- `hypermap.hl`:12217 `lemmaParameters`。 -/
theorem parameters (H : Hypermap α) {NF : Set (Loop α)} {hnf : H.IsNormalFamily NF}
    {L : Loop α} {x : α} (hmark : H.IsMarked NF hnf L x)
    (hLnot : L ∉ H.finalLoops NF) :
    H.hypM NF L x < H.hypQ hmark hLnot ∧
      H.hypQ hmark hLnot < (H.atomsOfLoop L).ncard ∧
      H.hypM NF L x + 1 < H.hypP NF L x + H.hypQ hmark hLnot ∧
      H.node (H.hypY NF L x) ≠ H.node x ∧
      H.node (H.hypY NF L x) ≠ H.node (H.hypZ NF L x) := by
  have hsplit : H.IsSplitCondition NF L x := H.split_marked_loop hmark hLnot
  obtain ⟨hres, -, hL, hLnot, hx, -⟩ := id hsplit
  have hspec := H.hypQ_spec hmark hLnot
  refine ⟨hspec.1, hspec.2.1, ?_, (H.on_hypY hsplit).2.2, (H.on_hypZ hsplit).1⟩
  -- m + 1 < p + q
  obtain ⟨d, hd⟩ : ∃ d : ℕ, H.hypM NF L x + 1 + d = H.hypQ hmark hLnot :=
    ⟨H.hypQ hmark hLnot - (H.hypM NF L x + 1), by omega⟩
  have hpd : 0 < H.hypP NF L x + d := by
    by_contra hcon
    push_neg at hcon
    have hp0 : H.hypP NF L x = 0 := by omega
    have hd0 : d = 0 := by omega
    exfalso
    have hiterS : ∀ (f : Equiv.Perm (Set α)) (k : ℕ) (w : Set α),
        (f ^ (k + 1)) w = f ((f ^ k) w) := fun f k w => by
      rw [pow_succ', Equiv.Perm.mul_apply]
    have hp3 := (H.atom_on_inside_dart hsplit).2
    have hqeq := hspec.2.2
    rw [show H.hypQ hmark hLnot = H.hypM NF L x + 1 from by omega] at hqeq
    have hchain : H.fQuotientPerm hnf (H.atom L (H.hypY NF L x))
        = H.atom L (H.hypZ NF L x) := by
      rw [← hqeq, hiterS (H.fQuotientPerm hnf) (H.hypM NF L x + 1) (H.atom L x), hp3]
    have hzy : H.hypZ NF L x = H.faceMap (H.hypY NF L x) := by
      show (H.faceMap ^ (H.hypP NF L x + 1)) (H.hypY NF L x) = _
      rw [hp0, Nat.zero_add, pow_one]
    have hyL : H.hypY NF L x ∈ L.darts := (H.on_hypY hsplit).1
    have hfq := H.fQuotient_atom hnf hL hyL
    rw [H.fQuotientPerm_apply hnf, hfq] at hchain
    have hfm : H.faceMap (H.headOfAtom NF (H.hypY NF L x))
        ∈ H.atom L (H.faceMap (H.headOfAtom NF (H.hypY NF L x))) :=
      H.atom_reflect L _
    rw [hchain] at hfm
    have hF19 : H.faceMap (H.headOfAtom NF (H.hypY NF L x))
        ∈ H.node (H.hypZ NF L x) :=
      H.atom_subset_node L (H.hypZ NF L x) hfm
    have hCV : ∀ w : α, H.edgeMap w = H.nodeMap (H.faceMap w) := by
      intro w
      have h1 : H.edgeMap = H.nodeMap * H.faceMap :=
        (H.plain_iff_edgeMap_eq).mp hres.plain
      rw [h1, Equiv.Perm.mul_apply]
    have hzfy : H.faceMap (H.hypY NF L x) ∈ H.node (H.hypZ NF L x) := by
      rw [hzy]
      exact mem_orbitMap_self _ _
    have hF20 : H.edgeMap (H.hypY NF L x) ∈ H.node (H.hypZ NF L x) := by
      rw [hCV (H.hypY NF L x)]
      exact H.nodeMap_mem_node_of_mem_node hzfy
    have hF20' : H.node (H.edgeMap (H.hypY NF L x)) = H.node (H.hypZ NF L x) :=
      (H.node_eq_of_mem hF20).symm
    have hF21 : H.edgeMap (H.headOfAtom NF (H.hypY NF L x))
        ∈ H.node (H.edgeMap (H.hypY NF L x)) := by
      rw [hCV (H.headOfAtom NF (H.hypY NF L x))]
      refine H.nodeMap_mem_node_of_mem_node ?_
      rw [hF20']
      exact hF19
    have hhead_node : H.headOfAtom NF (H.hypY NF L x) ∈ H.node (H.hypY NF L x) :=
      H.atom_subset_node L (H.hypY NF L x) (H.headOfAtom_mem_atom hnf hL hyL).1
    have hyy : H.hypY NF L x = H.headOfAtom NF (H.hypY NF L x) :=
      hres.noDoubleJoins (H.hypY NF L x) (H.headOfAtom NF (H.hypY NF L x))
        (H.mem_darts_of_isNormalFamily hnf hL hyL) hhead_node hF21
    have hF24 := (H.headOfAtom_mem_atom hnf hL hyL).2
    rw [← hyy] at hF24
    exact hF24 (H.on_hypY hsplit).2.1
  have harith : H.hypP NF L x + (H.hypM NF L x + 1 + d)
      = (H.hypP NF L x + d) + (H.hypM NF L x + 1) := by omega
  rw [← hd, harith]
  omega

/-! ## transform 机器（`hypermap.hl`:12308–13575，Block 18）

HOL 的 `transform`：把标记环 `L`（`is_marked`、非终环）沿 `hyp'y`/`hyp'z`
替换为两个新环 `loop1/loop2_transform`，得到族 `family_transform`。
`lemma_normal_family_transform`（13152）证明新族仍是正规族——这是本章
的主定理（AQIUNPP1）。本块先落地路径/基数定义与两条路径引理。 -/

/-- `hypermap.hl`:12308 `path1_transform`：环内段（`z` 起沿 `L`）接面部
等值线（`y` 起）。 -/
noncomputable def path1Transform (H : Hypermap α) (NF : Set (Loop α)) (L : Loop α)
    (x : α) : ℕ → α :=
  gluePaths (L.pathOf (H.hypZ NF L x)) (H.faceContour (H.hypY NF L x))
    (L.index (H.hypZ NF L x) (H.hypY NF L x))

/-- `hypermap.hl`:12311 `card1_transform`。 -/
noncomputable def card1Transform (H : Hypermap α) (NF : Set (Loop α)) (L : Loop α)
    (x : α) : ℕ :=
  L.index (H.hypZ NF L x) (H.hypY NF L x) + H.hypP NF L x

/-- `hypermap.hl`:12313 `path2_transform`：环内段（`invNode y` 起沿 `L`）
接补等值线（`z` 起）。 -/
noncomputable def path2Transform (H : Hypermap α) (NF : Set (Loop α)) (L : Loop α)
    (x : α) : ℕ → α :=
  gluePaths (L.pathOf (H.nodeMap.symm (H.hypY NF L x))) (complementPt H (H.hypZ NF L x))
    (L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x)))

/-- `hypermap.hl`:12316 `card2_transform`。 -/
noncomputable def card2Transform (H : Hypermap α) (NF : Set (Loop α)) (L : Loop α)
    (x : α) : ℕ :=
  L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x))
    + H.complementIndex (H.hypZ NF L x) (H.hypP NF L x)

section
variable {H : Hypermap α} {NF : Set (Loop α)} {L : Loop α} {x : α}

/-- `hypermap.hl`:12326 `lemma_path1_transform_loop`。 -/
theorem path1Transform_loop (H : Hypermap α) {NF : Set (Loop α)}
    {hnf : H.IsNormalFamily NF} {L : Loop α} {x : α}
    (hmark : H.IsMarked NF hnf L x) (hLnot : L ∉ H.finalLoops NF) :
    H.isInjContour (H.path1Transform NF L x) (H.card1Transform NF L x) ∧
    H.faceMap (H.path1Transform NF L x (H.card1Transform NF L x))
      = H.path1Transform NF L x 0 := by
  have hsplit : H.IsSplitCondition NF L x := H.split_marked_loop hmark hLnot
  obtain ⟨hres, -, hL, -, hx, -⟩ := id hsplit
  have hloop : Loop.IsLoopOf H L := (hnf.1 L hL).1
  have hq := H.hqymrtx hmark hLnot
  have hy := H.on_hypY hsplit
  have hzz : H.hypZ NF L x = (H.faceMap ^ (H.hypP NF L x + 1)) (H.hypY NF L x) := rfl
  have hzd : H.hypZ NF L x ∈ L.darts := hq.1
  have hyd : H.hypY NF L x ∈ L.darts := hy.1
  have hid := L.index_spec hzd hyd
  -- 面身份与基数
  have hyface : H.hypY NF L x ∈ H.face x := (H.hypY_hypZ_mem_face NF L x).1
  have hfeq : H.face (H.hypY NF L x) = H.face x := (H.face_eq_of_mem hyface).symm
  have hmnc : H.hypP NF L x < (H.face x).ncard := by
    have h := (H.on_hypZ hsplit).2
    omega
  -- 两段的单射轮廓性
  have hinjP : H.isInjContour (L.pathOf (H.hypZ NF L x)) L.preCard :=
    (Loop.isInjContour_pathOf hloop hzd).1
  have hinj1 : H.isInjContour (L.pathOf (H.hypZ NF L x))
      (L.index (H.hypZ NF L x) (H.hypY NF L x)) :=
    H.isInjContour_mono hinjP hid.1
  have hinj2 : H.isInjContour (H.faceContour (H.hypY NF L x)) (H.hypP NF L x) := by
    apply H.isInjContour_faceContour
    rw [hfeq]
    omega
  -- 拼接条件
  have hg0 : L.pathOf (H.hypZ NF L x) (L.index (H.hypZ NF L x) (H.hypY NF L x))
      = H.faceContour (H.hypY NF L x) 0 := by
    rw [H.faceContour_zero]
    exact hid.2.symm
  have hdisj : ∀ j : ℕ, 1 ≤ j → j ≤ H.hypP NF L x →
      H.faceContour (H.hypY NF L x) j ∉
        (fun i => L.pathOf (H.hypZ NF L x) i) '' ↑(Finset.range
          (L.index (H.hypZ NF L x) (H.hypY NF L x) + 1)) := by
    intro j hj1 hjm ha
    obtain ⟨i, hi, hieq⟩ := ha
    have hiid : i ≤ L.index (H.hypZ NF L x) (H.hypY NF L x) :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hi))
    have hjnot : (H.faceMap ^ j) (H.hypY NF L x) ∉ dartsOfFamily NF :=
      (H.hypP_spec hsplit).1 j hj1 hjm
    have hmem : (H.faceMap ^ j) (H.hypY NF L x) ∈ dartsOfFamily NF := by
      refine mem_dartsOfFamily hL ?_
      show (H.faceMap ^ j) (H.hypY NF L x) ∈ L.darts
      have hieq' : L.pathOf (H.hypZ NF L x) i = (H.faceMap ^ j) (H.hypY NF L x) := hieq
      rw [← hieq']
      exact L.pow_map_mem hzd i
    exact hjnot hmem
  have hglue : IsGlueing (L.pathOf (H.hypZ NF L x)) (H.faceContour (H.hypY NF L x))
      (L.index (H.hypZ NF L x) (H.hypY NF L x)) (H.hypP NF L x) := ⟨hg0, hdisj⟩
  refine ⟨H.isInjContour_gluePaths hinj1 hinj2 hglue, ?_⟩
  -- 闭合条件：faceMap (faceContour y m) = z
  have hgl := gluePaths_apply_add hg0 (H.hypP NF L x)
  have hp0 : gluePaths (L.pathOf (H.hypZ NF L x)) (H.faceContour (H.hypY NF L x))
      (L.index (H.hypZ NF L x) (H.hypY NF L x)) 0
      = L.pathOf (H.hypZ NF L x) 0 :=
    gluePaths_apply_le (Nat.zero_le _)
  have hp0z : L.pathOf (H.hypZ NF L x) 0 = H.hypZ NF L x := by
    show ((L.map : Equiv.Perm α) ^ 0) (H.hypZ NF L x) = H.hypZ NF L x
    rw [pow_zero, Equiv.Perm.one_apply]
  show H.faceMap (gluePaths (L.pathOf (H.hypZ NF L x)) (H.faceContour (H.hypY NF L x))
      (L.index (H.hypZ NF L x) (H.hypY NF L x))
      (L.index (H.hypZ NF L x) (H.hypY NF L x) + H.hypP NF L x))
    = gluePaths (L.pathOf (H.hypZ NF L x)) (H.faceContour (H.hypY NF L x))
      (L.index (H.hypZ NF L x) (H.hypY NF L x)) 0
  rw [hgl, hp0, hp0z]
  show H.faceMap ((H.faceMap ^ H.hypP NF L x) (H.hypY NF L x)) = H.hypZ NF L x
  rw [hzz, pow_succ', Equiv.Perm.mul_apply]

/-- `hypermap.hl`:12375 `lemma_complement_index`：补路径下标的分段分解。 -/
theorem exists_complementIndex_decomp (H : Hypermap α) {x : α}
    (hnn : H.NodeNondegenerate) (hx : x ∈ H.darts) {m k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ H.complementIndex x m) :
    ∃ i j : ℕ, i < m ∧ 1 ≤ j ∧ j < (H.node ((H.faceMap.symm ^ (i + 1)) x)).ncard ∧
      k = H.complementIndex x i + j := by
  have hf0 : H.complementIndex x 0 = 0 := H.complementIndex_zero_eq x
  have hlt : ∀ i, H.complementIndex x i < H.complementIndex x (i + 1) :=
    H.complementIndex_lt_succ hnn hx
  rcases strictInc_partition₂ hf0 hlt k with h0 | ⟨p, q, hq1, hq2, hkq⟩
  · omega
  · have hstep := H.complementIndex_succ_eq_sub hnn hx p
    have hnc2 : 2 ≤ (H.node ((H.faceMap.symm ^ (p + 1)) x)).ncard :=
      H.two_le_node_ncard_faceSymm hnn hx (p + 1)
    have hinc : ∀ a b : ℕ, a < b ↔ H.complementIndex x a < H.complementIndex x b :=
      fun _ _ => strictInc_lt_iff hlt
    refine ⟨p, q, ?_, hq1, ?_, hkq⟩
    · have hltm : H.complementIndex x p < H.complementIndex x m := by
        have : H.complementIndex x p < H.complementIndex x p + q := by omega
        omega
      exact (hinc p m).mpr hltm
    · have : q ≤ (H.node ((H.faceMap.symm ^ (p + 1)) x)).ncard - 1 := by
        have h2 : H.complementIndex x (p + 1)
            = H.complementIndex x p
              + ((H.node ((H.faceMap.symm ^ (p + 1)) x)).ncard - 1) := hstep
        have h3 : q ≤ H.complementIndex x (p + 1) - H.complementIndex x p := by omega
        omega
      omega

/-- `hypermap.hl`:12395 `reduce_exponent`：置换的逆幂可消去正幂。 -/
theorem pow_symm_pow_cancel {α : Type*} (p : Equiv.Perm α) {m n : ℕ} (hmn : m ≤ n)
    (x : α) : (p.symm ^ m) ((p ^ n) x) = (p ^ (n - m)) x := by
  have hcancel : ∀ (k : ℕ) (w : α), (p.symm ^ k) ((p ^ k) w) = w := by
    intro k
    induction k with
    | zero => intro w; simp
    | succ l ih =>
      intro w
      rw [pow_succ p.symm l, Equiv.Perm.mul_apply, pow_succ' p l, Equiv.Perm.mul_apply,
        Equiv.symm_apply_apply]
      exact ih w
  obtain ⟨i, rfl⟩ : ∃ i, n = m + i := ⟨n - m, by omega⟩
  have h1 : (p ^ (m + i)) x = (p ^ m) ((p ^ i) x) := by
    rw [pow_add, Equiv.Perm.mul_apply]
  rw [h1]
  have hsub : m + i - m = i := by omega
  rw [hsub]
  exact hcancel m ((p ^ i) x)

/-- `hypermap.hl`:12404 `lemma_on_adding_darts`。 -/
theorem on_adding_darts (H : Hypermap α) {NF : Set (Loop α)}
    {hnf : H.IsNormalFamily NF} {L : Loop α} {x : α}
    (hmark : H.IsMarked NF hnf L x) (hLnot : L ∉ H.finalLoops NF) :
    L.map (H.hypY NF L x) = H.nodeMap.symm (H.hypY NF L x) ∧
      L.invMap (H.hypZ NF L x) = H.nodeMap (H.hypZ NF L x) := by
  have hsplit : H.IsSplitCondition NF L x := H.split_marked_loop hmark hLnot
  obtain ⟨hres, hnf, hL, -, hx, -⟩ := id hsplit
  have hq := H.hqymrtx hmark hLnot
  have hy := H.on_hypY hsplit
  refine ⟨hy.2.1, ?_⟩
  have hzz : H.hypZ NF L x = (H.faceMap ^ (H.hypP NF L x + 1)) (H.hypY NF L x) := rfl
  have hzd : H.hypZ NF L x ∈ L.darts := hq.1
  have hyd : H.hypY NF L x ∈ L.darts := hy.1
  -- 归结：invMap z = nodeMap z ⟺ loop_map u = invNode u（u := invMap z）
  have huz : L.map (L.invMap (H.hypZ NF L x)) = H.hypZ NF L x := by
    show L.map (L.map.symm (H.hypZ NF L x)) = H.hypZ NF L x
    exact Equiv.apply_symm_apply _ _
  have huL : L.invMap (H.hypZ NF L x) ∈ L.darts := L.invMap_mem hzd
  have hkey : L.invMap (H.hypZ NF L x) = H.nodeMap (H.hypZ NF L x) ↔
      L.map (L.invMap (H.hypZ NF L x)) = H.nodeMap.symm (L.invMap (H.hypZ NF L x)) := by
    constructor
    · intro h
      rw [huz, h, Equiv.symm_apply_apply]
    · intro h
      have h1 : H.nodeMap (L.map (L.invMap (H.hypZ NF L x)))
          = L.invMap (H.hypZ NF L x) := by
        rw [h]
        exact Equiv.apply_symm_apply H.nodeMap _
      rw [← h1, huz]
  rw [hkey]
  rcases H.loopMap_eq_faceMap_or_nodeMap_symm hnf hL huL with h | h
  · exfalso
    have hfu : H.faceMap (L.invMap (H.hypZ NF L x)) = H.hypZ NF L x := by
      rw [← h]; exact huz
    have huM : L.invMap (H.hypZ NF L x)
        = (H.faceMap ^ H.hypP NF L x) (H.hypY NF L x) := by
      have h2 : H.faceMap (L.invMap (H.hypZ NF L x))
          = H.faceMap ((H.faceMap ^ H.hypP NF L x) (H.hypY NF L x)) := by
        rw [hfu, hzz, pow_succ', Equiv.Perm.mul_apply]
      exact H.faceMap.injective h2
    rcases Nat.eq_zero_or_pos (H.hypP NF L x) with hm0 | hm1
    · have huy : L.invMap (H.hypZ NF L x) = H.hypY NF L x := by
        rw [huM, hm0, pow_zero, Equiv.Perm.one_apply]
      have hzy : H.hypZ NF L x = L.map (H.hypY NF L x) := by
        rw [← huz, huy]
      have hface : H.faceMap (H.hypY NF L x) = L.map (H.hypY NF L x) := by
        rw [← hzy, hzz, hm0, pow_one]
      have hexc := (H.loopMap_eq_faceMap_iff hres hnf hL hyd).mp hface.symm
      exact hexc hy.2.1
    · exact absurd (mem_dartsOfFamily hL (by rw [← huM]; exact huL))
        ((H.hypP_spec hsplit).1 (H.hypP NF L x) hm1 le_rfl)
  · exact h

end


/-- `hypermap.hl`:12452 `lemma_path2_transform_loop`。 -/
theorem path2Transform_loop (H : Hypermap α) {NF : Set (Loop α)}
    {hnf : H.IsNormalFamily NF} {L : Loop α} {x : α}
    (hmark : H.IsMarked NF hnf L x) (hLnot : L ∉ H.finalLoops NF) :
    H.isInjContour (H.path2Transform NF L x) (H.card2Transform NF L x) ∧
    H.faceMap (H.path2Transform NF L x (H.card2Transform NF L x))
      = H.path2Transform NF L x 0 := by
  have hsplit : H.IsSplitCondition NF L x := H.split_marked_loop hmark hLnot
  obtain ⟨hres, hnf, hL, -, hx, -⟩ := id hsplit
  have hloop : Loop.IsLoopOf H L := (hnf.1 L hL).1
  have hq := H.hqymrtx hmark hLnot
  have hy := H.on_hypY hsplit
  have had := H.on_adding_darts hmark hLnot
  have hnn : H.NodeNondegenerate := hres.nodeNondegenerate
  have hzz : H.hypZ NF L x = (H.faceMap ^ (H.hypP NF L x + 1)) (H.hypY NF L x) := rfl
  have hzd : H.hypZ NF L x ∈ L.darts := hq.1
  have hyd : H.hypY NF L x ∈ L.darts := hy.1
  have hyH : H.hypY NF L x ∈ H.darts := H.mem_darts_of_isNormalFamily hnf hL hyd
  have hzH : H.hypZ NF L x ∈ H.darts := H.mem_darts_of_isNormalFamily hnf hL hzd
  -- 端点：u := nodeMap.symm y（= L.map y）、v := nodeMap z（= L.invMap z）
  have huL : H.nodeMap.symm (H.hypY NF L x) ∈ L.darts := by
    have h1 : H.nodeMap.symm (H.hypY NF L x) = (L.map ^ 1) (H.hypY NF L x) := by
      rw [pow_one]; exact hy.2.1.symm
    rw [h1]
    exact L.pow_map_mem hyd 1
  have hvL : H.nodeMap (H.hypZ NF L x) ∈ L.darts := by
    rw [← had.2]
    exact L.invMap_mem hzd
  have hid := L.index_spec huL hvL
  have hinjP : H.isInjContour (L.pathOf (H.nodeMap.symm (H.hypY NF L x))) L.preCard :=
    (Loop.isInjContour_pathOf hloop huL).1
  have hinj1 : H.isInjContour (L.pathOf (H.nodeMap.symm (H.hypY NF L x)))
      (L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x))) :=
    H.isInjContour_mono hinjP hid.1
  -- 补等值线的单射性
  have hzface : H.hypZ NF L x ∈ H.face x := (H.hypY_hypZ_mem_face NF L x).2
  have hfeq : H.face (H.hypZ NF L x) = H.face x := (H.face_eq_of_mem hzface).symm
  have hmnc : H.hypP NF L x < (H.face (H.hypZ NF L x)).ncard := by
    have h := (H.on_hypZ hsplit).2
    rw [← hfeq] at h
    omega
  have hKlt : H.complementIndex (H.hypZ NF L x) (H.hypP NF L x)
      < H.complementIndex (H.hypZ NF L x) ((H.face (H.hypZ NF L x)).ncard) :=
    H.complementIndex_lt_of_lt hnn hzH hmnc
  have hinjC := H.isInjContour_complementPt hres.plain hres.simple hnn hzH
  have hinj2 : H.isInjContour (complementPt H (H.hypZ NF L x))
      (H.complementIndex (H.hypZ NF L x) (H.hypP NF L x)) := by
    refine H.isInjContour_mono hinjC ?_
    have hpred : Nat.pred
        (H.complementIndex (H.hypZ NF L x) ((H.face (H.hypZ NF L x)).ncard))
        = H.complementIndex (H.hypZ NF L x) ((H.face (H.hypZ NF L x)).ncard) - 1 :=
      Nat.pred_eq_sub_one
    rw [hpred]
    omega
  -- 拼接条件
  have hcp0 : complementPt H (H.hypZ NF L x) 0 = H.nodeMap (H.hypZ NF L x) := by
    have h1 : H.complementIndex (H.hypZ NF L x) 0 = 0 := H.complementIndex_zero_eq _
    have h2 := H.complementPt_compIndex_eval hnn hzH 0
    rw [h1, pow_zero, Equiv.Perm.one_apply] at h2
    exact h2
  have hg0 : L.pathOf (H.nodeMap.symm (H.hypY NF L x))
        (L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x)))
      = complementPt H (H.hypZ NF L x) 0 := by
    rw [hcp0]
    show ((L.map : Equiv.Perm α) ^ L.index (H.nodeMap.symm (H.hypY NF L x))
        (H.nodeMap (H.hypZ NF L x))) (H.nodeMap.symm (H.hypY NF L x))
      = H.nodeMap (H.hypZ NF L x)
    rw [← hid.2]
  have hdisj : ∀ j : ℕ, 1 ≤ j → j ≤ H.complementIndex (H.hypZ NF L x) (H.hypP NF L x) →
      complementPt H (H.hypZ NF L x) j ∉
        (fun i => L.pathOf (H.nodeMap.symm (H.hypY NF L x)) i) '' ↑(Finset.range
          (L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x)) + 1)) := by
    intro j hj1 hjm ha
    obtain ⟨i, hi, hieq⟩ := ha
    have hiid : i ≤ L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x)) :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hi))
    obtain ⟨i', j', hi'm, hj'1, hj'lt, hjdecomp⟩ :=
      H.exists_complementIndex_decomp hnn hzH hj1 hjm
    have hev : complementPt H (H.hypZ NF L x) (H.complementIndex (H.hypZ NF L x) i' + j')
        = (H.nodeMap.symm ^ j') ((H.faceMap.symm ^ (i' + 1)) (H.hypZ NF L x)) :=
      H.complementPt_add_eval hnn hzH i' j' hj'1 hj'lt
    -- 消去面幂：g' := invFace^(i'+1) z = faceMap^(m-i') y（m - i' ≥ 1）
    have hred : (H.faceMap.symm ^ (i' + 1)) (H.hypZ NF L x)
        = (H.faceMap ^ (H.hypP NF L x - i')) (H.hypY NF L x) := by
      rw [hzz, pow_symm_pow_cancel H.faceMap (by omega) (H.hypY NF L x)]
      rw [show H.hypP NF L x + 1 - (i' + 1) = H.hypP NF L x - i' from by omega]
    -- 相撞点属于族，但 g' ∉ 族 —— 矛盾
    have hcrash : (H.nodeMap.symm ^ j') ((H.faceMap.symm ^ (i' + 1)) (H.hypZ NF L x))
        ∈ dartsOfFamily NF := by
      have hb : L.pathOf (H.nodeMap.symm (H.hypY NF L x)) i
          = (H.nodeMap.symm ^ j') ((H.faceMap.symm ^ (i' + 1)) (H.hypZ NF L x)) := by
        have hbeta : L.pathOf (H.nodeMap.symm (H.hypY NF L x)) i
            = complementPt H (H.hypZ NF L x) j := hieq
        rw [hbeta, hjdecomp]
        exact hev
      rw [← hb]
      exact mem_dartsOfFamily hL (L.pow_map_mem huL i)
    have hg'in : (H.nodeMap.symm ^ j') ((H.faceMap.symm ^ (i' + 1)) (H.hypZ NF L x))
        ∈ H.node ((H.faceMap.symm ^ (i' + 1)) (H.hypZ NF L x)) :=
      H.nodeMap_symm_pow_mem_node_self _ j'
    have hnodesub := H.node_subset_dartsOfFamily hnf hcrash
    have hnodeeq : H.node ((H.nodeMap.symm ^ j') ((H.faceMap.symm ^ (i' + 1)) (H.hypZ NF L x)))
        = H.node ((H.faceMap.symm ^ (i' + 1)) (H.hypZ NF L x)) :=
      (H.node_eq_of_mem hg'in).symm
    have hg'mem : (H.faceMap.symm ^ (i' + 1)) (H.hypZ NF L x) ∈ dartsOfFamily NF := by
      have h1 : (H.faceMap.symm ^ (i' + 1)) (H.hypZ NF L x)
          ∈ H.node ((H.nodeMap.symm ^ j') ((H.faceMap.symm ^ (i' + 1)) (H.hypZ NF L x))) := by
        rw [hnodeeq]
        exact mem_orbitMap_self _ _
      exact hnodesub h1
    rw [hred] at hg'mem
    exact (H.hypP_spec hsplit).1 (H.hypP NF L x - i') (by omega) (by omega) hg'mem
  have hglue : IsGlueing (L.pathOf (H.nodeMap.symm (H.hypY NF L x)))
      (complementPt H (H.hypZ NF L x))
      (L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x)))
      (H.complementIndex (H.hypZ NF L x) (H.hypP NF L x)) := ⟨hg0, hdisj⟩
  refine ⟨H.isInjContour_gluePaths hinj1 hinj2 hglue, ?_⟩
  -- 闭合：faceMap (path2 (id+K)) = path2 0
  have hgl := gluePaths_apply_add hg0 (H.complementIndex (H.hypZ NF L x) (H.hypP NF L x))
  have hcpK : complementPt H (H.hypZ NF L x)
      (H.complementIndex (H.hypZ NF L x) (H.hypP NF L x))
      = H.nodeMap ((H.faceMap.symm ^ (H.hypP NF L x)) (H.hypZ NF L x)) :=
    H.complementPt_compIndex_eval hnn hzH (H.hypP NF L x)
  have hred2 : (H.faceMap.symm ^ (H.hypP NF L x)) (H.hypZ NF L x)
      = H.faceMap (H.hypY NF L x) := by
    rw [hzz, pow_symm_pow_cancel H.faceMap (by omega) (H.hypY NF L x)]
    rw [show H.hypP NF L x + 1 - H.hypP NF L x = 1 by omega, pow_one]
  have hsq := (H.plain_iff_node_face_mul_apply).mp hres.plain (H.hypY NF L x) hyH
  show H.faceMap (gluePaths (L.pathOf (H.nodeMap.symm (H.hypY NF L x)))
      (complementPt H (H.hypZ NF L x))
      (L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x)))
      (L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x))
        + H.complementIndex (H.hypZ NF L x) (H.hypP NF L x)))
    = gluePaths (L.pathOf (H.nodeMap.symm (H.hypY NF L x)))
      (complementPt H (H.hypZ NF L x))
      (L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x))) 0
  rw [hgl, hcpK, hred2, gluePaths_apply_le (Nat.zero_le _)]
  have hu0 : L.pathOf (H.nodeMap.symm (H.hypY NF L x)) 0
      = H.nodeMap.symm (H.hypY NF L x) := by
    show ((L.map : Equiv.Perm α) ^ 0) _ = _
    rw [pow_zero, Equiv.Perm.one_apply]
  rw [hu0]
  -- 平方卷积恒等式给出 faceMap (nodeMap (faceMap y)) = nodeMap.symm y
  have hgoal : H.faceMap (H.nodeMap (H.faceMap (H.hypY NF L x)))
      = H.nodeMap.symm (H.hypY NF L x) := by
    have h3 : H.nodeMap.symm
        (H.nodeMap (H.faceMap (H.nodeMap (H.faceMap (H.hypY NF L x)))))
        = H.nodeMap.symm (H.hypY NF L x) := by rw [hsq]
    rw [Equiv.symm_apply_apply] at h3
    exact h3
  rw [hgoal]


/-- 单射路径的支撑集大小（`pathSupport` 的基数为 `n + 1`）。 -/
theorem card_pathSupport {p : ℕ → α} {n : ℕ} (hinj : Loop.IsInjList p n) :
    (Loop.pathSupport p n).card = n + 1 := by
  unfold Loop.pathSupport
  rw [Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb hab
    have h1 := Finset.mem_range.mp (Finset.mem_coe.mp ha)
    have h2 := Finset.mem_range.mp (Finset.mem_coe.mp hb)
    exact hinj a b (Nat.lt_succ_iff.mp h1) (Nat.lt_succ_iff.mp h2) hab

/-- `hypermap.hl`:12318 `loop1_transform`（由路径构造环；单射性证明来自
`lemma_path1_transform_loop`）。 -/
noncomputable def loop1Transform (H : Hypermap α) {NF : Set (Loop α)}
    {hnf : H.IsNormalFamily NF} {L : Loop α} {x : α}
    (hmark : H.IsMarked NF hnf L x) (hLnot : L ∉ H.finalLoops NF) : Loop α :=
  Loop.ofPath (H.path1Transform NF L x) (H.card1Transform NF L x)
    (H.isInjContour_pairwise (H.path1Transform_loop hmark hLnot).1)

/-- `hypermap.hl`:12322 `loop2_transform`。 -/
noncomputable def loop2Transform (H : Hypermap α) {NF : Set (Loop α)}
    {hnf : H.IsNormalFamily NF} {L : Loop α} {x : α}
    (hmark : H.IsMarked NF hnf L x) (hLnot : L ∉ H.finalLoops NF) : Loop α :=
  Loop.ofPath (H.path2Transform NF L x) (H.card2Transform NF L x)
    (H.isInjContour_pairwise (H.path2Transform_loop hmark hLnot).1)

/-- `hypermap.hl`:12546 `family_transform`。 -/
noncomputable def familyTransform (H : Hypermap α) {NF : Set (Loop α)}
    {hnf : H.IsNormalFamily NF} {L : Loop α} {x : α}
    (hmark : H.IsMarked NF hnf L x) (hLnot : L ∉ H.finalLoops NF) : Set (Loop α) :=
  NF \ {L} ∪ {H.loop1Transform hmark hLnot, H.loop2Transform hmark hLnot}

/-- `hypermap.hl`:12550 `lemma_on_loop1_transform`。 -/
theorem on_loop1Transform (H : Hypermap α) {NF : Set (Loop α)}
    {hnf : H.IsNormalFamily NF} {L : Loop α} {x : α}
    (hmark : H.IsMarked NF hnf L x) (hLnot : L ∉ H.finalLoops NF) :
    H.path1Transform NF L x 0 = H.hypZ NF L x ∧
      H.hypZ NF L x ∈ (H.loop1Transform hmark hLnot).darts ∧
      (H.loop1Transform hmark hLnot).preCard = H.card1Transform NF L x ∧
      (∀ i ≤ L.index (H.hypZ NF L x) (H.hypY NF L x),
        ((H.loop1Transform hmark hLnot).map ^ i) (H.hypZ NF L x)
          = (L.map ^ i) (H.hypZ NF L x)) ∧
      (∀ i ≤ H.hypP NF L x,
        ((H.loop1Transform hmark hLnot).map
            ^ (L.index (H.hypZ NF L x) (H.hypY NF L x) + i)) (H.hypZ NF L x)
          = (H.faceMap ^ i) (H.hypY NF L x)) := by
  have hmain := H.path1Transform_loop hmark hLnot
  have hq := H.hqymrtx hmark hLnot
  have hy := H.on_hypY (H.split_marked_loop hmark hLnot)
  have hzd : H.hypZ NF L x ∈ L.darts := hq.1
  have hyd : H.hypY NF L x ∈ L.darts := hy.1
  have hinj : Loop.IsInjList (H.path1Transform NF L x) (H.card1Transform NF L x) :=
    H.isInjContour_pairwise hmain.1
  have hdarts : (H.loop1Transform hmark hLnot).darts
      = Loop.pathSupport (H.path1Transform NF L x) (H.card1Transform NF L x) := rfl
  have hmap : (H.loop1Transform hmark hLnot).map
      = Loop.samsaraPerm hinj := rfl
  have hp0 : H.path1Transform NF L x 0 = H.hypZ NF L x := by
    show gluePaths (L.pathOf (H.hypZ NF L x)) (H.faceContour (H.hypY NF L x))
      (L.index (H.hypZ NF L x) (H.hypY NF L x)) 0 = _
    rw [gluePaths_apply_le (Nat.zero_le _)]
    show ((L.map : Equiv.Perm α) ^ 0) _ = _
    rw [pow_zero, Equiv.Perm.one_apply]
  have hg0 : L.pathOf (H.hypZ NF L x) (L.index (H.hypZ NF L x) (H.hypY NF L x))
      = H.faceContour (H.hypY NF L x) 0 := by
    rw [H.faceContour_zero]
    exact (L.index_spec hzd hyd).2.symm
  have hcard : (Loop.pathSupport (H.path1Transform NF L x)
      (H.card1Transform NF L x)).card = H.card1Transform NF L x + 1 :=
    card_pathSupport hinj
  refine ⟨hp0, ?_, ?_, ?_, ?_⟩
  · rw [hdarts, ← hp0]
    exact Loop.mem_pathSupport.mpr ⟨0, Nat.zero_le _, rfl⟩
  · show (H.loop1Transform hmark hLnot).darts.card - 1 = _
    rw [hdarts, hcard]
    omega
  · intro i hi
    have hzbase : ((H.loop1Transform hmark hLnot).map ^ i) (H.hypZ NF L x)
        = (Loop.samsaraPerm hinj ^ i) (H.path1Transform NF L x 0) := by
      rw [hmap, hp0]
    have hle : i ≤ H.card1Transform NF L x := by
      show i ≤ L.index (H.hypZ NF L x) (H.hypY NF L x) + H.hypP NF L x
      omega
    have hpow := (Loop.samsaraPerm_pow_apply (H.path1Transform NF L x)
      (H.card1Transform NF L x) hinj).2 i hle
    rw [hzbase, hpow]
    show gluePaths (L.pathOf (H.hypZ NF L x)) (H.faceContour (H.hypY NF L x))
      (L.index (H.hypZ NF L x) (H.hypY NF L x)) i = _
    rw [gluePaths_apply_le hi]
    rfl
  · intro i hi
    have hzbase : ((H.loop1Transform hmark hLnot).map
          ^ (L.index (H.hypZ NF L x) (H.hypY NF L x) + i)) (H.hypZ NF L x)
        = (Loop.samsaraPerm hinj ^ (L.index (H.hypZ NF L x) (H.hypY NF L x) + i))
            (H.path1Transform NF L x 0) := by
      rw [hmap, hp0]
    have hle : L.index (H.hypZ NF L x) (H.hypY NF L x) + i
        ≤ H.card1Transform NF L x := by
      show L.index (H.hypZ NF L x) (H.hypY NF L x) + i
        ≤ L.index (H.hypZ NF L x) (H.hypY NF L x) + H.hypP NF L x
      omega
    have hpow := (Loop.samsaraPerm_pow_apply (H.path1Transform NF L x)
      (H.card1Transform NF L x) hinj).2 _ hle
    rw [hzbase, hpow]
    show gluePaths (L.pathOf (H.hypZ NF L x)) (H.faceContour (H.hypY NF L x))
      (L.index (H.hypZ NF L x) (H.hypY NF L x))
      (L.index (H.hypZ NF L x) (H.hypY NF L x) + i) = _
    rw [gluePaths_apply_add hg0 i]
    rfl

/-- `hypermap.hl`:12598 `lemma_on_loop2_transform`。 -/
theorem on_loop2Transform (H : Hypermap α) {NF : Set (Loop α)}
    {hnf : H.IsNormalFamily NF} {L : Loop α} {x : α}
    (hmark : H.IsMarked NF hnf L x) (hLnot : L ∉ H.finalLoops NF) :
    H.path2Transform NF L x 0 = H.nodeMap.symm (H.hypY NF L x) ∧
      H.nodeMap.symm (H.hypY NF L x) ∈ (H.loop2Transform hmark hLnot).darts ∧
      (H.loop2Transform hmark hLnot).preCard = H.card2Transform NF L x ∧
      (∀ i ≤ L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x)),
        ((H.loop2Transform hmark hLnot).map ^ i) (H.nodeMap.symm (H.hypY NF L x))
          = (L.map ^ i) (H.nodeMap.symm (H.hypY NF L x))) ∧
      (∀ i ≤ H.complementIndex (H.hypZ NF L x) (H.hypP NF L x),
        ((H.loop2Transform hmark hLnot).map
            ^ (L.index (H.nodeMap.symm (H.hypY NF L x))
                (H.nodeMap (H.hypZ NF L x)) + i)) (H.nodeMap.symm (H.hypY NF L x))
          = complementPt H (H.hypZ NF L x) i) := by
  have hsplit : H.IsSplitCondition NF L x := H.split_marked_loop hmark hLnot
  obtain ⟨hres', hnf, hL, -, -, -⟩ := id hsplit
  have hq := H.hqymrtx hmark hLnot
  have hzd' : H.hypZ NF L x ∈ L.darts := hq.1
  have hyd' : H.hypY NF L x ∈ L.darts := (H.on_hypY hsplit).1
  have hzH' : H.hypZ NF L x ∈ H.darts := H.mem_darts_of_isNormalFamily hnf hL hzd'
  have hmain := H.path2Transform_loop hmark hLnot
  have hy := H.on_hypY hsplit
  have hinj : Loop.IsInjList (H.path2Transform NF L x) (H.card2Transform NF L x) :=
    H.isInjContour_pairwise hmain.1
  have hdarts : (H.loop2Transform hmark hLnot).darts
      = Loop.pathSupport (H.path2Transform NF L x) (H.card2Transform NF L x) := rfl
  have hmap : (H.loop2Transform hmark hLnot).map
      = Loop.samsaraPerm hinj := rfl
  have hp0 : H.path2Transform NF L x 0 = H.nodeMap.symm (H.hypY NF L x) := by
    show gluePaths (L.pathOf (H.nodeMap.symm (H.hypY NF L x)))
      (complementPt H (H.hypZ NF L x))
      (L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x))) 0 = _
    rw [gluePaths_apply_le (Nat.zero_le _)]
    show ((L.map : Equiv.Perm α) ^ 0) _ = _
    rw [pow_zero, Equiv.Perm.one_apply]
  have hg0 : L.pathOf (H.nodeMap.symm (H.hypY NF L x))
        (L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x)))
      = complementPt H (H.hypZ NF L x) 0 := by
    have huL : H.nodeMap.symm (H.hypY NF L x) ∈ L.darts := by
      have h1 : H.nodeMap.symm (H.hypY NF L x) = (L.map ^ 1) (H.hypY NF L x) := by
        rw [pow_one]; exact hy.2.1.symm
      rw [h1]
      exact L.pow_map_mem hyd' 1
    have hvL : H.nodeMap (H.hypZ NF L x) ∈ L.darts := by
      rw [← (H.on_adding_darts hmark hLnot).2]
      exact L.invMap_mem hzd'
    have hid := L.index_spec huL hvL
    have hcp0 : complementPt H (H.hypZ NF L x) 0 = H.nodeMap (H.hypZ NF L x) := by
      have h1 : H.complementIndex (H.hypZ NF L x) 0 = 0 := H.complementIndex_zero_eq _
      have h2 := H.complementPt_compIndex_eval
        (hres'.nodeNondegenerate) hzH' 0
      rw [h1, pow_zero, Equiv.Perm.one_apply] at h2
      exact h2
    rw [hcp0]
    show ((L.map : Equiv.Perm α) ^ L.index (H.nodeMap.symm (H.hypY NF L x))
        (H.nodeMap (H.hypZ NF L x))) (H.nodeMap.symm (H.hypY NF L x))
      = H.nodeMap (H.hypZ NF L x)
    rw [← hid.2]
  have hcard : (Loop.pathSupport (H.path2Transform NF L x)
      (H.card2Transform NF L x)).card = H.card2Transform NF L x + 1 :=
    card_pathSupport hinj
  refine ⟨hp0, ?_, ?_, ?_, ?_⟩
  · rw [hdarts, ← hp0]
    exact Loop.mem_pathSupport.mpr ⟨0, Nat.zero_le _, rfl⟩
  · show (H.loop2Transform hmark hLnot).darts.card - 1 = _
    rw [hdarts, hcard]
    omega
  · intro i hi
    have hubase : ((H.loop2Transform hmark hLnot).map ^ i)
          (H.nodeMap.symm (H.hypY NF L x))
        = (Loop.samsaraPerm hinj ^ i) (H.path2Transform NF L x 0) := by
      rw [hmap, hp0]
    have hle : i ≤ H.card2Transform NF L x := by
      show i ≤ L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x))
        + H.complementIndex (H.hypZ NF L x) (H.hypP NF L x)
      omega
    have hpow := (Loop.samsaraPerm_pow_apply (H.path2Transform NF L x)
      (H.card2Transform NF L x) hinj).2 i hle
    rw [hubase, hpow]
    show gluePaths (L.pathOf (H.nodeMap.symm (H.hypY NF L x)))
      (complementPt H (H.hypZ NF L x))
      (L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x))) i = _
    rw [gluePaths_apply_le hi]
    rfl
  · intro i hi
    have hubase : ((H.loop2Transform hmark hLnot).map
          ^ (L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x)) + i))
          (H.nodeMap.symm (H.hypY NF L x))
        = (Loop.samsaraPerm hinj ^ (L.index (H.nodeMap.symm (H.hypY NF L x))
            (H.nodeMap (H.hypZ NF L x)) + i)) (H.path2Transform NF L x 0) := by
      rw [hmap, hp0]
    have hle : L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x)) + i
        ≤ H.card2Transform NF L x := by
      show L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x)) + i
        ≤ L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x))
          + H.complementIndex (H.hypZ NF L x) (H.hypP NF L x)
      omega
    have hpow := (Loop.samsaraPerm_pow_apply (H.path2Transform NF L x)
      (H.card2Transform NF L x) hinj).2 _ hle
    rw [hubase, hpow]
    show gluePaths (L.pathOf (H.nodeMap.symm (H.hypY NF L x)))
      (complementPt H (H.hypZ NF L x))
      (L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x)))
      (L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x)) + i) = _
    rw [gluePaths_apply_add hg0 i]


/-- `hypermap.hl`:12659 `lemma_node_outside_darts_of_family`。 -/
theorem node_outside_dartsOfFamily (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    {x : α} (hsplit : H.IsSplitCondition NF L x) {i : ℕ} (hi1 : 1 ≤ i)
    (him : i ≤ H.hypP NF L x) :
    ∀ w, w ∈ H.node ((H.faceMap ^ i) (H.hypY NF L x)) → w ∉ dartsOfFamily NF := by
  obtain ⟨hres, hnf, hL, -, -, -⟩ := id hsplit
  intro w hwn hfam
  have hznot : (H.faceMap ^ i) (H.hypY NF L x) ∉ dartsOfFamily NF :=
    (H.hypP_spec hsplit).1 i hi1 him
  have hnodesub := H.node_subset_dartsOfFamily hnf hfam
  have hneq : H.node ((H.faceMap ^ i) (H.hypY NF L x)) = H.node w :=
    H.node_eq_of_mem hwn
  have hself : (H.faceMap ^ i) (H.hypY NF L x)
      ∈ H.node ((H.faceMap ^ i) (H.hypY NF L x)) := mem_orbitMap_self _ _
  rw [hneq] at hself
  exact hznot (hnodesub hself)

/-- `hypermap.hl`:12677 `lemma_in_loop1_transform`（`12548 lemma_in_couple`
经 `Set.mem_insert_iff` 内联）。 -/
theorem mem_loop1Transform_iff {H : Hypermap α} {NF : Set (Loop α)}
    {hnf : H.IsNormalFamily NF} {L : Loop α} {x : α}
    (hmark : H.IsMarked NF hnf L x) (hLnot : L ∉ H.finalLoops NF) {w : α} :
    w ∈ (H.loop1Transform hmark hLnot).darts ↔
      (∃ i, i ≤ L.index (H.hypZ NF L x) (H.hypY NF L x)
        ∧ w = (L.map ^ i) (H.hypZ NF L x)) ∨
      (∃ i, 1 ≤ i ∧ i ≤ H.hypP NF L x ∧ w = (H.faceMap ^ i) (H.hypY NF L x)) := by
  have hq := H.hqymrtx hmark hLnot
  have hzd := hq.1
  have hyd := (H.on_hypY (H.split_marked_loop hmark hLnot)).1
  have hg0 : L.pathOf (H.hypZ NF L x) (L.index (H.hypZ NF L x) (H.hypY NF L x))
      = H.faceContour (H.hypY NF L x) 0 := by
    rw [H.faceContour_zero]
    exact (L.index_spec hzd hyd).2.symm
  have hmem : w ∈ (H.loop1Transform hmark hLnot).darts ↔
      ∃ j, j ≤ H.card1Transform NF L x ∧ H.path1Transform NF L x j = w := by
    have h1 : (H.loop1Transform hmark hLnot).darts
        = @Loop.pathSupport α _ (H.path1Transform NF L x)
            (H.card1Transform NF L x) := rfl
    rw [h1]
    exact Loop.mem_pathSupport
  constructor
  · intro hwm
    obtain ⟨j, hjn, hwj⟩ := hmem.mp hwm
    by_cases hj : j ≤ L.index (H.hypZ NF L x) (H.hypY NF L x)
    · refine Or.inl ⟨j, hj, ?_⟩
      have hgp : H.path1Transform NF L x j = L.pathOf (H.hypZ NF L x) j := by
        show gluePaths (L.pathOf (H.hypZ NF L x)) (H.faceContour (H.hypY NF L x))
          (L.index (H.hypZ NF L x) (H.hypY NF L x)) j = _
        exact gluePaths_apply_le hj
      rw [hgp] at hwj
      exact hwj.symm
    · obtain ⟨i, rfl⟩ : ∃ i, j = L.index (H.hypZ NF L x) (H.hypY NF L x) + i :=
        ⟨j - L.index (H.hypZ NF L x) (H.hypY NF L x), by omega⟩
      have hi1 : 1 ≤ i := by omega
      have him : i ≤ H.hypP NF L x := by
        have hle : L.index (H.hypZ NF L x) (H.hypY NF L x) + i
            ≤ L.index (H.hypZ NF L x) (H.hypY NF L x) + H.hypP NF L x := hjn
        omega
      refine Or.inr ⟨i, hi1, him, ?_⟩
      have hg : H.path1Transform NF L x
          (L.index (H.hypZ NF L x) (H.hypY NF L x) + i)
          = H.faceContour (H.hypY NF L x) i := gluePaths_apply_add hg0 i
      rw [hg] at hwj
      exact hwj.symm
  · intro h
    rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi1, hile, rfl⟩
    · have hle : i ≤ H.card1Transform NF L x := by
        show i ≤ L.index (H.hypZ NF L x) (H.hypY NF L x) + H.hypP NF L x
        omega
      refine hmem.mpr ⟨i, hle, ?_⟩
      have hgp : H.path1Transform NF L x i = L.pathOf (H.hypZ NF L x) i := by
        show gluePaths (L.pathOf (H.hypZ NF L x)) (H.faceContour (H.hypY NF L x))
          (L.index (H.hypZ NF L x) (H.hypY NF L x)) i = _
        exact gluePaths_apply_le hi
      rw [hgp]
      rfl
    · have hle : L.index (H.hypZ NF L x) (H.hypY NF L x) + i
          ≤ H.card1Transform NF L x := by
        show L.index (H.hypZ NF L x) (H.hypY NF L x) + i
          ≤ L.index (H.hypZ NF L x) (H.hypY NF L x) + H.hypP NF L x
        omega
      refine hmem.mpr ⟨L.index (H.hypZ NF L x) (H.hypY NF L x) + i, hle, ?_⟩
      have hg : H.path1Transform NF L x
          (L.index (H.hypZ NF L x) (H.hypY NF L x) + i)
          = H.faceContour (H.hypY NF L x) i := gluePaths_apply_add hg0 i
      rw [hg]
      rfl

/-- `hypermap.hl`:12730 `lemma_in_loop1_transform2`。 -/
theorem mem_loop1Transform_of_pow_face {H : Hypermap α} {NF : Set (Loop α)}
    {hnf : H.IsNormalFamily NF} {L : Loop α} {x : α}
    (hmark : H.IsMarked NF hnf L x) (hLnot : L ∉ H.finalLoops NF) {w : α} {i : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ H.hypP NF L x)
    (hw : w = (H.faceMap ^ i) (H.hypY NF L x)) :
    w ∈ (H.loop1Transform hmark hLnot).darts :=
  (H.mem_loop1Transform_iff hmark hLnot).mpr (Or.inr ⟨i, hi1, him, hw⟩)

/-- `hypermap.hl`:12733 `lemma_in_loop2_transform`。 -/
theorem mem_loop2Transform_iff {H : Hypermap α} {NF : Set (Loop α)}
    {hnf : H.IsNormalFamily NF} {L : Loop α} {x : α}
    (hmark : H.IsMarked NF hnf L x) (hLnot : L ∉ H.finalLoops NF) {w : α} :
    w ∈ (H.loop2Transform hmark hLnot).darts ↔
      (∃ i, i ≤ L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x))
        ∧ w = (L.map ^ i) (H.nodeMap.symm (H.hypY NF L x))) ∨
      (∃ i, 1 ≤ i ∧ i ≤ H.complementIndex (H.hypZ NF L x) (H.hypP NF L x)
        ∧ w = complementPt H (H.hypZ NF L x) i) := by
  have hsplit : H.IsSplitCondition NF L x := H.split_marked_loop hmark hLnot
  obtain ⟨hres, hnf, hL, -, hx, -⟩ := id hsplit
  have hq := H.hqymrtx hmark hLnot
  have hy := H.on_hypY hsplit
  have had := H.on_adding_darts hmark hLnot
  have hnn : H.NodeNondegenerate := hres.nodeNondegenerate
  have hzd : H.hypZ NF L x ∈ L.darts := hq.1
  have hyd : H.hypY NF L x ∈ L.darts := hy.1
  have hzH : H.hypZ NF L x ∈ H.darts := H.mem_darts_of_isNormalFamily hnf hL hzd
  have huL : H.nodeMap.symm (H.hypY NF L x) ∈ L.darts := by
    have h1 : H.nodeMap.symm (H.hypY NF L x) = (L.map ^ 1) (H.hypY NF L x) := by
      rw [pow_one]; exact hy.2.1.symm
    rw [h1]
    exact L.pow_map_mem hyd 1
  have hvL : H.nodeMap (H.hypZ NF L x) ∈ L.darts := by
    rw [← had.2]
    exact L.invMap_mem hzd
  have hg0 : L.pathOf (H.nodeMap.symm (H.hypY NF L x))
        (L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x)))
      = complementPt H (H.hypZ NF L x) 0 := by
    have hcp0 : complementPt H (H.hypZ NF L x) 0 = H.nodeMap (H.hypZ NF L x) := by
      have h1 : H.complementIndex (H.hypZ NF L x) 0 = 0 := H.complementIndex_zero_eq _
      have h2 := H.complementPt_compIndex_eval hnn hzH 0
      rw [h1, pow_zero, Equiv.Perm.one_apply] at h2
      exact h2
    rw [hcp0]
    show ((L.map : Equiv.Perm α) ^ L.index (H.nodeMap.symm (H.hypY NF L x))
        (H.nodeMap (H.hypZ NF L x))) (H.nodeMap.symm (H.hypY NF L x))
      = H.nodeMap (H.hypZ NF L x)
    rw [← (L.index_spec huL hvL).2]
  have hmem : w ∈ (H.loop2Transform hmark hLnot).darts ↔
      ∃ j, j ≤ H.card2Transform NF L x ∧ H.path2Transform NF L x j = w := by
    have h1 : (H.loop2Transform hmark hLnot).darts
        = @Loop.pathSupport α _ (H.path2Transform NF L x)
            (H.card2Transform NF L x) := rfl
    rw [h1]
    exact Loop.mem_pathSupport
  constructor
  · intro hwm
    obtain ⟨j, hjn, hwj⟩ := hmem.mp hwm
    by_cases hj : j ≤ L.index (H.nodeMap.symm (H.hypY NF L x))
        (H.nodeMap (H.hypZ NF L x))
    · refine Or.inl ⟨j, hj, ?_⟩
      have hgp : H.path2Transform NF L x j
          = L.pathOf (H.nodeMap.symm (H.hypY NF L x)) j := by
        show gluePaths (L.pathOf (H.nodeMap.symm (H.hypY NF L x)))
          (complementPt H (H.hypZ NF L x))
          (L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x))) j = _
        exact gluePaths_apply_le hj
      rw [hgp] at hwj
      exact hwj.symm
    · obtain ⟨i, rfl⟩ : ∃ i, j = L.index (H.nodeMap.symm (H.hypY NF L x))
          (H.nodeMap (H.hypZ NF L x)) + i :=
        ⟨j - L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x)), by omega⟩
      have hi1 : 1 ≤ i := by omega
      have him : i ≤ H.complementIndex (H.hypZ NF L x) (H.hypP NF L x) := by
        have hle : L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x)) + i
            ≤ L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x))
              + H.complementIndex (H.hypZ NF L x) (H.hypP NF L x) := hjn
        omega
      refine Or.inr ⟨i, hi1, him, ?_⟩
      have hg : H.path2Transform NF L x
          (L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x)) + i)
          = complementPt H (H.hypZ NF L x) i := gluePaths_apply_add hg0 i
      rw [hg] at hwj
      exact hwj.symm
  · intro h
    rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi1, hile, rfl⟩
    · have hle : i ≤ H.card2Transform NF L x := by
        show i ≤ L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x))
          + H.complementIndex (H.hypZ NF L x) (H.hypP NF L x)
        omega
      refine hmem.mpr ⟨i, hle, ?_⟩
      have hgp : H.path2Transform NF L x i
          = L.pathOf (H.nodeMap.symm (H.hypY NF L x)) i := by
        show gluePaths (L.pathOf (H.nodeMap.symm (H.hypY NF L x)))
          (complementPt H (H.hypZ NF L x))
          (L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x))) i = _
        exact gluePaths_apply_le hi
      rw [hgp]
      rfl
    · have hle : L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x)) + i
          ≤ H.card2Transform NF L x := by
        show L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x)) + i
          ≤ L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x))
            + H.complementIndex (H.hypZ NF L x) (H.hypP NF L x)
        omega
      refine hmem.mpr ⟨L.index (H.nodeMap.symm (H.hypY NF L x))
        (H.nodeMap (H.hypZ NF L x)) + i, hle, ?_⟩
      have hg : H.path2Transform NF L x
          (L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x)) + i)
          = complementPt H (H.hypZ NF L x) i := gluePaths_apply_add hg0 i
      rw [hg]


/-- `hypermap.hl`:12865 `lemma_in_loop2_transform2`。 -/
theorem mem_loop2Transform_of_pow_invNode {H : Hypermap α} {NF : Set (Loop α)}
    {hnf : H.IsNormalFamily NF} {L : Loop α} {x : α}
    (hmark : H.IsMarked NF hnf L x) (hLnot : L ∉ H.finalLoops NF) {w : α} {i j : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ H.hypP NF L x) (hj1 : 1 ≤ j)
    (hjlt : j < (H.node ((H.faceMap ^ i) (H.hypY NF L x))).ncard)
    (hw : w = (H.nodeMap.symm ^ j) ((H.faceMap ^ i) (H.hypY NF L x))) :
    w ∈ (H.loop2Transform hmark hLnot).darts := by
  have hsplit : H.IsSplitCondition NF L x := H.split_marked_loop hmark hLnot
  obtain ⟨hres, hnf, hL, -, hx, -⟩ := id hsplit
  have hnn : H.NodeNondegenerate := hres.nodeNondegenerate
  have hq := H.hqymrtx hmark hLnot
  have hzd : H.hypZ NF L x ∈ L.darts := hq.1
  have hzH : H.hypZ NF L x ∈ H.darts := H.mem_darts_of_isNormalFamily hnf hL hzd
  have hzz : H.hypZ NF L x = (H.faceMap ^ (H.hypP NF L x + 1)) (H.hypY NF L x) := rfl
  -- 指标 i₂ := m - i 使 (invFace^(i₂+1)) z = (faceMap^i) y
  set i₂ := H.hypP NF L x - i with hi₂def
  have hred : (H.faceMap.symm ^ (i₂ + 1)) (H.hypZ NF L x)
      = (H.faceMap ^ i) (H.hypY NF L x) := by
    rw [hzz, pow_symm_pow_cancel H.faceMap (by omega) (H.hypY NF L x)]
    rw [show H.hypP NF L x + 1 - (i₂ + 1) = i from by omega]
  -- 步长与上界
  have hstep := H.complementIndex_succ_eq_sub hnn hzH i₂
  have hnc2 : 2 ≤ (H.node ((H.faceMap.symm ^ (i₂ + 1)) (H.hypZ NF L x))).ncard :=
    H.two_le_node_ncard_faceSymm hnn hzH (i₂ + 1)
  have hnodeeq : H.node ((H.faceMap.symm ^ (i₂ + 1)) (H.hypZ NF L x))
      = H.node ((H.faceMap ^ i) (H.hypY NF L x)) := by
    rw [hred]
  have hjlt' : j < (H.node ((H.faceMap.symm ^ (i₂ + 1)) (H.hypZ NF L x))).ncard := by
    rw [hnodeeq]
    exact hjlt
  have hmono : H.complementIndex (H.hypZ NF L x) i₂
      ≤ H.complementIndex (H.hypZ NF L x) (i₂ + 1) :=
    H.complementIndex_le_of_le hnn hzH (by omega)
  have hmono2 : H.complementIndex (H.hypZ NF L x) (i₂ + 1)
      ≤ H.complementIndex (H.hypZ NF L x) (H.hypP NF L x) :=
    H.complementIndex_le_of_le hnn hzH (by omega)
  -- 求值并落入 loop2
  have hev : complementPt H (H.hypZ NF L x) (H.complementIndex (H.hypZ NF L x) i₂ + j)
      = (H.nodeMap.symm ^ j) ((H.faceMap ^ i) (H.hypY NF L x)) := by
    rw [H.complementPt_add_eval hnn hzH i₂ j hj1 hjlt', hred]
  refine (H.mem_loop2Transform_iff hmark hLnot).mpr
    (Or.inr ⟨H.complementIndex (H.hypZ NF L x) i₂ + j, by omega, by omega, ?_⟩)
  rw [hw, hev]


/-- `hypermap.hl`:12869 的第一合取项（F16）：
两条新环的下标和恰好分割 `L` 的前基数。 -/
theorem transform_index_sum (H : Hypermap α) {NF : Set (Loop α)}
    {hnf : H.IsNormalFamily NF} {L : Loop α} {x : α}
    (hmark : H.IsMarked NF hnf L x) (hLnot : L ∉ H.finalLoops NF) :
    L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x))
      + (L.index (H.hypZ NF L x) (H.hypY NF L x) + 1) = L.preCard := by
  have hsplit : H.IsSplitCondition NF L x := H.split_marked_loop hmark hLnot
  obtain ⟨hres, hnf, hL, -, hx, -⟩ := id hsplit
  have hq := H.hqymrtx hmark hLnot
  have hy := H.on_hypY hsplit
  have had := H.on_adding_darts hmark hLnot
  have hzd := hq.1
  have hyd := hy.1
  have hmyL : L.map (H.hypY NF L x) ∈ L.darts := L.pow_map_mem hyd 1
  have hizL : L.invMap (H.hypZ NF L x) ∈ L.darts := L.invMap_mem hzd
  have hkey : L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x))
      = L.index (L.map (H.hypY NF L x)) (L.invMap (H.hypZ NF L x)) := by
    rw [← had.1, ← had.2]
  rw [hkey]
  set nz := L.index (H.hypZ NF L x) (H.hypY NF L x) with hnzd
  set ny := L.index (L.map (H.hypY NF L x)) (L.invMap (H.hypZ NF L x)) with hnyd
  have hnz := L.index_spec hzd hyd
  have hny := L.index_spec hmyL hizL
  have hcard : L.darts.card = L.preCard + 1 := L.card_pos.2.2
  rcases eq_or_lt_of_le hnz.1 with heq | hlt
  · exfalso
    have hone : (L.map ^ (L.preCard + 1)) (H.hypZ NF L x) = H.hypZ NF L x := by
      have h1 : (L.map ^ L.darts.card) (H.hypZ NF L x) = H.hypZ NF L x := by
        show (L.map ^ L.card) _ = _
        rw [L.pow_card_eq_one, Equiv.Perm.one_apply]
      rw [hcard] at h1
      exact h1
    have hstep : L.map (H.hypY NF L x) = H.hypZ NF L x := by
      have e1 : H.hypY NF L x = (L.map ^ L.preCard) (H.hypZ NF L x) := by
        have h2 := hnz.2
        rw [heq] at h2
        exact h2
      show L.map (H.hypY NF L x) = _
      rw [e1, ← Equiv.Perm.mul_apply, ← pow_succ', hone]
    have hzy : H.hypZ NF L x = H.nodeMap.symm (H.hypY NF L x) := by
      rw [← had.1, hstep]
    have hzn : H.hypZ NF L x ∈ H.node (H.hypY NF L x) := by
      rw [hzy]
      exact H.nodeMap_symm_mem_node (mem_orbitMap_self _ _)
    exact (H.on_hypZ hsplit).1 (H.node_eq_of_mem hzn)
  · -- nz < preCard：z = (L.map^(ny+1+nz+1)) z，同余分解
    have hzstep : H.hypZ NF L x = (L.map ^ (ny + 1 + (nz + 1))) (H.hypZ NF L x) := by
      have e1 : H.hypZ NF L x = L.map (L.invMap (H.hypZ NF L x)) := by
        show _ = L.map (L.map.symm _)
        exact (Equiv.apply_symm_apply _ _).symm
      have e2 : L.map (L.invMap (H.hypZ NF L x))
          = (L.map ^ (ny + 1)) (L.map (H.hypY NF L x)) := by
        rw [hny.2, pow_succ', Equiv.Perm.mul_apply]
      have e3 : L.map (H.hypY NF L x) = (L.map ^ (nz + 1)) (H.hypZ NF L x) := by
        rw [hnz.2, pow_succ', Equiv.Perm.mul_apply]
      have e4 : ∀ (a b : ℕ) (w : α),
          (L.map ^ a) ((L.map ^ b) w) = (L.map ^ (a + b)) w := by
        intro a b w
        rw [pow_add, Equiv.Perm.mul_apply]
      calc H.hypZ NF L x = L.map (L.invMap (H.hypZ NF L x)) := e1
        _ = (L.map ^ (ny + 1)) (L.map (H.hypY NF L x)) := e2
        _ = (L.map ^ (ny + 1)) ((L.map ^ (nz + 1)) (H.hypZ NF L x)) := by rw [e3]
        _ = (L.map ^ (ny + 1 + (nz + 1))) (H.hypZ NF L x) := e4 (ny + 1) (nz + 1) _
    have h0 : (L.map ^ (0 : ℕ)) (H.hypZ NF L x) = H.hypZ NF L x := by
      rw [pow_zero, Equiv.Perm.one_apply]
    have hz' : (L.map ^ (0 : ℕ)) (H.hypZ NF L x)
        = (L.map ^ (ny + 1 + (nz + 1))) (H.hypZ NF L x) := h0.trans hzstep
    obtain ⟨q, hq2⟩ := L.congruence hzd (Nat.zero_le _) hz'
    cases q with
    | zero =>
      rw [show (0 : ℕ) * L.card = 0 from Nat.zero_mul _, Nat.add_zero] at hq2
      omega
    | succ q =>
      have hc2 : L.card = L.preCard + 1 := hcard
      by_cases hq1 : q = 0
      · subst hq1
        rw [show (0 + 1) * L.card = L.preCard + 1 from by
              simp [hc2], Nat.add_zero] at hq2
        omega
      · exfalso
        have hge : 2 * L.card ≤ (q + 1) * L.card := by
          have h1 : 2 ≤ q + 1 := by omega
          exact Nat.mul_le_mul_right _ h1
        rw [hc2] at hq2 hge
        have hnyl := hny.1
        have hnzl := hnz.1
        have hnzt := hlt
        omega


/-- `hypermap.hl`:12869 `lemma_disjoint_new_loops`：
两条新环的成员不相交、都不在原族中，且二者恰好分割 `L` 的 dart。 -/
theorem disjoint_new_loops (H : Hypermap α) {NF : Set (Loop α)}
    {hnf : H.IsNormalFamily NF} {L : Loop α} {x : α}
    (hmark : H.IsMarked NF hnf L x) (hLnot : L ∉ H.finalLoops NF) :
    L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x))
        + (L.index (H.hypZ NF L x) (H.hypY NF L x) + 1) = L.preCard ∧
    (∀ u, u ∈ (H.loop1Transform hmark hLnot).darts →
      u ∉ (H.loop2Transform hmark hLnot).darts) ∧
    (∀ u, u ∈ (H.loop2Transform hmark hLnot).darts →
      u ∉ (H.loop1Transform hmark hLnot).darts) ∧
    H.loop1Transform hmark hLnot ∉ NF ∧ H.loop2Transform hmark hLnot ∉ NF ∧
    (∀ u, u ∈ L.darts → u ∈ (H.loop1Transform hmark hLnot).darts
      ∨ u ∈ (H.loop2Transform hmark hLnot).darts) := by
  have hsplit : H.IsSplitCondition NF L x := H.split_marked_loop hmark hLnot
  obtain ⟨hres, hnf, hL, -, hx, -⟩ := id hsplit
  have hq := H.hqymrtx hmark hLnot
  have hy := H.on_hypY hsplit
  have had := H.on_adding_darts hmark hLnot
  have hnn : H.NodeNondegenerate := hres.nodeNondegenerate
  have hzz : H.hypZ NF L x = (H.faceMap ^ (H.hypP NF L x + 1)) (H.hypY NF L x) := rfl
  have hzd := hq.1
  have hyd := hy.1
  have hyH : H.hypY NF L x ∈ H.darts := H.mem_darts_of_isNormalFamily hnf hL hyd
  have hzH : H.hypZ NF L x ∈ H.darts := H.mem_darts_of_isNormalFamily hnf hL hzd
  have hmyL : L.map (H.hypY NF L x) ∈ L.darts := L.pow_map_mem hyd 1
  have hizL : L.invMap (H.hypZ NF L x) ∈ L.darts := L.invMap_mem hzd
  have hnz := L.index_spec hzd hyd
  have hid2 := L.index_spec
    (show H.nodeMap.symm (H.hypY NF L x) ∈ L.darts by
      have h1 : H.nodeMap.symm (H.hypY NF L x) = (L.map ^ 1) (H.hypY NF L x) := by
        rw [pow_one]; exact hy.2.1.symm
      rw [h1]; exact L.pow_map_mem hyd 1)
    (show H.nodeMap (H.hypZ NF L x) ∈ L.darts by
      rw [← had.2]; exact L.invMap_mem hzd)
  set nz := L.index (H.hypZ NF L x) (H.hypY NF L x) with hnzd
  set id2 := L.index (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x)) with hid2d
  have F16 : id2 + (nz + 1) = L.preCard := H.transform_index_sum hmark hLnot
  have hcard : L.darts.card = L.preCard + 1 := L.card_pos.2.2
  have hpowL : ∀ (a b : ℕ) (w : α),
      (L.map ^ (a + b)) w = (L.map ^ a) ((L.map ^ b) w) := by
    intro a b w
    rw [pow_add, Equiv.Perm.mul_apply]
  -- 窗口单射性（False 形式，供轨道矛盾）
  have hinjW : ∀ i j : ℕ, i < j → j ≤ L.preCard →
      (L.map ^ i) (H.hypZ NF L x) = (L.map ^ j) (H.hypZ NF L x) → False := by
    intro i j hij hjpc h
    have hb : j < (orbitMap L.map (H.hypZ NF L x)).ncard := by
      rw [← L.eq_orbitMap_of_mem hzd, Set.ncard_coe_finset, hcard]
      omega
    exact orbitMap_pow_inj L.map_permutes hij hb h
  -- L.map y = (L.map^(nz+1)) z
  have hmapyz : L.map (H.hypY NF L x)
      = (L.map ^ (nz + 1)) (H.hypZ NF L x) := by
    rw [hnz.2, pow_succ', Equiv.Perm.mul_apply]
  -- 幂消去辅助：nodeMap^b ∘ symm^b = id
  have hcancel2 : ∀ (b : ℕ) (w : α),
      (H.nodeMap ^ b) ((H.nodeMap.symm ^ b) w) = w := by
    intro b
    induction b with
    | zero => intro w; simp
    | succ c ih =>
      intro w
      rw [pow_succ H.nodeMap c, Equiv.Perm.mul_apply,
        pow_succ' H.nodeMap.symm c, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
      exact ih w
  -- 主不相交性（F17）
  have F17 : ∀ u, u ∈ (H.loop1Transform hmark hLnot).darts →
      u ∉ (H.loop2Transform hmark hLnot).darts := by
    intro u u1 u2
    rcases (H.mem_loop1Transform_iff hmark hLnot).mp u1 with
      ⟨t, htnz, hut⟩ | ⟨d, hd1, hdm, hud⟩
    · rcases (H.mem_loop2Transform_iff hmark hLnot).mp u2 with
        ⟨k, hkny, huk⟩ | ⟨e, he1, heK, hue⟩
      · -- u = (L.map^t) z = (L.map^k)(nodeMap.symm y)：窗口单射矛盾
        have huA : u = (L.map ^ t) (H.hypZ NF L x) := hut
        have huB : u = (L.map ^ (k + 1)) (H.hypY NF L x) := by
          have e1 : (L.map ^ k) (H.nodeMap.symm (H.hypY NF L x))
              = (L.map ^ (k + 1)) (H.hypY NF L x) := by
            rw [show H.nodeMap.symm (H.hypY NF L x)
                = (L.map ^ 1) (H.hypY NF L x) from by rw [pow_one]; exact hy.2.1.symm]
            rw [← Equiv.Perm.mul_apply, ← pow_add]
          rw [huk]
          exact e1
        have hzB : u = (L.map ^ (k + 1 + nz)) (H.hypZ NF L x) := by
          rw [huB, hnz.2, hpowL (k + 1) nz (H.hypZ NF L x)]
        rcases Nat.lt_or_ge t (k + 1 + nz) with hlt | hge
        · exact hinjW t (k + 1 + nz) hlt (by omega) (by rw [← huA, hzB])
        · exact hinjW (k + 1 + nz) t (by omega) (by omega) (by rw [← huA, hzB])
      · -- u = (L.map^t) z ∈ 族；u = 补路径点：node 传递矛盾
        obtain ⟨a, b, ham, hb1, hbnc, hedecomp⟩ :=
          H.exists_complementIndex_decomp hnn hzH he1 heK
        have hev : complementPt H (H.hypZ NF L x)
            (H.complementIndex (H.hypZ NF L x) a + b)
            = (H.nodeMap.symm ^ b) ((H.faceMap.symm ^ (a + 1)) (H.hypZ NF L x)) :=
          H.complementPt_add_eval hnn hzH a b hb1 hbnc
        have hred : (H.faceMap.symm ^ (a + 1)) (H.hypZ NF L x)
            = (H.faceMap ^ (H.hypP NF L x - a)) (H.hypY NF L x) := by
          rw [hzz, pow_symm_pow_cancel H.faceMap (by omega) (H.hypY NF L x)]
          rw [show H.hypP NF L x + 1 - (a + 1) = H.hypP NF L x - a from by omega]
        have hug : u = (H.nodeMap.symm ^ b)
            ((H.faceMap ^ (H.hypP NF L x - a)) (H.hypY NF L x)) := by
          rw [hue, hedecomp, hev, hred]
        have hfam : u ∈ dartsOfFamily NF :=
          mem_dartsOfFamily hL (by rw [hut]; exact L.pow_map_mem hzd t)
        have hgnot : (H.faceMap ^ (H.hypP NF L x - a)) (H.hypY NF L x) ∉ dartsOfFamily NF :=
          (H.hypP_spec hsplit).1 (H.hypP NF L x - a) (by omega) (by omega)
        have hnodesub := H.node_subset_dartsOfFamily hnf hfam
        have hnodeeq : H.node u = H.node ((H.faceMap ^ (H.hypP NF L x - a))
          (H.hypY NF L x)) := by
          rw [hug]
          exact (H.node_eq_of_mem (H.nodeMap_symm_pow_mem_node_self _ b)).symm
        have hgself : (H.faceMap ^ (H.hypP NF L x - a)) (H.hypY NF L x)
            ∈ H.node ((H.faceMap ^ (H.hypP NF L x - a)) (H.hypY NF L x)) :=
          mem_orbitMap_self _ _
        rw [← hnodeeq] at hgself
        exact hgnot (hnodesub hgself)
    · rcases (H.mem_loop2Transform_iff hmark hLnot).mp u2 with
        ⟨k, hkny, huk⟩ | ⟨e, he1, heK, hue⟩
      · -- u = (faceMap^d) y ∉ 族；u = (L.map^k)(invNode y) ∈ 族
        have hudF : (H.faceMap ^ d) (H.hypY NF L x) ∉ dartsOfFamily NF :=
          (H.hypP_spec hsplit).1 d hd1 hdm
        have hfam : u ∈ dartsOfFamily NF := by
          refine mem_dartsOfFamily hL ?_
          rw [huk, ← hy.2.1]
          exact L.pow_map_mem hmyL k
        exact hudF (by rw [← hud]; exact hfam)
      · -- 双补段：simple 环节点单射矛盾
        obtain ⟨a, b, ham, hb1, hbnc, hedecomp⟩ :=
          H.exists_complementIndex_decomp hnn hzH he1 heK
        have hev : complementPt H (H.hypZ NF L x)
            (H.complementIndex (H.hypZ NF L x) a + b)
            = (H.nodeMap.symm ^ b) ((H.faceMap.symm ^ (a + 1)) (H.hypZ NF L x)) :=
          H.complementPt_add_eval hnn hzH a b hb1 hbnc
        have hred : (H.faceMap.symm ^ (a + 1)) (H.hypZ NF L x)
            = (H.faceMap ^ (H.hypP NF L x - a)) (H.hypY NF L x) := by
          rw [hzz, pow_symm_pow_cancel H.faceMap (by omega) (H.hypY NF L x)]
          rw [show H.hypP NF L x + 1 - (a + 1) = H.hypP NF L x - a from by omega]
        have hug : u = (H.nodeMap.symm ^ b)
            ((H.faceMap ^ (H.hypP NF L x - a)) (H.hypY NF L x)) := by
          rw [hue, hedecomp, hev, hred]
        obtain ⟨p, hp1⟩ : ∃ p, H.hypP NF L x - a = p + 1 :=
          ⟨H.hypP NF L x - a - 1, by omega⟩
        -- w' := (faceMap^(p+1)) y 同时落在 node u 与 face u 中
        have hw' : (H.nodeMap ^ b) u
            = (H.faceMap ^ (p + 1)) (H.hypY NF L x) := by
          rw [hug, hcancel2 b _, hp1]
        have hwin : (H.faceMap ^ (p + 1)) (H.hypY NF L x) ∈ H.node u := by
          rw [H.mem_node_iff]
          exact ⟨b, hw'.symm⟩
        have huface : H.face u = H.face (H.hypY NF L x) := by
          rw [hud]
          exact (H.face_eq_of_mem (pow_apply_mem_orbitMap _ _ _)).symm
        have hwface : (H.faceMap ^ (p + 1)) (H.hypY NF L x)
            ∈ H.face (H.hypY NF L x) := pow_apply_mem_orbitMap _ _ _
        have hudarts : u ∈ H.darts := by
          rw [hud]; exact H.dart_invariant_power_face hyH d
        have hsimp : (H.faceMap ^ (p + 1)) (H.hypY NF L x) ∈ ({u} : Set α) := by
          have hsi := hres.simple u hudarts
          have hm : (H.faceMap ^ (p + 1)) (H.hypY NF L x) ∈ H.node u ∩ H.face u :=
            ⟨hwin, by rw [huface]; exact hwface⟩
          rw [hsi] at hm
          exact hm
        have hweis : (H.faceMap ^ (p + 1)) (H.hypY NF L x) = u := Set.mem_singleton_iff.mp hsimp
        -- 代回：u = (invNode^b) u 而 b ≥ 1 —— node 等值线单射矛盾
        have huu : (H.nodeMap.symm ^ b) u = u := by
          have hstep : (H.nodeMap.symm ^ b) u
              = (H.nodeMap.symm ^ b) ((H.faceMap ^ (p + 1)) (H.hypY NF L x)) := by
            rw [hweis]
          rw [hstep, ← hp1]
          exact hug.symm
        have hncu : (H.node u).ncard = (H.node ((H.faceMap ^ (p + 1))
          (H.hypY NF L x))).ncard := by rw [hweis]
        have hbnc' : b < (H.node u).ncard := by
          have h1 : b < (H.node ((H.faceMap ^ (p + 1)) (H.hypY NF L x))).ncard := by
            rw [← hp1, ← hred]; exact hbnc
          rw [hweis] at h1
          exact h1
        have hpair := H.isInjContour_nodeContour u (k := (H.node u).ncard - 1)
          (by omega)
        have hpairlist := H.isInjContour_pairwise hpair
        have hbb : b = 0 := hpairlist b 0 (by omega) (by omega)
          (by show (H.nodeMap.symm ^ b) u = (H.nodeMap.symm ^ (0 : ℕ)) u
              rw [huu, pow_zero, Equiv.Perm.one_apply])
        omega
  -- 对称方向
  have F17' : ∀ u, u ∈ (H.loop2Transform hmark hLnot).darts →
      u ∉ (H.loop1Transform hmark hLnot).darts := fun u u2 u1 => F17 u u1 u2
  -- 两新环不在 NF 中（F18）
  have F18a : H.loop1Transform hmark hLnot ∉ NF := by
    intro hNF1
    have hLl : L = H.loop1Transform hmark hLnot :=
      hnf.2.2.1 L hL _ hNF1 (H.hypZ NF L x) hzd (H.on_loop1Transform hmark hLnot).2.1
    have hu2 : L.map (H.hypY NF L x) ∈ (H.loop2Transform hmark hLnot).darts := by
      refine (H.mem_loop2Transform_iff hmark hLnot).mpr (Or.inl ⟨0, by omega, ?_⟩)
      show L.map (H.hypY NF L x) = (L.map ^ 0) (H.nodeMap.symm (H.hypY NF L x))
      rw [pow_zero, Equiv.Perm.one_apply, ← hy.2.1]
    have hu1 : L.map (H.hypY NF L x) ∈ (H.loop1Transform hmark hLnot).darts := by
      rw [← hLl]; exact hmyL
    exact F17 _ hu1 hu2
  have F18b : H.loop2Transform hmark hLnot ∉ NF := by
    intro hNF2
    have hwL : L.map (H.hypY NF L x) ∈ L.darts := hmyL
    have hw2 : L.map (H.hypY NF L x) ∈ (H.loop2Transform hmark hLnot).darts := by
      refine (H.mem_loop2Transform_iff hmark hLnot).mpr (Or.inl ⟨0, by omega, ?_⟩)
      show L.map (H.hypY NF L x) = (L.map ^ 0) (H.nodeMap.symm (H.hypY NF L x))
      rw [pow_zero, Equiv.Perm.one_apply, ← hy.2.1]
    have hLl : L = H.loop2Transform hmark hLnot :=
      hnf.2.2.1 L hL _ hNF2 (L.map (H.hypY NF L x)) hwL hw2
    exact F17 _ (H.on_loop1Transform hmark hLnot).2.1 (by rw [← hLl]; exact hzd)
  -- L 的 dart 被两新环分割（F19）
  refine ⟨F16, F17, F17', F18a, F18b, ?_⟩
  intro u hu
  obtain ⟨nu, hnupc, hnu⟩ := L.exists_pow_apply hzd hu
  rcases Nat.lt_or_ge nu (nz + 1) with hlt | hge
  · refine Or.inl ?_
    have hp := (H.on_loop1Transform hmark hLnot).2.2.2.1 nu (show nu ≤ nz by omega)
    have hmemz : H.hypZ NF L x ∈ (H.loop1Transform hmark hLnot).darts :=
      (H.on_loop1Transform hmark hLnot).2.1
    have hpow := (H.loop1Transform hmark hLnot).pow_map_mem hmemz nu
    rw [hp, ← hnu] at hpow
    exact hpow
  · obtain ⟨q, hq1⟩ : ∃ q, nu = q + (nz + 1) :=
      ⟨nu - nz - 1, by omega⟩
    have hnuge : nz + 1 ≤ nu := hge
    have hq2 : q ≤ id2 := by
      have h1 : nu ≤ L.preCard := hnupc
      have h2 : id2 + (nz + 1) = L.preCard := F16
      have h3 : nu = q + (nz + 1) := hq1
      omega
    refine Or.inr ((H.mem_loop2Transform_iff hmark hLnot).mpr
      (Or.inl ⟨q, hq2, ?_⟩))
    show u = (L.map ^ q) (H.nodeMap.symm (H.hypY NF L x))
    rw [hnu, hq1, hpowL q (nz + 1) (H.hypZ NF L x), ← hmapyz, ← hy.2.1]


/-- `hypermap.hl`:13152 `lemma_normal_family_transform`（AQIUNPP1）：
变换后的族仍是正规族。 -/
theorem normal_family_transform (H : Hypermap α) {NF : Set (Loop α)}
    {hnf : H.IsNormalFamily NF} {L : Loop α} {x : α}
    (hmark : H.IsMarked NF hnf L x) (hLnot : L ∉ H.finalLoops NF) :
    H.IsNormalFamily (H.familyTransform hmark hLnot) := by
  have hsplit : H.IsSplitCondition NF L x := H.split_marked_loop hmark hLnot
  obtain ⟨hres, hnf, hL, -, hx, -⟩ := id hsplit
  have hq := H.hqymrtx hmark hLnot
  have hy := H.on_hypY hsplit
  have had := H.on_adding_darts hmark hLnot
  have hnn : H.NodeNondegenerate := hres.nodeNondegenerate
  have hzz : H.hypZ NF L x = (H.faceMap ^ (H.hypP NF L x + 1)) (H.hypY NF L x) := rfl
  have hzd := hq.1
  have hyd := hy.1
  have hyH : H.hypY NF L x ∈ H.darts := H.mem_darts_of_isNormalFamily hnf hL hyd
  have hzH : H.hypZ NF L x ∈ H.darts := H.mem_darts_of_isNormalFamily hnf hL hzd
  have hmyL : L.map (H.hypY NF L x) ∈ L.darts := L.pow_map_mem hyd 1
  have hnz := L.index_spec hzd hyd
  have huL : H.nodeMap.symm (H.hypY NF L x) ∈ L.darts := by
    have h1 : H.nodeMap.symm (H.hypY NF L x) = (L.map ^ 1) (H.hypY NF L x) := by
      rw [pow_one]; exact hy.2.1.symm
    rw [h1]; exact L.pow_map_mem hyd 1
  have hvL : H.nodeMap (H.hypZ NF L x) ∈ L.darts := by
    rw [← had.2]; exact L.invMap_mem hzd
  have hid2 := L.index_spec huL hvL
  obtain ⟨-, F17, -, -, -, F19⟩ := id (H.disjoint_new_loops hmark hLnot)
  -- 族成员的三分刻画
  have hmemF : ∀ M : Loop α, M ∈ H.familyTransform hmark hLnot ↔
      (M ∈ NF ∧ M ≠ L) ∨ M = H.loop1Transform hmark hLnot
        ∨ M = H.loop2Transform hmark hLnot := by
    intro M
    unfold familyTransform
    rw [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    tauto
  -- 环内成员的闭包引理：t ∈ 某 NF 环、w ∈ node t ⟹ w 落在新族某环中
  have hclos : ∀ (M : Loop α), M ∈ NF → ∀ t, t ∈ M.darts → ∀ w, w ∈ H.node t →
      ∃ M', M' ∈ H.familyTransform hmark hLnot ∧ w ∈ M'.darts := by
    intro M hM t ht w hwt
    obtain ⟨M'', hM''NF, hwM''⟩ := hnf.2.2.2 M hM t w ht hwt
    by_cases hML : M'' = L
    · rw [hML] at hwM''
      rcases F19 w hwM'' with hw1 | hw2
      · exact ⟨H.loop1Transform hmark hLnot, (hmemF _).mpr (Or.inr (Or.inl rfl)), hw1⟩
      · exact ⟨H.loop2Transform hmark hLnot, (hmemF _).mpr (Or.inr (Or.inr rfl)), hw2⟩
    · exact ⟨M'', (hmemF _).mpr (Or.inl ⟨hM''NF, hML⟩), hwM''⟩
  -- 闭合一步等值线
  have hclose1 : H.oneStepContour (H.path1Transform NF L x (H.card1Transform NF L x))
      (H.path1Transform NF L x 0) := Or.inl (H.path1Transform_loop hmark hLnot).2.symm
  have hclose2 : H.oneStepContour (H.path2Transform NF L x (H.card2Transform NF L x))
      (H.path2Transform NF L x 0) := Or.inl (H.path2Transform_loop hmark hLnot).2.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M hM
    rcases (hmemF M).mp hM with ⟨hMNF, hMne⟩ | rfl | rfl
    · exact hnf.1 M hMNF
    · exact ⟨Loop.isLoopOf_ofPath (H.path1Transform_loop hmark hLnot).1 hclose1,
      H.hypZ NF L x, hzH, (H.on_loop1Transform hmark hLnot).2.1⟩
    · exact ⟨Loop.isLoopOf_ofPath (H.path2Transform_loop hmark hLnot).1 hclose2,
      H.nodeMap.symm (H.hypY NF L x),
      (by rw [← hy.2.1]; exact H.mem_darts_of_isNormalFamily hnf hL hmyL),
      (H.on_loop2Transform hmark hLnot).2.1⟩
  · intro M hM
    rcases (hmemF M).mp hM with ⟨hMNF, hMne⟩ | rfl | rfl
    · exact hnf.2.1 M hMNF
    · refine ⟨H.hypY NF L x, (H.mem_loop1Transform_iff hmark hLnot).mpr
          (Or.inl ⟨L.index (H.hypZ NF L x) (H.hypY NF L x), le_rfl, hnz.2⟩),
        H.hypZ NF L x, (H.on_loop1Transform hmark hLnot).2.1, (H.on_hypZ hsplit).1⟩
    · refine ⟨H.nodeMap.symm (H.hypY NF L x), ?_, H.nodeMap (H.hypZ NF L x), ?_, ?_⟩
      · exact (H.on_loop2Transform hmark hLnot).2.1
      · exact (H.mem_loop2Transform_iff hmark hLnot).mpr (Or.inl ⟨L.index
          (H.nodeMap.symm (H.hypY NF L x)) (H.nodeMap (H.hypZ NF L x)), le_rfl, hid2.2⟩)
      · have h1 : H.node (H.nodeMap.symm (H.hypY NF L x)) = H.node (H.hypY NF L x) :=
          (H.node_eq_of_mem (H.nodeMap_symm_mem_node (mem_orbitMap_self _ _))).symm
        have h2 : H.node (H.nodeMap (H.hypZ NF L x)) = H.node (H.hypZ NF L x) :=
          (H.node_eq_of_mem (show H.nodeMap (H.hypZ NF L x) ∈ H.node (H.hypZ NF L x)
          from pow_apply_mem_orbitMap H.nodeMap 1 (H.hypZ NF L x))).symm
        rw [h1, h2]
        exact (H.on_hypZ hsplit).1

  · intro M hM M' hM' t htM htM'
    rcases (hmemF M).mp hM with ⟨hMNF, hMne⟩ | rfl | rfl <;>
      rcases (hmemF M').mp hM' with ⟨hM'NF, hM'ne⟩ | rfl | rfl
    · exact hnf.2.2.1 M hMNF M' hM'NF t htM htM'
    · -- M ∈ NF\{L}、M' = loop1
      rcases (H.mem_loop1Transform_iff hmark hLnot).mp htM' with ⟨i, -, hti⟩ |
          ⟨j, hj1, hjm, htj⟩
      · exact absurd (hnf.2.2.1 M hMNF L hL t htM
          (by rw [hti]; exact L.pow_map_mem hzd i)) hMne
      · exact absurd (show (H.faceMap ^ j) (H.hypY NF L x) ∈ dartsOfFamily NF by
          rw [← htj]; exact mem_dartsOfFamily hMNF htM)
          ((H.hypP_spec hsplit).1 j hj1 hjm)
    · -- M ∈ NF\{L}、M' = loop2
      rcases (H.mem_loop2Transform_iff hmark hLnot).mp htM' with ⟨k, -, htk⟩ |
          ⟨e, he1, heK, hte⟩
      · exact absurd (hnf.2.2.1 M hMNF L hL t htM
          (by rw [htk, ← hy.2.1]; exact L.pow_map_mem hmyL k)) hMne
      · obtain ⟨a, b, ham, hb1, hbnc, hedecomp⟩ :=
          H.exists_complementIndex_decomp hnn hzH he1 heK
        have hev : complementPt H (H.hypZ NF L x)
            (H.complementIndex (H.hypZ NF L x) a + b)
            = (H.nodeMap.symm ^ b) ((H.faceMap.symm ^ (a + 1)) (H.hypZ NF L x)) :=
          H.complementPt_add_eval hnn hzH a b hb1 hbnc
        have hred : (H.faceMap.symm ^ (a + 1)) (H.hypZ NF L x)
            = (H.faceMap ^ (H.hypP NF L x - a)) (H.hypY NF L x) := by
          rw [hzz, pow_symm_pow_cancel H.faceMap (by omega) (H.hypY NF L x)]
          rw [show H.hypP NF L x + 1 - (a + 1) = H.hypP NF L x - a from by omega]
        have htg : t = (H.nodeMap.symm ^ b)
            ((H.faceMap ^ (H.hypP NF L x - a)) (H.hypY NF L x)) := by
          rw [hte, hedecomp, hev, hred]
        have hfam : t ∈ dartsOfFamily NF := mem_dartsOfFamily hMNF htM
        have hnodesub := H.node_subset_dartsOfFamily hnf hfam
        have hng : (H.nodeMap.symm ^ b) ((H.faceMap ^ (H.hypP NF L x - a))
            (H.hypY NF L x)) ∈ H.node ((H.faceMap ^ (H.hypP NF L x - a))
            (H.hypY NF L x)) := H.nodeMap_symm_pow_mem_node_self _ b
        have hnodet : H.node t = H.node ((H.faceMap ^ (H.hypP NF L x - a))
          (H.hypY NF L x)) := by rw [htg]; exact (H.node_eq_of_mem hng).symm
        have hgself : (H.faceMap ^ (H.hypP NF L x - a)) (H.hypY NF L x)
            ∈ H.node ((H.faceMap ^ (H.hypP NF L x - a)) (H.hypY NF L x)) :=
          mem_orbitMap_self _ _
        rw [← hnodet] at hgself
        exact absurd (hnodesub hgself)
          ((H.hypP_spec hsplit).1 (H.hypP NF L x - a) (by omega) (by omega))
    · -- M = loop1、M' ∈ NF\{L}
      rcases (H.mem_loop1Transform_iff hmark hLnot).mp htM with ⟨i, -, hti⟩ |
          ⟨j, hj1, hjm, htj⟩
      · exact absurd (hnf.2.2.1 L hL M' hM'NF t
          (by rw [hti]; exact L.pow_map_mem hzd i) htM') (Ne.symm hM'ne)
      · exact absurd (show (H.faceMap ^ j) (H.hypY NF L x) ∈ dartsOfFamily NF by
          rw [← htj]; exact mem_dartsOfFamily hM'NF htM')
          ((H.hypP_spec hsplit).1 j hj1 hjm)
    · rfl
    · exact (F17 t htM htM').elim
    · -- M = loop2、M' ∈ NF\{L}
      rcases (H.mem_loop2Transform_iff hmark hLnot).mp htM with ⟨k, -, htk⟩ |
          ⟨e, he1, heK, hte⟩
      · exact absurd (hnf.2.2.1 L hL M' hM'NF t
          (by rw [htk, ← hy.2.1]; exact L.pow_map_mem hmyL k) htM') (Ne.symm hM'ne)
      · obtain ⟨a, b, ham, hb1, hbnc, hedecomp⟩ :=
          H.exists_complementIndex_decomp hnn hzH he1 heK
        have hev : complementPt H (H.hypZ NF L x)
            (H.complementIndex (H.hypZ NF L x) a + b)
            = (H.nodeMap.symm ^ b) ((H.faceMap.symm ^ (a + 1)) (H.hypZ NF L x)) :=
          H.complementPt_add_eval hnn hzH a b hb1 hbnc
        have hred : (H.faceMap.symm ^ (a + 1)) (H.hypZ NF L x)
            = (H.faceMap ^ (H.hypP NF L x - a)) (H.hypY NF L x) := by
          rw [hzz, pow_symm_pow_cancel H.faceMap (by omega) (H.hypY NF L x)]
          rw [show H.hypP NF L x + 1 - (a + 1) = H.hypP NF L x - a from by omega]
        have htg : t = (H.nodeMap.symm ^ b)
            ((H.faceMap ^ (H.hypP NF L x - a)) (H.hypY NF L x)) := by
          rw [hte, hedecomp, hev, hred]
        have hfam : t ∈ dartsOfFamily NF := mem_dartsOfFamily hM'NF htM'
        have hnodesub := H.node_subset_dartsOfFamily hnf hfam
        have hng : (H.nodeMap.symm ^ b) ((H.faceMap ^ (H.hypP NF L x - a))
            (H.hypY NF L x)) ∈ H.node ((H.faceMap ^ (H.hypP NF L x - a))
            (H.hypY NF L x)) := H.nodeMap_symm_pow_mem_node_self _ b
        have hnodet : H.node t = H.node ((H.faceMap ^ (H.hypP NF L x - a))
          (H.hypY NF L x)) := by rw [htg]; exact (H.node_eq_of_mem hng).symm
        have hgself : (H.faceMap ^ (H.hypP NF L x - a)) (H.hypY NF L x)
            ∈ H.node ((H.faceMap ^ (H.hypP NF L x - a)) (H.hypY NF L x)) :=
          mem_orbitMap_self _ _
        rw [← hnodet] at hgself
        exact absurd (hnodesub hgself)
          ((H.hypP_spec hsplit).1 (H.hypP NF L x - a) (by omega) (by omega))
    · exact (F17 t htM' htM).elim
    · rfl
  · intro M hM t w ht hwt
    rcases (hmemF M).mp hM with ⟨hMNF, hMne⟩ | rfl | rfl
    · exact hclos M hMNF t ht w hwt
    · -- M = loop1
      rcases (H.mem_loop1Transform_iff hmark hLnot).mp ht with ⟨i, -, hti⟩ |
          ⟨j, hj1, hjm, htj⟩
      · exact hclos L hL t (by rw [hti]; exact L.pow_map_mem hzd i) w hwt
      · obtain ⟨b, hbnc, hwb⟩ := H.exists_pow_nodeMap_symm_apply_of_mem_node hwt
        rcases Nat.eq_zero_or_pos b with rfl | hb1
        · have hw : w = (H.faceMap ^ j) (H.hypY NF L x) := by
            have hz0 : (H.nodeMap.symm ^ (0 : ℕ)) t = t := by
              rw [pow_zero, Equiv.Perm.one_apply]
            rw [hwb, hz0, htj]
          exact ⟨H.loop1Transform hmark hLnot,
            (hmemF _).mpr (Or.inr (Or.inl rfl)),
            H.mem_loop1Transform_of_pow_face hmark hLnot hj1 hjm hw⟩
        · have hw : w = (H.nodeMap.symm ^ b) ((H.faceMap ^ j) (H.hypY NF L x)) := by
            rw [hwb, htj]
          have hbnc' : b < (H.node ((H.faceMap ^ j) (H.hypY NF L x))).ncard := by
            rw [← htj]; exact hbnc
          exact ⟨H.loop2Transform hmark hLnot,
            (hmemF _).mpr (Or.inr (Or.inr rfl)),
            H.mem_loop2Transform_of_pow_invNode hmark hLnot hj1 hjm hb1 hbnc' hw⟩
    · -- M = loop2
      rcases (H.mem_loop2Transform_iff hmark hLnot).mp ht with ⟨k, -, htk⟩ |
          ⟨e, he1, heK, hte⟩
      · exact hclos L hL t (by rw [htk, ← hy.2.1]; exact L.pow_map_mem hmyL k) w hwt
      · obtain ⟨a, b, ham, hb1, hbnc, hedecomp⟩ :=
          H.exists_complementIndex_decomp hnn hzH he1 heK
        have hev : complementPt H (H.hypZ NF L x)
            (H.complementIndex (H.hypZ NF L x) a + b)
            = (H.nodeMap.symm ^ b) ((H.faceMap.symm ^ (a + 1)) (H.hypZ NF L x)) :=
          H.complementPt_add_eval hnn hzH a b hb1 hbnc
        have hred : (H.faceMap.symm ^ (a + 1)) (H.hypZ NF L x)
            = (H.faceMap ^ (H.hypP NF L x - a)) (H.hypY NF L x) := by
          rw [hzz, pow_symm_pow_cancel H.faceMap (by omega) (H.hypY NF L x)]
          rw [show H.hypP NF L x + 1 - (a + 1) = H.hypP NF L x - a from by omega]
        have htg : t = (H.nodeMap.symm ^ b)
            ((H.faceMap ^ (H.hypP NF L x - a)) (H.hypY NF L x)) := by
          rw [hte, hedecomp, hev, hred]
        have hng : (H.nodeMap.symm ^ b) ((H.faceMap ^ (H.hypP NF L x - a))
            (H.hypY NF L x)) ∈ H.node ((H.faceMap ^ (H.hypP NF L x - a))
            (H.hypY NF L x)) := H.nodeMap_symm_pow_mem_node_self _ b
        have hnodet : H.node t = H.node ((H.faceMap ^ (H.hypP NF L x - a))
          (H.hypY NF L x)) := by rw [htg]; exact (H.node_eq_of_mem hng).symm
        rw [hnodet] at hwt
        obtain ⟨c, hcnc, hwc⟩ := H.exists_pow_nodeMap_symm_apply_of_mem_node hwt
        rcases Nat.eq_zero_or_pos c with rfl | hc1
        · have hw : w = (H.faceMap ^ (H.hypP NF L x - a)) (H.hypY NF L x) := by
            have hz0 : (H.nodeMap.symm ^ (0 : ℕ))
                ((H.faceMap ^ (H.hypP NF L x - a)) (H.hypY NF L x))
                = (H.faceMap ^ (H.hypP NF L x - a)) (H.hypY NF L x) := by
              rw [pow_zero, Equiv.Perm.one_apply]
            rw [hwc, hz0]
          exact ⟨H.loop1Transform hmark hLnot,
            (hmemF _).mpr (Or.inr (Or.inl rfl)),
            H.mem_loop1Transform_of_pow_face hmark hLnot (by omega) (by omega) hw⟩
        · exact ⟨H.loop2Transform hmark hLnot,
            (hmemF _).mpr (Or.inr (Or.inr rfl)),
            H.mem_loop2Transform_of_pow_invNode hmark hLnot (by omega) (by omega)
              hc1 hcnc hwc⟩

/-- face 轨道在 `faceMap.symm` 下封闭：`faceMap.symm z` 的 `faceMap.symm`-轨道
即 `z` 的轨道（`orbitMap_eq_of_mem`），再经 `PermutesOn.orbitMap_symm` 换回
`faceMap`-轨道（即 `H.face z = H.face x`，`face_eq_of_mem`）。
HOL Light 侧该对称性由 `has_orders`/迭代逆元承担（如 local_lemmas 的
EE-二邻居链）；在 `Equiv.Perm` 编码下无需任何额外条件。
（EE-二邻居链专波 LA5→Hypermap 泛型件，2026-10-08。） -/
theorem face_symm_mem {α : Type*} [DecidableEq α] {x z : α}
    (H : Hypermap α) (hz : z ∈ H.face x) : H.faceMap.symm z ∈ H.face x := by
  have h1 : H.faceMap.symm z ∈ orbitMap H.faceMap.symm (H.faceMap.symm z) :=
    mem_orbitMap_self _ _
  have h2 := orbitMap_eq_of_mem H.faceMap_permutes.symm
    (pow_apply_mem_orbitMap H.faceMap.symm 1 z)
  rw [pow_one] at h2
  rw [h2, PermutesOn.orbitMap_symm H.faceMap_permutes z] at h1
  rw [H.face_eq_of_mem hz]
  exact h1

end Hypermap

end Kepler.Text
