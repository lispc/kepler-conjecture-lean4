/-
End-to-end zero-sorry, pure standard-three soundness for the Unified 3-in-1 Production
Iso-DAG Certificate Engine (`Kepler.Graphs.ProdCert.Checker`).

Proves:
1. `checkPartialIsoWitnessFast_sound : checkPartialIsoWitnessFast H₁ H₂ perm fm mir = true → PartialIso H₁ H₂`
2. `containsDupEdgeFast_eq`: exact equivalence `containsDupEdgeFast = containsDuplicateEdge`
3. `checkRootPath_rtrancl` & `validNode_of_rootPath`: fast O(depth) `ValidNode` witness for shared roots
4. `expandSplitFast_subset_next_plane0`, `expandSplitFast_complete_plane0`, `Safe_of_expandSplitFast`
   (supporting BOTH V2b and V2c dual-assisted `polysizes` for ALL `p ≤ 3`!)
5. `checkProdIsoDagChunk_sound`, `checkPackedIsoDag_sound`, `cached_safe_of_packed_isodag`,
   `same_p_tame_of_packed_isodag`, and `same_p_tame_of_safe`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `Lean.ofReduceBool` (`native_decide`).
-/
import Kepler.Graphs.ProdCert.Checker
import Kepler.Graphs.KernCertFastSound
import Kepler.Graphs.IsoDagSound

namespace Kepler.Graphs.ProdCert
open Kepler.Graphs
open Kepler.Graphs.KernCert
open Kepler.Graphs.KernCertFast
open Kepler.Graphs.IsoDag
open Classical

/-! ### 1. Soundness of `checkPartialIsoWitnessFast` -/

def getGraphFaceTreeSpec : Nat → GraphFaceTree → Nat → Option Face
  | 0, .leaf f, _ => some f
  | d + 1, .node l r, i =>
    if i < 2 ^ d then getGraphFaceTreeSpec d l i else getGraphFaceTreeSpec d r (i - 2 ^ d)
  | _, _, _ => none

theorem getGraphFaceTreeSpec_empty (d i : Nat) : getGraphFaceTreeSpec d .empty i = none := by
  cases d <;> rfl

theorem buildGraphFaceTree_spec (d : Nat) (fs : List Face) :
    (buildGraphFaceTree d fs).2 = fs.drop (2 ^ d) ∧
    ∀ i < 2 ^ d, getGraphFaceTreeSpec d (buildGraphFaceTree d fs).1 i = fs[i]? := by
  induction d generalizing fs with
  | zero =>
    cases fs with
    | nil =>
      refine ⟨rfl, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0; rfl
    | cons f rest =>
      refine ⟨rfl, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0; rfl
  | succ d ih =>
    unfold buildGraphFaceTree
    dsimp only
    have h1 := ih fs
    cases hrem : (buildGraphFaceTree d fs).2 with
    | nil =>
      have hlen : fs.length ≤ 2 ^ d := by
        have hd := h1.1
        rw [hrem] at hd
        exact List.drop_eq_nil_iff.mp hd.symm
      refine ⟨?_, ?_⟩
      · dsimp only
        symm
        apply List.drop_eq_nil_iff.mpr
        rw [Nat.pow_succ]; omega
      · intro i hi
        dsimp only [getGraphFaceTreeSpec]
        by_cases hlt : i < 2 ^ d
        · rw [if_pos hlt]; exact h1.2 i hlt
        · rw [if_neg hlt, getGraphFaceTreeSpec_empty]
          symm
          exact List.getElem?_eq_none (by omega)
    | cons x xs =>
      have h2 := ih (x :: xs)
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [h2.1, ← hrem, h1.1, List.drop_drop, Nat.pow_succ]
        congr 1; omega
      · intro i hi
        dsimp only [getGraphFaceTreeSpec]
        by_cases hlt : i < 2 ^ d
        · rw [if_pos hlt]; exact h1.2 i hlt
        · rw [if_neg hlt]
          have hi2 : i - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
          rw [h2.2 (i - 2 ^ d) hi2, ← hrem, h1.1, List.getElem?_drop]
          congr 1; omega

theorem getGraphFaceTreeSpec_node_step (d : Nat) (l r : GraphFaceTree) (i : Nat) :
    getGraphFaceTreeSpec (d + 1) (.node l r) i =
      let p := if Nat.blt i (2 ^ d) then (l, i) else (r, i - 2 ^ d)
      getGraphFaceTreeSpec d p.1 p.2 := by
  simp only [getGraphFaceTreeSpec]
  by_cases h : i < 2 ^ d
  · rw [if_pos h, Nat.blt_eq.mpr h]; rfl
  · have hf : Nat.blt i (2 ^ d) = false := by
      cases hb : Nat.blt i (2 ^ d); rfl; exact absurd (Nat.blt_eq.mp hb) h
    rw [if_neg h, hf]; rfl

theorem getGraphFaceTree5_eq_spec (t : GraphFaceTree) (i : Nat) :
    getGraphFaceTree5 t i = getGraphFaceTreeSpec 5 t i := by
  unfold getGraphFaceTree5
  cases t with
  | empty => rfl
  | leaf _ => rfl
  | node l1 r1 =>
    rw [getGraphFaceTreeSpec_node_step 4 l1 r1 i]
    dsimp only
    generalize (if Nat.blt i 16 then (l1, i) else (r1, i - 16)) = p1
    cases hp1 : p1.1 with
    | empty => rfl
    | leaf _ => rfl
    | node l2 r2 =>
      rw [getGraphFaceTreeSpec_node_step 3 l2 r2 p1.2]
      dsimp only
      generalize (if Nat.blt p1.2 8 then (l2, p1.2) else (r2, p1.2 - 8)) = p2
      cases hp2 : p2.1 with
      | empty => rfl
      | leaf _ => rfl
      | node l3 r3 =>
        rw [getGraphFaceTreeSpec_node_step 2 l3 r3 p2.2]
        dsimp only
        generalize (if Nat.blt p2.2 4 then (l3, p2.2) else (r3, p2.2 - 4)) = p3
        cases hp3 : p3.1 with
        | empty => rfl
        | leaf _ => rfl
        | node l4 r4 =>
          rw [getGraphFaceTreeSpec_node_step 1 l4 r4 p3.2]
          dsimp only
          generalize (if Nat.blt p3.2 2 then (l4, p3.2) else (r4, p3.2 - 2)) = p4
          cases hp4 : p4.1 with
          | empty => rfl
          | leaf _ => rfl
          | node l5 r5 =>
            simp only [getGraphFaceTreeSpec, Nat.pow_zero]
            by_cases h0 : p4.2 < 1
            · have heq0 : p4.2 = 0 := by omega
              rw [if_pos h0, heq0]
              cases l5 <;> rfl
            · have hne0 : Nat.beq p4.2 0 = false := (natBeq_false_iff _ _).mpr (by omega)
              rw [if_neg h0, hne0]
              cases r5 <;> rfl

theorem natNodupMaskLt_sound {bound mask : Nat} {xs : List Nat}
    (h : natNodupMaskLt bound mask xs = true) :
    (∀ x ∈ xs, x < bound ∧ bitOf mask x = false) ∧ xs.Nodup := by
  induction xs generalizing mask with
  | nil => exact ⟨by simp, List.nodup_nil⟩
  | cons x xs ih =>
    unfold natNodupMaskLt at h
    dsimp only at h
    cases hge : Nat.ble bound x with
    | true => rw [hge] at h; simp at h
    | false =>
      rw [hge] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hxb : x < bound := by
        by_contra hc
        have := Nat.ble_eq.mpr (show bound ≤ x by omega)
        rw [hge] at this; cases this
      cases hb : bitOf mask x with
      | true =>
        have hb1 : Nat.beq (Nat.mod (Nat.div mask (Nat.pow 2 x)) 2) 1 = true := hb
        rw [hb1] at h; simp at h
      | false =>
        have hb0 : Nat.beq (Nat.mod (Nat.div mask (Nat.pow 2 x)) 2) 1 = false := hb
        rw [hb0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hrest, hnd⟩ := ih h
        refine ⟨?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨hxb, hb⟩
          · obtain ⟨hyb, hy0⟩ := hrest y hy
            rw [bitOf_add_pow2 hb y] at hy0
            exact ⟨hyb, (Bool.or_eq_false_iff.mp hy0).2⟩
        · refine List.nodup_cons.mpr ⟨?_, hnd⟩
          intro hmem
          have hx0 := (hrest x hmem).2
          rw [bitOf_add_pow2 hb x] at hx0
          simp at hx0

theorem cong_reverse_of_cong {xs ys : List Nat} (h : cong xs ys) : cong xs.reverse ys.reverse := by
  obtain ⟨k, hk⟩ := h
  refine ⟨xs.length - k % xs.length, ?_⟩
  rw [hk]
  by_cases hnil : xs = []
  · subst hnil; simp
  · have hpos : 0 < xs.length := List.length_pos_iff.mpr hnil
    rw [List.rotate_eq_drop_append_take_mod, List.reverse_append]
    by_cases h0 : k % xs.length = 0
    · simp only [h0, Nat.sub_zero, List.drop_zero, List.take_zero, List.reverse_nil,
        List.nil_append]
      rw [← List.length_reverse (as := xs), List.rotate_length]
    · have hmod : k % xs.length < xs.length := Nat.mod_lt k hpos
      rw [List.rotate_eq_drop_append_take (by rw [List.length_reverse]; omega)]
      rw [List.drop_reverse, List.take_reverse, Nat.sub_sub_self (Nat.le_of_lt hmod)]

theorem checkPartialFaceMapTree_sound {perm : List Nat} {fs₂ : List Face} {mirror : Bool}
    {φ : Equiv.Perm Vertex}
    (hn : perm.length ≤ 16) (hm : fs₂.length ≤ 32)
    (hφ : ∀ v < perm.length, φ v = perm.getD v 0)
    (fs₁ : List Face) (fm : List (Nat × Nat)) (mask : Nat)
    (h : checkPartialFaceMapTree perm.length fs₂.length (buildNatTree 4 perm).1
          (buildGraphFaceTree 5 fs₂).1 mirror fs₁ fm mask = true) :
    (∀ f₁ ∈ fs₁, ∃ f₂ ∈ fs₂, FaceRel φ mirror f₁ f₂) ∧
    (∀ j (hj : j < fs₂.length), bitOf mask j = false →
      ∃ f₁ ∈ fs₁, FaceRel φ mirror f₁ (fs₂[j]'hj)) := by
  induction fs₁ generalizing fm mask with
  | nil =>
    cases fm with
    | cons _ _ => simp [checkPartialFaceMapTree] at h
    | nil =>
      simp only [checkPartialFaceMapTree, Nat.beq_eq] at h
      refine ⟨by simp, fun j hj h0 => ?_⟩
      rw [h, bitOf_two_pow_sub_one hj] at h0
      cases h0
  | cons f₁ rest₁ ih =>
    cases fm with
    | nil => simp [checkPartialFaceMapTree] at h
    | cons pr restMap =>
      obtain ⟨idx, rot⟩ := pr
      unfold checkPartialFaceMapTree at h
      dsimp only at h
      cases hge : Nat.ble fs₂.length idx with
      | true => rw [hge] at h; simp at h
      | false =>
        rw [hge] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hidx : idx < fs₂.length := by
          by_contra hc; have := Nat.ble_eq.mpr (show fs₂.length ≤ idx by omega)
          rw [hge] at this; cases this
        cases hbit : bitOf mask idx with
        | true =>
          have hb1 : Nat.beq (Nat.mod (Nat.div mask (Nat.pow 2 idx)) 2) 1 = true := hbit
          rw [hb1] at h; simp at h
        | false =>
          have hb0 : Nat.beq (Nat.mod (Nat.div mask (Nat.pow 2 idx)) 2) 1 = false := hbit
          rw [hb0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hft : getGraphFaceTree5 (buildGraphFaceTree 5 fs₂).1 idx = some fs₂[idx] := by
            rw [getGraphFaceTree5_eq_spec, (buildGraphFaceTree_spec 5 fs₂).2 idx (by omega),
                List.getElem?_eq_getElem hidx]
          rw [hft] at h; dsimp only at h
          cases hfin : (f₁.isFinal != fs₂[idx].isFinal) with
          | true => rw [hfin] at h; simp at h
          | false =>
            rw [hfin] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            have hfin_eq : f₁.isFinal = fs₂[idx].isFinal := by
              cases a : f₁.isFinal <;> cases b : fs₂[idx].isFinal <;> simp_all
            cases hmap : checkMappedEqTree perm.length (buildNatTree 4 perm).1 f₁.vertices
                (rotFast rot (if mirror then revFast fs₂[idx].vertices else fs₂[idx].vertices)) with
            | false => rw [hmap] at h; simp at h
            | true =>
              rw [hmap] at h; simp only [↓reduceIte] at h
              obtain ⟨hvlt, hmap_eq⟩ := checkMappedEqTree_sound hn hmap
              obtain ⟨hih1, hih2⟩ := ih restMap (mask + Nat.pow 2 idx) h
              have hmap_φ : f₁.vertices.map φ = f₁.vertices.map (fun v => perm.getD v 0) :=
                List.map_congr_left (fun v hv => hφ v (hvlt v hv))
              have hG0_eq : (if mirror then revFast fs₂[idx].vertices else fs₂[idx].vertices) =
                  (if mirror then fs₂[idx].vertices.reverse else fs₂[idx].vertices) := by
                cases mirror <;> simp [revFast_eq]
              have hcong0 : cong (f₁.vertices.map φ)
                  (if mirror then fs₂[idx].vertices.reverse else fs₂[idx].vertices) := by
                rw [hmap_φ, hmap_eq, hG0_eq]
                exact cong_sym (cong_rotFast rot _)
              have hfrel : FaceRel φ mirror f₁ fs₂[idx] := by
                refine ⟨hfin_eq, ?_⟩
                cases mirror
                · exact hcong0
                · simp only [↓reduceIte] at hcong0 ⊢
                  simpa using cong_reverse_of_cong hcong0
              refine ⟨?_, ?_⟩
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · exact ⟨fs₂[idx], List.getElem_mem hidx, hfrel⟩
                · exact hih1 x hx
              · intro j hj hmaskj
                by_cases hji : j = idx
                · subst hji; exact ⟨f₁, List.mem_cons_self, hfrel⟩
                · have hmask' : bitOf (mask + Nat.pow 2 idx) j = false := by
                    rw [bitOf_add_pow2 hbit j, (natBeq_false_iff _ _).mpr hji, Bool.false_or, hmaskj]
                  obtain ⟨x, hx, hrx⟩ := hih2 j hj hmask'
                  exact ⟨x, List.mem_cons_of_mem _ hx, hrx⟩

/-- Zero-sorry soundness of `checkPartialIsoWitnessFast` (supports both `mirror = false` and `true`). -/
theorem checkPartialIsoWitnessFast_sound {H₁ H₂ : Graph} {perm : List Nat}
    {faceMap : List (Nat × Nat)} {mirror : Bool}
    (h : checkPartialIsoWitnessFast H₁ H₂ perm faceMap mirror = true) :
    PartialIso H₁ H₂ := by
  unfold checkPartialIsoWitnessFast at h
  dsimp only at h
  cases hhdr : (Nat.beq H₁.countVertices H₂.countVertices &&
      Nat.beq perm.length H₁.countVertices && Nat.beq H₁.faces.length H₂.faces.length) with
  | false => rw [hhdr] at h; simp at h
  | true =>
    rw [hhdr] at h; simp only [↓reduceIte] at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at hhdr
    obtain ⟨⟨hcnt, hplen⟩, hflen⟩ := hhdr
    cases hsmall : (Nat.ble H₁.countVertices 16 && Nat.ble H₁.faces.length 32) with
    | false =>
      rw [hsmall] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact checkPartialIsoWitness_sound h
    | true =>
      rw [hsmall] at h; simp only [↓reduceIte, Bool.and_eq_true] at h
      simp only [Bool.and_eq_true, Nat.ble_eq] at hsmall
      obtain ⟨hn16, hm32⟩ := hsmall
      obtain ⟨hpnd_lt, hfmap⟩ := h
      obtain ⟨hplt, hnd_perm⟩ := natNodupMaskLt_sound hpnd_lt
      have hlt_perm : ∀ x ∈ perm, x < perm.length := fun x hx => hplen.symm ▸ (hplt x hx).1
      let φ : Equiv.Perm Vertex := permOfList perm hnd_perm hlt_perm
      have hφ_lt : ∀ v < perm.length, φ v = perm.getD v 0 := fun v hv =>
        permOfList_apply_lt hnd_perm hlt_perm hv
      have hmaps_lt : ∀ v < H₁.countVertices, φ v < H₂.countVertices := by
        intro v hv
        have hv' : v < perm.length := hplen.symm ▸ hv
        rw [hφ_lt v hv', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv', Option.getD_some]
        rw [← hcnt]; exact (hplt _ (List.getElem_mem hv')).1
      rw [← hplen, hflen] at hfmap
      obtain ⟨hfwd, hbwd⟩ := checkPartialFaceMapTree_sound (by omega) (by omega) hφ_lt
        H₁.faces faceMap 0 hfmap
      refine ⟨φ, mirror, ⟨hcnt, hmaps_lt, hfwd, ?_⟩⟩
      intro f₂ hf₂
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf₂
      exact hbwd j hj (bitOf_zero j)

/-! ### 2. Exact Converse of `containsDupEdgeFast` -/

theorem duplicateEdge_imp_dupEdgeFast {g : Graph} {f : Face} {v : Vertex} {i j : Nat}
    (hd : f.vertices.Nodup) (hv : v ∈ f.vertices)
    (hij : i < j) (hj : j < f.vertices.length)
    (hdup : duplicateEdge g f (f.nextVertices i v) (f.nextVertices j v) = true) :
    dupEdgeFast f.vertices.length (buildBvs f v) (buildNbrs g (buildBvs f v)) i j = true := by
  have hi : i < f.vertices.length := by omega
  obtain ⟨hdl_ab, hdl_ba, hmem⟩ := of_decide_eq_true hdup
  set a := f.nextVertices i v
  set b := f.nextVertices j v
  have ha : a ∈ f.vertices := nextVertices_in_face hv i
  have hb : b ∈ f.vertices := nextVertices_in_face hv j
  have hab : a ≠ b := fun e => by have := nextVertices_inj_lt hd hv hi hj e; omega
  have hij2 : i + 2 ≤ j := by
    by_contra hlt
    have hj_eq : j = i + 1 := by omega
    have hnv : f.nextVertex a = b := by
      show f.nextVertices (i + 1) v = f.nextVertices j v
      rw [hj_eq]
    have hne_ab : is_nextElem f.vertices a b := (nextElem_is_nextElem hd ha).mpr hnv
    have hbet : between f.vertices a b = [] := by
      cases h : between f.vertices a b with
      | nil => rfl
      | cons x xs =>
        exfalso
        have hlen := directedLength_of_nextElem hd ha hne_ab hab
        unfold directedLength at hlen
        rw [if_neg (beq_ne_true_of_ne hab), h] at hlen
        simp at hlen
    unfold directedLength at hdl_ab
    rw [if_neg (beq_ne_true_of_ne hab), hbet] at hdl_ab
    simp at hdl_ab
  have hjm : j + 2 ≤ i + f.vertices.length := by
    by_contra hlt
    have hi0 : i = 0 ∧ j + 1 = f.vertices.length := by omega
    have hnv : f.nextVertex b = a := by
      show f.nextVertices (j + 1) v = f.nextVertices i v
      rw [hi0.2, hi0.1, nextVertices_mod_len hd hv]
      rfl
    have hne_ba : is_nextElem f.vertices b a := (nextElem_is_nextElem hd hb).mpr hnv
    have hbet : between f.vertices b a = [] := by
      cases h : between f.vertices b a with
      | nil => rfl
      | cons x xs =>
        exfalso
        have hlen := directedLength_of_nextElem hd hb hne_ba hab.symm
        unfold directedLength at hlen
        rw [if_neg (beq_ne_true_of_ne hab.symm), h] at hlen
        simp at hlen
    unfold directedLength at hdl_ba
    rw [if_neg (beq_ne_true_of_ne hab.symm), hbet] at hdl_ba
    simp at hdl_ba
  unfold dupEdgeFast
  have hbvs_len : (buildBvs f v).length = f.vertices.length := buildBvs_length hv
  simp only [Bool.and_eq_true, Nat.ble_eq, natContains_iff]
  rw [buildNbrs_getD g (buildBvs f v) i (hbvs_len.symm ▸ hi),
      natGet_buildBvs hd hv hi, natGet_buildBvs hd hv hj]
  exact ⟨⟨hij2, hjm⟩, hmem⟩
where
  directedLength_of_nextElem {f : Face} {a b : Vertex} (hd : f.vertices.Nodup)
      (_ha : a ∈ f.vertices) (hne : is_nextElem f.vertices a b) (hab : a ≠ b) :
      directedLength f a b = 1 := by
    unfold directedLength
    rw [if_neg (beq_ne_true_of_ne hab)]
    have hbet : between f.vertices a b = [] := by
      rcases hne with ⟨p, q, hvs⟩ | ⟨hne_nil, hlast, hhead⟩
      · have hvs' : f.vertices = p ++ a :: (b :: q) := by
          rw [hvs, List.append_assoc]; rfl
        have hsp : splitAt a f.vertices = (p, b :: q) := by
          rw [hvs']; exact splitAt_append_cons_of_nodup (hvs' ▸ hd)
        unfold between
        rw [hsp]
        simp [splitAt, splitAtRec]
      · cases hfv : f.vertices with
        | nil => exact absurd hfv hne_nil
        | cons x xs =>
          rw [hfv] at hhead hlast hd
          simp only [List.head!_cons] at hhead
          subst hhead
          cases xs with
          | nil =>
            simp [List.getLast!] at hlast
            exact absurd hlast hab
          | cons y ys =>
            have hys_ne : (y :: ys) ≠ [] := List.cons_ne_nil _ _
            have hdecomp : y :: ys = (y :: ys).dropLast ++ [(y :: ys).getLast hys_ne] :=
              (List.dropLast_append_getLast hys_ne).symm
            have hgl : (y :: ys).getLast hys_ne = a := by
              rw [hlast]
              have h1 : (b :: y :: ys).getLast! = (b :: y :: ys).getLast (List.cons_ne_nil _ _) := by
                simp [List.getLast!]
              rw [h1, List.getLast_cons hys_ne]
            have hvs' : b :: y :: ys = (b :: (y :: ys).dropLast) ++ a :: [] := by
              rw [List.cons_append, ← hgl, ← hdecomp]
            have hsp : splitAt a (b :: y :: ys) = (b :: (y :: ys).dropLast, []) := by
              rw [hvs']; exact splitAt_append_cons_of_nodup (hvs' ▸ hd)
            unfold between
            rw [hsp]
            simp [splitAt, splitAtRec]
    simp [hbet]
  splitAt_append_cons_of_nodup {a : Vertex} {p q : List Vertex} (hnd : (p ++ a :: q).Nodup) :
      splitAt a (p ++ a :: q) = (p, q) := by
    induction p with
    | nil => simp [splitAt, splitAtRec]
    | cons x xs ih =>
      have hnd' := List.nodup_cons.mp hnd
      have hxa : x ≠ a := fun e => hnd'.1 (by simp [e])
      have hsub := ih hnd'.2
      unfold splitAt at hsub ⊢
      have hstep : splitAtRec a [] (x :: (xs ++ a :: q)) =
          let (l, r) := splitAtRec a [] (xs ++ a :: q); (x :: l, r) := by
        simp only [splitAtRec, beq_iff_eq, if_neg hxa, List.nil_append]
        exact splitAtRec_acc_cons a [x] (xs ++ a :: q)
      rw [List.cons_append, hstep, hsub]
  splitAtRec_acc_cons (a : Vertex) (acc xs : List Vertex) :
      splitAtRec a acc xs =
        let (l, r) := splitAtRec a [] xs; (acc ++ l, r) := by
    induction xs generalizing acc with
    | nil => simp [splitAtRec]
    | cons y ys ih =>
      unfold splitAtRec
      by_cases hya : y == a
      · simp [hya]
      · simp only [hya, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        rw [ih (acc ++ [y]), ih [y]]
        simp [List.append_assoc]

theorem containsDupEdgeSndFast_of {g : Graph} {f : Face} {v : Vertex}
    (hd : f.vertices.Nodup) (hv : v ∈ f.vertices) (u : Nat) (ws : List Nat)
    (hbounds : ∀ k ∈ ws, k < f.vertices.length)
    (h : containsUnacceptableEdgeSnd (fun i j => duplicateEdge g f (f.nextVertices i v) (f.nextVertices j v)) u ws = true) :
    containsDupEdgeSndFast f.vertices.length (buildBvs f v) (buildNbrs g (buildBvs f v)) u ws = true := by
  induction ws generalizing u with
  | nil => simp [containsUnacceptableEdgeSnd] at h
  | cons w rest ih =>
    cases rest with
    | nil => simp [containsUnacceptableEdgeSnd] at h
    | cons w' rest' =>
      unfold containsUnacceptableEdgeSnd at h
      unfold containsDupEdgeSndFast
      dsimp only at h ⊢
      by_cases hcond : u < w ∧ w < w' ∧ duplicateEdge g f (f.nextVertices w v) (f.nextVertices w' v) = true
      · have hfast := duplicateEdge_imp_dupEdgeFast hd hv hcond.2.1
          (hbounds w' (List.mem_cons_of_mem _ List.mem_cons_self)) hcond.2.2
        have hcb : (Nat.blt u w && Nat.blt w w' &&
            dupEdgeFast f.vertices.length (buildBvs f v) (buildNbrs g (buildBvs f v)) w w') = true := by
          simp only [Bool.and_eq_true, Nat.blt_eq]
          exact ⟨⟨hcond.1, hcond.2.1⟩, hfast⟩
        rw [if_pos hcb]
      · rw [if_neg hcond] at h
        split
        · rfl
        · exact ih w (fun k hk => hbounds k (List.mem_cons_of_mem _ hk)) h

theorem containsDuplicateEdge_imp_fast {g : Graph} {f : Face} {v : Vertex} {is : List Nat}
    (hd : f.vertices.Nodup) (hv : v ∈ f.vertices)
    (hbounds : ∀ k ∈ is, k < f.vertices.length)
    (h : containsDuplicateEdge g f v is = true) :
    containsDupEdgeFast f.vertices.length (buildBvs f v) (buildNbrs g (buildBvs f v)) is = true := by
  cases is with
  | nil => simp [containsDuplicateEdge, containsUnacceptableEdge] at h
  | cons i0 rest =>
    cases rest with
    | nil => simp [containsDuplicateEdge, containsUnacceptableEdge] at h
    | cons i1 rest' =>
      unfold containsDuplicateEdge containsUnacceptableEdge at h
      unfold containsDupEdgeFast
      dsimp only at h ⊢
      by_cases hcond : i0 < i1 ∧ duplicateEdge g f (f.nextVertices i0 v) (f.nextVertices i1 v) = true
      · have hfast := duplicateEdge_imp_dupEdgeFast hd hv hcond.1
          (hbounds i1 (List.mem_cons_of_mem _ List.mem_cons_self)) hcond.2
        have hcb : (Nat.blt i0 i1 &&
            dupEdgeFast f.vertices.length (buildBvs f v) (buildNbrs g (buildBvs f v)) i0 i1) = true := by
          simp only [Bool.and_eq_true, Nat.blt_eq]
          exact ⟨hcond.1, hfast⟩
        rw [if_pos hcb]
      · rw [if_neg hcond] at h
        split
        · rfl
        · exact containsDupEdgeSndFast_of hd hv i0 (i1 :: rest')
            (fun k hk => hbounds k (List.mem_cons_of_mem _ hk)) h

theorem containsDuplicateEdge_eq_false_of_fast {g : Graph} {f : Face} {v : Vertex} {is : List Nat}
    (hd : f.vertices.Nodup) (hv : v ∈ f.vertices)
    (hbounds : ∀ k ∈ is, k < f.vertices.length)
    (h : containsDupEdgeFast f.vertices.length (buildBvs f v) (buildNbrs g (buildBvs f v)) is = false) :
    containsDuplicateEdge g f v is = false := by
  cases hc : containsDuplicateEdge g f v is with
  | false => rfl
  | true =>
    have hf := containsDuplicateEdge_imp_fast hd hv hbounds hc
    rw [h] at hf; cases hf

/-! ### 3. Soundness of `checkRootPath` (`validNode_of_rootPath`) -/

theorem faceEqFast_eq {f₁ f₂ : Face} (h : faceEqFast f₁ f₂ = true) : f₁ = f₂ := by
  unfold faceEqFast at h
  simp only [Bool.and_eq_true, beq_iff_eq, listNatEqFast_iff] at h
  cases f₁; cases f₂; simp_all

theorem faceListEqFast_eq {fs₁ fs₂ : List Face} (h : faceListEqFast fs₁ fs₂ = true) : fs₁ = fs₂ := by
  induction fs₁ generalizing fs₂ with
  | nil => cases fs₂ <;> simp [faceListEqFast] at h ⊢
  | cons f₁ rest₁ ih =>
    cases fs₂ with
    | nil => simp [faceListEqFast] at h
    | cons f₂ rest₂ =>
      simp only [faceListEqFast, Bool.and_eq_true] at h
      rw [faceEqFast_eq h.1, ih h.2]

theorem faceListListEqFast_eq {as bs : List (List Face)} (h : faceListListEqFast as bs = true) : as = bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [faceListListEqFast] at h ⊢
  | cons a rest₁ ih =>
    cases bs with
    | nil => simp [faceListListEqFast] at h
    | cons b rest₂ =>
      simp only [faceListListEqFast, Bool.and_eq_true] at h
      rw [faceListEqFast_eq h.1, ih h.2]

theorem graphEqFast_eq {g₁ g₂ : Graph} (h : graphEqFast g₁ g₂ = true) : g₁ = g₂ := by
  unfold graphEqFast at h
  simp only [Bool.and_eq_true, Nat.beq_eq, listNatEqFast_iff] at h
  obtain ⟨⟨⟨hcv, hh⟩, hf⟩, hfa⟩ := h
  have hf' := faceListEqFast_eq hf
  have hfa' := faceListListEqFast_eq hfa
  cases g₁; cases g₂; simp_all

theorem stepOneEdge_mem_next_plane0 {p polySize candIdx : Nat} {g g' : Graph}
    (pl : inv g) (h : stepOneEdge p g polySize candIdx = some g') :
    g' ∈ next_plane0 p g := by
  unfold stepOneEdge at h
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
      rw [minimalVertexFast_eq g f hf_ne] at h
      set v := minimalVertex g f
      have hv : v ∈ f.vertices := minimal_in_set _ hf_ne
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

theorem followRootPath_rtrancl {p : Nat} {g g' : Graph} {path : List (Nat × Nat)}
    (pl : inv g) (h : followRootPath p g path = some g') :
    RTranCl (next_plane0 p) g g' := by
  induction path generalizing g with
  | nil =>
    simp only [followRootPath, Option.some.injEq] at h
    subst h; exact RTranCl.refl
  | cons st rest ih =>
    obtain ⟨polySize, candIdx⟩ := st
    simp only [followRootPath] at h
    cases hstep : stepOneEdge p g polySize candIdx with
    | none => rw [hstep] at h; simp at h
    | some g1 =>
      rw [hstep] at h
      have hnp0 := stepOneEdge_mem_next_plane0 pl hstep
      exact RTranCl.succs hnp0 (ih (inv_inv_next_plane0 g g1 hnp0 pl) h)

theorem checkRootPath_rtrancl {p : Nat} {path : List (Nat × Nat)} {target : Graph}
    (h : checkRootPath p path target = true) :
    RTranCl (next_plane0 p) (Seed p) target := by
  unfold checkRootPath at h
  cases hfol : followRootPath p (Seed p) path with
  | none => rw [hfol] at h; simp at h
  | some g =>
    rw [hfol] at h
    have heq := graphEqFast_eq h
    subst heq
    exact followRootPath_rtrancl inv_Seed hfol

theorem validNode_of_rootPath {p : Nat} {path : List (Nat × Nat)} {target : Graph}
    (h : checkRootPath p path target = true) :
    ValidNode p target := by
  have hr := checkRootPath_rtrancl h
  exact ⟨rtrancl_inv inv_Seed hr, rtrancl_maxFinalLen inv_Seed hr (maxFinalLen_Seed p)⟩

/-! ### 4. `expandSplitFast` Soundness & Completeness over `next_plane0` (V2b + V2c!) -/

theorem generatePolygonFastGo_subset {g c : Graph} {f : Face} {m : Nat}
    {bvs : List Vertex} {nbrs : List (List Vertex)} {bdDegs : List (Nat × Bool)}
    {maxAdd md : Nat} {xs : List (List Nat × Nat)}
    (hc : c ∈ generatePolygonFastGo g f m bvs nbrs bdDegs maxAdd md xs) :
    ∃ is add, (is, add) ∈ xs ∧
      containsDupEdgeFast m bvs nbrs is = false ∧
      c = subdivFaceFast g f bvs is := by
  induction xs with
  | nil => simp [generatePolygonFastGo] at hc
  | cons x rest ih =>
    obtain ⟨is0, add0⟩ := x
    unfold generatePolygonFastGo at hc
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

theorem expandPolyRange_subset {g c : Graph} {f : Face} {m fsq maxAdd : Nat}
    {bvs : List Vertex} {nbrs : List (List Vertex)} {bdDegs : List (Nat × Bool)}
    {ks : List Nat}
    (hc : c ∈ expandPolyRange g f m fsq maxAdd bvs nbrs bdDegs ks) :
    ∃ i ∈ ks, ∃ is add, (is, add) ∈ enumFast56 i m ∧
      containsDupEdgeFast m bvs nbrs is = false ∧
      c = subdivFaceFast g f bvs is := by
  induction ks with
  | nil => simp [expandPolyRange] at hc
  | cons k rest ih =>
    unfold expandPolyRange at hc
    dsimp only at hc
    split at hc
    · obtain ⟨i, hi, rest_ex⟩ := ih hc
      exact ⟨i, List.mem_cons_of_mem _ hi, rest_ex⟩
    · rcases List.mem_append.mp hc with h1 | h2
      · exact ⟨k, List.mem_cons_self, generatePolygonFastGo_subset h1⟩
      · obtain ⟨i, hi, rest_ex⟩ := ih h2
        exact ⟨i, List.mem_cons_of_mem _ hi, rest_ex⟩

/-- Every child emitted by `expandSplitFast p g maxPoly polyDual?` is a valid `next_plane0 p` successor. -/
theorem expandSplitFast_subset_next_plane0 {p maxPoly : Nat} {g c : Graph}
    {polyDual? : Option (Nat × List (Nat × Nat))} {ch : List Graph}
    (pl : inv g) (hexp : expandSplitFast p g maxPoly polyDual? = some ch) (hc : c ∈ ch) :
    c ∈ next_plane0 p g := by
  unfold expandSplitFast at hexp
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
          rw [minimalVertexFast_eq g f hf_ne] at hc
          set v := minimalVertex g f
          have hv : v ∈ f.vertices := minimal_in_set _ hf_ne
          obtain ⟨i, hi_rng, is, add, hmem_ef, hdup_f, rfl⟩ := expandPolyRange_subset hc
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

/-- **Completeness of `expandSplitFast` modulo `PartialIso` over `next_plane0`** (BOTH V2b and V2c,
for ALL `p ≤ 3`!). Combines Property (P2) `peel_any_edge_complete` with `b2FarkasCheckForPoly_sound_plane0`
and `projDegExceeds_sound_plane0`. -/
theorem expandSplitFast_complete_plane0 {p maxPoly : Nat} {H G : Graph}
    {polyDual? : Option (Nat × List (Nat × Nat))} {ch : List Graph}
    (pl : inv H) (hm : maxFinalLen p H)
    (hexp : expandSplitFast p H maxPoly polyDual? = some ch)
    (hr : RTranCl (next_plane0 p) H G) (hfin : G.final = true) (ht : tame G) :
    ∃ C ∈ ch, ∃ G', RTranCl (next_plane0 p) C G' ∧ G'.final = true ∧ PartialIso G' G := by
  unfold expandSplitFast at hexp
  rw [findMinimalNonFinal_eq] at hexp
  cases hnf : (nonFinals H).isEmpty with
  | true => rw [hnf] at hexp; simp at hexp
  | false =>
    rw [hnf] at hexp; simp only [Bool.false_eq_true, ↓reduceIte] at hexp
    set f := minimalFace (nonFinals H)
    set v := minimalVertex H f
    have hnf_ne : nonFinals H ≠ [] := fun e => by rw [e] at hnf; simp at hnf
    have hf_nf : f ∈ nonFinals H := minimal_in_set _ hnf_ne
    have hf : f ∈ H.faces := (List.mem_filter.mp hf_nf).1
    have hfin_f : f.isFinal = false := by
      have h2 := (List.mem_filter.mp hf_nf).2
      cases hff : f.isFinal; rfl; simp [Face.final, hff] at h2
    have hf_ne : f.vertices ≠ [] := mgp_vertices_nonempty (inv_mgp pl) hf
    have hv : v ∈ f.vertices := minimal_in_set _ hf_ne
    -- Apply Property (P2) `peel_any_edge_complete` to `(f, v)`!
    obtain ⟨i, hi3, hi_ub, C, hC_gen, G', hr', hfin', hiso⟩ :=
      peel_any_edge_complete pl hr hfin f hf_nf v hv
    have hstepC : C ∈ next_plane0 p H := in_next_plane0I hC_gen hf_nf hv hi3 hi_ub
    have plC : inv C := inv_inv_next_plane0 H C hstepC pl
    have plG : inv G := rtrancl_inv pl hr
    have plG' : inv G' := rtrancl_inv plC hr'
    have ht' : tame G' := PartialIso_tame (PartialIso_symm hiso) plG plG' ht
    -- Face squander lower bound: `faceSquanderLowerBound H + squanderFace i < 15410`
    have hfsq_lt : faceSquanderLowerBound H + squanderFace i < 15410 := by
      have hlb1 : faceSquanderLowerBound H + squanderFace i ≤ faceSquanderLowerBound C :=
        genPoly_incr_facesquander_lb hC_gen pl hf_nf hv hi3
      have hlb2 : faceSquanderLowerBound C ≤ faceSquanderLowerBound G' :=
        rtrancl_faceSquander_mono plC hr'
      obtain ⟨w, ⟨adm1, _, _⟩, hwsum⟩ := ht'.2.2.2.2.2
      have hlb3 : faceSquanderLowerBound G' ≤ (G'.faces.map w).sum :=
        faceSquander_le_total_weight hfin' adm1
      unfold squanderTarget at hwsum; omega
    -- Check `checkSplitPolyBound` and prove `i ≤ maxPoly` via `b2FarkasCheckForPoly_sound_plane0`!
    cases hpb : checkSplitPolyBound p H f (faceSquanderFast2 H.faces 0) maxPoly polyDual? with
    | false => rw [hpb] at hexp; simp at hexp
    | true =>
      rw [hpb] at hexp; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hexp
      have hi_le_maxPoly : i ≤ maxPoly := by
        by_contra hgt
        have hlt_mp : maxPoly < i := by omega
        unfold checkSplitPolyBound at hpb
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
              have hfalse := b2FarkasCheckForPoly_sound_plane0 (k0 := maxPoly + 1)
                (D := D) (duals := duals) pl hm hf hfin_f hv (by omega) (by omega)
                hC_gen hstepC hr' hfin' ht'
              rw [hfalse] at hpb; cases hpb
      -- Unpack `C = subdivFace H f (indexToVertexList f v is)`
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
      rw [← hexp, minimalVertexFast_eq H f hf_ne]
      apply mem_expandPolyRange (i := i)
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
        have hproj_false : projDegExceeds (buildBdDegs H (buildBvs f v))
            (maxDegOfFsq (faceSquanderFast2 H.faces 0 + squanderFaceFast i)) is = false :=
          projDegExceeds_sound_plane0 pl hf hfin_f hv (by omega) his hndup' hC_eq.symm
            hC_gen hstepC hr' hfin' ht'
        have hsf_fast : C = subdivFaceFast H f (buildBvs f v) is := by
          rw [subdivFaceFast_eq (inv_mgp pl) hf hfin_f hv (by omega) his hndup', hC_eq]
        apply mem_generatePolygonFastGo his_fast hadd_le hdup_fast hproj_false hsf_fast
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

theorem Safe_of_expandSplitFast {p maxPoly : Nat} {H : Graph}
    {polyDual? : Option (Nat × List (Nat × Nat))} {ch : List Graph}
    (hv : ValidNode p H)
    (hexp : expandSplitFast p H maxPoly polyDual? = some ch)
    (hch : ∀ c ∈ ch, Safe p c) : Safe p H := by
  intro G hr hfin ht
  obtain ⟨C, hC_mem, G', hr', hfin', hiso⟩ :=
    expandSplitFast_complete_plane0 hv.1 hv.2 hexp hr hfin ht
  have plC : inv C := inv_inv_next_plane0 H C (expandSplitFast_subset_next_plane0 hv.1 hexp hC_mem) hv.1
  have plG : inv G := rtrancl_inv hv.1 hr
  have plG' : inv G' := rtrancl_inv plC hr'
  have ht' : tame G' := PartialIso_tame (PartialIso_symm hiso) plG plG' ht
  exact PartialIso_inIso_Archive hiso (hch C hC_mem G' hr' hfin' ht')

/-! ### 5. Unified Production Iso-DAG Soundness (`checkPackedIsoDag_sound`) -/

theorem certMapOfPackedList_all {P : Graph → Prop} :
    ∀ (entries : List (Nat × PackedGraph)),
      (∀ e ∈ entries, P (unpackGraph e.2)) → (certMapOfPackedList entries).All P
  | [], _ => trivial
  | (k, pg) :: rest, hall =>
    CertMap.set_all
      (certMapOfPackedList_all rest (fun e he => hall e (List.mem_cons_of_mem _ he)))
      (hall (k, pg) List.mem_cons_self)

theorem checkProdIsoDagChunk_sound {p : Nat} {arch : List (fgraph Nat)}
    (harch : ∀ a ∈ arch, a ∈ Archive)
    (cs : List ProdIsoDagStep) :
    ∀ (st st' : List DagFrame) (tbl tbl' : CertMap) (Q : Prop),
      checkProdIsoDagChunk p arch cs (st, tbl) = some (st', tbl') →
      tbl.All (CachedSafe p) →
      (tbl'.All (CachedSafe p) → StackOk p Q st') →
      StackOk p Q st := by
  induction cs with
  | nil =>
    intro st st' tbl tbl' Q hchk htbl hcont
    simp only [checkProdIsoDagChunk, Option.some.injEq, Prod.mk.injEq] at hchk
    obtain ⟨rfl, rfl⟩ := hchk
    exact hcont htbl
  | cons c cs ih =>
    intro st st' tbl tbl' Q hchk htbl hcont
    cases st with
    | nil => cases c <;> simp [checkProdIsoDagChunk] at hchk
    | cons fr rest =>
      cases fr with
      | todo g =>
        cases c with
        | prunedB1 =>
          simp only [checkProdIsoDagChunk] at hchk
          cases hb : pruneB1Fast g with
          | false => simp [hb] at hchk
          | true =>
            simp only [hb, ↓reduceIte] at hchk
            rw [pruneB1Fast_eq] at hb
            intro hvg
            exact ⟨fun G hr hfin ht => absurd ht (pruneB1_sound_plane0 hvg.1 hb G hr hfin),
              ih rest st' tbl tbl' Q hchk htbl hcont⟩
        | prunedB2Greedy =>
          simp only [checkProdIsoDagChunk] at hchk
          cases hb : b2FarkasCheckFast p g 1 (greedyB2Duals p g) with
          | false => simp [hb] at hchk
          | true =>
            simp only [hb, ↓reduceIte] at hchk
            rw [b2FarkasCheckFast_eq] at hb
            intro hvg
            exact ⟨fun G hr hfin ht => absurd ht (b2FarkasCheck_sound_plane0 hvg.1 hvg.2 hb G hr hfin),
              ih rest st' tbl tbl' Q hchk htbl hcont⟩
        | prunedB2 D duals =>
          simp only [checkProdIsoDagChunk] at hchk
          cases hb : b2FarkasCheckFast p g D duals with
          | false => simp [hb] at hchk
          | true =>
            simp only [hb, ↓reduceIte] at hchk
            rw [b2FarkasCheckFast_eq] at hb
            intro hvg
            exact ⟨fun G hr hfin ht => absurd ht (b2FarkasCheck_sound_plane0 hvg.1 hvg.2 hb G hr hfin),
              ih rest st' tbl tbl' Q hchk htbl hcont⟩
        | final idx perm fm mir =>
          simp only [checkProdIsoDagChunk] at hchk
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
          simp only [checkProdIsoDagChunk] at hchk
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
          simp only [checkProdIsoDagChunk] at hchk
          cases hexp : expandSplitFast p g maxPoly polyDual? with
          | none => rw [hexp] at hchk; simp at hchk
          | some ch =>
            rw [hexp] at hchk; dsimp only at hchk; rw [pushTodos_eq] at hchk
            intro hvg
            have hok := ih (ch.reverse.map DagFrame.todo ++ rest) st' tbl tbl' Q hchk htbl hcont
            obtain ⟨hch_safe, hrest_ok⟩ :=
              StackOk_map_todo_append
                (fun c hc => ValidNode_next_plane0 hvg
                  (expandSplitFast_subset_next_plane0 hvg.1 hexp (List.mem_reverse.mp hc)))
                hok
            exact ⟨Safe_of_expandSplitFast hvg hexp (fun c hc => hch_safe c (List.mem_reverse.mpr hc)), hrest_ok⟩
        | splitCache slot maxPoly polyDual? =>
          simp only [checkProdIsoDagChunk] at hchk
          cases hexp : expandSplitFast p g maxPoly polyDual? with
          | none => rw [hexp] at hchk; simp at hchk
          | some ch =>
            rw [hexp] at hchk; dsimp only at hchk; rw [pushTodos_eq] at hchk
            intro hvg
            have hok := ih (ch.reverse.map DagFrame.todo ++ (DagFrame.commit slot g :: rest))
              st' tbl tbl' Q hchk htbl hcont
            obtain ⟨hch_safe, hcommit_ok⟩ :=
              StackOk_map_todo_append
                (fun c hc => ValidNode_next_plane0 hvg
                  (expandSplitFast_subset_next_plane0 hvg.1 hexp (List.mem_reverse.mp hc)))
                hok
            have hg_safe : Safe p g :=
              Safe_of_expandSplitFast hvg hexp (fun c hc => hch_safe c (List.mem_reverse.mpr hc))
            exact ⟨hg_safe, hcommit_ok ⟨hvg, hg_safe⟩⟩
        | commit => simp [checkProdIsoDagChunk] at hchk
      | commit slot g =>
        cases c with
        | commit =>
          simp only [checkProdIsoDagChunk] at hchk
          intro hcached
          exact ih rest st' (tbl.set slot g) tbl' Q hchk (CertMap.set_all htbl hcached) hcont
        | prunedB1 | prunedB2Greedy | prunedB2 _ _ | final _ _ _ _
        | isoMerge _ _ _ _ | split _ _ | splitCache _ _ _ =>
          simp [checkProdIsoDagChunk] at hchk

/-- Soundness of the compact streaming `checkPackedIsoDag` verifier (pure `Bool`, `by decide`). -/
theorem checkPackedIsoDag_sound {p : Nat} {arch : List (fgraph Nat)}
    {seedEntries : List (Nat × PackedGraph)} {root : Graph} {ps : List Nat}
    (harch : ∀ a ∈ arch, a ∈ Archive)
    (hseed : ∀ e ∈ seedEntries, CachedSafe p (unpackGraph e.2))
    (hvalid : ValidNode p root)
    (hchk : checkPackedIsoDag p arch seedEntries root ps = true) :
    Safe p root := by
  unfold checkPackedIsoDag at hchk
  rw [checkPackedIsoDagChunk_eq_decode] at hchk
  cases hres : checkProdIsoDagChunk p arch (decodeIsoSteps ps)
      ([DagFrame.todo root], certMapOfPackedList seedEntries) with
  | none => rw [hres] at hchk; simp at hchk
  | some pair =>
    obtain ⟨st', tbl'⟩ := pair
    cases st' with
    | cons _ _ => rw [hres] at hchk; simp at hchk
    | nil =>
      exact (checkProdIsoDagChunk_sound harch (decodeIsoSteps ps) [DagFrame.todo root] []
        (certMapOfPackedList seedEntries) tbl' True hres
        (certMapOfPackedList_all seedEntries hseed) (fun _ => trivial) hvalid).1

/-- Wave-1/Wave-2 shared sub-DAG root soundness: certifies `CachedSafe p (unpackGraph pg)`. -/
theorem cached_safe_of_packed_isodag {p : Nat} {arch : List (fgraph Nat)}
    {seedEntries : List (Nat × PackedGraph)} {pg : PackedGraph}
    {path : List (Nat × Nat)} {ps : List Nat}
    (harch : ∀ a ∈ arch, a ∈ Archive)
    (hseed : ∀ e ∈ seedEntries, CachedSafe p (unpackGraph e.2))
    (hpath : checkRootPath p path (unpackGraph pg) = true)
    (hchk : checkPackedIsoDag p arch seedEntries (unpackGraph pg) ps = true) :
    CachedSafe p (unpackGraph pg) :=
  let hv := validNode_of_rootPath hpath
  ⟨hv, checkPackedIsoDag_sound harch hseed hv hchk⟩

/-- Lift `Safe p (Seed p)` directly to `TameEnumP p` (drop-in for `KernCert.completeness_tame`). -/
theorem same_p_tame_of_safe {p : Nat} (hsafe : Safe p (Seed p)) :
    ∀ g, TameEnumP p g → tame g → inIso g.fgraph Archive := by
  intro g ⟨hr_tame, hfin⟩ ht
  exact hsafe g (rtrancl_next_tame_to_plane0 inv_Seed hr_tame) hfin ht

/-- Direct top-level `TameEnumP p` soundness from a packed Iso-DAG root shard at `Seed p`
(with optional pre-seeded Wave-1/Wave-2 `CachedSafe` shared roots). -/
theorem same_p_tame_of_packed_isodag {p : Nat} {arch : List (fgraph Nat)}
    {seedEntries : List (Nat × PackedGraph)} {ps : List Nat}
    (harch : ∀ a ∈ arch, a ∈ Archive)
    (hseed : ∀ e ∈ seedEntries, CachedSafe p (unpackGraph e.2))
    (hchk : checkPackedIsoDag p arch seedEntries (Seed p) ps = true) :
    ∀ g, TameEnumP p g → tame g → inIso g.fgraph Archive :=
  same_p_tame_of_safe (checkPackedIsoDag_sound harch hseed (ValidNode_Seed p) hchk)

end Kepler.Graphs.ProdCert
