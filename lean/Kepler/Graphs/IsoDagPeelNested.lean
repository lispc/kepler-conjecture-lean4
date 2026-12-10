/-
Nested-face commutation (Lemma 3) and the full single-edge peeling completeness
theorem (`peel_any_edge_complete`, Property P2) for Iso-DAG soundness.

Zero `sorry`, pure standard-three.
-/
import Kepler.Graphs.IsoDagPeel

namespace Kepler.Graphs.IsoDag
open Kepler.Graphs
open Kepler.Graphs.KernCert
open Classical

/-! ### Section 1: New Vertices Never Form a `duplicateEdge` on Their Residual Face -/

private theorem getElem_eq_of_eq' {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : Nat}
    (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) : l₁[i]'hi₁ = l₂[i]'hi₂ := by
  subst h; rfl

/-- Helper: every vertex of `planFinalVerts u c a steps` is either an old vertex `u k`
or a new vertex in `[c ..< c + planNewCount steps]`, and the list is `Nodup`. -/
theorem planFinalVerts_nodup_and_mem {f : Face} {v : Vertex} {L c : Nat}
    (hd : f.vertices.Nodup) (hv : v ∈ f.vertices) (hL : L = f.vertices.length)
    (hu_lt : ∀ k < L, f.nextVertices k v < c) :
    ∀ (steps : List (Nat × Nat)) (c0 a0 : Nat), c ≤ c0 → ValidPlan L a0 steps →
      (planFinalVerts (fun k => f.nextVertices k v) c0 a0 steps).Nodup ∧
      (∀ w ∈ planFinalVerts (fun k => f.nextVertices k v) c0 a0 steps,
        (∃ k, a0 ≤ k ∧ k < L ∧ w = f.nextVertices k v) ∨
        (c0 ≤ w ∧ w < c0 + planNewCount steps)) := by
  set u := fun k => f.nextVertices k v
  intro steps
  induction steps with
  | nil => intro _ _ _ h; simp [ValidPlan] at h
  | cons seg rest ih =>
    obtain ⟨m, b⟩ := seg
    intro c0 a0 hc0 hvs
    cases rest with
    | nil =>
      obtain ⟨hab, rfl⟩ := hvs
      simp only [planFinalVerts, planNewCount, Nat.add_zero, List.cons_append]
      have h1 : (List.range' c0 m ++ [u (L - 1)]).Nodup := by
        refine List.nodup_append.mpr ⟨List.nodup_range', List.nodup_singleton _, ?_⟩
        intro z hz w hw heq
        obtain ⟨j, _, rfl⟩ := List.mem_range'.mp hz
        rcases List.mem_singleton.mp hw with rfl
        have hlt := hu_lt (L - 1) (by omega)
        have hge : c0 ≤ u (L - 1) := by rw [← heq]; exact Nat.le_add_right _ _
        exact absurd (Nat.lt_of_lt_of_le hlt hc0) (Nat.not_lt.mpr hge)
      refine ⟨List.nodup_cons.mpr ⟨?_, h1⟩, ?_⟩
      · intro hm
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hr | heq
        · obtain ⟨j, _, hj⟩ := List.mem_range'.mp hr
          have hlt := hu_lt a0 (by omega)
          have hge : c0 ≤ u a0 := by rw [hj]; exact Nat.le_add_right _ _
          exact absurd (Nat.lt_of_lt_of_le hlt hc0) (Nat.not_lt.mpr hge)
        · have := nextVertices_inj hd hv (by omega) (by omega) heq; omega
      · intro w hw
        simp only [List.mem_cons, List.mem_append] at hw
        rcases hw with rfl | hr | hw_last
        · left; exact ⟨a0, le_refl _, by omega, rfl⟩
        · right; obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hr
          exact ⟨Nat.le_add_right _ _, by show c0 + 1 * j < c0 + m; omega⟩
        · rcases hw_last with rfl | hnil
          · left; exact ⟨L - 1, by omega, by omega, rfl⟩
          · cases hnil
    | cons s' rest' =>
      obtain ⟨hab, hb_le, hvs'⟩ := hvs
      obtain ⟨ih_nd, ih_mem⟩ := ih (c0 + m) b (by omega) hvs'
      rw [planFinalVerts, planNewCount]
      have h1 : (List.range' c0 m ++ planFinalVerts u (c0 + m) b (s' :: rest')).Nodup := by
        refine List.nodup_append.mpr ⟨List.nodup_range', ih_nd, ?_⟩
        intro z hz w hw heq
        obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hz
        rcases ih_mem w hw with ⟨k, _, hkL, rfl⟩ | ⟨hw1, _⟩
        · have hlt := hu_lt k hkL
          have hge : c0 ≤ f.nextVertices k v := by rw [← heq]; exact Nat.le_add_right _ _
          exact absurd (Nat.lt_of_lt_of_le hlt hc0) (Nat.not_lt.mpr hge)
        · have hge : c0 + m ≤ c0 + 1 * j := by rw [heq]; exact hw1
          omega
      refine ⟨List.nodup_cons.mpr ⟨?_, h1⟩, ?_⟩
      · intro hm
        rcases List.mem_append.mp hm with hr | hp
        · obtain ⟨j, _, hj⟩ := List.mem_range'.mp hr
          have hlt := hu_lt a0 (by omega)
          have hge : c0 ≤ u a0 := by rw [hj]; exact Nat.le_add_right _ _
          exact absurd (Nat.lt_of_lt_of_le hlt hc0) (Nat.not_lt.mpr hge)
        · rcases ih_mem (u a0) hp with ⟨k, hkb, hkL, heq⟩ | ⟨hw1, _⟩
          · have := nextVertices_inj hd hv (by omega) (by omega) heq; omega
          · have hlt := hu_lt a0 (by omega)
            exact absurd (Nat.lt_of_lt_of_le hlt (by omega : c ≤ c0 + m)) (Nat.not_lt.mpr hw1)
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · left; exact ⟨a0, le_refl _, by omega, rfl⟩
        · rcases List.mem_append.mp hw' with hr | hp
          · right; obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hr
            exact ⟨Nat.le_add_right _ _, by show c0 + 1 * j < c0 + (m + planNewCount (s' :: rest')); omega⟩
          · rcases ih_mem w hp with ⟨k, hkb, hkL, rfl⟩ | ⟨hw1, hw2⟩
            · left; exact ⟨k, by omega, hkL, rfl⟩
            · right
              exact ⟨Nat.le_trans (Nat.le_add_right c0 m) hw1,
                     Nat.lt_of_lt_of_le hw2 (by rw [Nat.add_assoc])⟩

/-- Helper: every vertex `w ≥ c` in `r ∈ planResidFaces u c a steps` lies in a unique segment's
`range' c_seg m_seg`, and its neighbors in `planFinalVerts` are the reverse of its neighbors in `r`! -/
theorem planResidFaces_new_vert_disjoint {u : Nat → Vertex} {L c : Nat}
    (hu_lt : ∀ k < L, u k < c) :
    ∀ (steps : List (Nat × Nat)) (c0 a0 : Nat), c ≤ c0 → ValidPlan L a0 steps →
      ∀ r ∈ planResidFaces u c0 a0 steps, ∀ w ∈ r.vertices, c ≤ w → c0 ≤ w ∧ w < c0 + planNewCount steps := by
  intro steps
  induction steps with
  | nil => intro _ _ _ _ _ h; simp [planResidFaces] at h
  | cons seg rest ih =>
    obtain ⟨m, b⟩ := seg
    intro c0 a0 hc0 hvs r hr w hw hwc
    have hab : a0 < b := by cases rest <;> exact hvs.1
    have hbL : b < L := by
      cases rest with
      | nil => have := hvs.2; omega
      | cons _ _ => have := hvs.2.1; omega
    rw [planResidFaces] at hr
    split at hr
    · have hvs' : ValidPlan L b rest := by
        cases rest with | nil => simp [planResidFaces] at hr | cons _ _ => exact hvs.2.2
      obtain ⟨h1, h2⟩ := ih (c0 + m) b (by omega) hvs' r hr w hw hwc
      rw [planNewCount]
      exact ⟨Nat.le_trans (Nat.le_add_right _ _) h1, Nat.lt_of_lt_of_le h2 (by rw [Nat.add_assoc])⟩
    · rcases List.mem_cons.mp hr with rfl | hr'
      · rcases List.mem_append.mp hw with hw_new | hw_arc
        · obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp (List.mem_reverse.mp hw_new)
          rw [planNewCount]
          exact ⟨Nat.le_add_right _ _, by show c0 + 1 * j < c0 + (m + planNewCount rest); omega⟩
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw_arc
          obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hk
          exact absurd (hu_lt (a0 + 1 * j) (by omega)) (Nat.not_lt.mpr hwc)
      · have hvs' : ValidPlan L b rest := by
          cases rest with | nil => simp [planResidFaces] at hr' | cons _ _ => exact hvs.2.2
        obtain ⟨h1, h2⟩ := ih (c0 + m) b (by omega) hvs' r hr' w hw hwc
        rw [planNewCount]
        exact ⟨Nat.le_trans (Nat.le_add_right _ _) h1, Nat.lt_of_lt_of_le h2 (by rw [Nat.add_assoc])⟩

/-- Helper: if `w ∈ List.range' c0 m` (`c0 ≤ w < c0 + m`) and `w` appears in `planFinalVerts u c_init a_init steps`
at a step `(m, b)` starting at `a_seg`, then for any `z` such that `(w, z)` is an edge of `planFinalVerts`,
`(z, w)` is an edge of the residual face `Face.mk ((List.range' c0 m).reverse ++ (List.range' a_seg (b - a_seg + 1)).map u) false`! -/
theorem planFinalVerts_new_edge_rev_in_resid {u : Nat → Vertex} {L c : Nat}
    (hu_lt : ∀ k < L, u k < c)
    (hu_inj : ∀ i j, i < L → j < L → u i = u j → i = j) :
    ∀ (steps : List (Nat × Nat)) (c_init a_init : Nat),
      c ≤ c_init → ValidPlan L a_init steps →
      ∀ (r : Face), r ∈ planResidFaces u c_init a_init steps →
      ∀ (w z : Vertex), w ∈ r.vertices → c ≤ w →
      (w, z) ∈ (Face.mk (planFinalVerts u c_init a_init steps) false).edges →
      (z, w) ∈ r.edges := by
  intro steps
  induction steps with
  | nil => intro _ _ _ _ _ h; simp [planResidFaces] at h
  | cons seg rest ih =>
    obtain ⟨m, b⟩ := seg
    intro c_init a_init hc0 hvs r hr w z hw hwc hedge
    have hab : a_init < b := by cases rest <;> exact hvs.1
    have hbL : b < L := by
      cases rest with
      | nil => have := hvs.2; omega
      | cons _ _ => have := hvs.2.1; omega
    have hhd_pf : ∀ (s : List (Nat × Nat)) (c' a' : Nat), (planFinalVerts u c' a' s).head! = u a' := by
      intro s c' a'; cases s <;> simp [planFinalVerts]
    rw [planResidFaces] at hr
    split at hr
    · rename_i hskip
      have hm0 : m = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hskip).1
      subst hm0
      have hvs' : ValidPlan L b rest := by
        cases rest with | nil => simp [planResidFaces] at hr | cons _ _ => exact hvs.2.2
      have hpf_eq : planFinalVerts u c_init a_init ((0, b) :: rest) =
          u a_init :: planFinalVerts u c_init b rest := by
        simp [planFinalVerts]
      have hne_w_ua : w ≠ u a_init := fun e => by
        subst e; exact absurd (hu_lt a_init (by omega)) (Nat.not_lt.mpr hwc)
      have hedge' : (w, z) ∈ (Face.mk (planFinalVerts u c_init b rest) false).edges := by
        obtain ⟨hw_pf, hnv⟩ := hedge
        rw [hpf_eq] at hw_pf hnv
        have hw_rest : w ∈ planFinalVerts u c_init b rest := by
          rcases List.mem_cons.mp hw_pf with rfl | h'
          · exact absurd rfl hne_w_ua
          · exact h'
        refine ⟨hw_rest, ?_⟩
        -- Since `w ≠ u a_init` and `w ∈ rest_pf`, `nextElem (u a_init :: rest_pf) (u a_init) w`:
        -- could `w` be the LAST element of `rest_pf`? NO, because the last element of `planFinalVerts` is `u (L - 1) < c`!
        have hlast_pf : ∀ (s : List (Nat × Nat)) (c' a' : Nat), ValidPlan L a' s →
            (planFinalVerts u c' a' s).getLast! = u (L - 1) := by
          intro s; induction s with
          | nil => intro _ _ h; simp [ValidPlan] at h
          | cons seg' rest' ihs =>
            intro c' a' hvs''
            cases rest' with
            | nil => rw [planFinalVerts, planFinalVerts, hvs''.2, getLast!_concat]
            | cons h' t' =>
              rw [planFinalVerts]
              have hne : planFinalVerts u (c' + seg'.1) seg'.2 (h' :: t') ≠ [] := by simp [planFinalVerts]
              rw [getLast!_append_right _ hne]
              exact ihs _ _ hvs''.2.2
        rcases nextElem_cases hnv with ⟨hnot, _⟩ | ⟨_, hlast, _, _⟩ | ⟨us, vs, hsp, _⟩
        · exact absurd hw_pf hnot
        · exfalso
          have hne_r : planFinalVerts u c_init b rest ≠ [] := by cases rest <;> simp [planFinalVerts]
          have hgl : (u a_init :: planFinalVerts u c_init b rest).getLast! = u (L - 1) := by
            rw [getLast!_cons_of_ne_nil hne_r, hlast_pf rest c_init b hvs']
          change w = _ at hlast
          rw [hgl] at hlast
          subst hlast
          exact absurd (hu_lt (L - 1) (by omega)) (Nat.not_lt.mpr hwc)
        · have hne_pf : planFinalVerts u c_init b rest ≠ [] := by cases rest <;> simp [planFinalVerts]
          have hnext_cons : ∀ (hd1 hd2 : Vertex) (l : List Vertex), w ∈ l → w ≠ hd1 → w ≠ l.getLast! →
              nextElem (hd1 :: l) hd1 w = nextElem l hd2 w := by
            intro hd1 hd2 l hwl hne1 hne_last
            have hne_b : (w == hd1) = false := beq_eq_false_iff_ne.mpr hne1
            cases l with
            | nil => simp at hwl
            | cons a as =>
              simp only [nextElem, hne_b, Bool.false_eq_true, ↓reduceIte]
              have aux2 : ∀ (x : Vertex) (xs : List Vertex), w ∈ x :: xs → w ≠ (x :: xs).getLast! →
                  nextElem (x :: xs) hd1 w = nextElem (x :: xs) hd2 w := by
                intro x xs
                induction xs generalizing x with
                | nil =>
                  intro hwx hne_x
                  rcases List.mem_singleton.mp hwx with rfl
                  exact absurd rfl hne_x
                | cons y ys ihy =>
                  intro hwx hne_y
                  by_cases hxw : x = w
                  · subst hxw; simp [nextElem]
                  · have hb : (w == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxw)
                    simp only [nextElem, hb, Bool.false_eq_true, ↓reduceIte]
                    have hwy : w ∈ y :: ys := by
                      rcases List.mem_cons.mp hwx with rfl | h'
                      · exact absurd rfl hxw
                      · exact h'
                    exact ihy y hwy (by rw [getLast!_cons_of_ne_nil (List.cons_ne_nil y ys)] at hne_y; exact hne_y)
              exact aux2 a as hwl hne_last
          have hne_last : w ≠ (planFinalVerts u c_init b rest).getLast! := by
            rw [hlast_pf rest c_init b hvs']
            intro e; subst e; exact absurd (hu_lt (L - 1) (by omega)) (Nat.not_lt.mpr hwc)
          change nextElem (planFinalVerts u c_init b rest) (planFinalVerts u c_init b rest).head! w = z
          rw [← hnext_cons (u a_init) (planFinalVerts u c_init b rest).head! (planFinalVerts u c_init b rest) hw_rest hne_w_ua hne_last]
          exact hnv
      exact ih c_init b hc0 hvs' r hr w z hw hwc hedge'
    · rcases List.mem_cons.mp hr with rfl | hr'
      · -- `r = Face.mk ((range' c_init m).reverse ++ (range' a_init (b - a_init + 1)).map u) false`
        -- Since `w ∈ r.vertices` and `c ≤ w`, `w ∈ range' c_init m`!
        have hw_rng : w ∈ List.range' c_init m := by
          rcases List.mem_append.mp hw with h1 | h2
          · exact List.mem_reverse.mp h1
          · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h2
            obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hk
            exact absurd (hu_lt (a_init + 1 * j) (by omega)) (Nat.not_lt.mpr hwc)
        obtain ⟨j, hj, hw_eq⟩ := List.mem_range'.mp hw_rng
        simp only [Nat.one_mul] at hw_eq
        -- Now compute `z = nextElem (planFinalVerts u c_init a_init ((m, b) :: rest)) ... w` directly!
        -- `planFinalVerts = u a_init :: range' c_init m ++ planFinalVerts u (c_init + m) b rest`!
        -- Since `w = c_init + j` with `j < m`:
        -- - if `j + 1 < m`, `z = c_init + j + 1`!
        -- - if `j + 1 = m`, `z = (planFinalVerts u (c_init + m) b rest).head! = u b`!
        have hz_val : (j + 1 < m ∧ z = c_init + (j + 1)) ∨ (j + 1 = m ∧ z = u b) := by
          obtain ⟨_, hnv⟩ := hedge
          change nextElem (planFinalVerts u c_init a_init ((m, b) :: rest)) _ w = z at hnv
          rw [planFinalVerts] at hnv
          have hhd_rest : (planFinalVerts u (c_init + m) b rest).head! = u b := hhd_pf rest (c_init + m) b
          have hne_rest : planFinalVerts u (c_init + m) b rest ≠ [] := by cases rest <;> simp [planFinalVerts]
          have hsplit_rng : List.range' c_init m =
              List.range' c_init j ++ [c_init + j] ++ List.range' (c_init + j + 1) (m - j - 1) := by
            have h1 : m = j + (1 + (m - j - 1)) := by omega
            conv_lhs => rw [h1, ← List.range'_append, ← List.range'_append]
            simp only [List.range'_one, Nat.one_mul, List.append_assoc, List.singleton_append]
          have hnot_pref : w ∉ u a_init :: List.range' c_init j := by
            intro hm
            rcases List.mem_cons.mp hm with rfl | h'
            · exact absurd (hu_lt a_init (by omega)) (Nat.not_lt.mpr hwc)
            · obtain ⟨i, hi, heq⟩ := List.mem_range'.mp h'
              omega
          have hpf_sp : u a_init :: List.range' c_init m ++ planFinalVerts u (c_init + m) b rest =
              (u a_init :: List.range' c_init j) ++
                (w :: (List.range' (c_init + j + 1) (m - j - 1) ++ planFinalVerts u (c_init + m) b rest)) := by
            rw [hsplit_rng, ← hw_eq]; simp [List.append_assoc]
          rw [hpf_sp, nextElem_append hnot_pref] at hnv
          by_cases hj1 : j + 1 < m
          · left
            have hm_pos : m - j - 1 = (m - j - 2) + 1 := by omega
            rw [hm_pos, List.range'_succ] at hnv
            simp only [List.cons_append, nextElem, beq_self_eq_true, ↓reduceIte] at hnv
            exact ⟨hj1, hnv.symm⟩
          · right
            have hj_eq : j + 1 = m := by omega
            have h0 : m - j - 1 = 0 := by omega
            rw [h0, List.range'_zero, List.nil_append] at hnv
            cases hrest_eq : planFinalVerts u (c_init + m) b rest with
            | nil => exact absurd hrest_eq hne_rest
            | cons rh rt =>
              rw [hrest_eq] at hnv hhd_rest
              simp only [nextElem, beq_self_eq_true, ↓reduceIte] at hnv
              simp only [List.head!_cons] at hhd_rest
              exact ⟨hj_eq, hnv.symm.trans hhd_rest⟩
        -- Now verify `(z, w) ∈ r.edges` in BOTH cases!
        -- `r.vertices = (range' c_init m).reverse ++ (range' a_init (b - a_init + 1)).map u`!
        have hrev_split : (List.range' c_init m).reverse =
            (List.range' (c_init + j + 1) (m - j - 1)).reverse ++ [w] ++ (List.range' c_init j).reverse := by
          have h1 : m = j + (1 + (m - j - 1)) := by omega
          conv_lhs => rw [h1, ← List.range'_append, ← List.range'_append]
          simp only [List.range'_one, Nat.one_mul, List.reverse_append, List.reverse_singleton,
            ← hw_eq, List.append_assoc]
        rcases hz_val with ⟨hj1, rfl⟩ | ⟨hj_eq, rfl⟩
        · -- `z = c_init + (j + 1)`, which IMMEDIATELY precedes `w = c_init + j` in `(range' c_init m).reverse`!
          have hz_mem : c_init + (j + 1) ∈ (Face.mk ((List.range' c_init m).reverse ++
              (List.range' a_init (b - a_init + 1)).map u) false).vertices := by
            refine List.mem_append_left _ (List.mem_reverse.mpr ?_)
            exact List.mem_range'.mpr ⟨j + 1, hj1, by omega⟩
          refine ⟨hz_mem, ?_⟩
          show nextElem _ _ (c_init + (j + 1)) = w
          have hrev_sp2 : (List.range' (c_init + j + 1) (m - j - 1)).reverse =
              (List.range' (c_init + j + 2) (m - j - 2)).reverse ++ [c_init + (j + 1)] := by
            have h1 : m - j - 1 = (m - j - 2) + 1 := by omega
            rw [h1, List.range'_succ, List.reverse_cons]
            congr 2
          have hnot_z : c_init + (j + 1) ∉ (List.range' (c_init + j + 2) (m - j - 2)).reverse := by
            intro hm
            obtain ⟨i, _, heq⟩ := List.mem_range'.mp (List.mem_reverse.mp hm)
            omega
          rw [hrev_split, hrev_sp2]
          simp only [List.append_assoc, List.singleton_append]
          rw [nextElem_append hnot_z]
          simp [nextElem]
        · -- `j + 1 = m`, so `w = c_init + m - 1 = r.vertices.head!`, and `z = u b = r.vertices.getLast!`!
          have hlast_r : ((List.range' c_init m).reverse ++ (List.range' a_init (b - a_init + 1)).map u).getLast! = u b := by
            have h1 : List.range' a_init (b - a_init + 1) = List.range' a_init (b - a_init) ++ [b] := by
              conv_lhs => rw [← List.range'_append]
              simp only [List.range'_one, Nat.one_mul]
              rw [show a_init + (b - a_init) = b by omega]
            rw [h1, List.map_append, List.map_singleton, ← List.append_assoc, getLast!_concat]
          have hhd_r : ((List.range' c_init m).reverse ++ (List.range' a_init (b - a_init + 1)).map u).head! = w := by
            rw [hrev_split, show m - j - 1 = 0 by omega, List.range'_zero, List.reverse_nil,
                List.nil_append, List.singleton_append, List.cons_append]
            rfl
          have hz_mem : u b ∈ ((List.range' c_init m).reverse ++ (List.range' a_init (b - a_init + 1)).map u) := by
            refine List.mem_append_right _ (List.mem_map.mpr ⟨b, ?_, rfl⟩)
            exact List.mem_range'.mpr ⟨b - a_init, by omega, by omega⟩
          have hz_not_init : u b ∉ ((List.range' c_init m).reverse ++ (List.range' a_init (b - a_init)).map u) := by
            intro hm
            rcases List.mem_append.mp hm with h1 | h2
            · obtain ⟨i, _, hi⟩ := List.mem_range'.mp (List.mem_reverse.mp h1)
              have hge : c_init ≤ u b := by rw [hi]; exact Nat.le_add_right _ _
              exact absurd (Nat.lt_of_lt_of_le (hu_lt b hbL) hc0) (Nat.not_lt.mpr hge)
            · obtain ⟨k, hk, hku⟩ := List.mem_map.mp h2
              obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hk
              have := hu_inj (a_init + 1 * i) b (by omega) hbL hku
              omega
          refine ⟨hz_mem, ?_⟩
          show nextElem ((List.range' c_init m).reverse ++ (List.range' a_init (b - a_init + 1)).map u)
            ((List.range' c_init m).reverse ++ (List.range' a_init (b - a_init + 1)).map u).head! (u b) = w
          have h1 : List.range' a_init (b - a_init + 1) = List.range' a_init (b - a_init) ++ [b] := by
            conv_lhs => rw [← List.range'_append]
            simp only [List.range'_one, Nat.one_mul]
            rw [show a_init + (b - a_init) = b by omega]
          rw [hhd_r, h1, List.map_append, List.map_singleton, ← List.append_assoc, nextElem_append hz_not_init]
          simp [nextElem]
      · -- `r ∈ planResidFaces u (c_init + m) b rest`:
        -- `w ≥ c_init + m`, so `w` is NOT in `u a_init :: range' c_init m`!
        have hvs' : ValidPlan L b rest := by
          cases rest with | nil => simp [planResidFaces] at hr' | cons _ _ => exact hvs.2.2
        have hw_ge : c_init + m ≤ w :=
          (planResidFaces_new_vert_disjoint hu_lt rest (c_init + m) b (by omega) hvs' r hr' w hw hwc).1
        have hnot_pref : w ∉ u a_init :: List.range' c_init m := by
          intro hm
          rcases List.mem_cons.mp hm with rfl | h'
          · exact absurd (hu_lt a_init (by omega)) (Nat.not_lt.mpr hwc)
          · obtain ⟨i, hi, heq⟩ := List.mem_range'.mp h'; omega
        have hedge' : (w, z) ∈ (Face.mk (planFinalVerts u (c_init + m) b rest) false).edges := by
          obtain ⟨hw_pf, hnv⟩ := hedge
          rw [planFinalVerts] at hw_pf hnv
          have hw_rest : w ∈ planFinalVerts u (c_init + m) b rest := by
            rcases List.mem_cons.mp hw_pf with rfl | h1
            · exact absurd List.mem_cons_self hnot_pref
            · rcases List.mem_append.mp h1 with h2 | h3
              · exact absurd (List.mem_cons_of_mem _ h2) hnot_pref
              · exact h3
          refine ⟨hw_rest, ?_⟩
          have hne_r : planFinalVerts u (c_init + m) b rest ≠ [] := by cases rest <;> simp [planFinalVerts]
          have hlast_pf : ∀ (s : List (Nat × Nat)) (c' a' : Nat), ValidPlan L a' s →
              (planFinalVerts u c' a' s).getLast! = u (L - 1) := by
            intro s; induction s with
            | nil => intro _ _ h; simp [ValidPlan] at h
            | cons seg' rest' ihs =>
              intro c' a' hvs''
              cases rest' with
              | nil => rw [planFinalVerts, planFinalVerts, hvs''.2, getLast!_concat]
              | cons h' t' =>
                rw [planFinalVerts]
                have hne : planFinalVerts u (c' + seg'.1) seg'.2 (h' :: t') ≠ [] := by simp [planFinalVerts]
                rw [getLast!_append_right _ hne]
                exact ihs _ _ hvs''.2.2
          have hne_last : w ≠ (planFinalVerts u (c_init + m) b rest).getLast! := by
            rw [hlast_pf rest (c_init + m) b hvs']
            intro e; subst e; exact absurd (hu_lt (L - 1) (by omega)) (Nat.not_lt.mpr hwc)
          have hne_head : ∀ (hd1 hd2 : Vertex) (l : List Vertex), w ∈ l → w ≠ l.getLast! →
              nextElem l hd1 w = nextElem l hd2 w := by
            intro hd1 hd2 l
            induction l with
            | nil => intro hwl _; simp at hwl
            | cons x xs ihx =>
              intro hwl hnl
              cases xs with
              | nil =>
                rcases List.mem_singleton.mp hwl with rfl
                exact absurd rfl hnl
              | cons y ys =>
                by_cases hxw : x = w
                · subst hxw; simp [nextElem]
                · have hb : (w == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxw)
                  simp only [nextElem, hb, Bool.false_eq_true, ↓reduceIte]
                  have hwy : w ∈ y :: ys := by
                    rcases List.mem_cons.mp hwl with rfl | h'
                    · exact absurd rfl hxw
                    · exact h'
                  exact ihx hwy (by rw [getLast!_cons_of_ne_nil (List.cons_ne_nil y ys)] at hnl; exact hnl)
          change nextElem (planFinalVerts u (c_init + m) b rest) (planFinalVerts u (c_init + m) b rest).head! w = z
          change nextElem (u a_init :: List.range' c_init m ++ planFinalVerts u (c_init + m) b rest) _ w = z at hnv
          rw [nextElem_append hnot_pref] at hnv
          rw [← hne_head _ _ _ hw_rest hne_last]
          exact hnv
        exact ih (c_init + m) b (by omega) hvs' r hr' w z hw hwc hedge'

/-- **Key Helper**: Any new vertex `w ≥ H.countVertices` created by `subdivFace` lying on a
residual face `T ∈ planResidFaces ...` can ONLY be adjacent in `H'` to `T.nextVertex w` and
`T.prevVertex w`! Therefore `duplicateEdge H' T w z = false` and `duplicateEdge H' T z w = false`
for EVERY `z`! -/
theorem subdivFace_new_vertex_not_duplicateEdge {H : Graph} {f : Face} {v : Vertex}
    {steps : List (Nat × Nat)} {T : Face} {w z : Vertex}
    (pl : inv H) (hf : f ∈ nonFinals H) (hv : v ∈ f.vertices)
    (hval : ValidPlan f.vertices.length 0 steps) (hlen : 3 ≤ planLen steps)
    (hH'_inv : inv (subdivFace H f (indexToVertexList f v (enumOfPlan steps))))
    (hT_res : T ∈ planResidFaces (fun k => f.nextVertices k v) H.countVertices 0 steps)
    (hw_T : w ∈ T.vertices) (hw_new : H.countVertices ≤ w) :
    duplicateEdge (subdivFace H f (indexToVertexList f v (enumOfPlan steps))) T w z = false ∧
    duplicateEdge (subdivFace H f (indexToVertexList f v (enumOfPlan steps))) T z w = false := by
  set H' := subdivFace H f (indexToVertexList f v (enumOfPlan steps))
  set u := fun k => f.nextVertices k v
  have hfg : f ∈ H.faces := (List.mem_filter.mp hf).1
  have hmgp := inv_mgp pl
  have hmgp' := inv_mgp hH'_inv
  have hd : f.vertices.Nodup := minGraphProps3 hmgp hfg
  have hL : 3 ≤ f.vertices.length := mgp_vertices3 hmgp hfg
  have hu_lt : ∀ k < f.vertices.length, u k < H.countVertices := fun k _ =>
    minGraphProps9' hmgp hfg (nextVertices_mem hv k)
  have hu_inj : ∀ i j, i < f.vertices.length → j < f.vertices.length → u i = u j → i = j :=
    fun i j hi hj heq => nextVertices_inj hd hv hi hj heq
  obtain ⟨_, hfwd, _, hres, _⟩ := subdivFace_plan_spec pl hf hv hval hlen
  have hT_mem : T ∈ H'.faces := hres T hT_res
  have hd_T : T.vertices.Nodup := minGraphProps3 hmgp' hT_mem
  -- Key claim: if `(w, z) ∈ H'.edges`, then `(w, z) ∈ T.edges ∨ (z, w) ∈ T.edges`!
  have hedge_T : (w, z) ∈ H'.edges → (w, z) ∈ T.edges ∨ (z, w) ∈ T.edges := by
    intro ⟨f', hf', hxz⟩
    rcases hfwd f' hf' with ⟨hf'H, _⟩ | hr' | ⟨_, hcong_fin⟩
    · -- Old face `f' ∈ H.faces`: every vertex `< H.countVertices`, contradicting `hw_new`!
      exact absurd (minGraphProps9' hmgp hf'H hxz.1) (Nat.not_lt.mpr hw_new)
    · -- Residual face `f' ∈ planResidFaces`: since `w` appears in a UNIQUE residual face, `f' = T`!
      have heq_f'T : f' = T := by
        -- Prove uniqueness of residual face containing `w ≥ H.countVertices`!
        have huniq : ∀ (s : List (Nat × Nat)) (c0 a0 : Nat), H.countVertices ≤ c0 →
            ValidPlan f.vertices.length a0 s →
            ∀ r1 r2, r1 ∈ planResidFaces u c0 a0 s → r2 ∈ planResidFaces u c0 a0 s →
            w ∈ r1.vertices → w ∈ r2.vertices → r1 = r2 := by
          intro s; induction s with
          | nil => intro _ _ _ _ _ _ h; simp [planResidFaces] at h
          | cons seg rest ih =>
            obtain ⟨m, b⟩ := seg
            intro c0 a0 hc0 hvs r1 r2 hr1 hr2 hw1 hw2
            have hab : a0 < b := by cases rest <;> exact hvs.1
            have hbL : b < f.vertices.length := by
              cases rest with | nil => have := hvs.2; omega | cons _ _ => have := hvs.2.1; omega
            rw [planResidFaces] at hr1 hr2
            by_cases hsk : (m == 0 && b == a0 + 1) = true
            · simp only [hsk, ↓reduceIte] at hr1 hr2
              have hvs' : ValidPlan f.vertices.length b rest := by
                cases rest with | nil => simp [planResidFaces] at hr1 | cons _ _ => exact hvs.2.2
              exact ih (c0 + m) b (by omega) hvs' r1 r2 hr1 hr2 hw1 hw2
            · simp only [hsk, Bool.false_eq_true, ↓reduceIte] at hr1 hr2
              rcases List.mem_cons.mp hr1 with rfl | hr1'
              · rcases List.mem_cons.mp hr2 with rfl | hr2'
                · rfl
                · exfalso
                  have hvs' : ValidPlan f.vertices.length b rest := by
                    cases rest with | nil => simp [planResidFaces] at hr2' | cons _ _ => exact hvs.2.2
                  have hw_ge := (planResidFaces_new_vert_disjoint hu_lt rest (c0 + m) b (by omega) hvs' r2 hr2' w hw2 hw_new).1
                  rcases List.mem_append.mp hw1 with h1 | h2
                  · obtain ⟨j, hj, heq⟩ := List.mem_range'.mp (List.mem_reverse.mp h1); omega
                  · obtain ⟨k, hk, heq⟩ := List.mem_map.mp h2
                    obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hk
                    exact absurd (hu_lt (a0 + 1 * j) (by omega)) (Nat.not_lt.mpr (by rw [heq]; exact hw_new))
              · rcases List.mem_cons.mp hr2 with rfl | hr2'
                · exfalso
                  have hvs' : ValidPlan f.vertices.length b rest := by
                    cases rest with | nil => simp [planResidFaces] at hr1' | cons _ _ => exact hvs.2.2
                  have hw_ge := (planResidFaces_new_vert_disjoint hu_lt rest (c0 + m) b (by omega) hvs' r1 hr1' w hw1 hw_new).1
                  rcases List.mem_append.mp hw2 with h1 | h2
                  · obtain ⟨j, hj, heq⟩ := List.mem_range'.mp (List.mem_reverse.mp h1); omega
                  · obtain ⟨k, hk, heq⟩ := List.mem_map.mp h2
                    obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hk
                    exact absurd (hu_lt (a0 + 1 * j) (by omega)) (Nat.not_lt.mpr (by rw [heq]; exact hw_new))
                · have hvs' : ValidPlan f.vertices.length b rest := by
                    cases rest with | nil => simp [planResidFaces] at hr1' | cons _ _ => exact hvs.2.2
                  exact ih (c0 + m) b (by omega) hvs' r1 r2 hr1' hr2' hw1 hw2
        exact huniq steps H.countVertices 0 (le_refl _) hval f' T hr' hT_res hxz.1 hw_T
      left; rwa [← heq_f'T]
    · -- New final face `f'` congruent to `planFinalVerts`: `(z, w) ∈ T.edges`!
      right
      have hd_f' : f'.vertices.Nodup := minGraphProps3 hmgp' hf'
      have hcong' : cong f'.vertices (Face.mk (planFinalVerts u H.countVertices 0 steps) false).vertices := hcong_fin
      have hxz_pf : (w, z) ∈ (Face.mk (planFinalVerts u H.countVertices 0 steps) false).edges := by
        refine ⟨(cong_mem hcong_fin).mp hxz.1, ?_⟩
        rw [nextVertex_of_cong hd_f' hcong' hxz.1]
        exact hxz.2
      exact planFinalVerts_new_edge_rev_in_resid hu_lt hu_inj steps H.countVertices 0 (le_refl _) hval T hT_res w z hw_T hw_new hxz_pf
  -- From `(w, z) ∈ T.edges ∨ (z, w) ∈ T.edges`, show `directedLength T w z = 1 ∨ directedLength T z w = 1`!
  have hdl_edge : ∀ a b, (a, b) ∈ T.edges → directedLength T a b ≤ 1 := by
    intro a b ⟨ha_T, hnv⟩
    by_cases hab : a = b
    · subst hab; simp [directedLength]
    · have hT3 : 3 ≤ T.vertices.length := mgp_vertices3 hmgp' hT_mem
      have hhb : b = T.nextVertices 1 a := by simp [Face.nextVertices, hnv]
      have hdl := (directedLength_nextVertices hd_T ha_T (a := 0) (b := 1) (by omega) (by omega)).1
      simp only [Face.nextVertices, Nat.sub_zero] at hdl
      change T.nextVertex a = b at hnv
      rw [← hnv]; omega
  have hw_H' : w ∈ H'.vertices := minGraphProps9 hmgp' hT_mem hw_T
  constructor
  · unfold duplicateEdge
    rw [decide_eq_false_iff_not]
    intro ⟨hdl1, hdl2, hnb⟩
    have hed : (w, z) ∈ H'.edges := (neighbors_edges hmgp' hw_H').mp hnb
    rcases hedge_T hed with h1 | h2
    · have := hdl_edge w z h1; omega
    · have := hdl_edge z w h2; omega
  · unfold duplicateEdge
    rw [decide_eq_false_iff_not]
    intro ⟨hdl1, hdl2, hnb⟩
    have hed : (z, w) ∈ H'.edges := by
      -- Since `w ∈ neighbors H' z`, need `z ∈ H'.vertices`!
      by_cases hz_H' : z ∈ H'.vertices
      · exact (neighbors_edges hmgp' hz_H').mp hnb
      · exfalso
        have hnil : H'.facesAt z = [] := by
          unfold Graph.facesAt
          have hge : H'.faceListAt.length ≤ z := by
            rw [minGraphProps4 hmgp']
            by_contra hlt; exact hz_H' (List.mem_range.mpr (by omega))
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
        simp [neighbors, hnil] at hnb
    have hed_sym : (w, z) ∈ H'.edges := minGraphProps10 hmgp' hed
    rcases hedge_T hed_sym with h1 | h2
    · have := hdl_edge w z h1; omega
    · have := hdl_edge z w h2; omega

/-! ### Section 2: Bridge Decomposition & `mid2Aux` Combinatorics -/

/-- Split a valid plan `steps` on `[0 .. L - 1]` around an interior block `(d_L, d_M]`
(with `0 ≤ d_L ≤ d_M < L - 1`):
`steps = pref ++ hits ++ [(mt, p_R)] ++ suff`
where:
- `pref` has all endpoints `≤ d_L` (ending at `p_L ≤ d_L`),
- `hits` has all endpoints in `(d_L, d_M]`,
- `(mt, p_R)` is the unique crossing step with `d_M < p_R < L`,
- `suff` has all remaining steps from `p_R` to `L - 1`. -/
theorem split_plan_bridge {L d_L d_M : Nat} (hdM : d_M < L - 1) :
    ∀ (steps : List (Nat × Nat)) (a : Nat),
      ValidPlan L a steps → a ≤ d_L → d_L ≤ d_M →
      ∃ (pref hits suff : List (Nat × Nat)) (p_L mt p_R : Nat),
        steps = pref ++ hits ++ (mt, p_R) :: suff ∧
        p_L ≤ d_L ∧ d_M < p_R ∧ p_R < L ∧
        (∀ q ∈ pref, q.2 ≤ d_L) ∧
        (match pref.getLast? with | none => a | some q => q.2) = p_L ∧
        StrictlyInc a pref ∧
        StrictlyInc p_L (hits ++ [(mt, p_R)]) ∧
        (∀ q ∈ hits, d_L < q.2 ∧ q.2 ≤ d_M) ∧
        (suff = [] → p_R = L - 1) ∧
        (suff ≠ [] → ValidPlan L p_R suff ∧ p_R ≤ L - 2) := by
  -- Helper 1: once `a > d_L` (or at the first step `> d_L`), collect `hits` in `(d_L, d_M]` until the first step `> d_M`!
  have split_hits : ∀ (steps : List (Nat × Nat)) (a : Nat),
      ValidPlan L a steps → a ≤ d_M →
      ∃ (hits suff : List (Nat × Nat)) (mt p_R : Nat),
        steps = hits ++ (mt, p_R) :: suff ∧
        d_M < p_R ∧ p_R < L ∧
        StrictlyInc a (hits ++ [(mt, p_R)]) ∧
        (∀ q ∈ hits, a < q.2 ∧ q.2 ≤ d_M) ∧
        (suff = [] → p_R = L - 1) ∧
        (suff ≠ [] → ValidPlan L p_R suff ∧ p_R ≤ L - 2) := by
    intro steps
    induction steps with
    | nil => intro _ h; simp [ValidPlan] at h
    | cons seg rest ih =>
      obtain ⟨m, b⟩ := seg
      intro a hval haM
      have hab : a < b := by cases rest <;> exact hval.1
      have hbL : b < L := by
        cases rest with | nil => have := hval.2; omega | cons _ _ => have := hval.2.1; omega
      by_cases hbM : d_M < b
      · refine ⟨[], rest, m, b, rfl, hbM, hbL, ⟨hab, trivial⟩, by simp,
          fun hr => by subst hr; exact hval.2,
          fun hr => by cases rest with | nil => exact absurd rfl hr | cons _ _ => exact ⟨hval.2.2, hval.2.1⟩⟩
      · cases rest with
        | nil => have := hval.2; omega
        | cons s' rest' =>
          obtain ⟨hits, suff, mt, p_R, heq, hpM, hpL, hinc, hhb, hs0, hsne⟩ :=
            ih b hval.2.2 (by omega)
          refine ⟨(m, b) :: hits, suff, mt, p_R, by rw [heq]; rfl, hpM, hpL, ⟨hab, hinc⟩, ?_, hs0, hsne⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨hab, by omega⟩
          · obtain ⟨h1, h2⟩ := hhb q hq'; exact ⟨by omega, h2⟩
  intro steps
  induction steps with
  | nil => intro _ h; simp [ValidPlan] at h
  | cons seg rest ih =>
    obtain ⟨m, b⟩ := seg
    intro a hval haL hdLM
    have hab : a < b := by cases rest <;> exact hval.1
    by_cases hbL : b ≤ d_L
    · cases rest with
      | nil => have := hval.2; omega
      | cons s' rest' =>
        obtain ⟨pref, hits, suff, p_L, mt, p_R, heq, hpL, hpR_M, hpR_L, hpref_le, hpref_end,
          hinc_p, hinc_h, hhits_b, hs0, hsne⟩ := ih b hval.2.2 hbL hdLM
        refine ⟨(m, b) :: pref, hits, suff, p_L, mt, p_R, by rw [heq]; simp [List.append_assoc],
          hpL, hpR_M, hpR_L, ?_, ?_, ⟨hab, hinc_p⟩, hinc_h, hhits_b, hs0, hsne⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hbL
          · exact hpref_le q hq'
        · cases pref with
          | nil => simpa using hpref_end
          | cons p ps => rw [List.getLast?_cons_cons]; exact hpref_end
    · -- `b > d_L`, so `pref = []` and `p_L = a`!
      obtain ⟨hits, suff, mt, p_R, heq, hpR_M, hpR_L, hinc_h, hhits_b, hs0, hsne⟩ :=
        split_hits ((m, b) :: rest) a hval (by omega)
      refine ⟨[], hits, suff, a, mt, p_R, heq, haL, hpR_M, hpR_L, by simp, rfl, trivial, hinc_h, ?_, hs0, hsne⟩
      intro q hq
      -- Wait: every `q ∈ hits` is either `(m, b)` (with `b > d_L`) or after `(m, b)` (with `q.2 > b > d_L`)!
      have hfirst : ∀ (l : List (Nat × Nat)), (m, b) :: rest = l ++ (mt, p_R) :: suff →
          StrictlyInc a (l ++ [(mt, p_R)]) → ∀ q ∈ l, d_L < q.2 := by
        intro l hl hinc_l q hq
        cases l with
        | nil => simp at hq
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at hl
          obtain ⟨rfl, _⟩ := hl
          rcases List.mem_cons.mp hq with rfl | hq'
          · omega
          · have hgt : ∀ (ys : List (Nat × Nat)) (a0 : Nat), StrictlyInc a0 ys → ∀ r ∈ ys, a0 < r.2 := by
              intro ys; induction ys with
              | nil => intro _ _ _ h; simp at h
              | cons y ys' ihy =>
                intro a0 ⟨h1, h2⟩ r hr
                rcases List.mem_cons.mp hr with rfl | hr'
                · exact h1
                · have := ihy y.2 h2 r hr'; omega
            have := hgt (xs ++ [(mt, p_R)]) b hinc_l.2 q (List.mem_append_left _ hq')
            omega
      exact ⟨hfirst hits heq hinc_h q hq, (hhits_b q hq).2⟩

/-- Build `mid₂` (the `t + 1` steps inside `T` replacing `(mj, bj)`) by walking `hits.reverse`
from `cur_y = d_M` down to `d_L`, starting at `cur_q = a_R + 1 + mt`. -/
def mid2Aux (d_L shiftT_bj : Nat) : List (Nat × Nat) → Nat → Nat → List (Nat × Nat)
  | [], cur_y, _ => [(cur_y - d_L, shiftT_bj)]
  | (m, y) :: rest, cur_y, cur_q =>
      (cur_y - y, cur_q) :: mid2Aux d_L shiftT_bj rest (y - 1) (cur_q + 1 + m)

/-- Permutation targets for the `m_bridge` new vertices of the bridge step in `steps₁'`:
for each `(m, y)` in `hits`, emits `range' c_R m ++ [c_j + (d_M - y)]`, then `range' c_R mt`! -/
def bridgePermTargets (c_j d_M : Nat) : List (Nat × Nat) → Nat → Nat → List Nat
  | [], c_R, mt => List.range' c_R mt
  | (m, y) :: rest, c_R, mt =>
      List.range' c_R m ++ [c_j + (d_M - y)] ++ bridgePermTargets c_j d_M rest (c_R + m) mt

/-- Permutation targets for the `mj - t` new vertices of `mid₂` in `steps₂'`:
walks `hits.reverse` emitting `List.range' (c_j + (d_M - cur_y)) (cur_y - y)` for each gap! -/
def mid2PermTargets (c_j d_L d_M : Nat) : List (Nat × Nat) → Nat → List Nat
  | [], cur_y => List.range' (c_j + (d_M - cur_y)) (cur_y - d_L)
  | (_, y) :: rest, cur_y =>
      List.range' (c_j + (d_M - cur_y)) (cur_y - y) ++ mid2PermTargets c_j d_L d_M rest (y - 1)

theorem bridgePermTargets_length (c_j d_M : Nat) (hits : List (Nat × Nat)) (c_R mt : Nat) :
    (bridgePermTargets c_j d_M hits c_R mt).length = hits.length + planNewCount hits + mt := by
  induction hits generalizing c_R with
  | nil => simp [bridgePermTargets, planNewCount]
  | cons seg rest ih =>
    obtain ⟨m, y⟩ := seg
    simp only [bridgePermTargets, List.length_append, List.length_range', List.length_cons,
      List.length_nil, planNewCount, ih (c_R + m)]
    omega

/-- Helper: `StrictlyDec` on a reversed hit list (every `y` satisfies `d_L < y ≤ cur_y` and strictly decreases). -/
def HitRevOk (d_L : Nat) : Nat → List (Nat × Nat) → Prop
  | cur_y, [] => d_L ≤ cur_y
  | cur_y, (_, y) :: rest => d_L < y ∧ y ≤ cur_y ∧ HitRevOk d_L (y - 1) rest

theorem hitRevOk_of_strictlyInc {d_L d_M : Nat} (hdLM : d_L ≤ d_M) :
    ∀ (hits : List (Nat × Nat)) (a : Nat),
      d_L ≤ a →
      StrictlyInc a hits →
      (∀ q ∈ hits, d_L < q.2 ∧ q.2 ≤ d_M) →
      HitRevOk d_L d_M hits.reverse := by
  -- Prove generalized version for `hits.reverse` by snoc / list induction from the right using `List.reverseRecOn`!
  intro hits
  refine List.reverseRecOn hits ?_ ?_
  · intro a ha _ _; simp [HitRevOk]; omega
  · intro l seg ih a ha hinc hmem
    obtain ⟨m, y⟩ := seg
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    have hy : d_L < y ∧ y ≤ d_M := hmem (m, y) (by simp)
    refine ⟨hy.1, hy.2, ?_⟩
    -- Need `HitRevOk d_L (y - 1) l.reverse`, which follows from `ih` with `d_M' := y - 1`!
    -- Even cleaner: generalize `d_M` in the induction!
    clear ih
    have aux : ∀ (ys : List (Nat × Nat)) (ub a0 : Nat),
        d_L ≤ a0 → a0 ≤ ub → StrictlyInc a0 ys →
        (∀ q ∈ ys, d_L < q.2 ∧ q.2 ≤ ub) →
        HitRevOk d_L ub ys.reverse := by
      intro ys
      refine List.reverseRecOn ys ?_ ?_
      · intro ub a0 h1 h2 _ _; simp [HitRevOk]; omega
      · intro xs s ixs ub a0 h1 h2 hinc' hmem'
        obtain ⟨m', y'⟩ := s
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        have hy' := hmem' (m', y') (by simp)
        refine ⟨hy'.1, hy'.2, ixs (y' - 1) a0 h1 ?_ ?_ ?_⟩
        · -- `a0 ≤ y' - 1`: since `a0 < y'` from `StrictlyInc a0 (xs ++ [(m', y')])`!
          have hgt : ∀ (zs : List (Nat × Nat)) (x0 : Nat), StrictlyInc x0 zs → ∀ r ∈ zs, x0 < r.2 := by
            intro zs; induction zs with
            | nil => intro _ _ _ h; simp at h
            | cons z zs' ihz =>
              intro x0 ⟨hxz, hrest⟩ r hr
              rcases List.mem_cons.mp hr with rfl | hr'
              · exact hxz
              · have := ihz z.2 hrest r hr'; omega
          have := hgt (xs ++ [(m', y')]) a0 hinc' (m', y') (by simp)
          omega
        · -- `StrictlyInc a0 xs`
          have hpref : ∀ (l1 l2 : List (Nat × Nat)) (x0 : Nat), StrictlyInc x0 (l1 ++ l2) → StrictlyInc x0 l1 := by
            intro l1; induction l1 with
            | nil => intro _ _ _; trivial
            | cons z zs ihz => intro l2 x0 ⟨hxz, hrest⟩; exact ⟨hxz, ihz l2 z.2 hrest⟩
          exact hpref xs [(m', y')] a0 hinc'
        · -- `∀ q ∈ xs, d_L < q.2 ∧ q.2 ≤ y' - 1`
          intro q hq
          refine ⟨(hmem' q (List.mem_append_left _ hq)).1, ?_⟩
          have hlt : ∀ (l1 : List (Nat × Nat)) (x0 : Nat),
              StrictlyInc x0 (l1 ++ [(m', y')]) → ∀ r ∈ l1, r.2 < y' := by
            intro l1; induction l1 with
            | nil => intro _ _ _ h; simp at h
            | cons z zs ihz =>
              intro x0 ⟨_, hrest⟩ r hr
              rcases List.mem_cons.mp hr with rfl | hr'
              · have hgt : ∀ (zs' : List (Nat × Nat)) (u0 : Nat), StrictlyInc u0 zs' → ∀ w ∈ zs', u0 < w.2 := by
                  intro zs'; induction zs' with
                  | nil => intro _ _ _ h; simp at h
                  | cons w ws ihw =>
                    intro u0 ⟨h1, h2⟩ t ht
                    rcases List.mem_cons.mp ht with rfl | ht'
                    · exact h1
                    · have := ihw w.2 h2 t ht'; omega
                exact hgt (zs ++ [(m', y')]) r.2 hrest (m', y') (by simp)
              · exact ihz z.2 hrest r hr'
          have := hlt xs a0 hinc' q hq
          omega
    -- Apply `aux` to `l` with `ub = y - 1`!
    have hgt_l : ∀ (l1 : List (Nat × Nat)) (x0 : Nat),
        StrictlyInc x0 (l1 ++ [(m, y)]) → ∀ r ∈ l1, r.2 < y := by
      intro l1; induction l1 with
      | nil => intro _ _ _ h; simp at h
      | cons z zs ihz =>
        intro x0 ⟨_, hrest⟩ r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · have hgt : ∀ (zs' : List (Nat × Nat)) (u0 : Nat), StrictlyInc u0 zs' → ∀ w ∈ zs', u0 < w.2 := by
            intro zs'; induction zs' with
            | nil => intro _ _ _ h; simp at h
            | cons w ws ihw =>
              intro u0 ⟨h1, h2⟩ t ht
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact h1
              · have := ihw w.2 h2 t ht'; omega
          exact hgt (zs ++ [(m, y)]) r.2 hrest (m, y) (by simp)
        · exact ihz z.2 hrest r hr'
    have hpref_l : ∀ (l1 l2 : List (Nat × Nat)) (x0 : Nat), StrictlyInc x0 (l1 ++ l2) → StrictlyInc x0 l1 := by
      intro l1; induction l1 with
      | nil => intro _ _ _; trivial
      | cons z zs ihz => intro l2 x0 ⟨hxz, hrest⟩; exact ⟨hxz, ihz l2 z.2 hrest⟩
    have ha_lt_y : a < y := by
      have hgt : ∀ (zs : List (Nat × Nat)) (x0 : Nat), StrictlyInc x0 zs → ∀ r ∈ zs, x0 < r.2 := by
        intro zs; induction zs with
        | nil => intro _ _ _ h; simp at h
        | cons z zs' ihz =>
          intro x0 ⟨hxz, hrest⟩ r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact hxz
          · have := ihz z.2 hrest r hr'; omega
      exact hgt (l ++ [(m, y)]) a hinc (m, y) (by simp)
    exact aux l (y - 1) a ha (by omega) (hpref_l l [(m, y)] a hinc)
      (fun q hq => ⟨(hmem q (List.mem_append_left _ hq)).1, by have := hgt_l l a hinc q hq; omega⟩)

theorem mid2Aux_newCount {d_L shiftT_bj : Nat} :
    ∀ (r : List (Nat × Nat)) (cur_y cur_q : Nat),
      HitRevOk d_L cur_y r →
      planNewCount (mid2Aux d_L shiftT_bj r cur_y cur_q) + r.length = cur_y - d_L := by
  intro r
  induction r with
  | nil => intro cur_y _ _; simp [mid2Aux, planNewCount]
  | cons seg rest ih =>
    obtain ⟨m, y⟩ := seg
    intro cur_y cur_q ⟨hyL, hyc, hrest⟩
    simp only [mid2Aux, planNewCount, List.length_cons]
    have := ih (y - 1) (cur_q + 1 + m) hrest
    omega

theorem mid2Aux_len_sum {d_L shiftT_bj : Nat} :
    ∀ (r : List (Nat × Nat)) (cur_y cur_q : Nat),
      HitRevOk d_L cur_y r →
      ((mid2Aux d_L shiftT_bj r cur_y cur_q).map (fun s => s.1 + 1)).sum = cur_y - d_L + 1 := by
  intro r
  induction r with
  | nil => intro cur_y _ _; simp [mid2Aux]
  | cons seg rest ih =>
    obtain ⟨m, y⟩ := seg
    intro cur_y cur_q ⟨hyL, hyc, hrest⟩
    simp only [mid2Aux, List.map_cons, List.sum_cons]
    have := ih (y - 1) (cur_q + 1 + m) hrest
    omega

theorem mid2PermTargets_length {c_j d_L d_M : Nat} :
    ∀ (r : List (Nat × Nat)) (cur_y : Nat),
      HitRevOk d_L cur_y r →
      (mid2PermTargets c_j d_L d_M r cur_y).length + r.length = cur_y - d_L := by
  intro r
  induction r with
  | nil => intro cur_y _; simp [mid2PermTargets]
  | cons seg rest ih =>
    obtain ⟨m, y⟩ := seg
    intro cur_y ⟨hyL, hyc, hrest⟩
    simp only [mid2PermTargets, List.length_append, List.length_range', List.length_cons]
    have := ih (y - 1) hrest
    omega

theorem mid2Aux_ne_nil (d_L shiftT_bj : Nat) (r : List (Nat × Nat)) (cur_y cur_q : Nat) :
    mid2Aux d_L shiftT_bj r cur_y cur_q ≠ [] := by
  cases r <;> simp [mid2Aux]

theorem mid2Aux_getLast? (d_L shiftT_bj : Nat) (r : List (Nat × Nat)) (cur_y cur_q : Nat) :
    (mid2Aux d_L shiftT_bj r cur_y cur_q).getLast?.map Prod.snd = some shiftT_bj := by
  induction r generalizing cur_y cur_q with
  | nil => simp [mid2Aux]
  | cons seg rest ih =>
    obtain ⟨m, y⟩ := seg
    simp only [mid2Aux]
    cases hr : mid2Aux d_L shiftT_bj rest (y - 1) (cur_q + 1 + m) with
    | nil => exact absurd hr (mid2Aux_ne_nil _ _ _ _ _)
    | cons z zs =>
      rw [List.getLast?_cons_cons, ← hr]
      exact ih (y - 1) (cur_q + 1 + m)

theorem mid2Aux_strictlyInc {d_L shiftT_bj : Nat} :
    ∀ (r : List (Nat × Nat)) (a0 cur_y cur_q : Nat),
      a0 < cur_q →
      cur_q + r.length + planNewCount r ≤ shiftT_bj →
      StrictlyInc a0 (mid2Aux d_L shiftT_bj r cur_y cur_q) ∧
      (∀ seg ∈ mid2Aux d_L shiftT_bj r cur_y cur_q, seg.2 ≤ shiftT_bj) := by
  intro r
  induction r with
  | nil =>
    intro a0 cur_y cur_q h1 h2
    simp only [mid2Aux, StrictlyInc, List.mem_singleton, forall_eq, planNewCount, List.length_nil] at h2 ⊢
    exact ⟨⟨by omega, trivial⟩, le_refl _⟩
  | cons seg rest ih =>
    obtain ⟨m, y⟩ := seg
    intro a0 cur_y cur_q h1 h2
    simp only [List.length_cons, planNewCount] at h2
    obtain ⟨hinc, hle⟩ := ih cur_q (y - 1) (cur_q + 1 + m) (by omega) (by omega)
    refine ⟨⟨h1, hinc⟩, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · omega
    · exact hle q hq'

/-- Helper: every element of `mid2PermTargets c_j d_L d_M r cur_y` lies in `[c_j + (d_M - cur_y) ..< c_j + (d_M - d_L)]`
and is strictly increasing (hence `Nodup`), and is disjoint from `{c_j + (d_M - q.2) | q ∈ r}`! -/
theorem mid2PermTargets_props {c_j d_L d_M : Nat} :
    ∀ (r : List (Nat × Nat)) (cur_y : Nat),
      cur_y ≤ d_M → HitRevOk d_L cur_y r →
      (mid2PermTargets c_j d_L d_M r cur_y).Nodup ∧
      (∀ z ∈ mid2PermTargets c_j d_L d_M r cur_y,
        c_j + (d_M - cur_y) ≤ z ∧ z < c_j + (d_M - d_L) ∧
        ∀ q ∈ r, z ≠ c_j + (d_M - q.2)) := by
  intro r
  induction r with
  | nil =>
    intro cur_y hcm hok
    simp only [mid2PermTargets]
    refine ⟨List.nodup_range', ?_⟩
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hz
    exact ⟨by omega, by omega, by simp⟩
  | cons seg rest ih =>
    obtain ⟨m, y⟩ := seg
    intro cur_y hcm ⟨hyL, hyc, hrest⟩
    obtain ⟨hnd, hprops⟩ := ih (y - 1) (by omega) hrest
    simp only [mid2PermTargets]
    refine ⟨List.nodup_append.mpr ⟨List.nodup_range', hnd, ?_⟩, ?_⟩
    · intro a ha b hb heq
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp ha
      have hb1 := (hprops b hb).1
      omega
    · intro z hz
      rcases List.mem_append.mp hz with h1 | h2
      · obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp h1
        refine ⟨by omega, by omega, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · omega
        · -- `q.2 ≤ y - 1` by `HitRevOk`!
          have hq_le : ∀ (zs : List (Nat × Nat)) (cy : Nat), HitRevOk d_L cy zs → ∀ t ∈ zs, t.2 ≤ cy := by
            intro zs; induction zs with
            | nil => intro _ _ _ h; simp at h
            | cons w ws ihw =>
              intro cy ⟨_, hwc, hwr⟩ t ht
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact hwc
              · have := ihw (w.2 - 1) hwr t ht'; omega
          have := hq_le rest (y - 1) hrest q hq'
          omega
      · obtain ⟨h2a, h2b, h2c⟩ := hprops z h2
        refine ⟨by omega, h2b, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · omega
        · exact h2c q hq'

/-- Helper: `bridgePermTargets` is `Nodup`, with every element either in `[c_R ..< c_R + planNewCount hits + mt]`
OR equal to `c_j + (d_M - q.2)` for some `q ∈ hits`! -/
theorem bridgePermTargets_props {c_j d_L d_M : Nat} (hsep : c_j + (d_M - d_L) ≤ c_R_base) :
    ∀ (hits : List (Nat × Nat)) (c_R mt a0 : Nat),
      c_R_base ≤ c_R →
      StrictlyInc a0 hits →
      (∀ q ∈ hits, d_L < q.2 ∧ q.2 ≤ d_M) →
      (bridgePermTargets c_j d_M hits c_R mt).Nodup ∧
      (∀ z ∈ bridgePermTargets c_j d_M hits c_R mt,
        (c_R ≤ z ∧ z < c_R + planNewCount hits + mt) ∨
        (∃ q ∈ hits, z = c_j + (d_M - q.2))) := by
  intro hits
  induction hits with
  | nil =>
    intro c_R mt _ _ _ _
    simp only [bridgePermTargets, planNewCount]
    refine ⟨List.nodup_range', ?_⟩
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hz
    left; exact ⟨by omega, by omega⟩
  | cons seg rest ih =>
    obtain ⟨m, y⟩ := seg
    intro c_R mt a0 hcR ⟨hay, hinc⟩ hmem
    have hy := hmem (m, y) List.mem_cons_self
    obtain ⟨hnd, hprops⟩ := ih (c_R + m) mt y (by omega) hinc (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
    have hgt_rest : ∀ q ∈ rest, y < q.2 := by
      have aux : ∀ (zs : List (Nat × Nat)) (x0 : Nat), StrictlyInc x0 zs → ∀ t ∈ zs, x0 < t.2 := by
        intro zs; induction zs with
        | nil => intro _ _ _ h; simp at h
        | cons w ws ihw =>
          intro x0 ⟨h1, h2⟩ t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact h1
          · have := ihw w.2 h2 t ht'; omega
      exact aux rest y hinc
    simp only [bridgePermTargets, planNewCount]
    have hnd1 : (List.range' c_R m ++ [c_j + (d_M - y)]).Nodup := by
      refine List.nodup_append.mpr ⟨List.nodup_range', List.nodup_singleton _, ?_⟩
      intro a ha b hb heq
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp ha
      rcases List.mem_singleton.mp hb with rfl
      omega
    refine ⟨List.nodup_append.mpr ⟨hnd1, hnd, ?_⟩, ?_⟩
    · intro a ha b hb heq
      subst heq
      rcases List.mem_append.mp ha with h1 | h1
      · obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp h1
        rcases hprops _ hb with ⟨hb1, _⟩ | ⟨q, hq, heq⟩
        · omega
        · have := hmem q (List.mem_cons_of_mem _ hq); omega
      · rcases List.mem_singleton.mp h1 with rfl
        rcases hprops _ hb with ⟨hb1, _⟩ | ⟨q, hq, heq⟩
        · omega
        · have hqy := hgt_rest q hq
          have hqm := hmem q (List.mem_cons_of_mem _ hq)
          omega
    · intro z hz
      rcases List.mem_append.mp hz with h1 | h2
      · rcases List.mem_append.mp h1 with h1a | h1b
        · obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp h1a
          left; exact ⟨by omega, by omega⟩
        · rcases List.mem_singleton.mp h1b with rfl
          right; exact ⟨(m, y), List.mem_cons_self, rfl⟩
      · rcases hprops z h2 with ⟨hb1, hb2⟩ | ⟨q, hq, heq⟩
        · left; exact ⟨by omega, by omega⟩
        · right; exact ⟨q, List.mem_cons_of_mem _ hq, heq⟩

/-- Snoc decomposition of `bridgePermTargets` (for `List.reverseRecOn` induction!). -/
theorem bridgePermTargets_snoc (c_j d_M : Nat) (xs : List (Nat × Nat)) (m_last y_last c_R mt : Nat) :
    bridgePermTargets c_j d_M (xs ++ [(m_last, y_last)]) c_R mt =
      bridgePermTargets c_j d_M xs c_R m_last ++ [c_j + (d_M - y_last)] ++
        List.range' (c_R + planNewCount xs + m_last) mt := by
  induction xs generalizing c_R with
  | nil => simp [bridgePermTargets, planNewCount]
  | cons seg rest ih =>
    obtain ⟨m, y⟩ := seg
    simp only [List.cons_append, bridgePermTargets, planNewCount, ih (c_R + m), List.append_assoc]
    rw [Nat.add_assoc c_R m, Nat.add_assoc c_R (m + planNewCount rest)]

/-- `planFinalVerts` of `hits ++ [(mt, p_R)]` matches `bridgePermTargets` identically! -/
theorem planFinalVerts_bridge_eq {u_R : Nat → Vertex} {c_j d_L d_M : Nat}
    (hu_mid : ∀ k, d_L < k → k ≤ d_M → u_R k = c_j + (d_M - k)) :
    ∀ (hits : List (Nat × Nat)) (c_R p_L mt p_R : Nat),
      (∀ q ∈ hits, d_L < q.2 ∧ q.2 ≤ d_M) →
      u_R p_L :: bridgePermTargets c_j d_M hits c_R mt ++ [u_R p_R] =
        planFinalVerts u_R c_R p_L (hits ++ [(mt, p_R)]) := by
  intro hits
  induction hits with
  | nil => intro c_R p_L mt p_R _; simp [bridgePermTargets, planFinalVerts]
  | cons seg rest ih =>
    obtain ⟨m, y⟩ := seg
    intro c_R p_L mt p_R hmem
    have hy := hmem (m, y) List.mem_cons_self
    simp only [bridgePermTargets, List.cons_append, planFinalVerts, List.append_assoc,
      List.nil_append]
    rw [← hu_mid y hy.1 hy.2]
    have hrec := ih (c_R + m) y mt p_R (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
    simp only [List.cons_append] at hrec
    rw [hrec]

/-- `planFinalVerts` tail of `mid2Aux` under `φ` reconstructs `List.range' (c_j + (d_M - cur_y)) (cur_y - d_L) ++ [u_bj]`! -/
theorem planFinalVerts_mid2_map {u_T : Nat → Vertex} {φ : Vertex → Vertex}
    {c_j d_L d_M shiftT_bj : Nat} {u_bj : Vertex}
    (hφ_bj : φ (u_T shiftT_bj) = u_bj) :
    ∀ (hits : List (Nat × Nat)) (c_mid c_R a_start cur_y cur_q _ : Nat),
      cur_y ≤ d_M → HitRevOk d_L cur_y hits.reverse →
      ((List.range' c_mid (planNewCount (mid2Aux d_L shiftT_bj hits.reverse cur_y cur_q))).map φ =
        mid2PermTargets c_j d_L d_M hits.reverse cur_y) →
      (((List.range' cur_q (hits.length + planNewCount hits)).map u_T).map φ =
        (bridgePermTargets c_j d_M hits c_R 0).reverse) →
      ((planFinalVerts u_T c_mid a_start (mid2Aux d_L shiftT_bj hits.reverse cur_y cur_q)).tail).map φ =
        List.range' (c_j + (d_M - cur_y)) (cur_y - d_L) ++ [u_bj] := by
  intro hits
  refine List.reverseRecOn hits ?_ ?_
  · intro c_mid c_R a_start cur_y cur_q mt _ _ hmid _
    simp only [List.reverse_nil, mid2Aux, planFinalVerts, planNewCount, Nat.add_zero,
      List.cons_append, List.tail_cons, List.map_append, List.map_singleton, hφ_bj, mid2PermTargets] at hmid ⊢
    rw [hmid]
  · intro xs seg ih c_mid c_R a_start cur_y cur_q mt hcm hok hmid hbr
    obtain ⟨m_last, y_last⟩ := seg
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at hok hmid ⊢
    obtain ⟨hyL, hyc, hok'⟩ := hok
    simp only [mid2Aux, planFinalVerts, planNewCount] at hmid ⊢
    -- Unpack `hbr`: `bridgePermTargets c_j d_M (xs ++ [(m_last, y_last)]) c_R 0`
    -- `= bridgePermTargets c_j d_M xs c_R m_last ++ [c_j + (d_M - y_last)]`!
    -- Wait: `(xs ++ [(m_last, y_last)]).length + planNewCount (xs ++ [(m_last, y_last)])`
    -- `= 1 + m_last + (xs.length + planNewCount xs)`!
    have hbr_snoc := bridgePermTargets_snoc c_j d_M xs m_last y_last c_R 0
    simp only [List.range'_zero, List.append_nil] at hbr_snoc
    have hbr_rev : (bridgePermTargets c_j d_M (xs ++ [(m_last, y_last)]) c_R 0).reverse =
        [c_j + (d_M - y_last)] ++ (List.range' (c_R + planNewCount xs) m_last).reverse ++
          (bridgePermTargets c_j d_M xs c_R 0).reverse := by
      rw [hbr_snoc, List.reverse_append, List.reverse_singleton]
      -- Wait: `bridgePermTargets c_j d_M xs c_R m_last = bridgePermTargets c_j d_M xs c_R 0 ++ List.range' (c_R + planNewCount xs) m_last`!
      have hmt_split : ∀ (ys : List (Nat × Nat)) (c0 m0 : Nat),
          bridgePermTargets c_j d_M ys c0 m0 =
            bridgePermTargets c_j d_M ys c0 0 ++ List.range' (c0 + planNewCount ys) m0 := by
        intro ys; induction ys with
        | nil => intro c0 m0; simp [bridgePermTargets, planNewCount]
        | cons s rest ihy =>
          intro c0 m0
          simp only [bridgePermTargets, planNewCount, ihy (c0 + s.1) m0, List.append_assoc]
          congr 2; rw [Nat.add_assoc]
      rw [hmt_split xs c_R m_last, List.reverse_append, List.append_assoc]
    have hlen_tot : (xs ++ [(m_last, y_last)]).length + planNewCount (xs ++ [(m_last, y_last)]) =
        1 + m_last + (xs.length + planNewCount xs) := by
      simp [planNewCount_append, planNewCount]; omega
    rw [hlen_tot, hbr_rev] at hbr
    -- Extract `φ (u_T cur_q) = c_j + (d_M - y_last)` (index 0 of `hbr`!)
    have hφ_curq : φ (u_T cur_q) = c_j + (d_M - y_last) := by
      have h0 := congrArg List.head! hbr
      have h1 : 1 + m_last + (xs.length + planNewCount xs) = (m_last + (xs.length + planNewCount xs)) + 1 := by omega
      rw [h1, List.range'_succ] at h0
      simpa using h0
    -- Extract the remaining suffix of `hbr` starting at `cur_q + 1 + m_last`!
    have hbr_tail : ((List.range' (cur_q + 1 + m_last) (xs.length + planNewCount xs)).map u_T).map φ =
        (bridgePermTargets c_j d_M xs c_R 0).reverse := by
      have hdrop := congrArg (List.drop (1 + m_last)) hbr
      have hrng_sp : List.range' cur_q (1 + m_last + (xs.length + planNewCount xs)) =
          List.range' cur_q (1 + m_last) ++ List.range' (cur_q + 1 + m_last) (xs.length + planNewCount xs) := by
        conv_lhs => rw [← List.range'_append]
        simp only [Nat.one_mul, Nat.add_assoc]
      rw [hrng_sp, List.map_append, List.map_append,
          List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp), List.nil_append] at hdrop
      have hrhs_drop : ([c_j + (d_M - y_last)] ++ (List.range' (c_R + planNewCount xs) m_last).reverse ++
          (bridgePermTargets c_j d_M xs c_R 0).reverse).drop (1 + m_last) =
          (bridgePermTargets c_j d_M xs c_R 0).reverse := by
        rw [List.drop_append_of_le_length (by simp [Nat.add_comm]),
            List.drop_eq_nil_of_le (by simp [Nat.add_comm]), List.nil_append]
      rw [hrhs_drop] at hdrop
      exact hdrop
    -- Split `hmid` into the first `cur_y - y_last` elements and the rest!
    have hmid_sp : List.range' c_mid ((cur_y - y_last) + planNewCount (mid2Aux d_L shiftT_bj xs.reverse (y_last - 1) (cur_q + 1 + m_last))) =
        List.range' c_mid (cur_y - y_last) ++
          List.range' (c_mid + (cur_y - y_last)) (planNewCount (mid2Aux d_L shiftT_bj xs.reverse (y_last - 1) (cur_q + 1 + m_last))) := by
      rw [← List.range'_append, Nat.one_mul]
    simp only [mid2PermTargets] at hmid
    rw [hmid_sp, List.map_append] at hmid
    have hmid1 : (List.range' c_mid (cur_y - y_last)).map φ = List.range' (c_j + (d_M - cur_y)) (cur_y - y_last) := by
      have ht := congrArg (List.take (cur_y - y_last)) hmid
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
          List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at ht
      exact ht
    have hmid2 : (List.range' (c_mid + (cur_y - y_last)) (planNewCount (mid2Aux d_L shiftT_bj xs.reverse (y_last - 1) (cur_q + 1 + m_last)))).map φ =
        mid2PermTargets c_j d_L d_M xs.reverse (y_last - 1) := by
      have hd := congrArg (List.drop (cur_y - y_last)) hmid
      rw [List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp), List.nil_append,
          List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp), List.nil_append] at hd
      exact hd
    have hrec := ih (c_mid + (cur_y - y_last)) c_R cur_q (y_last - 1) (cur_q + 1 + m_last) m_last
      (by omega) hok' hmid2 hbr_tail
    have hhead_rec : planFinalVerts u_T (c_mid + (cur_y - y_last)) cur_q (mid2Aux d_L shiftT_bj xs.reverse (y_last - 1) (cur_q + 1 + m_last)) =
        u_T cur_q :: (planFinalVerts u_T (c_mid + (cur_y - y_last)) cur_q (mid2Aux d_L shiftT_bj xs.reverse (y_last - 1) (cur_q + 1 + m_last))).tail := by
      cases hq : mid2Aux d_L shiftT_bj xs.reverse (y_last - 1) (cur_q + 1 + m_last) with
      | nil => exact absurd hq (mid2Aux_ne_nil _ _ _ _ _)
      | cons _ _ => simp [planFinalVerts]
    simp only [List.cons_append, List.tail_cons, List.map_append]
    rw [hmid1, hhead_rec, List.map_cons, hφ_curq, hrec]
    -- Combine `range' (c_j + (d_M - cur_y)) (cur_y - y_last) ++ [c_j + (d_M - y_last)] ++ range' (c_j + (d_M - (y_last - 1))) (y_last - 1 - d_L)`!
    have hcomb : List.range' (c_j + (d_M - cur_y)) (cur_y - y_last) ++
        ((c_j + (d_M - y_last)) :: (List.range' (c_j + (d_M - (y_last - 1))) (y_last - 1 - d_L) ++ [u_bj])) =
        List.range' (c_j + (d_M - cur_y)) (cur_y - d_L) ++ [u_bj] := by
      have h1 : List.range' (c_j + (d_M - cur_y)) (cur_y - d_L) =
          List.range' (c_j + (d_M - cur_y)) (cur_y - y_last) ++
          [c_j + (d_M - y_last)] ++
          List.range' (c_j + (d_M - (y_last - 1))) (y_last - 1 - d_L) := by
        have hlen : cur_y - d_L = (cur_y - y_last) + (1 + (y_last - 1 - d_L)) := by omega
        have heq1 : c_j + (d_M - cur_y) + (cur_y - y_last) = c_j + (d_M - y_last) := by omega
        have heq2 : c_j + (d_M - y_last) + 1 = c_j + (d_M - (y_last - 1)) := by omega
        rw [hlen, ← List.range'_append, ← List.range'_append]
        simp only [Nat.one_mul, List.range'_one, List.append_assoc, heq1, heq2]
      rw [h1, List.append_assoc, List.append_assoc, List.singleton_append]
    exact hcomb

/-- **Unified Residual-Face Bijection**: EVERY residual face of `mid2Aux` under `φ` is `cong` to
the matching residual face of `planResidFaces u_R c_R p_L (hits ++ [(mt, r_end)])` (in exact reverse order)! -/
theorem planResidFaces_mid2_forall2 {u_R u_T : Nat → Vertex} {φ : Vertex → Vertex}
    {c_j d_L d_M shiftT_bj : Nat}
    (hu_mid : ∀ k, d_L < k → k ≤ d_M → u_R k = c_j + (d_M - k)) :
    ∀ (hits : List (Nat × Nat)) (c_mid c_R p_L a_start cur_y cur_q mt r_end : Nat),
      p_L ≤ d_L → d_L ≤ cur_y → cur_y ≤ d_M → cur_y < r_end →
      a_start < cur_q → cur_q ≤ shiftT_bj →
      cur_q - a_start = (r_end - cur_y) + mt →
      StrictlyInc p_L (hits ++ [(mt, r_end)]) →
      (∀ q ∈ hits, d_L < q.2 ∧ q.2 ≤ cur_y) →
      ((List.range' c_mid (planNewCount (mid2Aux d_L shiftT_bj hits.reverse cur_y cur_q))).map φ =
        mid2PermTargets c_j d_L d_M hits.reverse cur_y) →
      (((List.range' a_start (cur_q - a_start)).map u_T).map φ =
        (List.range' (cur_y + 1) (r_end - cur_y)).map u_R ++ (List.range' (c_R + planNewCount hits) mt).reverse) →
      (((List.range' cur_q (hits.length + planNewCount hits)).map u_T).map φ =
        (bridgePermTargets c_j d_M hits c_R 0).reverse) →
      (((List.range' (cur_q + hits.length + planNewCount hits) (d_L - p_L + 1)).map u_T).map φ =
        (List.range' p_L (d_L - p_L + 1)).map u_R) →
      shiftT_bj = cur_q + hits.length + planNewCount hits + (d_L - p_L) →
      List.Forall₂ (fun r1 r2 => r1.isFinal = r2.isFinal ∧ cong (r1.vertices.map φ) r2.vertices)
        (planResidFaces u_T c_mid a_start (mid2Aux d_L shiftT_bj hits.reverse cur_y cur_q))
        (planResidFaces u_R c_R p_L (hits ++ [(mt, r_end)])).reverse := by
  intro hits
  refine List.reverseRecOn hits ?_ ?_
  · -- Base case: `hits = []`!
    intro c_mid c_R p_L a_start cur_y cur_q mt r_end hpL hdLc hcm hcr haq hqbj hqa _ _ hmid harc_tail _ harc_end hbj_eq
    simp only [List.reverse_nil, List.nil_append, mid2Aux, planResidFaces, planNewCount,
      Nat.add_zero, List.length_nil] at hmid harc_tail harc_end hbj_eq ⊢
    -- Compare skip conditions: `(cur_y - d_L == 0 && shiftT_bj == a_start + 1)` vs `(mt == 0 && r_end == p_L + 1)`!
    have hcond : (cur_y - d_L == 0 && shiftT_bj == a_start + 1) = (mt == 0 && r_end == p_L + 1) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, beq_iff_eq]
      omega
    rw [hcond]
    by_cases hsk : (mt == 0 && r_end == p_L + 1) = true
    · simp only [hsk, ↓reduceIte, List.reverse_nil, List.Forall₂.nil]
    · simp only [hsk, Bool.false_eq_true, ↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append]
      refine List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil
      simp only [List.map_append, List.map_reverse, hmid]
      -- Compute `(mid2PermTargets c_j d_L d_M [] cur_y).reverse = (List.range' (d_L + 1) (cur_y - d_L)).map u_R`!
      have hmid_rev : (mid2PermTargets c_j d_L d_M [] cur_y).reverse =
          (List.range' (d_L + 1) (cur_y - d_L)).map u_R := by
        simp only [mid2PermTargets]
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.length_map, List.length_range'] at hi2
          rw [List.getElem_reverse, List.getElem_range', List.getElem_map, List.getElem_range',
              hu_mid (d_L + 1 + 1 * i) (by omega) (by omega)]
          simp only [List.length_range']
          omega
      -- Split `range' a_start (shiftT_bj - a_start + 1)` at `cur_q`!
      have harc_sp : List.range' a_start (shiftT_bj - a_start + 1) =
          List.range' a_start (cur_q - a_start) ++ List.range' cur_q (d_L - p_L + 1) := by
        have h1 : shiftT_bj - a_start + 1 = (cur_q - a_start) + (d_L - p_L + 1) := by omega
        conv_lhs => rw [h1, ← List.range'_append]
        simp only [Nat.one_mul]; congr 2; omega
      rw [hmid_rev, harc_sp, List.map_append, List.map_append, harc_tail, harc_end]
      have hmerge : (List.range' (d_L + 1) (cur_y - d_L)).map u_R ++ (List.range' (cur_y + 1) (r_end - cur_y)).map u_R =
          (List.range' (d_L + 1) (r_end - d_L)).map u_R := by
        rw [← List.map_append]
        congr 1
        have h1 : r_end - d_L = (cur_y - d_L) + (r_end - cur_y) := by omega
        conv_rhs => rw [h1, ← List.range'_append]
        simp only [Nat.one_mul]; congr 2; omega
      have hrhs_sp : (List.range' p_L (r_end - p_L + 1)).map u_R =
          (List.range' p_L (d_L - p_L + 1)).map u_R ++ (List.range' (d_L + 1) (r_end - d_L)).map u_R := by
        rw [← List.map_append]
        congr 1
        have h1 : r_end - p_L + 1 = (d_L - p_L + 1) + (r_end - d_L) := by omega
        conv_lhs => rw [h1, ← List.range'_append]
        simp only [Nat.one_mul]; congr 2; omega
      rw [hrhs_sp, ← List.append_assoc, ← List.append_assoc, hmerge,
          List.append_assoc ((List.range' (d_L + 1) (r_end - d_L)).map u_R),
          ← List.append_assoc ((List.range' c_R mt).reverse)]
      exact cong_append_comm _ _
  · -- Inductive step: `hits = xs ++ [(m_last, y_last)]`!
    intro xs seg ih c_mid c_R p_L a_start cur_y cur_q mt r_end hpL hdLc hcm hcr haq hqbj hqa
      hinc hmem hmid harc_tail hbr harc_end hbj_eq
    obtain ⟨m_last, y_last⟩ := seg
    have hy_b : d_L < y_last ∧ y_last ≤ cur_y := hmem (m_last, y_last) (by simp)
    -- Split `planResidFaces u_R c_R p_L ((xs ++ [(m_last, y_last)]) ++ [(mt, r_end)])`!
    have hres_R_sp : planResidFaces u_R c_R p_L ((xs ++ [(m_last, y_last)]) ++ [(mt, r_end)]) =
        planResidFaces u_R c_R p_L (xs ++ [(m_last, y_last)]) ++
        planResidFaces u_R (c_R + planNewCount xs + m_last) y_last [(mt, r_end)] := by
      rw [planResidFaces_append]
      have hgl : (xs ++ [(m_last, y_last)]).getLast? = some (m_last, y_last) := by simp
      rw [hgl]; dsimp only
      simp only [planNewCount_append, planNewCount, Nat.add_zero, Nat.add_assoc]
    rw [hres_R_sp, List.reverse_append]
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at hmid ⊢
    simp only [mid2Aux, planNewCount] at hmid
    have hmt_split : ∀ (ys : List (Nat × Nat)) (c0 m0 : Nat),
        bridgePermTargets c_j d_M ys c0 m0 =
          bridgePermTargets c_j d_M ys c0 0 ++ List.range' (c0 + planNewCount ys) m0 := by
      intro ys; induction ys with
      | nil => intro c0 m0; simp [bridgePermTargets, planNewCount]
      | cons s rest ihy =>
        intro c0 m0
        simp only [bridgePermTargets, planNewCount, ihy (c0 + s.1) m0, List.append_assoc]
        congr 2; rw [Nat.add_assoc]
    have hbr_rev : (bridgePermTargets c_j d_M (xs ++ [(m_last, y_last)]) c_R 0).reverse =
        [u_R y_last] ++ (List.range' (c_R + planNewCount xs) m_last).reverse ++
          (bridgePermTargets c_j d_M xs c_R 0).reverse := by
      have h1 := bridgePermTargets_snoc c_j d_M xs m_last y_last c_R 0
      simp only [List.range'_zero, List.append_nil] at h1
      rw [h1, List.reverse_append, List.reverse_singleton, hmt_split xs c_R m_last,
          List.reverse_append, List.append_assoc, hu_mid y_last hy_b.1 (by omega)]
    have hlen_tot : (xs ++ [(m_last, y_last)]).length + planNewCount (xs ++ [(m_last, y_last)]) =
        1 + m_last + (xs.length + planNewCount xs) := by
      simp [planNewCount_append, planNewCount]; omega
    rw [hlen_tot, hbr_rev] at hbr
    have hrng_br : List.range' cur_q (1 + m_last + (xs.length + planNewCount xs)) =
        List.range' cur_q (1 + m_last) ++ List.range' (cur_q + 1 + m_last) (xs.length + planNewCount xs) := by
      rw [← List.range'_append, Nat.one_mul, Nat.add_assoc]
    have hbr_head : ((List.range' cur_q (1 + m_last)).map u_T).map φ =
        [u_R y_last] ++ (List.range' (c_R + planNewCount xs) m_last).reverse := by
      have ht := congrArg (List.take (1 + m_last)) hbr
      rw [hrng_br, List.map_append, List.map_append,
          List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
          List.take_append_of_le_length (by simp [Nat.add_comm]), List.take_of_length_le (by simp [Nat.add_comm])] at ht
      exact ht
    have hφ_curq : φ (u_T cur_q) = u_R y_last := by
      have h0 := congrArg List.head! hbr_head
      have h1 : 1 + m_last = m_last + 1 := by omega
      rw [h1, List.range'_succ] at h0
      simpa using h0
    have hbr_tail : ((List.range' (cur_q + 1 + m_last) (xs.length + planNewCount xs)).map u_T).map φ =
        (bridgePermTargets c_j d_M xs c_R 0).reverse := by
      have hd := congrArg (List.drop (1 + m_last)) hbr
      rw [hrng_br, List.map_append, List.map_append,
          List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp), List.nil_append,
          List.drop_append_of_le_length (by simp [Nat.add_comm]), List.drop_eq_nil_of_le (by simp [Nat.add_comm]), List.nil_append] at hd
      exact hd
    have hmid_sp : List.range' c_mid ((cur_y - y_last) + planNewCount (mid2Aux d_L shiftT_bj xs.reverse (y_last - 1) (cur_q + 1 + m_last))) =
        List.range' c_mid (cur_y - y_last) ++
          List.range' (c_mid + (cur_y - y_last)) (planNewCount (mid2Aux d_L shiftT_bj xs.reverse (y_last - 1) (cur_q + 1 + m_last))) := by
      rw [← List.range'_append, Nat.one_mul]
    simp only [mid2PermTargets] at hmid
    rw [hmid_sp, List.map_append] at hmid
    have hmid1 : (List.range' c_mid (cur_y - y_last)).map φ = List.range' (c_j + (d_M - cur_y)) (cur_y - y_last) := by
      have ht := congrArg (List.take (cur_y - y_last)) hmid
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
          List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at ht
      exact ht
    have hmid2 : (List.range' (c_mid + (cur_y - y_last)) (planNewCount (mid2Aux d_L shiftT_bj xs.reverse (y_last - 1) (cur_q + 1 + m_last)))).map φ =
        mid2PermTargets c_j d_L d_M xs.reverse (y_last - 1) := by
      have hd := congrArg (List.drop (cur_y - y_last)) hmid
      rw [List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp), List.nil_append,
          List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp), List.nil_append] at hd
      exact hd
    have hinc_pref : StrictlyInc p_L (xs ++ [(m_last, y_last)]) := by
      have aux : ∀ (l1 l2 : List (Nat × Nat)) (x0 : Nat), StrictlyInc x0 (l1 ++ l2) → StrictlyInc x0 l1 := by
        intro l1; induction l1 with
        | nil => intro _ _ _; trivial
        | cons z zs ihz => intro l2 x0 ⟨h1, h2⟩; exact ⟨h1, ihz l2 z.2 h2⟩
      exact aux (xs ++ [(m_last, y_last)]) [(mt, r_end)] p_L (by simpa [List.append_assoc] using hinc)
    have hmem_xs : ∀ q ∈ xs, d_L < q.2 ∧ q.2 ≤ y_last - 1 := by
      intro q hq
      refine ⟨(hmem q (List.mem_append_left _ hq)).1, ?_⟩
      have hlt : ∀ (l1 : List (Nat × Nat)) (x0 : Nat), StrictlyInc x0 (l1 ++ [(m_last, y_last)]) → ∀ r ∈ l1, r.2 < y_last := by
        intro l1; induction l1 with
        | nil => intro _ _ _ h; simp at h
        | cons z zs ihz =>
          intro x0 ⟨_, hrest⟩ r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · have hgt : ∀ (zs' : List (Nat × Nat)) (u0 : Nat), StrictlyInc u0 zs' → ∀ w ∈ zs', u0 < w.2 := by
              intro zs'; induction zs' with
              | nil => intro _ _ _ h; simp at h
              | cons w ws ihw =>
                intro u0 ⟨h1, h2⟩ t ht
                rcases List.mem_cons.mp ht with rfl | ht'
                · exact h1
                · have := ihw w.2 h2 t ht'; omega
            exact hgt (zs ++ [(m_last, y_last)]) r.2 hrest (m_last, y_last) (by simp)
          · exact ihz z.2 hrest r hr'
      have := hlt xs p_L hinc_pref q hq; omega
    -- Recursive call `ih`!
    have hrec := ih (c_mid + (cur_y - y_last)) c_R p_L cur_q (y_last - 1) (cur_q + 1 + m_last) m_last y_last
      hpL (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hinc_pref hmem_xs hmid2
      (by
        have h1 : cur_q + 1 + m_last - cur_q = 1 + m_last := by omega
        have h2 : y_last - 1 + 1 = y_last := by omega
        have h3 : y_last - (y_last - 1) = 1 := by omega
        rw [h1, h2, h3, List.range'_one, List.map_singleton]
        exact hbr_head)
      hbr_tail
      (by
        have h1 : cur_q + 1 + m_last + xs.length + planNewCount xs =
            cur_q + (xs ++ [(m_last, y_last)]).length + planNewCount (xs ++ [(m_last, y_last)]) := by
          simp [planNewCount_append, planNewCount]; omega
        rw [h1]; exact harc_end)
      (by simp [planNewCount_append, planNewCount] at hbj_eq ⊢; omega)
    -- Now compare the head step `(cur_y - y_last, cur_q)` of `mid2Aux` with the last step `(mt, r_end)` of `bridge_R`!
    simp only [mid2Aux, planResidFaces]
    have hcond : (cur_y - y_last == 0 && cur_q == a_start + 1) = (mt == 0 && r_end == y_last + 1) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, beq_iff_eq]
      omega
    rw [hcond]
    by_cases hsk : (mt == 0 && r_end == y_last + 1) = true
    · simp only [hsk, ↓reduceIte, List.reverse_nil, List.nil_append]
      exact hrec
    · simp only [hsk, Bool.false_eq_true, ↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
      refine List.Forall₂.cons ⟨rfl, ?_⟩ hrec
      simp only [List.map_append, List.map_reverse, hmid1]
      have hmid1_rev : (List.range' (c_j + (d_M - cur_y)) (cur_y - y_last)).reverse =
          (List.range' (y_last + 1) (cur_y - y_last)).map u_R := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.length_map, List.length_range'] at hi2
          rw [List.getElem_reverse, List.getElem_range', List.getElem_map, List.getElem_range',
              hu_mid (y_last + 1 + 1 * i) (by omega) (by omega)]
          simp only [List.length_range']
          omega
      have harc_sp : List.range' a_start (cur_q - a_start + 1) =
          List.range' a_start (cur_q - a_start) ++ [cur_q] := by
        conv_lhs => rw [← List.range'_append]
        simp only [List.range'_one, Nat.one_mul]
        congr 2; omega
      have hpn_eq : planNewCount (xs ++ [(m_last, y_last)]) = planNewCount xs + m_last := by
        simp [planNewCount_append, planNewCount]
      rw [hmid1_rev, harc_sp, List.map_append, List.map_append, List.map_singleton, List.map_singleton,
          harc_tail, hφ_curq, hpn_eq, ← Nat.add_assoc]
      have hmerge : (List.range' (y_last + 1) (cur_y - y_last)).map u_R ++
          (List.range' (cur_y + 1) (r_end - cur_y)).map u_R =
          (List.range' (y_last + 1) (r_end - y_last)).map u_R := by
        rw [← List.map_append]
        congr 1
        have h1 : r_end - y_last = (cur_y - y_last) + (r_end - cur_y) := by omega
        conv_rhs => rw [h1, ← List.range'_append]
        simp only [Nat.one_mul]; congr 2; omega
      have hrhs_sp : (List.range' y_last (r_end - y_last + 1)).map u_R =
          [u_R y_last] ++ (List.range' (y_last + 1) (r_end - y_last)).map u_R := by
        have h1 : r_end - y_last + 1 = 1 + (r_end - y_last) := by omega
        rw [h1, ← List.range'_append, List.range'_one, List.map_append, List.map_singleton]
      rw [hrhs_sp, ← List.append_assoc, ← List.append_assoc, hmerge,
          List.append_assoc ((List.range' (y_last + 1) (r_end - y_last)).map u_R),
          ← List.append_assoc ((List.range' (c_R + planNewCount xs + m_last) mt).reverse)]
      exact cong_append_comm _ _

/-! ### Section 3: Lemma 3 — Commuting Nested Subdivisions (`commute_nested_face`) -/

/-- If `f.vertices.Nodup`, `cong f.vertices l`, `l ≠ []`, and `l.head! = v`, then
`f.nextVertices k v = l[k]` for all `k < l.length`! -/
theorem nextVertices_eq_getElem_of_cong_head {f : Face} {l : List Vertex} {v : Vertex}
    (hd : f.vertices.Nodup) (hc : cong f.vertices l) (hne : l ≠ []) (hhd : l.head! = v) :
    ∀ {k : Nat} (hk : k < l.length), f.nextVertices k v = l[k]'hk := by
  have hnd : l.Nodup := (cong_distinct hc).mp hd
  intro k
  induction k with
  | zero =>
    intro hk
    cases l with
    | nil => exact absurd rfl hne
    | cons x xs => simp only [List.head!_cons] at hhd; exact hhd.symm
  | succ j ih =>
    intro hk
    have hj : j < l.length := by omega
    have hprev := ih hj
    show f.nextVertex (f.nextVertices j v) = l[j + 1]'hk
    rw [hprev]
    have hmem_l : l[j]'hj ∈ l := List.getElem_mem hj
    have hmem_f : l[j]'hj ∈ f.vertices := (cong_mem hc).mpr hmem_l
    have hc' : cong f.vertices (Face.mk l false).vertices := hc
    rw [← nextVertex_of_cong hd hc' hmem_f]
    show nextElem l l.head! (l[j]'hj) = l[j + 1]'hk
    set x := l[j]'hj
    set y := l[j + 1]'hk
    have hsp : l = l.take j ++ [x, y] ++ l.drop (j + 2) := by
      have h1 := (List.take_append_drop j l).symm
      have h2 : l.drop j = x :: l.drop (j + 1) := List.drop_eq_getElem_cons hj
      have h3 : l.drop (j + 1) = y :: l.drop (j + 2) := List.drop_eq_getElem_cons hk
      rw [h2, h3] at h1
      simpa [List.append_assoc] using h1
    have hnot : x ∉ l.take j := by
      intro hm
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hm
      simp only [List.length_take] at hi
      rw [List.getElem_take] at heq
      have := (List.Nodup.getElem_inj_iff hnd).mp heq
      omega
    conv_lhs => rw [hsp]
    rw [List.append_assoc, nextElem_append hnot]
    simp [nextElem]

/-- Helper: every chord in `planChords a0 (mid2Aux d_L shiftT_bj r cur_y cur_q)` has either
an endpoint inside `[cur_q ..< shiftT_bj]` (which is a new vertex in `ws_bridge`!) OR `r = []`! -/
theorem planChords_mid2Aux_mem {d_L shiftT_bj : Nat} :
    ∀ (r : List (Nat × Nat)) (a0 cur_y cur_q : Nat) (p : Nat × Nat),
      p ∈ planChords a0 (mid2Aux d_L shiftT_bj r cur_y cur_q) →
      (r = [] ∧ cur_y - d_L = 0 ∧ p = (a0, shiftT_bj)) ∨
      (cur_q ≤ p.1 ∧ p.1 < cur_q + r.length + planNewCount r) ∨
      (cur_q ≤ p.2 ∧ p.2 < cur_q + r.length + planNewCount r) := by
  intro r
  induction r with
  | nil =>
    intro a0 cur_y cur_q p hp
    simp only [mid2Aux, planChords, List.append_nil] at hp
    cases h0 : cur_y - d_L with
    | zero =>
      rw [h0] at hp
      rcases List.mem_singleton.mp hp with rfl
      left; exact ⟨rfl, rfl, rfl⟩
    | succ _ => rw [h0] at hp; simp at hp
  | cons seg rest ih =>
    obtain ⟨m, y⟩ := seg
    intro a0 cur_y cur_q p hp
    simp only [mid2Aux, planChords, List.mem_append] at hp
    rcases hp with h1 | h2
    · cases h0 : cur_y - y with
      | zero =>
        rw [h0] at h1
        rcases List.mem_singleton.mp h1 with rfl
        right; right
        simp only [List.length_cons, planNewCount]; omega
      | succ _ => rw [h0] at h1; simp at h1
    · rcases ih cur_q (y - 1) (cur_q + 1 + m) p h2 with ⟨hr0, _, rfl⟩ | h2a | h2b
      · right; left; simp only [List.length_cons, planNewCount]; omega
      · right; left; simp only [List.length_cons, planNewCount]; omega
      · right; right; simp only [List.length_cons, planNewCount]; omega

private theorem planNewCount_reverse (l : List (Nat × Nat)) :
    planNewCount l.reverse = planNewCount l := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    rcases q with ⟨m, b⟩
    rw [List.reverse_cons, planNewCount_append, ih]
    simp [planNewCount, Nat.add_comm]

private theorem zone_contra_hi {aj bj a' b' c' d' : Nat}
    (hab : a' < b') (hz : b' ≤ aj ∨ bj ≤ a' ∨ (a' = aj ∧ b' = bj))
    (hc : aj < c' ∧ c' ≤ bj) (hd : aj < d' ∧ d' ≤ bj)
    (hp : (a' = c' ∧ b' = d') ∨ (a' = d' ∧ b' = c')) : False := by omega

private theorem zone_contra_lo {aj bj a' b' c' d' : Nat}
    (hab : a' < b') (hz : b' ≤ aj ∨ bj ≤ a' ∨ (a' = aj ∧ b' = bj))
    (hc : aj ≤ c' ∧ c' < bj) (hd : aj ≤ d' ∧ d' < bj)
    (hp : (a' = c' ∧ b' = d') ∨ (a' = d' ∧ b' = c')) : False := by omega

private theorem zone_bridge_eq {aj bj a' b' a_L a_R : Nat}
    (hab : a' < b') (hz : b' ≤ aj ∨ bj ≤ a' ∨ (a' = aj ∧ b' = bj))
    (hL : aj < a_L ∧ a_L ≤ bj) (hR : aj ≤ a_R ∧ a_R < bj)
    (hp : (a' = a_L ∧ b' = a_R) ∨ (a' = a_R ∧ b' = a_L)) :
    a_L = bj ∧ a_R = aj ∧ a' = aj ∧ b' = bj := by omega

private theorem forall₂_mem_left {α β : Type _} {P : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ P l₁ l₂) : ∀ a ∈ l₁, ∃ b ∈ l₂, P a b := by
  induction h with
  | nil => intro _ ha; cases ha
  | cons hab _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hp⟩ := ih x hx'
      exact ⟨b, List.mem_cons_of_mem _ hb, hp⟩

private theorem forall₂_mem_right {α β : Type _} {P : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ P l₁ l₂) : ∀ b ∈ l₂, ∃ a ∈ l₁, P a b := by
  induction h with
  | nil => intro _ hb; cases hb
  | cons hab _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hp⟩ := ih y hy'
      exact ⟨a, List.mem_cons_of_mem _ ha, hp⟩

set_option maxHeartbeats 3000000 in
/-- **Lemma 3 (Sub-case 2b)**: Commuting a `generatePolygon` step on `f` (at `v₀`) with a
subsequent step on one of its residual non-final faces `R` (at `v = f.nextVertices s v₀`,
where `s` lies inside the non-skipped segment `(mj, bj)` of `steps₀` producing `R`). -/
theorem commute_nested_face {p : Nat} {H H₁ H₂ : Graph} {f R : Face} {v₀ : Vertex}
    {n₀ n_R s aj bj mj : Nat} {steps₀ pref₀ suff₀ : List (Nat × Nat)}
    (pl : inv H) (hf : f ∈ nonFinals H) (hv₀ : v₀ ∈ f.vertices)
    (hn₀ : 3 ≤ n₀) (hn₀_ub : n₀ < 4 + p) (hn_R : 3 ≤ n_R) (hn_R_ub : n_R < 4 + p)
    (hval₀ : ValidPlan f.vertices.length 0 steps₀) (hlen₀ : planLen steps₀ = n₀)
    (hndup₀ : containsDuplicateEdge H f v₀ (enumOfPlan steps₀) = false)
    (hH₁ : H₁ = subdivFace H f (indexToVertexList f v₀ (enumOfPlan steps₀)))
    (hsplit₀ : steps₀ = pref₀ ++ (mj, bj) :: suff₀)
    (hs_gt : aj < s) (hs_le : s ≤ bj) (hbj_lt : bj < f.vertices.length)
    (hp0 : pref₀ = [] → aj = 0)
    (hpne : pref₀ ≠ [] → pref₀.getLast?.map Prod.snd = some aj)
    (hs0_suff : suff₀ = [] → bj = f.vertices.length - 1)
    (hsne_suff : suff₀ ≠ [] → ValidPlan f.vertices.length bj suff₀ ∧ bj ≤ f.vertices.length - 2)
    (hinc₀_pref : StrictlyInc 0 (pref₀ ++ [(mj, bj)]))
    (hnskip : ¬ (mj = 0 ∧ bj = aj + 1))
    (hR_eq : R = Face.mk ((List.range' (H.countVertices + planNewCount pref₀) mj).reverse ++
        (List.range' aj (bj - aj + 1)).map (fun k => f.nextVertices k v₀)) false)
    (hH₂ : H₂ ∈ generatePolygon n_R (f.nextVertices s v₀) R H₁) :
    ∃ H₁' ∈ generatePolygon n_R (f.nextVertices s v₀) f H,
    ∃ H₂' ∈ next_plane0 p H₁',
      PartialIso H₂' H₂ := by
  set L := f.vertices.length
  set u := fun k => f.nextVertices k v₀
  set v := u s
  set u' := fun k => f.nextVertices k v
  set n := H.countVertices
  set M_pref₀ := planNewCount pref₀
  set M_suff₀ := planNewCount suff₀
  set c_j := n + M_pref₀
  set M₀ := planNewCount steps₀
  have hM₀_eq : M₀ = M_pref₀ + mj + M_suff₀ := by
    rw [show M₀ = planNewCount (pref₀ ++ (mj, bj) :: suff₀) by rw [← hsplit₀],
        planNewCount_append, planNewCount]; omega
  have hfg : f ∈ H.faces := (List.mem_filter.mp hf).1
  have hmgp := inv_mgp pl
  have hd : f.vertices.Nodup := minGraphProps3 hmgp hfg
  have hL : 3 ≤ L := mgp_vertices3 hmgp hfg
  have hv : v ∈ f.vertices := nextVertices_mem hv₀ s
  have hu_lt : ∀ k, u k < n := fun k => minGraphProps9' hmgp hfg (nextVertices_mem hv₀ k)
  -- `H₁ ∈ next_plane0 p H` and `pl₁ : inv H₁`!
  have hH₁_gen : H₁ ∈ generatePolygon n₀ v₀ f H := by
    rw [hH₁]; unfold generatePolygon
    simp only [List.mem_map, List.mem_filter]
    exact ⟨indexToVertexList f v₀ (enumOfPlan steps₀),
      ⟨enumOfPlan steps₀, ⟨mem_enumerator_of_plan hn₀ hL hval₀ hlen₀, by simp [hndup₀]⟩, rfl⟩, rfl⟩
  have hstep1 : H₁ ∈ next_plane0 p H := in_next_plane0I hH₁_gen hf hv₀ hn₀ hn₀_ub
  have pl₁ : inv H₁ := inv_inv_next_plane0 H H₁ hstep1 pl
  have hmgp₁ := inv_mgp pl₁
  -- Spec of `H₁` and membership of `R ∈ nonFinals H₁`!
  obtain ⟨hc_H₁, hfwd_H₁, hbwd_H₁, hres_H₁, hfn_H₁⟩ := subdivFace_plan_spec pl hf hv₀ hval₀ (by omega)
  rw [← hH₁] at hc_H₁ hfwd_H₁ hbwd_H₁ hres_H₁ hfn_H₁
  have hpref₀_none : pref₀.getLast? = none → aj = 0 := fun h => hp0 (List.getLast?_eq_none_iff.mp h)
  have hpref₀_some : ∀ seg, pref₀.getLast? = some seg → seg.2 = aj := by
    intro seg hgl
    have hne : pref₀ ≠ [] := fun e => by rw [e] at hgl; simp at hgl
    have h1 := hpne hne
    rw [hgl, Option.map_some, Option.some.injEq] at h1
    exact h1
  have hres₀_split : planResidFaces u n 0 steps₀ =
      planResidFaces u n 0 pref₀ ++ R :: planResidFaces u (c_j + mj) bj suff₀ := by
    rw [hsplit₀, planResidFaces_append]
    have hnskip_b : (mj == 0 && bj == aj + 1) = false := by
      cases hm : (mj == 0 && bj == aj + 1) with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        exact absurd hm hnskip
    have hstep_R : planResidFaces u c_j aj ((mj, bj) :: suff₀) =
        R :: planResidFaces u (c_j + mj) bj suff₀ := by
      rw [planResidFaces, hnskip_b, if_neg (by simp), hR_eq]
    cases hgl : pref₀.getLast? with
    | none => dsimp only; rw [hpref₀_none hgl] at hstep_R; exact congrArg (planResidFaces u n 0 pref₀ ++ ·) hstep_R
    | some seg => dsimp only; rw [hpref₀_some seg hgl]; exact congrArg (planResidFaces u n 0 pref₀ ++ ·) hstep_R
  have hR_res : R ∈ planResidFaces u n 0 steps₀ := by rw [hres₀_split]; simp
  have hR_H₁ : R ∈ H₁.faces := hres_H₁ R hR_res
  have hR_nf_b : R.isFinal = false := by rw [hR_eq]
  have hR_nf : R ∈ nonFinals H₁ := List.mem_filter.mpr ⟨hR_H₁, by simp [Face.final, hR_nf_b]⟩
  have hd_R : R.vertices.Nodup := minGraphProps3 hmgp₁ hR_H₁
  have hL_R_eq : R.vertices.length = mj + (bj - aj + 1) := by rw [hR_eq]; simp
  set L_R := R.vertices.length
  have hL_R3 : 3 ≤ L_R := mgp_vertices3 hmgp₁ hR_H₁
  have hv_R : v ∈ R.vertices := by
    rw [hR_eq]
    refine List.mem_append_right _ (List.mem_map.mpr ⟨s, ?_, rfl⟩)
    exact List.mem_range'.mpr ⟨s - aj, by omega, by omega⟩
  -- Unpack `steps_R` from `hH₂ : H₂ ∈ generatePolygon n_R v R H₁`!
  unfold generatePolygon at hH₂
  simp only [List.mem_map, List.mem_filter] at hH₂
  obtain ⟨_, ⟨is_R, ⟨his_R, hndup_R_b⟩, rfl⟩, rfl⟩ := hH₂
  have hndup_R : containsDuplicateEdge H₁ R v is_R = false := by simpa using hndup_R_b
  obtain ⟨hsteps_R_eq, hval_R, hlen_R⟩ := plan_of_mem_enumerator hn_R hL_R3 his_R
  set steps_R := planOfEnum is_R
  rw [← hsteps_R_eq] at hndup_R ⊢
  set H₂ := subdivFace H₁ R (indexToVertexList R v (enumOfPlan steps_R))
  have hH₂_gen : H₂ ∈ generatePolygon n_R v R H₁ := by
    unfold generatePolygon; simp only [List.mem_map, List.mem_filter]
    exact ⟨indexToVertexList R v (enumOfPlan steps_R),
      ⟨enumOfPlan steps_R, ⟨mem_enumerator_of_plan hn_R hL_R3 hval_R hlen_R, by simp [hndup_R]⟩, rfl⟩, rfl⟩
  have hstep2 : H₂ ∈ next_plane0 p H₁ := in_next_plane0I hH₂_gen hR_nf hv_R hn_R hn_R_ub
  have pl₂ : inv H₂ := inv_inv_next_plane0 H₁ H₂ hstep2 pl₁
  obtain ⟨hc_H₂, hfwd_H₂, hbwd_H₂, hres_H₂, hfn_H₂⟩ := subdivFace_plan_spec pl₁ hR_nf hv_R hval_R (by omega)
  set M_R := planNewCount steps_R
  -- Relation between `u'` and `u`!
  have hu'_add : ∀ k, u' k = u ((s + k) % L) := by
    intro k; show f.nextVertices k (f.nextVertices s v₀) = f.nextVertices ((s + k) % L) v₀
    rw [← nextVertices_add, nextVertices_mod hd hv₀]
  have hu'_lo : ∀ k, k < L - s → u' k = u (s + k) := by
    intro k hk; rw [hu'_add, Nat.mod_eq_of_lt (by omega)]
  have hu'_hi : ∀ k, k < s → u' (L - s + k) = u k := by
    intro k hk; rw [hu'_add, show s + (L - s + k) = L + k by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  -- Compute `u_R k := R.nextVertices k v` explicitly on all 3 blocks!
  set u_R := fun k => R.nextVertices k v
  set d_L := bj - s
  set d_M := d_L + mj
  have hR_rot : cong R.vertices
      ((List.range' s (d_L + 1)).map u ++ (List.range' c_j mj).reverse ++ (List.range' aj (s - aj)).map u) := by
    have harc_sp : (List.range' aj (bj - aj + 1)).map u =
        (List.range' aj (s - aj)).map u ++ (List.range' s (d_L + 1)).map u := by
      rw [← List.map_append]; congr 1
      have h1 : bj - aj + 1 = (s - aj) + (d_L + 1) := by omega
      conv_lhs => rw [h1, ← List.range'_append]
      simp only [Nat.one_mul]; congr 2; omega
    rw [hR_eq]; dsimp only
    rw [harc_sp, ← List.append_assoc]
    have hc1 := cong_append_comm ((List.range' c_j mj).reverse ++ (List.range' aj (s - aj)).map u)
      ((List.range' s (d_L + 1)).map u)
    rw [← List.append_assoc] at hc1
    -- Wait: `cong (ws.rev ++ arc1 ++ arc2) (arc2 ++ ws.rev ++ arc1)`!
    simpa [List.append_assoc] using hc1
  have hu_R_eq : ∀ k (hk : k < L_R),
      u_R k = ((List.range' s (d_L + 1)).map u ++ (List.range' c_j mj).reverse ++ (List.range' aj (s - aj)).map u)[k]'(by rw [hL_R_eq] at hk; simp [d_L]; omega) := by
    intro k hk
    have hhd : ((List.range' s (d_L + 1)).map u ++ (List.range' c_j mj).reverse ++ (List.range' aj (s - aj)).map u).head! = v := by
      simp [List.range'_succ, v]
    have hne : (List.range' s (d_L + 1)).map u ++ (List.range' c_j mj).reverse ++ (List.range' aj (s - aj)).map u ≠ [] := by
      intro e; have := congrArg List.length e; simp at this
    exact nextVertices_eq_getElem_of_cong_head hd_R hR_rot hne hhd (by rw [hL_R_eq] at hk; simp [d_L]; omega)
  have hu_R_lo : ∀ k, k ≤ d_L → u_R k = u (s + k) := by
    intro k hk
    rw [hu_R_eq k (by rw [hL_R_eq]; dsimp only [d_L] at hk; omega),
        List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range']
    simp
  have hu_R_mid : ∀ k, d_L < k → k ≤ d_M → u_R k = c_j + (d_M - k) := by
    intro k h1 h2
    rw [hu_R_eq k (by rw [hL_R_eq]; dsimp only [d_M, d_L] at h1 h2; omega),
        List.getElem_append_left (by simp; dsimp only [d_M] at h2; omega),
        List.getElem_append_right (by simp; omega), List.getElem_reverse, List.getElem_range']
    simp only [List.length_map, List.length_range', Nat.one_mul]
    congr 1; dsimp only [d_M, d_L] at h1 h2 ⊢; omega
  have hu_R_hi : ∀ k, d_M < k → k < L_R → u_R k = u (aj + (k - (d_M + 1))) := by
    intro k h1 h2
    rw [hu_R_eq k h2, List.getElem_append_right (by simp; omega),
        List.getElem_map, List.getElem_range']
    simp only [List.length_append, List.length_map, List.length_reverse, List.length_range', Nat.one_mul]
    congr 1; omega
  -- Split `steps_R = pref_R ++ hits ++ (mt, p_R) :: suff_R` around `(d_L, d_M]`!
  obtain ⟨pref_R, hits, suff_R, p_L, mt, p_R, hsplit_R, hpL_le, hpR_gt, hpR_lt,
    hpref_R_le, hpref_R_end, hinc_pref_R, hinc_br, hhits_b, hsuff_R_0, hsuff_R_ne⟩ :=
    split_plan_bridge (L := L_R) (d_L := d_L) (d_M := d_M) (by omega) steps_R 0 hval_R (Nat.zero_le _) (by omega)
  set t := hits.length
  set M_pref_R := planNewCount pref_R
  set M_hits := planNewCount hits
  set M_bridge := M_hits + mt
  set M_suff_R := planNewCount suff_R
  set m_bridge := t + M_bridge
  have hM_R_eq : M_R = M_pref_R + M_bridge + M_suff_R := by
    rw [show M_R = planNewCount (pref_R ++ hits ++ (mt, p_R) :: suff_R) by rw [← hsplit_R],
        planNewCount_append, planNewCount_append, planNewCount]; omega
  set a_L := s + p_L
  set a_R := aj + (p_R - (d_M + 1))
  -- Define `shiftR` (for `suff_R` on `f` starting at `v`) and Plan 1 `steps₁'`!
  set shiftR : Nat → Nat := fun k => (k - (d_M + 1)) + (L - s + aj)
  set suff_R' := shiftPlan shiftR suff_R
  set steps₁' := pref_R ++ (m_bridge, shiftR p_R) :: suff_R'
  have hshiftR_pR : shiftR p_R = L - s + a_R := by dsimp only [shiftR, a_R]; omega
  have hu'_shiftR : ∀ k, d_M < k → k < L_R → u' (shiftR k) = u_R k := by
    intro k h1 h2
    rw [hu_R_hi k h1 h2]
    have heq : shiftR k = L - s + (aj + (k - (d_M + 1))) := by dsimp only [shiftR]; omega
    rw [heq, hu'_hi _ (by omega)]
  have hpref_R_none : pref_R.getLast? = none → p_L = 0 := fun h => by rw [h] at hpref_R_end; exact hpref_R_end.symm
  have hpref_R_some : ∀ seg, pref_R.getLast? = some seg → seg.2 = p_L := fun seg h => by rw [h] at hpref_R_end; exact hpref_R_end
  -- 1. Prove `ValidPlan L 0 steps₁'` and `planLen steps₁' = n_R`!
  have hval₁' : ValidPlan L 0 steps₁' := by
    have htail : ValidPlan L p_L ((m_bridge, shiftR p_R) :: suff_R') := by
      cases hs : suff_R with
      | nil =>
        have hpR_last := hsuff_R_0 hs
        simp only [suff_R', hs, shiftPlan, ValidPlan, shiftR]
        exact ⟨by dsimp only [d_M, d_L]; omega, by dsimp only [L_R, hL_R_eq, d_M, d_L] at hpR_last ⊢; omega⟩
      | cons x xs =>
        obtain ⟨hvs_R, hpR_le2⟩ := hsuff_R_ne (by simp [hs])
        have hval_sr : ValidPlan L (shiftR p_R) suff_R' := by
          have aux : ∀ (l : List (Nat × Nat)) (a0 : Nat),
              d_M < a0 → ValidPlan L_R a0 l → ValidPlan L (shiftR a0) (shiftPlan shiftR l) := by
            intro l; induction l with
            | nil => intro _ _ h; simp [ValidPlan] at h
            | cons seg rest ih =>
              obtain ⟨m, b⟩ := seg
              intro a0 ha0 hvl
              cases rest with
              | nil =>
                obtain ⟨hab, hbl⟩ := hvl
                simp only [shiftPlan, ValidPlan, shiftR]
                exact ⟨by omega, by dsimp only [L_R, hL_R_eq, d_M, d_L] at hbl ⊢; omega⟩
              | cons y ys =>
                obtain ⟨hab, hble, hvr⟩ := hvl
                simp only [shiftPlan, ValidPlan]
                exact ⟨by dsimp only [shiftR]; omega,
                       by dsimp only [shiftR, L_R, hL_R_eq, d_M, d_L] at hble ⊢; omega,
                       ih b (by omega) hvr⟩
          exact aux suff_R p_R hpR_gt hvs_R
        cases hs' : suff_R' with
        | nil => simp [suff_R', hs, shiftPlan] at hs'
        | cons y ys =>
          rw [hs'] at hval_sr
          exact ⟨by dsimp only [shiftR]; omega, by dsimp only [shiftR, L_R, hL_R_eq, d_M, d_L] at hpR_le2 ⊢; omega, hval_sr⟩
    refine ValidPlan_append pref_R ((m_bridge, shiftR p_R) :: suff_R') 0 (List.cons_ne_nil _ _) hinc_pref_R
      (fun q hq => by have := hpref_R_le q hq; dsimp only [d_L] at this; omega) ?_
    cases hgl : pref_R.getLast? with
    | none => dsimp only; rw [hpref_R_none hgl] at htail; exact htail
    | some seg => dsimp only; rw [hpref_R_some seg hgl]; exact htail
  have hlen₁' : planLen steps₁' = n_R := by
    unfold planLen at hlen_R ⊢
    rw [hsplit_R, List.map_append, List.map_append, List.sum_append, List.sum_append,
        List.map_cons, List.sum_cons] at hlen_R
    have hhits_sum : (hits.map (fun q => q.1 + 1)).sum = t + M_hits := by
      have aux : ∀ (l : List (Nat × Nat)), (l.map (fun q => q.1 + 1)).sum = l.length + planNewCount l := by
        intro l; induction l with
        | nil => simp [planNewCount]
        | cons q qs ih => simp [planNewCount, ih]; omega
      exact aux hits
    change 1 + ((pref_R ++ (m_bridge, shiftR p_R) :: suff_R').map (fun q => q.1 + 1)).sum = n_R
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      suff_R', shiftPlan_len_sum]
    dsimp only [m_bridge, M_bridge]
    omega
  -- Helper: `planChords 0 steps_R` decomposition!
  have hch_R_pref : ∀ q ∈ planChords 0 pref_R, q ∈ planChords 0 steps_R := by
    intro q hq; rw [hsplit_R, List.append_assoc, planChords_append]; exact List.mem_append_left _ hq
  have hch_R_suff : ∀ q ∈ planChords p_R suff_R, q ∈ planChords 0 steps_R := by
    intro q hq
    have hsp : steps_R = (pref_R ++ hits ++ [(mt, p_R)]) ++ suff_R := by
      rw [hsplit_R]; simp [List.append_assoc]
    rw [hsp, planChords_append, List.mem_append]; right
    have hgl : (pref_R ++ hits ++ [(mt, p_R)]).getLast? = some (mt, p_R) := by simp
    rw [hgl]; exact hq
  -- 2. Prove `containsDuplicateEdge H f v (enumOfPlan steps₁') = false`!
  have hndup₁' : containsDuplicateEdge H f v (enumOfPlan steps₁') = false := by
    cases hc : containsDuplicateEdge H f v (enumOfPlan steps₁') with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨⟨a, b⟩, hab_ch, hdup⟩ := (containsDuplicateEdge_enumOfPlan_iff H f v hval₁').mp hc
      unfold duplicateEdge at hdup
      rw [decide_eq_true_eq] at hdup
      have hab_ch' : (a, b) ∈ planChords 0 pref_R ∨
          (m_bridge = 0 ∧ (a, b) = (p_L, shiftR p_R)) ∨
          (a, b) ∈ planChords (shiftR p_R) suff_R' := by
        rw [show steps₁' = pref_R ++ (m_bridge, shiftR p_R) :: suff_R' from rfl, planChords_append] at hab_ch
        cases hgl : pref_R.getLast? with
        | none =>
          rw [hgl] at hab_ch; dsimp only at hab_ch; rw [planChords, List.mem_append, List.mem_append] at hab_ch
          rcases hab_ch with h1 | h2 | h3
          · exact Or.inl h1
          · cases hm : m_bridge with
            | zero =>
              rw [hm] at h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h2)
              exact Or.inr (Or.inl ⟨rfl, by rw [hpref_R_none hgl]⟩)
            | succ _ => rw [hm] at h2; simp at h2
          · exact Or.inr (Or.inr h3)
        | some seg =>
          rw [hgl] at hab_ch; dsimp only at hab_ch; rw [hpref_R_some seg hgl, planChords, List.mem_append, List.mem_append] at hab_ch
          rcases hab_ch with h1 | h2 | h3
          · exact Or.inl h1
          · cases hm : m_bridge with
            | zero =>
              rw [hm] at h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h2)
              exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            | succ _ => rw [hm] at h2; simp at h2
          · exact Or.inr (Or.inr h3)
      -- Helper to lift `y ∈ neighbors H x` to `y ∈ neighbors H₁ x`!
      have hnb_lift : ∀ x y, x ∈ H.vertices → y ∈ neighbors H x → y ∈ neighbors H₁ x := fun x y hx hnb =>
        (neighbors_edges hmgp₁ (next_plane0_vertices_subset hstep1 hmgp x hx)).mpr
          (next_plane0_set_edges_subset hmgp hstep1 ((neighbors_edges hmgp hx).mp hnb))
      rcases hab_ch' with h_pref | ⟨hmbr0, heq_br⟩ | h_suff
      · -- Chord `(a, b) ∈ planChords 0 pref_R`!
        have hch_in := hch_R_pref (a, b) h_pref
        have hb := planChords_bounds steps_R 0 hval_R (a, b) hch_in
        dsimp only at hb
        have hb_le_dL : b ≤ d_L := by
          have aux : ∀ (l : List (Nat × Nat)) (a0 : Nat),
              (∀ seg ∈ l, seg.2 ≤ d_L) → ∀ q ∈ planChords a0 l, q.2 ≤ d_L := by
            intro l; induction l with
            | nil => intro _ _ _ h; simp [planChords] at h
            | cons seg rest ih =>
              obtain ⟨m, b0⟩ := seg
              intro a0 hle q hq
              rw [planChords, List.mem_append] at hq
              rcases hq with h1 | h2
              · cases m with | zero => rcases List.mem_singleton.mp h1 with rfl; exact hle (0, b0) List.mem_cons_self | succ _ => simp at h1
              · exact ih b0 (fun r hr => hle r (List.mem_cons_of_mem _ hr)) q h2
          exact aux pref_R 0 hpref_R_le (a, b) h_pref
        have hua : f.nextVertices a v = u_R a := by
          rw [show f.nextVertices a v = u' a from rfl, hu'_lo a (by omega), hu_R_lo a (by omega)]
        have hub : f.nextVertices b v = u_R b := by
          rw [show f.nextVertices b v = u' b from rfl, hu'_lo b (by omega), hu_R_lo b hb_le_dL]
        have hdl_f := directedLength_nextVertices hd hv hb.2.1 (by omega)
        have hdl_R := directedLength_nextVertices hd_R hv_R hb.2.1 hb.2.2
        have hnb1 : u_R b ∈ neighbors H₁ (u_R a) := by
          have := hnb_lift (f.nextVertices a v) (f.nextVertices b v)
            (minGraphProps9 hmgp hfg (nextVertices_mem hv a)) hdup.2.2
          rwa [hua, hub] at this
        have hdup_R : duplicateEdge H₁ R (u_R a) (u_R b) = true := by
          unfold duplicateEdge; rw [decide_eq_true_eq]
          dsimp only at hdup
          dsimp only [u_R] at hdl_R ⊢
          have hLRv : R.vertices.length = mj + (bj - aj + 1) := hL_R_eq
          dsimp only [d_L] at hb_le_dL
          exact ⟨by omega, by rw [hLRv] at hdl_R; omega, hnb1⟩
        have hc_R := (containsDuplicateEdge_enumOfPlan_iff H₁ R v hval_R).mpr ⟨(a, b), hch_in, hdup_R⟩
        rw [hndup_R] at hc_R; cases hc_R
      · -- Bridge chord `m_bridge = 0`, `(a, b) = (p_L, shiftR p_R)`!
        obtain ⟨ha_eq, hb_eq⟩ := Prod.mk.inj heq_br
        rw [ha_eq, hb_eq] at hdup
        have ht0 : hits = [] := List.eq_nil_of_length_eq_zero (by dsimp only [m_bridge, M_bridge, t] at hmbr0; omega)
        have hmt0 : mt = 0 := by dsimp only [m_bridge, M_bridge] at hmbr0; omega
        have hch_br : (p_L, p_R) ∈ planChords 0 steps_R := by
          rw [hsplit_R, ht0, List.append_nil, hmt0, planChords_append, List.mem_append]; right
          cases hgl : pref_R.getLast? with
          | none => dsimp only; rw [hpref_R_none hgl, planChords]; simp
          | some seg => dsimp only; rw [hpref_R_some seg hgl, planChords]; simp
        have hua : f.nextVertices p_L v = u_R p_L := by
          rw [show f.nextVertices p_L v = u' p_L from rfl, hu'_lo p_L (by dsimp only [d_L] at hpL_le; omega), hu_R_lo p_L hpL_le]
        have hub : f.nextVertices (shiftR p_R) v = u_R p_R := hu'_shiftR p_R hpR_gt hpR_lt
        have hdl_f := directedLength_nextVertices hd hv (a := p_L) (b := shiftR p_R)
          (by dsimp only [shiftR, d_L] at hpL_le ⊢; omega)
          (by rw [hL_R_eq] at hpR_lt; dsimp only [shiftR, d_M, d_L] at hpR_lt ⊢; omega)
        have hdl_R := directedLength_nextVertices hd_R hv_R (a := p_L) (b := p_R) (by dsimp only [d_M] at hpR_gt; omega) hpR_lt
        by_cases hgap1 : p_R - p_L = 1
        · -- `mj = 0`, `p_L = d_L`, `p_R = d_M + 1`, so `u_R p_L = u bj`, `u_R p_R = u aj`!
          have hmj0 : mj = 0 := by dsimp only [d_M, d_L] at hpR_gt; omega
          have hpL_eq : p_L = d_L := by dsimp only [d_M] at hpR_gt; omega
          have hpR_eq : p_R = d_M + 1 := by dsimp only [d_M] at hpR_gt; omega
          have hua_bj : f.nextVertices p_L v = u bj := by
            rw [hua, hu_R_lo p_L hpL_le]; congr 1; dsimp only [d_L] at hpL_eq; omega
          have hub_aj : f.nextVertices (shiftR p_R) v = u aj := by
            rw [hub, hu_R_hi p_R hpR_gt hpR_lt]; congr 1; omega
          have hch0 : (aj, bj) ∈ planChords 0 steps₀ := by
            rw [hsplit₀, hmj0, planChords_append, List.mem_append]; right
            cases hgl : pref₀.getLast? with
            | none => dsimp only; rw [hpref₀_none hgl, planChords]; simp
            | some seg => dsimp only; rw [hpref₀_some seg hgl, planChords]; simp
          have hnb_sym : u bj ∈ neighbors H (u aj) := by
            rw [hua_bj, hub_aj] at hdup
            have hed := (neighbors_edges hmgp (minGraphProps9 hmgp hfg (nextVertices_mem hv₀ bj))).mp hdup.2.2
            exact (neighbors_edges hmgp (minGraphProps9 hmgp hfg (nextVertices_mem hv₀ aj))).mpr (minGraphProps10 hmgp hed)
          have hdup0 : duplicateEdge H f (u aj) (u bj) = true := by
            unfold duplicateEdge; rw [decide_eq_true_eq]
            rw [hua_bj, hub_aj] at hdup
            exact ⟨hdup.2.1, hdup.1, hnb_sym⟩
          have hc0 := (containsDuplicateEdge_enumOfPlan_iff H f v₀ hval₀).mpr ⟨(aj, bj), hch0, hdup0⟩
          rw [hndup₀] at hc0; cases hc0
        · -- `p_R - p_L ≥ 2` and `L_R - (p_R - p_L) ≥ 2` (since `shiftR p_R - p_L ≤ L - 2` forbids `p_L = 0 ∧ p_R = L_R - 1`)!
          have hnb1 : u_R p_R ∈ neighbors H₁ (u_R p_L) := by
            have := hnb_lift (f.nextVertices p_L v) (f.nextVertices (shiftR p_R) v)
              (minGraphProps9 hmgp hfg (nextVertices_mem hv p_L)) hdup.2.2
            rwa [hua, hub] at this
          have hdup_R : duplicateEdge H₁ R (u_R p_L) (u_R p_R) = true := by
            unfold duplicateEdge; rw [decide_eq_true_eq]
            dsimp only at hdup
            rw [hdl_f.1, hdl_f.2] at hdup
            dsimp only [u_R] at hdl_R ⊢
            have hLRv : R.vertices.length = mj + (bj - aj + 1) := hL_R_eq
            rw [hL_R_eq] at hpR_lt
            rw [hLRv] at hdl_R
            dsimp only [shiftR, d_M, d_L] at hdup hpR_gt hpR_lt ⊢
            exact ⟨by omega, by omega, hnb1⟩
          have hc_R := (containsDuplicateEdge_enumOfPlan_iff H₁ R v hval_R).mpr ⟨(p_L, p_R), hch_br, hdup_R⟩
          rw [hndup_R] at hc_R; cases hc_R
      · -- Chord `(a, b) ∈ planChords (shiftR p_R) suff_R'`!
        rw [show suff_R' = shiftPlan shiftR suff_R from rfl, planChords_shiftPlan] at h_suff
        obtain ⟨⟨a₁, b₁⟩, hp1, heqp⟩ := List.mem_map.mp h_suff
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heqp
        have hch_in := hch_R_suff (a₁, b₁) hp1
        have hsne : suff_R ≠ [] := fun e => by rw [e] at hp1; simp [planChords] at hp1
        have hb := planChords_bounds suff_R p_R (hsuff_R_ne hsne).1 (a₁, b₁) hp1
        dsimp only at hb
        have hua : f.nextVertices (shiftR a₁) v = u_R a₁ := hu'_shiftR a₁ (by omega) (by omega)
        have hub : f.nextVertices (shiftR b₁) v = u_R b₁ := hu'_shiftR b₁ (by omega) hb.2.2
        have hdl_f := directedLength_nextVertices hd hv (a := shiftR a₁) (b := shiftR b₁)
          (by dsimp only [shiftR]; omega)
          (by rw [hL_R_eq] at hb; dsimp only [shiftR, d_M, d_L] at hb ⊢; omega)
        have hdl_R := directedLength_nextVertices hd_R hv_R hb.2.1 hb.2.2
        have hnb1 : u_R b₁ ∈ neighbors H₁ (u_R a₁) := by
          have := hnb_lift (f.nextVertices (shiftR a₁) v) (f.nextVertices (shiftR b₁) v)
            (minGraphProps9 hmgp hfg (nextVertices_mem hv (shiftR a₁))) hdup.2.2
          rwa [hua, hub] at this
        have hdup_R : duplicateEdge H₁ R (u_R a₁) (u_R b₁) = true := by
          unfold duplicateEdge; rw [decide_eq_true_eq]
          dsimp only at hdup
          rw [hdl_f.1, hdl_f.2] at hdup
          dsimp only [u_R] at hdl_R ⊢
          have hLRv : R.vertices.length = mj + (bj - aj + 1) := hL_R_eq
          dsimp only [shiftR] at hdup
          rw [hLRv] at hdl_R
          exact ⟨by omega, by omega, hnb1⟩
        have hc_R := (containsDuplicateEdge_enumOfPlan_iff H₁ R v hval_R).mpr ⟨(a₁, b₁), hch_in, hdup_R⟩
        rw [hndup_R] at hc_R; cases hc_R
  -- Build `H₁'` and prove `H₁' ∈ generatePolygon n_R v f H` and `pl₁' : inv H₁'`!
  set H₁' := subdivFace H f (indexToVertexList f v (enumOfPlan steps₁'))
  have hH₁'_gen : H₁' ∈ generatePolygon n_R v f H := by
    unfold generatePolygon; simp only [List.mem_map, List.mem_filter]
    exact ⟨indexToVertexList f v (enumOfPlan steps₁'),
      ⟨enumOfPlan steps₁', ⟨mem_enumerator_of_plan hn_R hL hval₁' hlen₁', by simp [hndup₁']⟩, rfl⟩, rfl⟩
  have hstep1' : H₁' ∈ next_plane0 p H := in_next_plane0I hH₁'_gen hf hv hn_R hn_R_ub
  have pl₁' : inv H₁' := inv_inv_next_plane0 H H₁' hstep1' pl
  have hmgp₁' := inv_mgp pl₁'
  obtain ⟨hc_H₁', hfwd_H₁', hbwd_H₁', hres_H₁', hfn_H₁'⟩ := subdivFace_plan_spec pl hf hv hval₁' (by omega)
  -- 3. Prove the bridge step in `steps₁'` is NOT skipped, so residual face `T ∈ nonFinals H₁'`!
  have hT_nskip : ¬ (m_bridge = 0 ∧ shiftR p_R = p_L + 1) := by
    intro ⟨hmbr0, hsp1⟩
    have haj0 : aj = 0 := by dsimp only [shiftR] at hsp1; omega
    have hbjL : bj = L - 1 := by dsimp only [shiftR] at hsp1; omega
    have hpL_eq : p_L = d_L := by dsimp only [shiftR] at hsp1; omega
    have hpR_eq : p_R = d_M + 1 := by dsimp only [shiftR] at hsp1; omega
    -- Since `aj = 0` and `bj = L - 1`, `pref₀ = []` and `suff₀ = []`, so `steps₀ = [(mj, L - 1)]`, hence `mj ≥ 1`!
    have hpref0_nil : pref₀ = [] := by
      cases hp : pref₀ with
      | nil => rfl
      | cons seg rest =>
        have h1 : 0 < seg.2 := by rw [hp] at hinc₀_pref; exact hinc₀_pref.1
        have h2 : seg.2 < bj := by
          have aux : ∀ (l : List (Nat × Nat)) (a0 : Nat), StrictlyInc a0 (l ++ [(mj, bj)]) → ∀ q ∈ l, q.2 < bj := by
            intro l; induction l with
            | nil => intro _ _ _ h; simp at h
            | cons z zs ihz =>
              intro a0 ⟨_, hr⟩ q hq
              rcases List.mem_cons.mp hq with rfl | hq'
              · have hgt : ∀ (ws : List (Nat × Nat)) (u0 : Nat), StrictlyInc u0 ws → ∀ r ∈ ws, u0 < r.2 := by
                  intro ws; induction ws with
                  | nil => intro _ _ _ h; simp at h
                  | cons w ws' ihw =>
                    intro u0 ⟨h1, h2⟩ r hr
                    rcases List.mem_cons.mp hr with rfl | hr'
                    · exact h1
                    · have := ihw w.2 h2 r hr'; omega
                exact hgt (zs ++ [(mj, bj)]) q.2 hr (mj, bj) (by simp)
              · exact ihz z.2 hr q hq'
          exact aux pref₀ 0 hinc₀_pref seg (by rw [hp]; exact List.mem_cons_self)
        have h3 := hpne (by simp [hp])
        -- Actually `aj = 0` and `seg.2 ≤ aj` from `hinc₀_pref`!
        have hle : ∀ (l : List (Nat × Nat)) (a0 : Nat), StrictlyInc a0 l →
            ∀ q ∈ l, q.2 ≤ (match l.getLast? with | none => a0 | some r => r.2) := by
          intro l; induction l with
          | nil => intro _ _ _ h; simp at h
          | cons z zs ihz =>
            intro a0 ⟨_, hr⟩ q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · cases zs with
              | nil => simp
              | cons y ys =>
                rw [List.getLast?_cons_cons]
                have := ihz q.2 hr y List.mem_cons_self
                rw [List.getLast?_eq_some_getLast (List.cons_ne_nil y ys)] at this ⊢
                have hqy : q.2 < y.2 := hr.1; dsimp only at this ⊢; omega
            · cases zs with
              | nil => simp at hq'
              | cons y ys => rw [List.getLast?_cons_cons]; exact ihz z.2 hr q hq'
        have hinc_p0 : StrictlyInc 0 pref₀ := by
          have aux : ∀ (l1 l2 : List (Nat × Nat)) (a0 : Nat), StrictlyInc a0 (l1 ++ l2) → StrictlyInc a0 l1 := by
            intro l1; induction l1 with
            | nil => intro _ _ _; trivial
            | cons z zs ihz => intro l2 a0 ⟨h1, h2⟩; exact ⟨h1, ihz l2 z.2 h2⟩
          exact aux pref₀ [(mj, bj)] 0 hinc₀_pref
        have hseg_le := hle pref₀ 0 hinc_p0 seg (by rw [hp]; exact List.mem_cons_self)
        cases hgl : pref₀.getLast? with
        | none => rw [hp] at hgl; simp at hgl
        | some r => have hr2 := hpref₀_some r hgl; rw [hgl] at hseg_le; dsimp only at hseg_le; omega
    have hsuff0_nil : suff₀ = [] := by
      cases hs : suff₀ with
      | nil => rfl
      | cons _ _ => have := (hsne_suff (by simp [hs])).2; omega
    have hmj_pos : 1 ≤ mj := by
      rw [hsplit₀, hpref0_nil, hsuff0_nil] at hlen₀
      simp [planLen] at hlen₀; omega
    -- Now `(p_L, p_R)` is a chord in `steps_R`, with `u_R p_L = u (L - 1)` and `u_R p_R = u 0`,
    -- which is the closing edge `(f.prevVertex v₀, v₀) ∈ f.edges ⊆ H.edges ⊆ H₁.edges`!
    have ht0 : hits = [] := List.eq_nil_of_length_eq_zero (by dsimp only [m_bridge, M_bridge, t] at hmbr0; omega)
    have hmt0 : mt = 0 := by dsimp only [m_bridge, M_bridge] at hmbr0; omega
    have hch_br : (p_L, p_R) ∈ planChords 0 steps_R := by
      rw [hsplit_R, ht0, List.append_nil, hmt0, planChords_append, List.mem_append]; right
      cases hgl : pref_R.getLast? with
      | none => dsimp only; rw [hpref_R_none hgl, planChords]; simp
      | some seg => dsimp only; rw [hpref_R_some seg hgl, planChords]; simp
    have huL1 : u_R p_L = u (L - 1) := by rw [hu_R_lo p_L hpL_le]; congr 1; dsimp only [d_L] at hpL_eq; omega
    have hu0 : u_R p_R = u 0 := by rw [hu_R_hi p_R hpR_gt hpR_lt]; congr 1; omega
    have hed_f : (u (L - 1), u 0) ∈ f.edges := by
      change (f.nextVertices (L - 1) v₀, f.nextVertices 0 v₀) ∈ f.edges
      rw [nextVertices_last_eq_prev hd hv₀ (by omega)]
      have hpm : f.prevVertex v₀ ∈ f.vertices := by
        rw [← nextVertices_last_eq_prev hd hv₀ (by omega)]; exact nextVertices_mem hv₀ _
      exact ⟨hpm, nextElem_prevElem hd hv₀⟩
    have hed_H₁ : (u_R p_L, u_R p_R) ∈ H₁.edges := by
      rw [huL1, hu0]
      exact next_plane0_set_edges_subset hmgp hstep1 ⟨f, hfg, hed_f⟩
    have hnb1 : u_R p_R ∈ neighbors H₁ (u_R p_L) :=
      (neighbors_edges hmgp₁ (minGraphProps9 hmgp₁ hR_H₁ (nextVertices_mem hv_R p_L))).mpr hed_H₁
    have hdl_R := directedLength_nextVertices hd_R hv_R (a := p_L) (b := p_R) (by dsimp only [d_M] at hpR_gt; omega) hpR_lt
    have hdup_R : duplicateEdge H₁ R (u_R p_L) (u_R p_R) = true := by
      unfold duplicateEdge; rw [decide_eq_true_eq]
      dsimp only [u_R] at hdl_R ⊢
      dsimp only [L_R, hL_R_eq, d_M, d_L] at hdl_R hpL_eq hpR_eq ⊢
      exact ⟨by omega, by omega, hnb1⟩
    have hc_R := (containsDuplicateEdge_enumOfPlan_iff H₁ R v hval_R).mpr ⟨(p_L, p_R), hch_br, hdup_R⟩
    rw [hndup_R] at hc_R; cases hc_R
  -- Define residual face `T` of `H₁'`!
  set c_br := n + M_pref_R
  set T : Face := Face.mk ((List.range' c_br m_bridge).reverse ++
      (List.range' p_L (shiftR p_R - p_L + 1)).map u') false
  have hres₁'_split : planResidFaces u' n 0 steps₁' =
      planResidFaces u' n 0 pref_R ++ T :: planResidFaces u' (c_br + m_bridge) (shiftR p_R) suff_R' := by
    rw [show steps₁' = pref_R ++ (m_bridge, shiftR p_R) :: suff_R' from rfl, planResidFaces_append]
    have hnskip_b : (m_bridge == 0 && shiftR p_R == p_L + 1) = false := by
      cases hm : (m_bridge == 0 && shiftR p_R == p_L + 1) with
      | false => rfl
      | true => simp only [Bool.and_eq_true, beq_iff_eq] at hm; exact absurd hm hT_nskip
    have hstep_T : planResidFaces u' c_br p_L ((m_bridge, shiftR p_R) :: suff_R') =
        T :: planResidFaces u' (c_br + m_bridge) (shiftR p_R) suff_R' := by
      rw [planResidFaces, hnskip_b, if_neg (by simp)]
    cases hgl : pref_R.getLast? with
    | none => dsimp only; rw [hpref_R_none hgl] at hstep_T; exact congrArg (planResidFaces u' n 0 pref_R ++ ·) hstep_T
    | some seg => dsimp only; rw [hpref_R_some seg hgl]; exact congrArg (planResidFaces u' n 0 pref_R ++ ·) hstep_T
  have hT_res : T ∈ planResidFaces u' n 0 steps₁' := by rw [hres₁'_split]; simp
  have hT_H₁' : T ∈ H₁'.faces := hres_H₁' T hT_res
  have hT_nf : T ∈ nonFinals H₁' := List.mem_filter.mpr ⟨hT_H₁', by simp [Face.final, T]⟩
  have hd_T : T.vertices.Nodup := minGraphProps3 hmgp₁' hT_H₁'
  have hL_T_eq : T.vertices.length = m_bridge + (shiftR p_R - p_L + 1) := by simp [T]
  set L_T := T.vertices.length
  have hL_T3 : 3 ≤ L_T := mgp_vertices3 hmgp₁' hT_H₁'
  -- Compute `u_T k := T.nextVertices k v₀` explicitly on all 3 blocks!
  have hv₀_T : v₀ ∈ T.vertices := by
    refine List.mem_append_right _ (List.mem_map.mpr ⟨L - s, ?_, ?_⟩)
    · exact List.mem_range'.mpr ⟨L - s - p_L, by dsimp only [shiftR, d_L] at hpL_le ⊢; omega, by dsimp only [d_L] at hpL_le; omega⟩
    · have h1 := hu'_hi 0 (by omega); simpa [u, Face.nextVertices] using h1
  set u_T := fun k => T.nextVertices k v₀
  have hT_rot : cong T.vertices
      ((List.range' 0 (a_R + 1)).map u ++ (List.range' c_br m_bridge).reverse ++ (List.range' a_L (L - a_L)).map u) := by
    have harc_sp : (List.range' p_L (shiftR p_R - p_L + 1)).map u' =
        (List.range' a_L (L - a_L)).map u ++ (List.range' 0 (a_R + 1)).map u := by
      have hsp1 : List.range' p_L (shiftR p_R - p_L + 1) =
          List.range' p_L (L - s - p_L) ++ List.range' (L - s) (a_R + 1) := by
        have hlen : shiftR p_R - p_L + 1 = (L - s - p_L) + (a_R + 1) := by dsimp only [shiftR, a_R]; omega
        conv_lhs => rw [hlen, ← List.range'_append]
        simp only [Nat.one_mul]; congr 2; omega
      rw [hsp1, List.map_append]
      congr 1
      · apply List.ext_getElem
        · simp [a_L]; omega
        · intro i hi1 hi2
          simp only [List.length_map, List.length_range'] at hi1
          rw [List.getElem_map, List.getElem_map, List.getElem_range', List.getElem_range',
              hu'_lo (p_L + 1 * i) (by omega)]
          congr 1; dsimp only [a_L]; omega
      · apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.length_map, List.length_range'] at hi1
          rw [List.getElem_map, List.getElem_map, List.getElem_range', List.getElem_range',
              hu'_hi (1 * i) (by omega)]
          congr 1; omega
    dsimp only [T]
    rw [harc_sp, ← List.append_assoc]
    have hc1 := cong_append_comm ((List.range' c_br m_bridge).reverse ++ (List.range' a_L (L - a_L)).map u)
      ((List.range' 0 (a_R + 1)).map u)
    simpa [List.append_assoc] using hc1
  have hu_T_eq : ∀ k (hk : k < L_T),
      u_T k = ((List.range' 0 (a_R + 1)).map u ++ (List.range' c_br m_bridge).reverse ++ (List.range' a_L (L - a_L)).map u)[k]'(by rw [hL_T_eq] at hk; simp [shiftR, a_R, a_L, d_L] at hk hpL_le ⊢; omega) := by
    intro k hk
    have hhd : ((List.range' 0 (a_R + 1)).map u ++ (List.range' c_br m_bridge).reverse ++ (List.range' a_L (L - a_L)).map u).head! = v₀ := by
      simp [List.range'_succ, u, Face.nextVertices]
    have hne : (List.range' 0 (a_R + 1)).map u ++ (List.range' c_br m_bridge).reverse ++ (List.range' a_L (L - a_L)).map u ≠ [] := by
      intro e; have := congrArg List.length e; simp at this
    exact nextVertices_eq_getElem_of_cong_head hd_T hT_rot hne hhd (by rw [hL_T_eq] at hk; simp [shiftR, a_R, a_L, d_L] at hk hpL_le ⊢; omega)
  have hu_T_lo : ∀ k, k ≤ a_R → u_T k = u k := by
    intro k hk
    rw [hu_T_eq k (by rw [hL_T_eq]; dsimp only [shiftR, a_R, d_L] at hk hpL_le ⊢; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_map, List.getElem_range']
    simp
  have hu_T_mid : ∀ i, i < m_bridge → u_T (a_R + 1 + i) = c_br + (m_bridge - 1 - i) := by
    intro i hi
    rw [hu_T_eq (a_R + 1 + i) (by rw [hL_T_eq]; dsimp only [shiftR, a_R, d_L] at hpL_le ⊢; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp),
        List.getElem_reverse, List.getElem_range']
    simp only [List.length_map, List.length_range', Nat.one_mul]; congr 1; omega
  set shiftT : Nat → Nat := fun k => (k - a_L) + (a_R + m_bridge + 1)
  have hu_T_hi : ∀ k, a_L ≤ k → k < L → u_T (shiftT k) = u k := by
    intro k h1 h2
    rw [hu_T_eq (shiftT k) (by rw [hL_T_eq]; dsimp only [shiftT, shiftR, a_R, a_L, d_L] at h1 hpL_le ⊢; omega),
        List.getElem_append_right (by simp [shiftT]; omega),
        List.getElem_map, List.getElem_range']
    simp only [List.length_append, List.length_map, List.length_reverse, List.length_range', Nat.one_mul, shiftT]
    congr 1; omega
  -- 4. Define Plan 2 `steps₂'` on `T` starting at `v₀`!
  set mid₂ := mid2Aux d_L (shiftT bj) hits.reverse d_M (a_R + 1 + mt)
  set suff₀' := shiftPlan shiftT suff₀
  set steps₂' := pref₀ ++ mid₂ ++ suff₀'
  have hinc_hits : StrictlyInc p_L hits := by
    have aux : ∀ (l1 l2 : List (Nat × Nat)) (a0 : Nat), StrictlyInc a0 (l1 ++ l2) → StrictlyInc a0 l1 := by
      intro l1; induction l1 with
      | nil => intro _ _ _; trivial
      | cons z zs ihz => intro l2 a0 ⟨h1, h2⟩; exact ⟨h1, ihz l2 z.2 h2⟩
    exact aux hits [(mt, p_R)] p_L hinc_br
  have hinc_hits_dL : StrictlyInc d_L hits := by
    cases hh : hits with
    | nil => trivial
    | cons x xs =>
      rw [hh] at hinc_hits
      exact ⟨(hhits_b x (by rw [hh]; exact List.mem_cons_self)).1, hinc_hits.2⟩
  have hhit_rev_ok : HitRevOk d_L d_M hits.reverse :=
    hitRevOk_of_strictlyInc (by omega) hits d_L (le_refl _) hinc_hits_dL hhits_b
  have hmid₂_nc : planNewCount mid₂ + t = mj := by
    have h1 := mid2Aux_newCount (d_L := d_L) (shiftT_bj := shiftT bj) hits.reverse d_M (a_R + 1 + mt) hhit_rev_ok
    simp only [List.length_reverse] at h1
    dsimp only [mid₂, t, d_M] at h1 ⊢; omega
  have hmid₂_len : (mid₂.map (fun q => q.1 + 1)).sum = mj + 1 := by
    have h1 := mid2Aux_len_sum (d_L := d_L) (shiftT_bj := shiftT bj) hits.reverse d_M (a_R + 1 + mt) hhit_rev_ok
    dsimp only [mid₂, d_M] at h1 ⊢; omega
  have hval₂' : ValidPlan L_T 0 steps₂' := by
    have hinc_p0 : StrictlyInc 0 pref₀ := by
      have aux : ∀ (l1 l2 : List (Nat × Nat)) (a0 : Nat), StrictlyInc a0 (l1 ++ l2) → StrictlyInc a0 l1 := by
        intro l1; induction l1 with
        | nil => intro _ _ _; trivial
        | cons z zs ihz => intro l2 a0 ⟨h1, h2⟩; exact ⟨h1, ihz l2 z.2 h2⟩
      exact aux pref₀ [(mj, bj)] 0 hinc₀_pref
    have hp0_le : ∀ q ∈ pref₀, q.2 ≤ aj := by
      have hle : ∀ (l : List (Nat × Nat)) (a0 : Nat), StrictlyInc a0 l →
          ∀ q ∈ l, q.2 ≤ (match l.getLast? with | none => a0 | some r => r.2) := by
        intro l; induction l with
        | nil => intro _ _ _ h; simp at h
        | cons z zs ihz =>
          intro a0 ⟨_, hr⟩ q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · cases zs with
            | nil => simp
            | cons y ys =>
              rw [List.getLast?_cons_cons]
              have := ihz q.2 hr y List.mem_cons_self
              rw [List.getLast?_eq_some_getLast (List.cons_ne_nil y ys)] at this ⊢
              have hqy : q.2 < y.2 := hr.1; dsimp only at this ⊢; omega
          · cases zs with
            | nil => simp at hq'
            | cons y ys => rw [List.getLast?_cons_cons]; exact ihz z.2 hr q hq'
      intro q hq
      have := hle pref₀ 0 hinc_p0 q hq
      cases hgl : pref₀.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) (List.ne_nil_of_mem hq)
      | some r => have hr2 := hpref₀_some r hgl; rw [hgl] at this; dsimp only at this; omega
    have hpn_rev : planNewCount hits.reverse = M_hits := planNewCount_reverse hits
    obtain ⟨hinc_mid₂, hle_mid₂⟩ := mid2Aux_strictlyInc (d_L := d_L) (shiftT_bj := shiftT bj)
      hits.reverse aj d_M (a_R + 1 + mt) (by omega)
      (by simp only [List.length_reverse, hpn_rev]; dsimp only [shiftT, m_bridge, M_bridge, t, a_L, d_L] at hpL_le ⊢; omega)
    have htail : ValidPlan L_T aj (mid₂ ++ suff₀') := by
      cases hs : suff₀ with
      | nil =>
        have hbj_last := hs0_suff hs
        simp only [suff₀', hs, shiftPlan, List.append_nil]
        -- `mid₂` is non-empty, `StrictlyInc aj mid₂`, and its last element has `.2 = shiftT bj = L_T - 1`!
        have aux : ∀ (l : List (Nat × Nat)) (a0 : Nat),
            l ≠ [] → StrictlyInc a0 l → (l.getLast?.map Prod.snd = some (L_T - 1)) → ValidPlan L_T a0 l := by
          intro l; induction l with
          | nil => intro _ hne; exact absurd rfl hne
          | cons seg rest ih =>
            obtain ⟨m, b⟩ := seg
            intro a0 _ ⟨hab, hinc⟩ hgl
            cases rest with
            | nil =>
              simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hgl
              exact ⟨hab, hgl⟩
            | cons y ys =>
              rw [List.getLast?_cons_cons] at hgl
              have hrec := ih b (List.cons_ne_nil _ _) hinc hgl
              have hb_le : b ≤ L_T - 2 := by
                have hgt : ∀ (ws : List (Nat × Nat)) (u0 : Nat), ValidPlan L_T u0 ws → u0 ≤ L_T - 2 := by
                  intro ws; induction ws with
                  | nil => intro _ h; simp [ValidPlan] at h
                  | cons w ws' ihw =>
                    intro u0 hv
                    cases ws' with
                    | nil => have := hv.1; have := hv.2; omega
                    | cons _ _ => have := hv.1; have := hv.2.1; omega
                exact hgt (y :: ys) b hrec
              exact ⟨hab, hb_le, hrec⟩
        refine aux mid₂ aj (mid2Aux_ne_nil _ _ _ _ _) hinc_mid₂ ?_
        have hgl := mid2Aux_getLast? d_L (shiftT bj) hits.reverse d_M (a_R + 1 + mt)
        have hlast_eq : shiftT bj = L_T - 1 := by
          rw [hL_T_eq]; dsimp only [shiftT, shiftR, a_R, a_L, d_L] at hpL_le ⊢; omega
        rwa [← hlast_eq]
      | cons x xs =>
        obtain ⟨hvs₀, hbj_le2⟩ := hsne_suff (by simp [hs])
        have hval_s0 : ValidPlan L_T (shiftT bj) suff₀' := by
          have aux : ∀ (l : List (Nat × Nat)) (a0 : Nat),
              a_L ≤ a0 → ValidPlan L a0 l → ValidPlan L_T (shiftT a0) (shiftPlan shiftT l) := by
            intro l; induction l with
            | nil => intro _ _ h; simp [ValidPlan] at h
            | cons seg rest ih =>
              obtain ⟨m, b⟩ := seg
              intro a0 ha0 hvl
              cases rest with
              | nil =>
                obtain ⟨hab, hbl⟩ := hvl
                simp only [shiftPlan, ValidPlan]
                exact ⟨by dsimp only [shiftT]; omega,
                       by rw [hL_T_eq]; dsimp only [shiftT, shiftR, a_R, a_L, d_L] at hpL_le ⊢; omega⟩
              | cons y ys =>
                obtain ⟨hab, hble, hvr⟩ := hvl
                simp only [shiftPlan, ValidPlan]
                exact ⟨by dsimp only [shiftT]; omega,
                       by rw [hL_T_eq]; dsimp only [shiftT, shiftR, a_R, a_L, d_L] at hpL_le ⊢; omega,
                       ih b (by omega) hvr⟩
          exact aux suff₀ bj (by dsimp only [a_L, d_L] at hpL_le ⊢; omega) hvs₀
        refine ValidPlan_append mid₂ suff₀' aj (by simp [suff₀', hs, shiftPlan]) hinc_mid₂
          (fun q hq => by
            have := hle_mid₂ q hq
            rw [hL_T_eq]; dsimp only [shiftT, shiftR, a_R, a_L, d_L] at this hpL_le ⊢; omega) ?_
        cases hgl : mid₂.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) (mid2Aux_ne_nil _ _ _ _ _)
        | some seg =>
          have h1 := mid2Aux_getLast? d_L (shiftT bj) hits.reverse d_M (a_R + 1 + mt)
          rw [hgl, Option.map_some, Option.some.injEq] at h1
          simpa [h1] using hval_s0
    rw [show steps₂' = pref₀ ++ (mid₂ ++ suff₀') by simp [steps₂', List.append_assoc]]
    refine ValidPlan_append pref₀ (mid₂ ++ suff₀') 0 (by intro e; exact mid2Aux_ne_nil _ _ _ _ _ (List.append_eq_nil_iff.mp e).1)
      hinc_p0 (fun q hq => by
        have := hp0_le q hq
        rw [hL_T_eq]; dsimp only [shiftR, a_R, a_L, d_L] at hpL_le ⊢; omega) ?_
    cases hgl : pref₀.getLast? with
    | none => dsimp only; rwa [← hpref₀_none hgl]
    | some seg => dsimp only; rwa [hpref₀_some seg hgl]
  have hlen₂' : planLen steps₂' = n₀ := by
    unfold planLen at hlen₀ ⊢
    rw [hsplit₀, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hlen₀
    simp only [steps₂', List.map_append, List.sum_append, suff₀', shiftPlan_len_sum, hmid₂_len]
    omega
  -- 5. Prove `containsDuplicateEdge H₁' T v₀ (enumOfPlan steps₂') = false`!
  have hndup₂' : containsDuplicateEdge H₁' T v₀ (enumOfPlan steps₂') = false := by
    cases hc : containsDuplicateEdge H₁' T v₀ (enumOfPlan steps₂') with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨⟨a, b⟩, hab_ch, hdup⟩ := (containsDuplicateEdge_enumOfPlan_iff H₁' T v₀ hval₂').mp hc
      -- Helper: if `u_T k ≥ n`, `duplicateEdge H₁' T (u_T a) (u_T b) = false` by `subdivFace_new_vertex_not_duplicateEdge`!
      have hnot_new_a : ¬ (a_R + 1 ≤ a ∧ a ≤ a_R + m_bridge) := by
        intro ⟨h1, h2⟩
        have hw_new : n ≤ u_T a := by
          have := hu_T_mid (a - (a_R + 1)) (by omega)
          rw [show a_R + 1 + (a - (a_R + 1)) = a by omega] at this
          rw [this]; dsimp only [c_br]; omega
        have hnd := (subdivFace_new_vertex_not_duplicateEdge (z := T.nextVertices b v₀) pl hf hv hval₁' (by omega) pl₁' hT_res
          (nextVertices_mem hv₀_T a) hw_new).1
        dsimp only at hdup; rw [hnd] at hdup; cases hdup
      have hnot_new_b : ¬ (a_R + 1 ≤ b ∧ b ≤ a_R + m_bridge) := by
        intro ⟨h1, h2⟩
        have hw_new : n ≤ u_T b := by
          have := hu_T_mid (b - (a_R + 1)) (by omega)
          rw [show a_R + 1 + (b - (a_R + 1)) = b by omega] at this
          rw [this]; dsimp only [c_br]; omega
        have hnd := (subdivFace_new_vertex_not_duplicateEdge (z := T.nextVertices a v₀) pl hf hv hval₁' (by omega) pl₁' hT_res
          (nextVertices_mem hv₀_T b) hw_new).2
        dsimp only at hdup; rw [hnd] at hdup; cases hdup
      -- Unpack `(a, b) ∈ planChords 0 (pref₀ ++ mid₂ ++ suff₀')` -> must be a chord `(a', b') ∈ planChords 0 steps₀`!
      have hch_orig : ∃ a' b', (a', b') ∈ planChords 0 steps₀ ∧
          u_T a = u a' ∧ u_T b = u b' ∧
          (b' ≤ aj ∨ bj ≤ a' ∨ (a' = aj ∧ b' = bj)) ∧
          (b' = a' + 1 → b = a + 1) ∧
          (a' = 0 ∧ b' = L - 1 → a = 0 ∧ b = L_T - 1) ∧
          (a' = aj ∧ b' = bj → a = aj ∧ b = shiftT bj) := by
        rw [show steps₂' = pref₀ ++ mid₂ ++ suff₀' from rfl, List.append_assoc, planChords_append,
            List.mem_append] at hab_ch
        rcases hab_ch with h_p0 | h_rest
        · -- In `pref₀`!
          have hch0 : (a, b) ∈ planChords 0 steps₀ := by
            rw [hsplit₀, planChords_append]; exact List.mem_append_left _ h_p0
          have hb := planChords_bounds steps₀ 0 hval₀ (a, b) hch0
          dsimp only at hb
          have hb_le_aj : b ≤ aj := by
            have aux : ∀ (l : List (Nat × Nat)) (a0 : Nat),
                (∀ seg ∈ l, seg.2 ≤ aj) → ∀ q ∈ planChords a0 l, q.2 ≤ aj := by
              intro l; induction l with
              | nil => intro _ _ _ h; simp [planChords] at h
              | cons seg rest ih =>
                obtain ⟨m, b0⟩ := seg
                intro a0 hle q hq
                rw [planChords, List.mem_append] at hq
                rcases hq with h1 | h2
                · cases m with | zero => rcases List.mem_singleton.mp h1 with rfl; exact hle (0, b0) List.mem_cons_self | succ _ => simp at h1
                · exact ih b0 (fun r hr => hle r (List.mem_cons_of_mem _ hr)) q h2
            have hp0_le : ∀ q ∈ pref₀, q.2 ≤ aj := by
              have hinc_p0 : StrictlyInc 0 pref₀ := by
                have aux2 : ∀ (l1 l2 : List (Nat × Nat)) (a0 : Nat), StrictlyInc a0 (l1 ++ l2) → StrictlyInc a0 l1 := by
                  intro l1; induction l1 with
                  | nil => intro _ _ _; trivial
                  | cons z zs ihz => intro l2 a0 ⟨h1, h2⟩; exact ⟨h1, ihz l2 z.2 h2⟩
                exact aux2 pref₀ [(mj, bj)] 0 hinc₀_pref
              have hle : ∀ (l : List (Nat × Nat)) (a0 : Nat), StrictlyInc a0 l →
                  ∀ q ∈ l, q.2 ≤ (match l.getLast? with | none => a0 | some r => r.2) := by
                intro l; induction l with
                | nil => intro _ _ _ h; simp at h
                | cons z zs ihz =>
                  intro a0 ⟨_, hr⟩ q hq
                  rcases List.mem_cons.mp hq with rfl | hq'
                  · cases zs with
                    | nil => simp
                    | cons y ys =>
                      rw [List.getLast?_cons_cons]
                      have := ihz q.2 hr y List.mem_cons_self
                      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil y ys)] at this ⊢
                      have hqy : q.2 < y.2 := hr.1; dsimp only at this ⊢; omega
                  · cases zs with
                    | nil => simp at hq'
                    | cons y ys => rw [List.getLast?_cons_cons]; exact ihz z.2 hr q hq'
              intro q hq
              have := hle pref₀ 0 hinc_p0 q hq
              cases hgl : pref₀.getLast? with
              | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) (List.ne_nil_of_mem hq)
              | some r => have hr2 := hpref₀_some r hgl; rw [hgl] at this; dsimp only at this; omega
            exact aux pref₀ 0 hp0_le (a, b) h_p0
          exact ⟨a, b, hch0, hu_T_lo a (by dsimp only [a_R]; omega), hu_T_lo b (by dsimp only [a_R]; omega), Or.inl hb_le_aj,
            fun h => h, fun ⟨_, hbL⟩ => by omega, fun ⟨_, hbb⟩ => by omega⟩
        · have h_rest' : (a, b) ∈ planChords aj (mid₂ ++ suff₀') := by
            cases hgl : pref₀.getLast? with
            | none => rw [hgl] at h_rest; dsimp only at h_rest; rwa [hpref₀_none hgl]
            | some seg => rw [hgl] at h_rest; dsimp only at h_rest; rwa [hpref₀_some seg hgl] at h_rest
          rw [planChords_append, List.mem_append] at h_rest'
          rcases h_rest' with h_mid | h_s0
          · -- In `mid₂`!
            have hpn_rev : planNewCount hits.reverse = M_hits := planNewCount_reverse hits
            rcases planChords_mid2Aux_mem hits.reverse aj d_M (a_R + 1 + mt) (a, b) h_mid with
              ⟨hrev0, hmj0, heq⟩ | ha_in | hb_in
            · obtain ⟨ha_eq, hb_eq⟩ := Prod.mk.inj heq
              have hmj_eq0 : mj = 0 := by dsimp only [d_M] at hmj0; omega
              have hch0 : (aj, bj) ∈ planChords 0 steps₀ := by
                rw [hsplit₀, hmj_eq0, planChords_append, List.mem_append]; right
                cases hgl : pref₀.getLast? with
                | none => dsimp only; rw [hpref₀_none hgl, planChords]; simp
                | some seg => dsimp only; rw [hpref₀_some seg hgl, planChords]; simp
              exact ⟨aj, bj, hch0, by rw [ha_eq]; exact hu_T_lo aj (by dsimp only [a_R]; omega),
                by rw [hb_eq]; exact hu_T_hi bj (by dsimp only [a_L, d_L] at hpL_le ⊢; omega) hbj_lt,
                Or.inr (Or.inr ⟨rfl, rfl⟩),
                fun h => absurd ⟨hmj_eq0, h⟩ hnskip,
                fun ⟨haj0, hbjL⟩ => ⟨by omega, by rw [hb_eq]; rw [hL_T_eq]; dsimp only [shiftT, shiftR, a_R, a_L, d_L] at hpL_le ⊢; omega⟩,
                fun _ => ⟨ha_eq, hb_eq⟩⟩
            · exfalso; apply hnot_new_a
              simp only [List.length_reverse, hpn_rev] at ha_in
              dsimp only [m_bridge, M_bridge, t]; omega
            · exfalso; apply hnot_new_b
              simp only [List.length_reverse, hpn_rev] at hb_in
              dsimp only [m_bridge, M_bridge, t]; omega
          · -- In `suff₀'`!
            have h_s0' : (a, b) ∈ planChords (shiftT bj) suff₀' := by
              cases hgl : mid₂.getLast? with
              | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) (mid2Aux_ne_nil _ _ _ _ _)
              | some seg =>
                have h1 := mid2Aux_getLast? d_L (shiftT bj) hits.reverse d_M (a_R + 1 + mt)
                rw [hgl, Option.map_some, Option.some.injEq] at h1
                rw [hgl] at h_s0; dsimp only at h_s0; rwa [h1] at h_s0
            rw [show suff₀' = shiftPlan shiftT suff₀ from rfl, planChords_shiftPlan] at h_s0'
            obtain ⟨⟨a₁, b₁⟩, hp1, heqp⟩ := List.mem_map.mp h_s0'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heqp
            have hsne : suff₀ ≠ [] := fun e => by rw [e] at hp1; simp [planChords] at hp1
            have hb := planChords_bounds suff₀ bj (hsne_suff hsne).1 (a₁, b₁) hp1
            dsimp only at hb
            have hch0 : (a₁, b₁) ∈ planChords 0 steps₀ := by
              have hsp : steps₀ = (pref₀ ++ [(mj, bj)]) ++ suff₀ := by rw [hsplit₀]; simp [List.append_assoc]
              rw [hsp, planChords_append, List.mem_append]; right
              have hgl : (pref₀ ++ [(mj, bj)]).getLast? = some (mj, bj) := by simp
              rw [hgl]; exact hp1
            exact ⟨a₁, b₁, hch0, hu_T_hi a₁ (by omega) (by omega), hu_T_hi b₁ (by omega) hb.2.2,
              Or.inr (Or.inl hb.1),
              fun h => by dsimp only [shiftT]; omega,
              fun ⟨ha0, _⟩ => by omega,
              fun ⟨ha_eq, _⟩ => by omega⟩
      obtain ⟨a', b', hch0, hua', hub', hzone, hgap1, hclose1, hmid_eq⟩ := hch_orig
      have hb0 := planChords_bounds steps₀ 0 hval₀ (a', b') hch0
      dsimp only at hb0
      unfold duplicateEdge at hdup
      rw [decide_eq_true_eq] at hdup
      dsimp only at hdup
      have hdl_T := directedLength_nextVertices hd_T hv₀_T (a := a) (b := b)
        (planChords_bounds steps₂' 0 hval₂' (a, b) hab_ch).2.1
        (planChords_bounds steps₂' 0 hval₂' (a, b) hab_ch).2.2
      have hua'_H : u a' ∈ H.vertices := minGraphProps9 hmgp hfg (nextVertices_mem hv₀ a')
      have hub'_H : u b' ∈ H.vertices := minGraphProps9 hmgp hfg (nextVertices_mem hv₀ b')
      have hua'_H₁' : u a' ∈ H₁'.vertices := next_plane0_vertices_subset hstep1' hmgp _ hua'_H
      have hed_H₁' : (u a', u b') ∈ H₁'.edges := by
        have hnb := hdup.2.2
        rw [show T.nextVertices a v₀ = u_T a from rfl, show T.nextVertices b v₀ = u_T b from rfl,
            hua', hub'] at hnb
        exact (neighbors_edges hmgp₁' hua'_H₁').mp hnb
      by_cases hed_H : (u a', u b') ∈ H.edges
      · -- Subcase A: already an edge of `H`, contradicting `hndup₀`!
        have hdl_f := directedLength_nextVertices hd hv₀ hb0.2.1 hb0.2.2
        have hge1 : 2 ≤ directedLength f (u a') (u b') := by
          by_contra hlt
          dsimp only [u] at hlt
          have h1 : b' = a' + 1 := by omega
          have := hgap1 h1
          omega
        have hge2 : 2 ≤ directedLength f (u b') (u a') := by
          by_contra hlt
          dsimp only [u] at hlt
          have h1 : a' = 0 ∧ b' = L - 1 := by omega
          have := hclose1 h1
          omega
        have hnb_H : u b' ∈ neighbors H (u a') := (neighbors_edges hmgp hua'_H).mpr hed_H
        have hdup0 : duplicateEdge H f (u a') (u b') = true := by
          unfold duplicateEdge; rw [decide_eq_true_eq]; exact ⟨hge1, hge2, hnb_H⟩
        have hc0 := (containsDuplicateEdge_enumOfPlan_iff H f v₀ hval₀).mpr ⟨(a', b'), hch0, hdup0⟩
        rw [hndup₀] at hc0; cases hc0
      · -- Subcase B: newly added by `H →(steps₁') H₁'` between two old vertices `u a', u b' < n`!
        obtain ⟨⟨c, d⟩, hcd_ch, hpair⟩ := subdivFace_new_old_edge pl hf hv hval₁' (by omega)
          (hu_lt a') (hu_lt b') hed_H₁' hed_H
        dsimp only at hpair
        have hcd_b := planChords_bounds steps₁' 0 hval₁' (c, d) hcd_ch
        dsimp only at hcd_b
        -- Map `c, d` to indices `c', d' ∈ [aj .. bj]` on `f` (`u' c = u c'`, `u' d = u d'`)!
        have hcd_in_steps₁' : (c, d) ∈ planChords 0 pref_R ∨
            (m_bridge = 0 ∧ (c, d) = (p_L, shiftR p_R)) ∨
            (c, d) ∈ planChords (shiftR p_R) suff_R' := by
          rw [show steps₁' = pref_R ++ (m_bridge, shiftR p_R) :: suff_R' from rfl, planChords_append] at hcd_ch
          cases hgl : pref_R.getLast? with
          | none =>
            rw [hgl] at hcd_ch; dsimp only at hcd_ch; rw [planChords, List.mem_append, List.mem_append] at hcd_ch
            rcases hcd_ch with h1 | h2 | h3
            · exact Or.inl h1
            · cases hm : m_bridge with
              | zero =>
                rw [hm] at h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h2)
                exact Or.inr (Or.inl ⟨rfl, by rw [hpref_R_none hgl]⟩)
              | succ _ => rw [hm] at h2; simp at h2
            · exact Or.inr (Or.inr h3)
          | some seg =>
            rw [hgl] at hcd_ch; dsimp only at hcd_ch; rw [hpref_R_some seg hgl, planChords, List.mem_append, List.mem_append] at hcd_ch
            rcases hcd_ch with h1 | h2 | h3
            · exact Or.inl h1
            · cases hm : m_bridge with
              | zero =>
                rw [hm] at h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h2)
                exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              | succ _ => rw [hm] at h2; simp at h2
            · exact Or.inr (Or.inr h3)
        -- Every chord `(c, d)` of `steps₁'` has `{c', d'} ⊆ [aj .. bj]`, AND the ONLY way
        -- `{a', b'} = {c', d'}` with `a' < b'` and `b' ≤ aj ∨ bj ≤ a' ∨ (a'=aj ∧ b'=bj)` is
        -- `a' = aj, b' = bj`, `(c, d) = (p_L, shiftR p_R)`, `m_bridge = 0`, `a_L = bj`, `a_R = aj`!
        have hbad : m_bridge = 0 ∧ a_L = bj ∧ a_R = aj ∧ a' = aj ∧ b' = bj := by
          have hpair_idx : ∀ c' d', c' < L → d' < L → u' c = u c' → u' d = u d' →
              (a' = c' ∧ b' = d') ∨ (a' = d' ∧ b' = c') := by
            intro c' d' hc' hd' huc hud
            rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact ⟨nextVertices_inj hd hv₀ (by omega) hc' (h1.trans huc),
                           nextVertices_inj hd hv₀ hb0.2.2 hd' (h2.trans hud)⟩
            · right; exact ⟨nextVertices_inj hd hv₀ (by omega) hd' (h1.trans hud),
                            nextVertices_inj hd hv₀ hb0.2.2 hc' (h2.trans huc)⟩
          clear pl pl₁ pl₂ pl₁' hmgp hmgp₁ hmgp₁' hH₁_gen hstep1 hH₂_gen hstep2 hH₁'_gen hstep1'
            hfwd_H₁ hbwd_H₁ hres_H₁ hfn_H₁ hfwd_H₂ hbwd_H₂ hres_H₂ hfn_H₂ hfwd_H₁' hbwd_H₁' hres_H₁' hfn_H₁'
            hR_rot hT_rot hres₀_split hres₁'_split hT_res hT_H₁' hT_nf hR_res hR_H₁ hR_nf
            hc_H₁ hc_H₂ hc_H₁' hdup hc hab_ch hcd_ch hed_H₁' hed_H hua'_H hub'_H hua'_H₁'
            hdl_T hndup₀ hndup_R hndup₁' hval₀ hval_R hval₁' hval₂' hlen₀ hlen_R hlen₁' hlen₂'
            hpair hH₁ hR_eq hu_R_eq hu_T_eq hM₀_eq hM_R_eq hmid₂_nc hmid₂_len
            hnot_new_a hnot_new_b hch_R_pref hch_R_suff hinc_hits hinc_hits_dL hhit_rev_ok
            hinc_pref_R hinc_br hhits_b hinc₀_pref hT_nskip hnskip hs0_suff hsne_suff hp0 hpne
            hpref₀_none hpref₀_some hpref_R_none hpref_R_some hpref_R_end hsplit₀ hsplit_R
            hsteps_R_eq his_R hndup_R_b hR_nf_b hu'_add hu_lt hd hd_R hd_T hv hv₀ hv_R hv₀_T hf hfg
            hL hL_R3 hL_T3 hn₀ hn₀_ub hn_R hn_R_ub hgap1 hclose1 hmid_eq hua' hub' hch0
            hu_R_lo hu_R_mid hu_T_lo hu_T_mid hu_T_hi hsuff_R_0
          rcases hcd_in_steps₁' with h_pR | ⟨hmbr0, heq_br⟩ | h_sR
          · -- Both `c, d ≤ d_L`, so `c' = s + c ∈ (aj .. bj]` and `d' = s + d ∈ (aj .. bj]`, contradicting `hzone`!
            have hd_le_dL : d ≤ d_L := by
              have aux : ∀ (l : List (Nat × Nat)) (a0 : Nat),
                  (∀ seg ∈ l, seg.2 ≤ d_L) → ∀ q ∈ planChords a0 l, q.2 ≤ d_L := by
                intro l; induction l with
                | nil => intro _ _ _ h; simp [planChords] at h
                | cons seg rest ih =>
                  obtain ⟨m, b0⟩ := seg
                  intro a0 hle q hq
                  rw [planChords, List.mem_append] at hq
                  rcases hq with h1 | h2
                  · cases m with | zero => rcases List.mem_singleton.mp h1 with rfl; exact hle (0, b0) List.mem_cons_self | succ _ => simp at h1
                  · exact ih b0 (fun r hr => hle r (List.mem_cons_of_mem _ hr)) q h2
              exact aux pref_R 0 hpref_R_le (c, d) h_pR
            have := hpair_idx (s + c) (s + d) (by omega) (by omega) (hu'_lo c (by omega)) (hu'_lo d (by omega))
            exact (zone_contra_hi hb0.2.1 hzone ⟨by omega, by dsimp only [d_L] at hd_le_dL; omega⟩
              ⟨by omega, by dsimp only [d_L] at hd_le_dL; omega⟩ this).elim
          · -- Bridge chord: `c' = a_L ∈ (aj .. bj]` and `d' = a_R ∈ [aj .. s - 1]`!
            obtain ⟨hc_eq, hd_eq⟩ := Prod.mk.inj heq_br
            rw [hc_eq, hd_eq] at hpair_idx
            have ha_L_le : a_L ≤ bj := by dsimp only [a_L, d_L] at hpL_le ⊢; omega
            have ha_R_lt : a_R < s := by
              have hlt := hpR_lt; rw [hL_R_eq] at hlt; dsimp only [a_R, d_M, d_L] at hlt ⊢; omega
            have huc : u' p_L = u a_L := hu'_lo p_L (by dsimp only [d_L] at hpL_le; omega)
            have hud : u' (shiftR p_R) = u a_R := by rw [hshiftR_pR, hu'_hi a_R ha_R_lt]
            have := hpair_idx a_L a_R (by omega) (by omega) huc hud
            have ⟨h1, h2, h3, h4⟩ := zone_bridge_eq hb0.2.1 hzone
              ⟨by dsimp only [a_L]; omega, ha_L_le⟩
              ⟨by dsimp only [a_R]; omega, by omega⟩ this
            exact ⟨hmbr0, h1, h2, h3, h4⟩
          · -- Both in `suff_R'`: `c', d' ∈ [aj .. s - 1]`, strictly `< bj`!
            rw [show suff_R' = shiftPlan shiftR suff_R from rfl, planChords_shiftPlan] at h_sR
            obtain ⟨⟨c₁, d₁⟩, hp1, heqp⟩ := List.mem_map.mp h_sR
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heqp
            have hsne : suff_R ≠ [] := fun e => by rw [e] at hp1; simp [planChords] at hp1
            have hb1 := planChords_bounds suff_R p_R (hsuff_R_ne hsne).1 (c₁, d₁) hp1
            dsimp only at hb1
            have huc : u' (shiftR c₁) = u (aj + (c₁ - (d_M + 1))) := by
              rw [hu'_shiftR c₁ (by omega) (by omega), hu_R_hi c₁ (by omega) (by omega)]
            have hud : u' (shiftR d₁) = u (aj + (d₁ - (d_M + 1))) := by
              rw [hu'_shiftR d₁ (by omega) hb1.2.2, hu_R_hi d₁ (by omega) hb1.2.2]
            have hlt_d1 : d₁ < mj + (bj - aj + 1) := by rw [← hL_R_eq]; exact hb1.2.2
            have := hpair_idx (aj + (c₁ - (d_M + 1))) (aj + (d₁ - (d_M + 1)))
              (by dsimp only [d_M, d_L] at hlt_d1 ⊢; omega)
              (by dsimp only [d_M, d_L] at hlt_d1 ⊢; omega) huc hud
            exact (zone_contra_lo hb0.2.1 hzone
              ⟨by omega, by dsimp only [d_M, d_L] at hlt_d1 ⊢; omega⟩
              ⟨by omega, by dsimp only [d_M, d_L] at hlt_d1 ⊢; omega⟩ this).elim
        obtain ⟨hmbr0, haL_bj, haR_aj, ha'_eq, hb'_eq⟩ := hbad
        obtain ⟨ha_eq, hb_eq⟩ := hmid_eq ⟨ha'_eq, hb'_eq⟩
        -- Then `b = shiftT bj = (bj - a_L) + (a_R + m_bridge + 1) = aj + 1 = a + 1`, contradicting `hdup.1`!
        have : b = a + 1 := by rw [ha_eq, hb_eq]; dsimp only [shiftT]; omega
        omega
  -- 6. Build `H₂'` and prove `H₂' ∈ next_plane0 p H₁'`!
  set H₂' := subdivFace H₁' T (indexToVertexList T v₀ (enumOfPlan steps₂'))
  have hH₂'_gen : H₂' ∈ generatePolygon n₀ v₀ T H₁' := by
    unfold generatePolygon; simp only [List.mem_map, List.mem_filter]
    exact ⟨indexToVertexList T v₀ (enumOfPlan steps₂'),
      ⟨enumOfPlan steps₂', ⟨mem_enumerator_of_plan hn₀ hL_T3 hval₂' hlen₂', by simp [hndup₂']⟩, rfl⟩, rfl⟩
  have hstep2' : H₂' ∈ next_plane0 p H₁' := in_next_plane0I hH₂'_gen hT_nf hv₀_T hn₀ hn₀_ub
  obtain ⟨hc_H₂', hfwd_H₂', hbwd_H₂', hres_H₂', hfn_H₂'⟩ := subdivFace_plan_spec pl₁' hT_nf hv₀_T hval₂' (by omega)
  -- 7. Construct the vertex permutation `φ := permOfRangeList n (M₀ + M_R) ys` and prove `PartialIso H₂' H₂`!
  have hnc₁' : planNewCount steps₁' = M_R + t := by
    rw [show steps₁' = pref_R ++ (m_bridge, shiftR p_R) :: suff_R' from rfl,
        planNewCount_append, planNewCount, shiftPlan_newCount]; omega
  have hnc₂' : planNewCount steps₂' + t = M₀ := by
    rw [show steps₂' = pref₀ ++ mid₂ ++ suff₀' from rfl,
        planNewCount_append, planNewCount_append, shiftPlan_newCount]; omega
  set c_R_br := n + M₀ + M_pref_R
  set b_br := bridgePermTargets c_j d_M hits c_R_br mt
  set b_mid := mid2PermTargets c_j d_L d_M hits.reverse d_M
  set ys : List Nat :=
    List.range' (n + M₀) M_pref_R ++ b_br ++ List.range' (c_R_br + M_bridge) M_suff_R ++
    List.range' n M_pref₀ ++ b_mid ++ List.range' (c_j + mj) M_suff₀
  have hb_br_len : b_br.length = m_bridge := by
    dsimp only [b_br]; rw [bridgePermTargets_length]; dsimp only [m_bridge, M_bridge, M_hits, t]; omega
  have hb_mid_len : b_mid.length + t = mj := by
    have h1 := mid2PermTargets_length (c_j := c_j) (d_L := d_L) (d_M := d_M) hits.reverse d_M hhit_rev_ok
    simp only [List.length_reverse] at h1; dsimp only [b_mid, t, d_M] at h1 ⊢; omega
  have hys_len : ys.length = M₀ + M_R := by
    simp only [ys, List.length_append, List.length_range', hb_br_len]; omega
  obtain ⟨hb_br_nd, hb_br_mem⟩ := bridgePermTargets_props (c_j := c_j) (d_L := d_L) (d_M := d_M)
    (c_R_base := n + M₀) (by dsimp only [c_j, d_M]; omega) hits c_R_br mt p_L (by omega) hinc_hits hhits_b
  obtain ⟨hb_mid_nd, hb_mid_mem⟩ := mid2PermTargets_props (c_j := c_j) (d_L := d_L) (d_M := d_M)
    hits.reverse d_M (le_refl _) hhit_rev_ok
  have hys_bnd : ∀ z ∈ ys, n ≤ z ∧ z < n + (M₀ + M_R) := by
    intro z hz
    simp only [ys, List.mem_append] at hz
    rcases hz with ((((h1 | h2) | h3) | h4) | h5) | h6
    · obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp h1; omega
    · rcases hb_br_mem z h2 with ⟨h2a, h2b⟩ | ⟨q, hq, rfl⟩
      · omega
      · have := hhits_b q hq; dsimp only [c_j, d_M]; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp h3; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp h4; omega
    · obtain ⟨h5a, h5b, _⟩ := hb_mid_mem z h5; dsimp only [c_j, d_M] at h5a h5b; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp h6; dsimp only [c_j]; omega
  have hys_nd : ys.Nodup := by
    -- Helper: prove pairwise disjointness of the 6 blocks of `ys`!
    have hnd12 : (List.range' (n + M₀) M_pref_R ++ b_br).Nodup := by
      refine List.nodup_append.mpr ⟨List.nodup_range', hb_br_nd, ?_⟩
      intro x hx y hy heq; subst heq
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hx
      rcases hb_br_mem _ hy with ⟨h1, _⟩ | ⟨q, hq, heq⟩
      · omega
      · have := hhits_b q hq; dsimp only [c_j, d_M] at heq; omega
    have hnd123 : (List.range' (n + M₀) M_pref_R ++ b_br ++ List.range' (c_R_br + M_bridge) M_suff_R).Nodup := by
      refine List.nodup_append.mpr ⟨hnd12, List.nodup_range', ?_⟩
      intro x hx y hy heq; subst heq
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hy
      rcases List.mem_append.mp hx with h1 | h2
      · obtain ⟨j, hj, heq⟩ := List.mem_range'.mp h1; omega
      · rcases hb_br_mem _ h2 with ⟨_, h2b⟩ | ⟨q, hq, heq⟩
        · dsimp only [c_R_br, M_bridge, M_hits] at h2b ⊢; omega
        · have := hhits_b q hq; dsimp only [c_j, d_M] at heq; omega
    have hnd45 : (List.range' n M_pref₀ ++ b_mid).Nodup := by
      refine List.nodup_append.mpr ⟨List.nodup_range', hb_mid_nd, ?_⟩
      intro x hx y hy heq; subst heq
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hx
      obtain ⟨h5a, _, _⟩ := hb_mid_mem _ hy; dsimp only [c_j] at h5a; omega
    have hnd456 : (List.range' n M_pref₀ ++ b_mid ++ List.range' (c_j + mj) M_suff₀).Nodup := by
      refine List.nodup_append.mpr ⟨hnd45, List.nodup_range', ?_⟩
      intro x hx y hy heq; subst heq
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hy
      rcases List.mem_append.mp hx with h4 | h5
      · obtain ⟨j, hj, heq⟩ := List.mem_range'.mp h4; dsimp only [c_j] at heq; omega
      · obtain ⟨_, h5b, _⟩ := hb_mid_mem _ h5; dsimp only [c_j, d_M] at h5b; omega
    have hys_eq : ys = (List.range' (n + M₀) M_pref_R ++ b_br ++ List.range' (c_R_br + M_bridge) M_suff_R) ++
        (List.range' n M_pref₀ ++ b_mid ++ List.range' (c_j + mj) M_suff₀) := by
      simp [ys, List.append_assoc]
    rw [hys_eq]
    refine List.nodup_append.mpr ⟨hnd123, hnd456, ?_⟩
    intro x hx y hy heq; subst heq
    simp only [List.mem_append] at hx hy
    rcases hx with (h1 | h2) | h3
    · obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp h1
      rcases hy with (h4 | h5) | h6
      · obtain ⟨j, hj, heq⟩ := List.mem_range'.mp h4; omega
      · obtain ⟨_, h5b, _⟩ := hb_mid_mem _ h5; dsimp only [c_j, d_M] at h5b; omega
      · obtain ⟨j, hj, heq⟩ := List.mem_range'.mp h6; dsimp only [c_j] at heq; omega
    · rcases hb_br_mem x h2 with ⟨h2a, _⟩ | ⟨q, hq, rfl⟩
      · rcases hy with (h4 | h5) | h6
        · obtain ⟨j, hj, heq⟩ := List.mem_range'.mp h4; omega
        · obtain ⟨_, h5b, _⟩ := hb_mid_mem _ h5; dsimp only [c_j, d_M] at h5b; omega
        · obtain ⟨j, hj, heq⟩ := List.mem_range'.mp h6; dsimp only [c_j] at heq; omega
      · have := hhits_b q hq
        rcases hy with (h4 | h5) | h6
        · obtain ⟨j, hj, heq⟩ := List.mem_range'.mp h4; dsimp only [c_j, d_M] at heq; omega
        · exact (hb_mid_mem _ h5).2.2 q (List.mem_reverse.mpr hq) rfl
        · obtain ⟨j, hj, heq⟩ := List.mem_range'.mp h6; dsimp only [c_j, d_M] at heq; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp h3
      rcases hy with (h4 | h5) | h6
      · obtain ⟨j, hj, heq⟩ := List.mem_range'.mp h4; omega
      · obtain ⟨_, h5b, _⟩ := hb_mid_mem _ h5; dsimp only [c_j, d_M] at h5b; omega
      · obtain ⟨j, hj, heq⟩ := List.mem_range'.mp h6; dsimp only [c_j] at heq; omega
  let φ : Equiv.Perm Vertex := permOfRangeList n (M₀ + M_R) ys hys_nd hys_len hys_bnd
  have hφ_lt : ∀ w < n, φ w = w := fun w hw => permOfRangeList_lt hw
  -- Extract the 6 slice identities for `φ`!
  have hslice_eq : ∀ (A B C : List Nat) (off len : Nat),
      ys = A ++ B ++ C → A.length = off → B.length = len →
      (List.range' (n + off) len).map φ = B := by
    intro A B C off len hsp hA hB
    have hle : off + len ≤ M₀ + M_R := by
      have := congrArg List.length hsp; simp [hys_len, hA, hB] at this; omega
    rw [map_permOfRangeList_slice hle, hsp, List.append_assoc,
        List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hφ_1 : (List.range' n M_pref_R).map φ = List.range' (n + M₀) M_pref_R := by
    have := hslice_eq [] (List.range' (n + M₀) M_pref_R)
      (b_br ++ List.range' (c_R_br + M_bridge) M_suff_R ++ List.range' n M_pref₀ ++ b_mid ++ List.range' (c_j + mj) M_suff₀)
      0 M_pref_R (by simp [ys, List.append_assoc]) rfl (by simp)
    simpa using this
  have hφ_2 : (List.range' c_br m_bridge).map φ = b_br :=
    hslice_eq (List.range' (n + M₀) M_pref_R) b_br
      (List.range' (c_R_br + M_bridge) M_suff_R ++ List.range' n M_pref₀ ++ b_mid ++ List.range' (c_j + mj) M_suff₀)
      M_pref_R m_bridge (by simp [ys, List.append_assoc]) (by simp) hb_br_len
  have hφ_3 : (List.range' (c_br + m_bridge) M_suff_R).map φ = List.range' (c_R_br + M_bridge) M_suff_R := by
    have := hslice_eq (List.range' (n + M₀) M_pref_R ++ b_br) (List.range' (c_R_br + M_bridge) M_suff_R)
      (List.range' n M_pref₀ ++ b_mid ++ List.range' (c_j + mj) M_suff₀)
      (M_pref_R + m_bridge) M_suff_R (by simp [ys, List.append_assoc]) (by simp [hb_br_len]) (by simp)
    simpa [c_br, Nat.add_assoc] using this
  set c_H₁' := H₁'.countVertices
  have hc_H₁'_eq : c_H₁' = n + (M_pref_R + m_bridge + M_suff_R) := by
    rw [hc_H₁', hnc₁']
    dsimp only [n, m_bridge, M_bridge, t]; omega
  have hφ_4 : (List.range' c_H₁' M_pref₀).map φ = List.range' n M_pref₀ := by
    have := hslice_eq (List.range' (n + M₀) M_pref_R ++ b_br ++ List.range' (c_R_br + M_bridge) M_suff_R)
      (List.range' n M_pref₀) (b_mid ++ List.range' (c_j + mj) M_suff₀)
      (M_pref_R + m_bridge + M_suff_R) M_pref₀ (by simp [ys, List.append_assoc]) (by simp [hb_br_len]; omega) (by simp)
    simpa [hc_H₁'_eq] using this
  have hφ_5 : (List.range' (c_H₁' + M_pref₀) (planNewCount mid₂)).map φ = b_mid := by
    have := hslice_eq (List.range' (n + M₀) M_pref_R ++ b_br ++ List.range' (c_R_br + M_bridge) M_suff_R ++ List.range' n M_pref₀)
      b_mid (List.range' (c_j + mj) M_suff₀)
      (M_pref_R + m_bridge + M_suff_R + M_pref₀) (planNewCount mid₂)
      (by simp [ys, List.append_assoc]) (by simp [hb_br_len]; omega) (by omega)
    simpa [hc_H₁'_eq, Nat.add_assoc] using this
  have hφ_6 : (List.range' (c_H₁' + M_pref₀ + planNewCount mid₂) M_suff₀).map φ = List.range' (c_j + mj) M_suff₀ := by
    have := hslice_eq (List.range' (n + M₀) M_pref_R ++ b_br ++ List.range' (c_R_br + M_bridge) M_suff_R ++ List.range' n M_pref₀ ++ b_mid)
      (List.range' (c_j + mj) M_suff₀) []
      (M_pref_R + m_bridge + M_suff_R + M_pref₀ + planNewCount mid₂) M_suff₀
      (by simp [ys, List.append_assoc]) (by simp [hb_br_len]; omega) (by simp)
    simpa [hc_H₁'_eq, Nat.add_assoc] using this
  -- Sub-range slice helper for `hφ_1, hφ_3, hφ_4, hφ_6`!
  have hsub_range : ∀ {s1 s2 m : Nat}, (List.range' s1 m).map φ = List.range' s2 m →
      ∀ c0 m0, c0 + m0 ≤ m → (List.range' (s1 + c0) m0).map φ = List.range' (s2 + c0) m0 := by
    intro s1 s2 m heq c0 m0 hle
    have h1 := congrArg (fun l => (l.drop c0).take m0) heq
    have hd : ∀ (s : Nat), ((List.range' s m).drop c0).take m0 = List.range' (s + c0) m0 := by
      intro s
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        rw [List.getElem_take, List.getElem_drop, List.getElem_range', List.getElem_range']; omega
    rw [← List.map_drop, ← List.map_take, hd s1, hd s2] at h1
    exact h1
  -- Reusable map helpers on `planFinalVerts` and `planResidFaces`!
  have hmap_pf_gen : ∀ (fn : Nat → Nat) (u1 u2 : Nat → Vertex) (hi : Nat) (l : List (Nat × Nat))
      (off_src off_dst a0 : Nat)
      (hφ_r : ∀ c0 m0, c0 + m0 ≤ planNewCount l → (List.range' (off_src + c0) m0).map φ = List.range' (off_dst + c0) m0)
      (hu_eq : ∀ k, a0 ≤ k → k < hi → φ (u1 (fn k)) = u2 k)
      (ha0 : a0 < hi) (hl_lt : ∀ q ∈ l, q.2 < hi) (hinc : StrictlyInc a0 l),
      (planFinalVerts u1 off_src (fn a0) (shiftPlan fn l)).map φ = planFinalVerts u2 off_dst a0 l := by
    intro fn u1 u2 hi l; induction l with
    | nil => intro _ _ a0 _ hu ha0 _ _; simp [shiftPlan, planFinalVerts, hu a0 (le_refl _) ha0]
    | cons seg rest ih =>
      obtain ⟨m, b⟩ := seg
      intro off_src off_dst a0 hφ_r hu ha0 hl_lt ⟨hab, hinc⟩
      simp only [shiftPlan, planFinalVerts, List.cons_append, List.map_cons, List.map_append]
      rw [hu a0 (le_refl _) ha0,
          show (List.range' off_src m).map φ = List.range' off_dst m by simpa using hφ_r 0 m (by simp [planNewCount]),
          ih (off_src + m) (off_dst + m) b
            (fun c0 m0 hle => by simpa [Nat.add_assoc] using hφ_r (m + c0) m0 (by simp [planNewCount]; omega))
            (fun k hk hk1 => hu k (by omega) hk1) (hl_lt (m, b) List.mem_cons_self)
            (fun q hq => hl_lt q (List.mem_cons_of_mem _ hq)) hinc]
  have hmap_res_gen : ∀ (fn : Nat → Nat) (u1 u2 : Nat → Vertex) (hi : Nat) (l : List (Nat × Nat))
      (off_src off_dst a0 : Nat)
      (hφ_r : ∀ c0 m0, c0 + m0 ≤ planNewCount l → (List.range' (off_src + c0) m0).map φ = List.range' (off_dst + c0) m0)
      (hfn : ∀ k, a0 ≤ k → k + 1 < hi → fn (k + 1) = fn k + 1)
      (hu_eq : ∀ k, a0 ≤ k → k < hi → φ (u1 (fn k)) = u2 k)
      (ha0 : a0 < hi) (hl_lt : ∀ q ∈ l, q.2 < hi) (hinc : StrictlyInc a0 l),
      (planResidFaces u1 off_src (fn a0) (shiftPlan fn l)).map (fun r => Face.mk (r.vertices.map φ) r.isFinal) =
        planResidFaces u2 off_dst a0 l := by
    intro fn u1 u2 hi l; induction l with
    | nil => intro _ _ _ _ _ _ _ _ _; simp [shiftPlan, planResidFaces]
    | cons seg rest ih =>
      obtain ⟨m, b⟩ := seg
      intro off_src off_dst a0 hφ_r hfn hu ha0 hl_lt ⟨hab, hinc⟩
      have hb_hi := hl_lt (m, b) List.mem_cons_self
      have hdiff : ∀ d, a0 + d < hi → fn (a0 + d) = fn a0 + d := by
        intro d; induction d with
        | zero => intro _; simp
        | succ j ihd => intro hlt; rw [← Nat.add_assoc, hfn (a0 + j) (Nat.le_add_right _ _) (by omega), ihd (by omega), Nat.add_assoc]
      have hfb : fn b = fn a0 + (b - a0) := by
        calc fn b = fn (a0 + (b - a0)) := by rw [show a0 + (b - a0) = b by omega]
          _ = fn a0 + (b - a0) := hdiff (b - a0) (by omega)
      have hcond : (m == 0 && fn b == fn a0 + 1) = (m == 0 && b == a0 + 1) := by
        cases m with
        | zero =>
          by_cases h : b = a0 + 1
          · have h2 : fn b = fn a0 + 1 := by rw [hfb, h]; omega
            rw [h2, h]; simp
          · have h2 : fn b ≠ fn a0 + 1 := by omega
            simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h2]
        | succ _ => simp
      have hrec := ih (off_src + m) (off_dst + m) b
        (fun c0 m0 hle => by simpa [Nat.add_assoc] using hφ_r (m + c0) m0 (by simp [planNewCount]; omega))
        (fun k hk hk1 => hfn k (by omega) hk1) (fun k hk hk1 => hu k (by omega) hk1)
        hb_hi (fun q hq => hl_lt q (List.mem_cons_of_mem _ hq)) hinc
      rw [shiftPlan, planResidFaces, planResidFaces, hcond]
      by_cases hsk : (m == 0 && b == a0 + 1) = true
      · simp only [hsk, ↓reduceIte]; exact hrec
      · simp only [hsk, Bool.false_eq_true, ↓reduceIte]
        simp only [List.map_cons, hrec]
        congr 1; congr 1
        simp only [List.map_append, List.map_reverse]
        congr 1
        · congr 1; simpa using hφ_r 0 m (by simp [planNewCount])
        · apply List.ext_getElem
          · simp; omega
          · intro i hi1 hi2
            simp only [List.length_map, List.length_range'] at hi2
            rw [List.getElem_map, List.getElem_map, List.getElem_map, List.getElem_range', List.getElem_range']
            simp only [Nat.one_mul]
            rw [← hdiff i (by omega), hu (a0 + i) (Nat.le_add_right _ _) (by omega)]
  have hshift_id : ∀ (l : List (Nat × Nat)), shiftPlan id l = l := by
    intro l; induction l with | nil => rfl | cons s rest ih => obtain ⟨m, b⟩ := s; simp [shiftPlan, ih]
  -- Bounds for `suff_R`, `pref₀`, `suff₀`!
  have hinc_suff_R : StrictlyInc p_R suff_R := by
    cases hs : suff_R with | nil => trivial | cons _ _ => exact hs ▸ (hsuff_R_ne (by simp [hs])).1.strictlyInc
  have hsuff_R_lt : ∀ q ∈ suff_R, q.2 < L_R := by
    intro q hq
    have hne : suff_R ≠ [] := List.ne_nil_of_mem hq
    have hv := (hsuff_R_ne hne).1
    have aux : ∀ (l : List (Nat × Nat)) (a0 : Nat), ValidPlan L_R a0 l → ∀ r ∈ l, r.2 < L_R := by
      intro l; induction l with
      | nil => intro _ h; simp [ValidPlan] at h
      | cons seg rest ih =>
        intro a0 hvl r hr
        cases rest with
        | nil => rcases List.mem_singleton.mp hr with rfl; have := hvl.2; omega
        | cons _ _ =>
          rcases List.mem_cons.mp hr with rfl | hr'
          · have := hvl.2.1; omega
          · exact ih seg.2 hvl.2.2 r hr'
    exact aux suff_R p_R hv q hq
  have hinc_p0 : StrictlyInc 0 pref₀ := by
    have aux : ∀ (l1 l2 : List (Nat × Nat)) (a0 : Nat), StrictlyInc a0 (l1 ++ l2) → StrictlyInc a0 l1 := by
      intro l1; induction l1 with | nil => intro _ _ _; trivial | cons z zs ihz => intro l2 a0 ⟨h1, h2⟩; exact ⟨h1, ihz l2 z.2 h2⟩
    exact aux pref₀ [(mj, bj)] 0 hinc₀_pref
  have hp0_le : ∀ q ∈ pref₀, q.2 ≤ aj := by
    have hle : ∀ (l : List (Nat × Nat)) (a0 : Nat), StrictlyInc a0 l →
        ∀ q ∈ l, q.2 ≤ (match l.getLast? with | none => a0 | some r => r.2) := by
      intro l; induction l with
      | nil => intro _ _ _ h; simp at h
      | cons z zs ihz =>
        intro a0 ⟨_, hr⟩ q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · cases zs with
          | nil => simp
          | cons y ys =>
            rw [List.getLast?_cons_cons]
            have := ihz q.2 hr y List.mem_cons_self
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil y ys)] at this ⊢
            have hqy : q.2 < y.2 := hr.1; dsimp only at this ⊢; omega
        · cases zs with | nil => simp at hq' | cons y ys => rw [List.getLast?_cons_cons]; exact ihz z.2 hr q hq'
    intro q hq
    have := hle pref₀ 0 hinc_p0 q hq
    cases hgl : pref₀.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) (List.ne_nil_of_mem hq)
    | some r => have hr2 := hpref₀_some r hgl; rw [hgl] at this; dsimp only at this; omega
  have hinc_s0 : StrictlyInc bj suff₀ := by
    cases hs : suff₀ with | nil => trivial | cons _ _ => exact hs ▸ (hsne_suff (by simp [hs])).1.strictlyInc
  have hs0_lt : ∀ q ∈ suff₀, q.2 < L := by
    intro q hq
    have hne : suff₀ ≠ [] := List.ne_nil_of_mem hq
    have hv := (hsne_suff hne).1
    have aux : ∀ (l : List (Nat × Nat)) (a0 : Nat), ValidPlan L a0 l → ∀ r ∈ l, r.2 < L := by
      intro l; induction l with
      | nil => intro _ h; simp [ValidPlan] at h
      | cons seg rest ih =>
        intro a0 hvl r hr
        cases rest with
        | nil => rcases List.mem_singleton.mp hr with rfl; have := hvl.2; omega
        | cons _ _ =>
          rcases List.mem_cons.mp hr with rfl | hr'
          · have := hvl.2.1; omega
          · exact ih seg.2 hvl.2.2 r hr'
    exact aux suff₀ bj hv q hq
  -- Prove the 4 residual-face equalities (`pref_R`, `suff_R`, `pref₀`, `suff₀`)!
  have hres_pref_R : (planResidFaces u' n 0 pref_R).map (fun r => Face.mk (r.vertices.map φ) r.isFinal) =
      planResidFaces u_R (n + M₀) 0 pref_R := by
    have h1 := hmap_res_gen id u' u_R (d_L + 1) pref_R n (n + M₀) 0 (hsub_range hφ_1)
      (fun _ _ _ => rfl)
      (fun k _ hk => by dsimp only [id]; rw [hu'_lo k (by omega), hu_R_lo k (by omega), hφ_lt _ (hu_lt _)])
      (by omega) (fun q hq => by have := hpref_R_le q hq; omega) hinc_pref_R
    simpa [hshift_id] using h1
  have hres_suff_R : (planResidFaces u' (c_br + m_bridge) (shiftR p_R) suff_R').map (fun r => Face.mk (r.vertices.map φ) r.isFinal) =
      planResidFaces u_R (c_R_br + M_bridge) p_R suff_R := by
    exact hmap_res_gen shiftR u' u_R L_R suff_R (c_br + m_bridge) (c_R_br + M_bridge) p_R (hsub_range hφ_3)
      (fun k hk _ => by dsimp only [shiftR]; omega)
      (fun k hk hkL => by rw [hu'_shiftR k (by omega) hkL, hu_R_hi k (by omega) hkL, hφ_lt _ (hu_lt _)])
      hpR_lt hsuff_R_lt hinc_suff_R
  have hres_pref₀ : (planResidFaces u_T c_H₁' 0 pref₀).map (fun r => Face.mk (r.vertices.map φ) r.isFinal) =
      planResidFaces u n 0 pref₀ := by
    have h1 := hmap_res_gen id u_T u (a_R + 1) pref₀ c_H₁' n 0 (hsub_range hφ_4)
      (fun _ _ _ => rfl)
      (fun k _ hk => by dsimp only [id]; rw [hu_T_lo k (by omega), hφ_lt _ (hu_lt _)])
      (by omega) (fun q hq => by have := hp0_le q hq; omega) hinc_p0
    simpa [hshift_id] using h1
  have hres_suff₀ : (planResidFaces u_T (c_H₁' + M_pref₀ + planNewCount mid₂) (shiftT bj) suff₀').map
        (fun r => Face.mk (r.vertices.map φ) r.isFinal) =
      planResidFaces u (c_j + mj) bj suff₀ := by
    exact hmap_res_gen shiftT u_T u L suff₀ (c_H₁' + M_pref₀ + planNewCount mid₂) (c_j + mj) bj (hsub_range hφ_6)
      (fun k hk _ => by dsimp only [shiftT]; omega)
      (fun k hk hkL => by rw [hu_T_hi k (by omega) hkL, hφ_lt _ (hu_lt _)])
      hbj_lt hs0_lt hinc_s0
  -- Prove the 2 final-face equalities (`F*` and `F₀'`)!
  have hpf_steps₁' : (planFinalVerts u' n 0 steps₁').map φ =
      planFinalVerts u_R (n + M₀) 0 steps_R := by
    have hpf_pR : (planFinalVerts u' n 0 pref_R).map φ = planFinalVerts u_R (n + M₀) 0 pref_R := by
      have h1 := hmap_pf_gen id u' u_R (d_L + 1) pref_R n (n + M₀) 0 (hsub_range hφ_1)
        (fun k _ hk => by dsimp only [id]; rw [hu'_lo k (by omega), hu_R_lo k (by omega), hφ_lt _ (hu_lt _)])
        (by omega) (fun q hq => by have := hpref_R_le q hq; omega) hinc_pref_R
      simpa [hshift_id] using h1
    have hpf_sR : (planFinalVerts u' (c_br + m_bridge) (shiftR p_R) suff_R').map φ =
        planFinalVerts u_R (c_R_br + M_bridge) p_R suff_R :=
      hmap_pf_gen shiftR u' u_R L_R suff_R (c_br + m_bridge) (c_R_br + M_bridge) p_R (hsub_range hφ_3)
        (fun k hk hkL => by rw [hu'_shiftR k (by omega) hkL, hu_R_hi k (by omega) hkL, hφ_lt _ (hu_lt _)])
        hpR_lt hsuff_R_lt hinc_suff_R
    have hsp_R : steps_R = pref_R ++ ((hits ++ [(mt, p_R)]) ++ suff_R) := by
      rw [hsplit_R]; simp [List.append_assoc]
    rw [show steps₁' = pref_R ++ (m_bridge, shiftR p_R) :: suff_R' from rfl, hsp_R,
        planFinalVerts_append, planFinalVerts_append, List.map_append, List.map_dropLast, hpf_pR]
    congr 1
    have hbr_tail : ∀ (a0 : Nat), a0 = p_L →
        (planFinalVerts u' c_br a0 ((m_bridge, shiftR p_R) :: suff_R')).map φ =
          planFinalVerts u_R c_R_br a0 ((hits ++ [(mt, p_R)]) ++ suff_R) := by
      intro a0 ha0; rw [ha0]
      rw [planFinalVerts, List.cons_append, List.map_cons, List.map_append,
          show φ (u' p_L) = u_R p_L by rw [hu'_lo p_L (by dsimp only [d_L] at hpL_le; omega), hu_R_lo p_L hpL_le, hφ_lt _ (hu_lt _)],
          hφ_2, hpf_sR]
      rw [planFinalVerts_append]
      have hgl : (hits ++ [(mt, p_R)]).getLast? = some (mt, p_R) := by simp
      rw [hgl]; dsimp only
      have hpn_br : planNewCount (hits ++ [(mt, p_R)]) = M_bridge := by
        simp [planNewCount_append, planNewCount, M_bridge, M_hits]
      rw [hpn_br]
      have hbr_eq := planFinalVerts_bridge_eq hu_R_mid hits c_R_br p_L mt p_R hhits_b
      rw [← hbr_eq]
      have hdl : (u_R p_L :: b_br ++ [u_R p_R]).dropLast = u_R p_L :: b_br := by
        rw [List.dropLast_concat]
      rw [hdl]
      have hhd_sR : (planFinalVerts u_R (c_R_br + M_bridge) p_R suff_R).head! = u_R p_R := by
        cases suff_R <;> simp [planFinalVerts]
      simp
    cases hgl : pref_R.getLast? with
    | none => dsimp only; exact hbr_tail 0 (hpref_R_none hgl).symm
    | some seg => dsimp only; exact hbr_tail seg.2 (hpref_R_some seg hgl)
  -- Compute `((List.range' (a_R + 1) m_bridge).map u_T).map φ = b_br.reverse`!
  have hT_mid_map : ((List.range' (a_R + 1) m_bridge).map u_T).map φ = b_br.reverse := by
    have h1 : (List.range' (a_R + 1) m_bridge).map u_T = (List.range' c_br m_bridge).reverse := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.length_map, List.length_range'] at hi1
        rw [List.getElem_map, List.getElem_range', List.getElem_reverse, List.getElem_range']
        simp only [Nat.one_mul, List.length_range']
        exact hu_T_mid i hi1
    rw [h1, List.map_reverse, hφ_2]
  have hb_br_split : b_br = bridgePermTargets c_j d_M hits c_R_br 0 ++ List.range' (c_R_br + M_hits) mt := by
    have aux : ∀ (ys : List (Nat × Nat)) (c0 m0 : Nat),
        bridgePermTargets c_j d_M ys c0 m0 =
          bridgePermTargets c_j d_M ys c0 0 ++ List.range' (c0 + planNewCount ys) m0 := by
      intro ys; induction ys with
      | nil => intro c0 m0; simp [bridgePermTargets, planNewCount]
      | cons seg rest ihy =>
        rcases seg with ⟨m, y⟩
        intro c0 m0
        simp only [bridgePermTargets, planNewCount, ihy (c0 + m) m0, List.cons_append, List.append_assoc]
        rw [Nat.add_assoc c0 m]
    exact aux hits c_R_br mt
  have hT_mid_1 : ((List.range' (a_R + 1) mt).map u_T).map φ = (List.range' (c_R_br + M_hits) mt).reverse := by
    have ht := congrArg (List.take mt) hT_mid_map
    have hrng : List.range' (a_R + 1) m_bridge = List.range' (a_R + 1) mt ++ List.range' (a_R + 1 + mt) (t + M_hits) := by
      have hlen : m_bridge = mt + (t + M_hits) := by dsimp only [m_bridge, M_bridge]; omega
      conv_lhs => rw [hlen, ← List.range'_append]
      simp only [Nat.one_mul]
    rw [hrng, List.map_append, List.map_append, List.take_append_of_le_length (by simp),
        List.take_of_length_le (by simp), hb_br_split, List.reverse_append,
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at ht
    exact ht
  have hT_mid_2 : ((List.range' (a_R + 1 + mt) (t + M_hits)).map u_T).map φ =
      (bridgePermTargets c_j d_M hits c_R_br 0).reverse := by
    have hd := congrArg (List.drop mt) hT_mid_map
    have hrng : List.range' (a_R + 1) m_bridge = List.range' (a_R + 1) mt ++ List.range' (a_R + 1 + mt) (t + M_hits) := by
      have hlen : m_bridge = mt + (t + M_hits) := by dsimp only [m_bridge, M_bridge]; omega
      conv_lhs => rw [hlen, ← List.range'_append]
      simp only [Nat.one_mul]
    rw [hrng, List.map_append, List.map_append, List.drop_append_of_le_length (by simp),
        List.drop_eq_nil_of_le (by simp), List.nil_append, hb_br_split, List.reverse_append,
        List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp), List.nil_append] at hd
    exact hd
  -- Final face `F₀'` of `H₂'` maps identically to `planFinalVerts u n 0 steps₀`!
  have hpf_steps₂' : (planFinalVerts u_T c_H₁' 0 steps₂').map φ = planFinalVerts u n 0 steps₀ := by
    have hpf_p0 : (planFinalVerts u_T c_H₁' 0 pref₀).map φ = planFinalVerts u n 0 pref₀ := by
      have h1 := hmap_pf_gen id u_T u (a_R + 1) pref₀ c_H₁' n 0 (hsub_range hφ_4)
        (fun k _ hk => by dsimp only [id]; rw [hu_T_lo k (by omega), hφ_lt _ (hu_lt _)])
        (by omega) (fun q hq => by have := hp0_le q hq; omega) hinc_p0
      simpa [hshift_id] using h1
    have hpf_s0 : (planFinalVerts u_T (c_H₁' + M_pref₀ + planNewCount mid₂) (shiftT bj) suff₀').map φ =
        planFinalVerts u (c_j + mj) bj suff₀ :=
      hmap_pf_gen shiftT u_T u L suff₀ (c_H₁' + M_pref₀ + planNewCount mid₂) (c_j + mj) bj (hsub_range hφ_6)
        (fun k hk hkL => by rw [hu_T_hi k (by omega) hkL, hφ_lt _ (hu_lt _)])
        hbj_lt hs0_lt hinc_s0
    conv_lhs => rw [show steps₂' = pref₀ ++ (mid₂ ++ suff₀') by simp [steps₂', List.append_assoc], planFinalVerts_append]
    conv_rhs => rw [hsplit₀, planFinalVerts_append]
    rw [List.map_append, List.map_dropLast, hpf_p0]
    congr 1
    have hmid_tail : ∀ (a0 : Nat), a0 = aj →
        (planFinalVerts u_T (c_H₁' + M_pref₀) a0 (mid₂ ++ suff₀')).map φ =
          planFinalVerts u c_j a0 ((mj, bj) :: suff₀) := by
      intro a0 ha0; rw [ha0]
      rw [planFinalVerts_append, List.map_append, List.map_dropLast]
      cases hgl : mid₂.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) (mid2Aux_ne_nil _ _ _ _ _)
      | some seg =>
        have h1 := mid2Aux_getLast? d_L (shiftT bj) hits.reverse d_M (a_R + 1 + mt)
        rw [hgl, Option.map_some, Option.some.injEq] at h1
        dsimp only; rw [h1, hpf_s0]
        have hmid_pf := planFinalVerts_mid2_map (u_T := u_T) (φ := φ) (c_j := c_j) (d_L := d_L)
          (d_M := d_M) (shiftT_bj := shiftT bj) (u_bj := u bj)
          (by rw [hu_T_hi bj (by dsimp only [a_L, d_L] at hpL_le ⊢; omega) hbj_lt, hφ_lt _ (hu_lt _)])
          hits (c_H₁' + M_pref₀) c_R_br aj d_M (a_R + 1 + mt) mt (le_refl _) hhit_rev_ok hφ_5 hT_mid_2
        have hhd_m : planFinalVerts u_T (c_H₁' + M_pref₀) aj mid₂ =
            u_T aj :: (planFinalVerts u_T (c_H₁' + M_pref₀) aj mid₂).tail := by
          cases hm : mid₂ with | nil => exact absurd hm (mid2Aux_ne_nil _ _ _ _ _) | cons _ _ => simp [planFinalVerts]
        have hmap_m : (planFinalVerts u_T (c_H₁' + M_pref₀) aj mid₂).map φ =
            u aj :: List.range' c_j mj ++ [u bj] := by
          conv_lhs => rw [hhd_m]
          rw [List.map_cons, hu_T_lo aj (by omega), hφ_lt _ (hu_lt _), hmid_pf]
          simp [d_M]
        rw [hmap_m, List.dropLast_concat, planFinalVerts]
    cases hgl : pref₀.getLast? with
    | none => dsimp only; exact hmid_tail 0 (hpref₀_none hgl).symm
    | some seg => dsimp only; exact hmid_tail seg.2 (hpref₀_some seg hgl)
  -- Residual-face bijection between `mid₂` and `bridge_R = hits ++ [(mt, p_R)]`!
  have hres_mid₂_forall2 :
      List.Forall₂ (fun r1 r2 => r1.isFinal = r2.isFinal ∧ cong (r1.vertices.map φ) r2.vertices)
        (planResidFaces u_T (c_H₁' + M_pref₀) aj mid₂)
        (planResidFaces u_R c_R_br p_L (hits ++ [(mt, p_R)])).reverse := by
    refine planResidFaces_mid2_forall2 hu_R_mid hits (c_H₁' + M_pref₀) c_R_br p_L aj d_M (a_R + 1 + mt) mt p_R
      hpL_le (by omega) (le_refl _) hpR_gt (by omega)
      (by dsimp only [shiftT, m_bridge, M_bridge, a_L]; omega)
      (by dsimp only [a_R]; omega) hinc_br hhits_b hφ_5 ?_ hT_mid_2 ?_
      (by dsimp only [shiftT, m_bridge, M_bridge, M_hits, t, a_L, d_L]; omega)
    · -- `harc_tail`: `range' aj (a_R + 1 + mt - aj)` = `range' aj (a_R - aj + 1) ++ range' (a_R + 1) mt`!
      have hsp : List.range' aj (a_R + 1 + mt - aj) = List.range' aj (a_R - aj + 1) ++ List.range' (a_R + 1) mt := by
        have hlen : a_R + 1 + mt - aj = (a_R - aj + 1) + mt := by omega
        conv_lhs => rw [hlen, ← List.range'_append]
        simp only [Nat.one_mul]; congr 2; omega
      rw [hsp, List.map_append, List.map_append, hT_mid_1]
      congr 1
      apply List.ext_getElem
      · simp [a_R]; omega
      · intro i hi1 hi2
        simp only [List.length_map, List.length_range'] at hi1
        rw [List.getElem_map, List.getElem_map, List.getElem_map, List.getElem_range', List.getElem_range',
            hu_T_lo (aj + 1 * i) (by omega), hφ_lt _ (hu_lt _), hu_R_hi (d_M + 1 + 1 * i) (by omega) (by omega)]
        congr 1; omega
    · -- `harc_end`: `range' (a_R + 1 + mt + t + M_hits) (d_L - p_L + 1)` maps to `range' p_L (d_L - p_L + 1)`!
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.length_map, List.length_range'] at hi1
        have hk : a_R + 1 + mt + t + M_hits + 1 * i = shiftT (a_L + i) := by
          dsimp only [shiftT, m_bridge, M_bridge, M_hits, t]; omega
        rw [List.getElem_map, List.getElem_map, List.getElem_map, List.getElem_range', List.getElem_range',
            hk, hu_T_hi (a_L + i) (by omega) (by omega), hφ_lt _ (hu_lt _), hu_R_lo (p_L + 1 * i) (by omega)]
        congr 1; dsimp only [a_L]; omega
  -- Decompose `planResidFaces` of `steps₂'` and `steps_R`!
  have hres_steps₂'_sp : planResidFaces u_T c_H₁' 0 steps₂' =
      planResidFaces u_T c_H₁' 0 pref₀ ++
      planResidFaces u_T (c_H₁' + M_pref₀) aj mid₂ ++
      planResidFaces u_T (c_H₁' + M_pref₀ + planNewCount mid₂) (shiftT bj) suff₀' := by
    rw [show steps₂' = (pref₀ ++ mid₂) ++ suff₀' from rfl, planResidFaces_append, planResidFaces_append,
        planNewCount_append]
    have hmid_end : (pref₀ ++ mid₂).getLast?.map Prod.snd = some (shiftT bj) := by
      have hne : mid₂ ≠ [] := mid2Aux_ne_nil _ _ _ _ _
      rw [List.getLast?_append_of_ne_nil _ hne]
      exact mid2Aux_getLast? d_L (shiftT bj) hits.reverse d_M (a_R + 1 + mt)
    congr 1
    · congr 1
      cases hgl : pref₀.getLast? with
      | none => dsimp only; rw [← hpref₀_none hgl]
      | some seg => dsimp only; rw [hpref₀_some seg hgl]
    · cases hgl : (pref₀ ++ mid₂).getLast? with
      | none => rw [hgl] at hmid_end; simp at hmid_end
      | some seg =>
        rw [hgl, Option.map_some, Option.some.injEq] at hmid_end
        dsimp only; rw [hmid_end, Nat.add_assoc]
  have hres_steps_R_sp : planResidFaces u_R (n + M₀) 0 steps_R =
      planResidFaces u_R (n + M₀) 0 pref_R ++
      planResidFaces u_R c_R_br p_L (hits ++ [(mt, p_R)]) ++
      planResidFaces u_R (c_R_br + M_bridge) p_R suff_R := by
    have hsp : steps_R = (pref_R ++ (hits ++ [(mt, p_R)])) ++ suff_R := by
      rw [hsplit_R]; simp [List.append_assoc]
    rw [hsp, planResidFaces_append, planResidFaces_append, planNewCount_append]
    have hgl_br : (pref_R ++ (hits ++ [(mt, p_R)])).getLast? = some (mt, p_R) := by simp
    have hpn_br : planNewCount (hits ++ [(mt, p_R)]) = M_bridge := by
      simp [planNewCount_append, planNewCount, M_bridge, M_hits]
    rw [hgl_br, hpn_br]; dsimp only
    rw [← Nat.add_assoc (n + M₀) M_pref_R M_bridge]
    congr 1; congr 1
    cases hgl : pref_R.getLast? with
    | none => dsimp only; rw [← hpref_R_none hgl]
    | some seg => dsimp only; rw [hpref_R_some seg hgl]
  -- Helper: every `r ∈ planResidFaces pref₀` or `suff₀` satisfies `r ≠ R`, and every `r ∈ planResidFaces pref_R` or `suff_R'` satisfies `r ≠ T`!
  have hres_ne_R : ∀ r ∈ planResidFaces u n 0 pref₀ ++ planResidFaces u (c_j + mj) bj suff₀, r ≠ R := by
    intro r hr heq
    rcases List.mem_append.mp hr with hp | hs
    · -- `r ∈ planResidFaces u n 0 pref₀`: `u s ∉ r.vertices`, contradicting `u s ∈ R.vertices`!
      have hnot : ∀ (l : List (Nat × Nat)) (c0 a0 : Nat), n ≤ c0 → a0 ≤ aj → (∀ q ∈ l, q.2 ≤ aj) →
          r ∈ planResidFaces u c0 a0 l → u s ∉ r.vertices := by
        intro l; induction l with
        | nil => intro _ _ _ _ _ h; simp [planResidFaces] at h
        | cons seg rest ih =>
          obtain ⟨m, b⟩ := seg
          intro c0 a0 hc0 ha0 hle hr'
          have hb_aj := hle (m, b) List.mem_cons_self
          rw [planResidFaces] at hr'
          split at hr'
          · exact ih (c0 + m) b (by omega) hb_aj (fun q hq => hle q (List.mem_cons_of_mem _ hq)) hr'
          · rcases List.mem_cons.mp hr' with rfl | hr''
            · intro hm
              rcases List.mem_append.mp hm with h1 | h2
              · obtain ⟨i, _, hi⟩ := List.mem_range'.mp (List.mem_reverse.mp h1)
                exact absurd (hu_lt s) (Nat.not_lt.mpr (Nat.le_trans hc0 (by rw [hi]; exact Nat.le_add_right _ _)))
              · obtain ⟨k, hk, hku⟩ := List.mem_map.mp h2
                obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hk
                have := nextVertices_inj hd hv₀ (by omega) (by omega) hku; omega
            · exact ih (c0 + m) b (by omega) hb_aj (fun q hq => hle q (List.mem_cons_of_mem _ hq)) hr''
      exact hnot pref₀ n 0 (le_refl _) (Nat.zero_le _) hp0_le hp (heq ▸ hv_R)
    · -- `r ∈ planResidFaces u (c_j + mj) bj suff₀`: `r` contains either a vertex `≥ c_j + mj` or `u (a0 + 1)` with `bj < a0 + 1 < L`,
      -- neither of which is in `R.vertices`!
      have hR_vert_bound : ∀ w ∈ R.vertices, w < c_j + mj ∧ (∀ k, bj < k → k < L → w ≠ u k) := by
        intro w hw
        rw [hR_eq] at hw
        rcases List.mem_append.mp hw with h1 | h2
        · obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp (List.mem_reverse.mp h1)
          refine ⟨Nat.add_lt_add_left (by omega : 1 * i < mj) c_j, fun k _ _ heq' => ?_⟩
          exact absurd (hu_lt k) (Nat.not_lt.mpr (by rw [← heq']; dsimp only [c_j]; omega))
        · obtain ⟨k0, hk0, rfl⟩ := List.mem_map.mp h2
          obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hk0
          refine ⟨Nat.lt_of_lt_of_le (hu_lt _) (by dsimp only [c_j]; omega), fun k hk1 hk2 heq' => ?_⟩
          have := nextVertices_inj hd hv₀ (by omega) hk2 heq'; omega
      have hcontra : ∀ (l : List (Nat × Nat)) (c0 a0 : Nat), c_j + mj ≤ c0 → bj ≤ a0 →
          StrictlyInc a0 l → (∀ q ∈ l, q.2 < L) → r ∈ planResidFaces u c0 a0 l → False := by
        intro l; induction l with
        | nil => intro _ _ _ _ _ _ h; simp [planResidFaces] at h
        | cons seg rest ih =>
          obtain ⟨m, b⟩ := seg
          intro c0 a0 hc0 ha0 ⟨hab, hinc⟩ hlt hr'
          have hbL := hlt (m, b) List.mem_cons_self
          rw [planResidFaces] at hr'
          split at hr'
          · exact ih (c0 + m) b (by omega) (by omega) hinc (fun q hq => hlt q (List.mem_cons_of_mem _ hq)) hr'
          · rename_i hns
            rcases List.mem_cons.mp hr' with rfl | hr''
            · cases hm : m with
              | zero =>
                subst hm
                have hab2 : a0 + 1 < b := by by_contra hc; apply hns; simp [show b = a0 + 1 by omega]
                have hm_in : u (a0 + 1) ∈ R.vertices := by
                  rw [← heq]; refine List.mem_append_right _ (List.mem_map.mpr ⟨a0 + 1, ?_, rfl⟩)
                  exact List.mem_range'.mpr ⟨1, by omega, by omega⟩
                exact (hR_vert_bound _ hm_in).2 (a0 + 1) (by omega) (by omega) rfl
              | succ k =>
                subst hm
                have hm_in : c0 ∈ R.vertices := by
                  rw [← heq]; refine List.mem_append_left _ (List.mem_reverse.mpr ?_)
                  exact List.mem_range'.mpr ⟨0, by omega, by omega⟩
                have hlt_c0 : c0 < c_j + mj := (hR_vert_bound _ hm_in).1
                omega
            · exact ih (c0 + m) b (by omega) (by omega) hinc (fun q hq => hlt q (List.mem_cons_of_mem _ hq)) hr''
      exact hcontra suff₀ (c_j + mj) bj (le_refl _) (le_refl _) hinc_s0 hs0_lt hs
  have hres_ne_T : ∀ r ∈ planResidFaces u' n 0 pref_R ++ planResidFaces u' (c_br + m_bridge) (shiftR p_R) suff_R', r ≠ T := by
    intro r hr heq
    rcases List.mem_append.mp hr with hp | hs
    · -- `r ∈ planResidFaces u' n 0 pref_R`: `u' (L - s) = v₀ ∉ r.vertices`, contradicting `hv₀_T`!
      have hv0_eq : v₀ = u' (L - s) := by have := hu'_hi 0 (by omega); simpa [Nat.add_zero, u, Face.nextVertices] using this.symm
      have hnot : ∀ (l : List (Nat × Nat)) (c0 a0 : Nat), n ≤ c0 → a0 ≤ d_L → (∀ q ∈ l, q.2 ≤ d_L) →
          r ∈ planResidFaces u' c0 a0 l → u' (L - s) ∉ r.vertices := by
        intro l; induction l with
        | nil => intro _ _ _ _ _ h; simp [planResidFaces] at h
        | cons seg rest ih =>
          obtain ⟨m, b⟩ := seg
          intro c0 a0 hc0 ha0 hle hr'
          have hb_dL := hle (m, b) List.mem_cons_self
          rw [planResidFaces] at hr'
          split at hr'
          · exact ih (c0 + m) b (by omega) hb_dL (fun q hq => hle q (List.mem_cons_of_mem _ hq)) hr'
          · rcases List.mem_cons.mp hr' with rfl | hr''
            · intro hm
              rcases List.mem_append.mp hm with h1 | h2
              · obtain ⟨i, _, hi⟩ := List.mem_range'.mp (List.mem_reverse.mp h1)
                dsimp only [u'] at hi
                exact absurd (minGraphProps9' hmgp hfg (nextVertices_mem hv (L - s)))
                  (Nat.not_lt.mpr (Nat.le_trans hc0 (by rw [hi]; exact Nat.le_add_right _ _)))
              · obtain ⟨k, hk, hku⟩ := List.mem_map.mp h2
                obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hk
                have := nextVertices_inj hd hv (by omega) (by omega) hku; omega
            · exact ih (c0 + m) b (by omega) hb_dL (fun q hq => hle q (List.mem_cons_of_mem _ hq)) hr''
      exact hnot pref_R n 0 (le_refl _) (Nat.zero_le _) hpref_R_le hp (by rw [← hv0_eq, heq]; exact hv₀_T)
    · -- `r ∈ planResidFaces u' (c_br + m_bridge) (shiftR p_R) suff_R'`!
      have hT_vert_bound : ∀ w ∈ T.vertices, w < c_br + m_bridge ∧ (∀ k, shiftR p_R < k → k < L → w ≠ u' k) := by
        intro w hw
        rcases List.mem_append.mp hw with h1 | h2
        · obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp (List.mem_reverse.mp h1)
          refine ⟨Nat.add_lt_add_left (by omega : 1 * i < m_bridge) c_br, fun k _ _ heq' => ?_⟩
          dsimp only [u'] at heq'
          exact absurd (minGraphProps9' hmgp hfg (nextVertices_mem hv k))
            (Nat.not_lt.mpr (by rw [← heq']; dsimp only [c_br]; omega))
        · obtain ⟨k0, hk0, rfl⟩ := List.mem_map.mp h2
          obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hk0
          refine ⟨Nat.lt_of_lt_of_le (minGraphProps9' hmgp hfg (nextVertices_mem hv _)) (by dsimp only [c_br]; omega),
            fun k hk1 hk2 heq' => ?_⟩
          have := nextVertices_inj hd hv (by dsimp only [shiftR] at hi; omega) hk2 heq'; omega
      have hinc_sR' : StrictlyInc (shiftR p_R) suff_R' := by
        have aux : ∀ (l : List (Nat × Nat)) (a0 : Nat), d_M < a0 → StrictlyInc a0 l → StrictlyInc (shiftR a0) (shiftPlan shiftR l) := by
          intro l; induction l with
          | nil => intro _ _ _; trivial
          | cons seg rest ih => intro a0 ha0 ⟨hab, hr⟩; exact ⟨by dsimp only [shiftR]; omega, ih seg.2 (by omega) hr⟩
        exact aux suff_R p_R hpR_gt hinc_suff_R
      have hsR'_lt : ∀ q ∈ suff_R', q.2 < L := by
        intro q hq
        have aux : ∀ (l : List (Nat × Nat)) (r : Nat × Nat), r ∈ shiftPlan shiftR l → ∃ w ∈ l, r = (w.1, shiftR w.2) := by
          intro l; induction l with
          | nil => intro _ h; simp [shiftPlan] at h
          | cons seg rest ih =>
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact ⟨seg, List.mem_cons_self, rfl⟩
            · obtain ⟨w, hw, heq'⟩ := ih r hr'; exact ⟨w, List.mem_cons_of_mem _ hw, heq'⟩
        obtain ⟨w, hw, rfl⟩ := aux suff_R q hq
        have := hsuff_R_lt w hw; dsimp only [shiftR]; omega
      have hcontra : ∀ (l : List (Nat × Nat)) (c0 a0 : Nat), c_br + m_bridge ≤ c0 → shiftR p_R ≤ a0 →
          StrictlyInc a0 l → (∀ q ∈ l, q.2 < L) → r ∈ planResidFaces u' c0 a0 l → False := by
        intro l; induction l with
        | nil => intro _ _ _ _ _ _ h; simp [planResidFaces] at h
        | cons seg rest ih =>
          obtain ⟨m, b⟩ := seg
          intro c0 a0 hc0 ha0 ⟨hab, hinc⟩ hlt hr'
          have hbL := hlt (m, b) List.mem_cons_self
          rw [planResidFaces] at hr'
          split at hr'
          · exact ih (c0 + m) b (by omega) (by omega) hinc (fun q hq => hlt q (List.mem_cons_of_mem _ hq)) hr'
          · rename_i hns
            rcases List.mem_cons.mp hr' with rfl | hr''
            · cases hm : m with
              | zero =>
                subst hm
                have hab2 : a0 + 1 < b := by by_contra hc; apply hns; simp [show b = a0 + 1 by omega]
                have hm_in : u' (a0 + 1) ∈ T.vertices := by
                  rw [← heq]; refine List.mem_append_right _ (List.mem_map.mpr ⟨a0 + 1, ?_, rfl⟩)
                  exact List.mem_range'.mpr ⟨1, by omega, by omega⟩
                exact (hT_vert_bound _ hm_in).2 (a0 + 1) (by omega) (by omega) rfl
              | succ k =>
                subst hm
                have hm_in : c0 ∈ T.vertices := by
                  rw [← heq]; refine List.mem_append_left _ (List.mem_reverse.mpr ?_)
                  exact List.mem_range'.mpr ⟨0, by omega, by omega⟩
                have hlt_c0 : c0 < c_br + m_bridge := (hT_vert_bound _ hm_in).1
                omega
            · exact ih (c0 + m) b (by omega) (by omega) hinc (fun q hq => hlt q (List.mem_cons_of_mem _ hq)) hr''
      exact hcontra suff_R' (c_br + m_bridge) (shiftR p_R) (le_refl _) (le_refl _) hinc_sR' hsR'_lt hs
  -- Assemble `PartialIso H₂' H₂`!
  have hc_H₂_eq : H₂.countVertices = n + (M₀ + M_R) := by rw [hc_H₂, hc_H₁]; omega
  have hc_H₂'_eq : H₂'.countVertices = n + (M₀ + M_R) := by rw [hc_H₂', hc_H₁', hnc₁']; omega
  have hT_nf_b : T.isFinal = false := rfl
  refine ⟨H₁', hH₁'_gen, H₂', hstep2', φ, false, ⟨by rw [hc_H₂_eq, hc_H₂'_eq], ?_, ?_, ?_⟩⟩
  · -- Vertex range `[0 ..< n + M₀ + M_R]` preserved!
    intro w hw
    rw [hc_H₂'_eq] at hw; rw [hc_H₂_eq]
    by_cases hwn : w < n
    · rw [hφ_lt w hwn]; omega
    · have hge : n ≤ w := Nat.le_of_not_lt hwn
      have hlt : w - n < M₀ + M_R := by omega
      have hw_eq : w = n + (w - n) := by omega
      rw [hw_eq, permOfRangeList_in hlt]
      exact (hys_bnd _ (List.getElem_mem (hys_len.symm ▸ hlt))).2
  · -- Forward face map: `H₂'.faces → H₂.faces`!
    intro g' hg'
    rcases hfwd_H₂' g' hg' with ⟨hg'1', hneT⟩ | hres₂' | ⟨hfin₂', hcong₂'⟩
    · rcases hfwd_H₁' g' hg'1' with ⟨hg'H, hnef⟩ | hres₁' | ⟨hfin₁', hcong₁'⟩
      · -- Old face `g' ∈ H.faces, g' ≠ f` -> survives into `H₁` and `H₂` (since `g' ≠ R`, as `g' ∈ H.faces` and `R` has `u s ∈ R` or `c_j`... wait: could `g' = R`? NO! If `g' ∈ H.faces` and `g' = R`, `g'` contains `(u aj, u (aj+1)) ∈ f.edges` contradicting `edges_disj` OR `c_j ≥ n` contradicting `minGraphProps9'`!)
        have hg'_ne_R : g' ≠ R := by
          intro e; rw [e] at hg'H hnef
          cases hm : mj with
          | zero =>
            have hab2 : aj + 1 < bj := by by_contra hc; exact hnskip ⟨hm, by omega⟩
            have hed_R : (u aj, u (aj + 1)) ∈ R.edges := by
              rw [hR_eq, hm]
              have h1 : List.range' aj (bj - aj + 1) = aj :: (aj + 1) :: List.range' (aj + 2) (bj - aj - 1) := by
                have hlen : bj - aj + 1 = (bj - aj - 1) + 1 + 1 := by omega
                rw [hlen, List.range'_succ, List.range'_succ]
              simp only [List.range'_zero, List.reverse_nil, List.nil_append, h1, List.map_cons]
              exact ⟨List.mem_cons_self, by simp [Face.nextVertex, nextElem]⟩
            have hed_f : (u aj, u (aj + 1)) ∈ f.edges := ⟨nextVertices_mem hv₀ aj, rfl⟩
            exact hmgp.2.2.2.2.2.2.2.1 f hfg R hg'H hnef.symm _ hed_f hed_R
          | succ k =>
            have hc_in : c_j ∈ R.vertices := by
              rw [hR_eq, hm]; refine List.mem_append_left _ (List.mem_reverse.mpr ?_)
              exact List.mem_range'.mpr ⟨0, by omega, by omega⟩
            exact absurd (minGraphProps9' hmgp hg'H hc_in) (Nat.not_lt.mpr (by dsimp only [c_j]; omega))
        refine ⟨g', hbwd_H₂ g' (hbwd_H₁ g' hg'H hnef) hg'_ne_R, rfl, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hmap_id : g'.vertices.map φ = g'.vertices := by
          conv_rhs => rw [← List.map_id g'.vertices]
          exact List.map_congr_left fun w hw => hφ_lt w (minGraphProps9' hmgp hg'H hw)
        rw [hmap_id]; exact cong_refl _
      · -- `g' ∈ planResidFaces u' n 0 steps₁'` with `g' ≠ T` -> in `pref_R` or `suff_R'`!
        rw [hres₁'_split, List.mem_append, List.mem_cons] at hres₁'
        rcases hres₁' with h_pR | rfl | h_sR
        · have hm : Face.mk (g'.vertices.map φ) g'.isFinal ∈ planResidFaces u_R (n + M₀) 0 steps_R := by
            rw [hres_steps_R_sp, List.mem_append, List.mem_append]; left; left
            rw [← hres_pref_R]; exact List.mem_map_of_mem h_pR
          exact ⟨Face.mk (g'.vertices.map φ) g'.isFinal, hres_H₂ _ (by rw [hc_H₁]; exact hm), rfl, by simp [cong_refl]⟩
        · exact absurd rfl hneT
        · have hm : Face.mk (g'.vertices.map φ) g'.isFinal ∈ planResidFaces u_R (n + M₀) 0 steps_R := by
            rw [hres_steps_R_sp, List.mem_append]; right
            rw [← hres_suff_R]; exact List.mem_map_of_mem h_sR
          exact ⟨Face.mk (g'.vertices.map φ) g'.isFinal, hres_H₂ _ (by rw [hc_H₁]; exact hm), rfl, by simp [cong_refl]⟩
      · -- Final face `F*` of `H₁'` -> final face `F_R` of `H₂`!
        obtain ⟨F_R, hF_R, hF_R_fin, hF_R_cong⟩ := hfn_H₂
        refine ⟨F_R, hF_R, hfin₁'.trans hF_R_fin.symm, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hc_H₁] at hF_R_cong
        exact cong_trans (hpf_steps₁' ▸ cong_map φ hcong₁') (cong_sym hF_R_cong)
    · -- Residual face `g' ∈ planResidFaces u_T c_H₁' 0 steps₂'`!
      rw [hres_steps₂'_sp, List.mem_append, List.mem_append] at hres₂'
      rcases hres₂' with (h_p0 | h_mid) | h_s0
      · have hm : Face.mk (g'.vertices.map φ) g'.isFinal ∈ planResidFaces u n 0 pref₀ := by
          rw [← hres_pref₀]; exact List.mem_map_of_mem h_p0
        have hm0 : Face.mk (g'.vertices.map φ) g'.isFinal ∈ planResidFaces u n 0 steps₀ := by
          rw [hres₀_split]; exact List.mem_append_left _ hm
        exact ⟨_, hbwd_H₂ _ (hres_H₁ _ hm0) (hres_ne_R _ (List.mem_append_left _ hm)), rfl, by simp [cong_refl]⟩
      · -- In `mid₂` -> matched via `hres_mid₂_forall2` to `bridge_R`!
        obtain ⟨r₂, hr₂_rev, hfin_eq, hcong_r⟩ := forall₂_mem_left hres_mid₂_forall2 g' h_mid
        have hr₂ : r₂ ∈ planResidFaces u_R (n + M₀) 0 steps_R := by
          rw [hres_steps_R_sp, List.mem_append, List.mem_append]; left; right
          exact List.mem_reverse.mp hr₂_rev
        exact ⟨r₂, hres_H₂ r₂ (by rw [hc_H₁]; exact hr₂), hfin_eq, by simp [hcong_r]⟩
      · have hm : Face.mk (g'.vertices.map φ) g'.isFinal ∈ planResidFaces u (c_j + mj) bj suff₀ := by
          rw [← hres_suff₀]; exact List.mem_map_of_mem h_s0
        have hm0 : Face.mk (g'.vertices.map φ) g'.isFinal ∈ planResidFaces u n 0 steps₀ := by
          rw [hres₀_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)
        exact ⟨_, hbwd_H₂ _ (hres_H₁ _ hm0) (hres_ne_R _ (List.mem_append_right _ hm)), rfl, by simp [cong_refl]⟩
    · -- Final face `F₀'` of `H₂'` -> final face `F₀` of `H₁` (`≠ R`, so in `H₂`)!
      obtain ⟨F₀, hF₀, hF₀_fin, hF₀_cong⟩ := hfn_H₁
      have hF₀_ne : F₀ ≠ R := fun e => by rw [e, hR_nf_b] at hF₀_fin; cases hF₀_fin
      refine ⟨F₀, hbwd_H₂ F₀ hF₀ hF₀_ne, hfin₂'.trans hF₀_fin.symm, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact cong_trans (hpf_steps₂' ▸ cong_map φ hcong₂') (cong_sym hF₀_cong)
  · -- Backward face map: `H₂.faces → H₂'.faces`!
    intro g₂ hg₂
    rcases hfwd_H₂ g₂ hg₂ with ⟨hg₂1, hneR⟩ | hres₂ | ⟨hfin₂, hcong₂⟩
    · rcases hfwd_H₁ g₂ hg₂1 with ⟨hg₂H, hnef⟩ | hres₁ | ⟨hfin₁, hcong₁⟩
      · -- Old face `g₂ ∈ H.faces, g₂ ≠ f` -> survives into `H₁'` and `H₂'` (`g₂ ≠ T`)!
        have hg₂_ne_T : g₂ ≠ T := by
          intro e; rw [e] at hg₂H hnef
          cases hm : m_bridge with
          | zero =>
            have hab2 : p_L + 1 < shiftR p_R := by by_contra hc; exact hT_nskip ⟨hm, by dsimp only [shiftR] at hc ⊢; omega⟩
            have hed_T : (u' p_L, u' (p_L + 1)) ∈ T.edges := by
              dsimp only [T]; rw [hm]
              have h1 : List.range' p_L (shiftR p_R - p_L + 1) = p_L :: (p_L + 1) :: List.range' (p_L + 2) (shiftR p_R - p_L - 1) := by
                have hlen : shiftR p_R - p_L + 1 = (shiftR p_R - p_L - 1) + 1 + 1 := by omega
                rw [hlen, List.range'_succ, List.range'_succ]
              simp only [List.range'_zero, List.reverse_nil, List.nil_append, h1, List.map_cons]
              exact ⟨List.mem_cons_self, by simp [Face.nextVertex, nextElem]⟩
            have hed_f : (u' p_L, u' (p_L + 1)) ∈ f.edges := ⟨nextVertices_mem hv p_L, rfl⟩
            exact hmgp.2.2.2.2.2.2.2.1 f hfg T hg₂H hnef.symm _ hed_f hed_T
          | succ k =>
            have hc_in : c_br ∈ T.vertices := by
              dsimp only [T]; rw [hm]; refine List.mem_append_left _ (List.mem_reverse.mpr ?_)
              exact List.mem_range'.mpr ⟨0, by omega, by omega⟩
            exact absurd (minGraphProps9' hmgp hg₂H hc_in) (Nat.not_lt.mpr (by dsimp only [c_br]; omega))
        refine ⟨g₂, hbwd_H₂' g₂ (hbwd_H₁' g₂ hg₂H hnef) hg₂_ne_T, rfl, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hmap_id : g₂.vertices.map φ = g₂.vertices := by
          conv_rhs => rw [← List.map_id g₂.vertices]
          exact List.map_congr_left fun w hw => hφ_lt w (minGraphProps9' hmgp hg₂H hw)
        rw [hmap_id]; exact cong_refl _
      · -- `g₂ ∈ planResidFaces u n 0 steps₀` with `g₂ ≠ R` -> in `pref₀` or `suff₀`!
        rw [hres₀_split, List.mem_append, List.mem_cons] at hres₁
        rcases hres₁ with h_p0 | rfl | h_s0
        · rw [← hres_pref₀] at h_p0
          obtain ⟨r', hr', rfl⟩ := List.mem_map.mp h_p0
          have hm : r' ∈ planResidFaces u_T c_H₁' 0 steps₂' := by
            rw [hres_steps₂'_sp, List.mem_append, List.mem_append]; left; left; exact hr'
          exact ⟨r', hres_H₂' r' hm, rfl, by simp [cong_refl]⟩
        · exact absurd rfl hneR
        · rw [← hres_suff₀] at h_s0
          obtain ⟨r', hr', rfl⟩ := List.mem_map.mp h_s0
          have hm : r' ∈ planResidFaces u_T c_H₁' 0 steps₂' := by
            rw [hres_steps₂'_sp, List.mem_append]; right; exact hr'
          exact ⟨r', hres_H₂' r' hm, rfl, by simp [cong_refl]⟩
      · -- Final face `F₀` of `H₁` -> final face `F₀'` of `H₂'`!
        obtain ⟨F₀', hF₀', hF₀'_fin, hF₀'_cong⟩ := hfn_H₂'
        refine ⟨F₀', hF₀', hF₀'_fin.trans hfin₁.symm, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact cong_trans (hpf_steps₂' ▸ cong_map φ hF₀'_cong) (cong_sym hcong₁)
    · -- Residual face `g₂ ∈ planResidFaces u_R H₁.countVertices 0 steps_R`!
      rw [hc_H₁, hres_steps_R_sp, List.mem_append, List.mem_append] at hres₂
      rcases hres₂ with (h_pR | h_br) | h_sR
      · rw [← hres_pref_R] at h_pR
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp h_pR
        have hm : r' ∈ planResidFaces u' n 0 steps₁' := by rw [hres₁'_split]; exact List.mem_append_left _ hr'
        exact ⟨r', hbwd_H₂' r' (hres_H₁' r' hm) (hres_ne_T r' (List.mem_append_left _ hr')), rfl, by simp [cong_refl]⟩
      · -- In `bridge_R` -> matched via `hres_mid₂_forall2` to `mid₂`!
        obtain ⟨r', hr', hfin_eq, hcong_r⟩ :=
          forall₂_mem_right hres_mid₂_forall2 g₂ (List.mem_reverse.mpr h_br)
        have hm : r' ∈ planResidFaces u_T c_H₁' 0 steps₂' := by
          rw [hres_steps₂'_sp, List.mem_append, List.mem_append]; left; right; exact hr'
        exact ⟨r', hres_H₂' r' hm, hfin_eq, by simp [hcong_r]⟩
      · rw [← hres_suff_R] at h_sR
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp h_sR
        have hm : r' ∈ planResidFaces u' n 0 steps₁' := by
          rw [hres₁'_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hr')
        exact ⟨r', hbwd_H₂' r' (hres_H₁' r' hm) (hres_ne_T r' (List.mem_append_right _ hr')), rfl, by simp [cong_refl]⟩
    · -- Final face `F_R` of `H₂` -> final face `F*` of `H₁'` (`≠ T`, so in `H₂'`)!
      obtain ⟨F₁', hF₁', hF₁'_fin, hF₁'_cong⟩ := hfn_H₁'
      have hF₁'_ne : F₁' ≠ T := fun e => by rw [e, hT_nf_b] at hF₁'_fin; cases hF₁'_fin
      refine ⟨F₁', hbwd_H₂' F₁' hF₁' hF₁'_ne, hF₁'_fin.trans hfin₂.symm, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hc_H₁] at hcong₂
      exact cong_trans (hpf_steps₁' ▸ cong_map φ hF₁'_cong) (cong_sym hcong₂)

/-! ### Section 4: Main Theorem — Property (P2) `peel_any_edge_complete` -/

/-- **Property (P2): Single-`(f, v)` Peeling Completeness**.
For ANY reachable graph `H` (`inv H`) that completes to a final graph `G`
(`RTranCl (next_plane0 p) H G`, `G.final = true`), and ANY non-final face `f ∈ nonFinals H`
and ANY vertex `v ∈ f.vertices`, there exists a polygon size `n ∈ [3 .. 3 + p]`,
a child `H' ∈ generatePolygon n v f H`, and a final graph `G'` such that
`RTranCl (next_plane0 p) H' G'`, `G'.final = true`, and `PartialIso G' G`! -/
theorem peel_any_edge_complete {p : Nat} {H G : Graph}
    (pl : inv H) (hr : RTranCl (next_plane0 p) H G) (hfin : G.final = true) :
    ∀ f ∈ nonFinals H, ∀ v ∈ f.vertices,
      ∃ n, 3 ≤ n ∧ n < 4 + p ∧
      ∃ H' ∈ generatePolygon n v f H,
      ∃ G', RTranCl (next_plane0 p) H' G' ∧ G'.final = true ∧ PartialIso G' G := by
  induction hr with
  | refl =>
    intro f hf
    have hne : nonFinals _ ≠ [] := List.ne_nil_of_mem hf
    have hempty : (nonFinals _).isEmpty = true := hfin
    exact absurd (List.isEmpty_iff.mp hempty) hne
  | @succs H H₁ G hstep hr_rest ih =>
    intro f hf v hv
    have pl₁ : inv H₁ := inv_inv_next_plane0 H H₁ hstep pl
    obtain ⟨f₀, hf₀, v₀, hv₀, n₀, hn₀_mem, hH₁_gen⟩ := next_plane0_ex hstep
    have hn₀ : 3 ≤ n₀ := by rw [List.mem_range'] at hn₀_mem; omega
    have hn₀_ub : n₀ < 4 + p := by rw [List.mem_range'] at hn₀_mem; unfold maxGon at *; omega
    by_cases hfeq : f = f₀
    · -- **Case 2: `f = f₀`**!
      subst hfeq
      by_cases hveq : v = v₀
      · -- Sub-case 2.0: `v = v₀` -> immediate!
        subst hveq
        exact ⟨n₀, hn₀, hn₀_ub, H₁, hH₁_gen, G, hr_rest, hfin, PartialIso_refl G⟩
      · -- Sub-case 2.1: `v ≠ v₀` -> locate `v = f.nextVertices s v₀` with `0 < s < L`!
        have hfg : f ∈ H.faces := (List.mem_filter.mp hf).1
        have hmgp := inv_mgp pl
        have hd : f.vertices.Nodup := minGraphProps3 hmgp hfg
        have hL : 3 ≤ f.vertices.length := mgp_vertices3 hmgp hfg
        have ⟨s, hs_pos, hs_lt, hv_eq⟩ : ∃ s, 0 < s ∧ s < f.vertices.length ∧ v = f.nextVertices s v₀ := by
          have hc := cong_map_nextVertices_range hd hv₀
          have hm : v ∈ (List.range' 0 f.vertices.length).map (fun k => f.nextVertices k v₀) := (cong_mem hc).mp hv
          obtain ⟨k, hk, hkv⟩ := List.mem_map.mp hm
          obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hk
          simp only [Nat.zero_add, Nat.one_mul] at hkv
          have hpos : 0 < i := by
            by_contra h0
            have hi0 : i = 0 := by omega
            subst hi0; exact hveq hkv.symm
          exact ⟨i, hpos, hi, hkv.symm⟩
        -- Unpack `steps₀` from `hH₁_gen`!
        have hH₁_gen' := hH₁_gen
        unfold generatePolygon at hH₁_gen'
        simp only [List.mem_map, List.mem_filter] at hH₁_gen'
        obtain ⟨_, ⟨is₀, ⟨his₀, hndup₀_b⟩, rfl⟩, hH₁_eq⟩ := hH₁_gen'
        have hndup₀ : containsDuplicateEdge H f v₀ is₀ = false := by simpa using hndup₀_b
        obtain ⟨hsteps₀_eq, hval₀, hlen₀⟩ := plan_of_mem_enumerator hn₀ hL his₀
        set steps₀ := planOfEnum is₀
        rw [← hsteps₀_eq] at hndup₀ hH₁_eq
        -- Split `steps₀` at edge `s`!
        obtain ⟨pref₀, suff₀, aj, bj, mj, hsplit₀, haj_lt, hbj_ge, hbj_lt, hp0, hpne, hs0, hsne, hinc₀⟩ :=
          split_plan_at_edge steps₀ 0 s hval₀ hs_pos hs_lt
        by_cases hskip : mj = 0 ∧ bj = aj + 1
        · -- **Sub-case 2a**: `(f.prevVertex v, v)` is a skip edge of `steps₀` -> **Lemma 1**!
          obtain ⟨hmj0, hbj1⟩ := hskip
          have hbj_s : bj = s := by omega
          have haj_s : aj = s - 1 := by omega
          have hpref_end : (match pref₀.getLast? with | none => 0 | some seg => seg.2) = s - 1 := by
            cases hp : pref₀ with
            | nil => rw [hp] at hp0; have := hp0 rfl; simp; omega
            | cons x xs =>
              have h1 := hpne (by simp [hp])
              cases hgl : (x :: xs).getLast? with
              | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) (List.cons_ne_nil _ _)
              | some seg => rw [hp, hgl, Option.map_some, Option.some.injEq] at h1; dsimp only; rw [h1, haj_s]
          obtain ⟨H₁', hH₁'_gen, hiso⟩ := generatePolygon_rotate_start pl hf hv₀ hn₀ hval₀ hlen₀ hndup₀
            (by rw [hsplit₀, hmj0, hbj_s]) hs_pos hs_lt hpref_end
          rw [hH₁_eq] at hiso
          obtain ⟨G', hr', hisoG⟩ := PartialIso_rtrancl_next_plane0 pl₁ (inv_inv_next_plane0 H H₁'
            (in_next_plane0I hH₁'_gen hf (by rw [← hv_eq]; exact hv) hn₀ hn₀_ub) pl)
            (PartialIso_symm hiso) hr_rest
          refine ⟨n₀, hn₀, hn₀_ub, H₁', by rwa [hv_eq], G', hr',
            (PartialIso_final hisoG).symm.trans hfin, PartialIso_symm hisoG⟩
        · -- **Sub-case 2b**: `(f.prevVertex v, v)` lies on residual non-final face `R` -> IH + **Lemma 3**!
          set R : Face := Face.mk ((List.range' (H.countVertices + planNewCount pref₀) mj).reverse ++
              (List.range' aj (bj - aj + 1)).map (fun k => f.nextVertices k v₀)) false
          obtain ⟨_, _, _, hres_H₁, _⟩ := subdivFace_plan_spec pl hf hv₀ hval₀ (by omega)
          rw [hH₁_eq] at hres_H₁
          have hR_res : R ∈ planResidFaces (fun k => f.nextVertices k v₀) H.countVertices 0 steps₀ := by
            rw [hsplit₀, planResidFaces_append, List.mem_append]; right
            have hnskip_b : (mj == 0 && bj == aj + 1) = false := by
              cases hm : (mj == 0 && bj == aj + 1) with
              | false => rfl
              | true => simp only [Bool.and_eq_true, beq_iff_eq] at hm; exact absurd hm hskip
            cases hp : pref₀ with
            | nil =>
              have haj0 := hp0 hp
              simp only [List.getLast?_nil, planResidFaces]
              have hnskip_0 : (mj == 0 && bj == 0 + 1) = false := by rw [haj0] at hnskip_b; exact hnskip_b
              rw [hnskip_0, if_neg (by simp)]
              have hR0 : R = Face.mk ((List.range' (H.countVertices + planNewCount []) mj).reverse ++
                  (List.range' 0 (bj - 0 + 1)).map (fun k => f.nextVertices k v₀)) false := by
                simp only [R, hp, haj0]
              rw [hR0]; exact List.mem_cons_self
            | cons x xs =>
              have h1 := hpne (by simp [hp])
              cases hgl : (x :: xs).getLast? with
              | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) (List.cons_ne_nil _ _)
              | some seg =>
                rw [hp, hgl, Option.map_some, Option.some.injEq] at h1
                dsimp only
                rw [h1, planResidFaces, hnskip_b, if_neg (by simp)]
                have hR1 : R = Face.mk ((List.range' (H.countVertices + planNewCount (x :: xs)) mj).reverse ++
                    (List.range' aj (bj - aj + 1)).map (fun k => f.nextVertices k v₀)) false := by
                  simp only [R, hp]
                rw [hR1]; exact List.mem_cons_self
          have hR_nf : R ∈ nonFinals H₁ := List.mem_filter.mpr ⟨hres_H₁ R hR_res, by simp [Face.final, R]⟩
          have hv_R : v ∈ R.vertices := by
            rw [hv_eq]; refine List.mem_append_right _ (List.mem_map.mpr ⟨s, ?_, rfl⟩)
            exact List.mem_range'.mpr ⟨s - aj, by omega, by omega⟩
          obtain ⟨n_R, hn_R, hn_R_ub, H₂, hH₂_gen, G₁, hr_G₁, hfin_G₁, hiso_G₁⟩ :=
            ih pl₁ hfin R hR_nf v hv_R
          obtain ⟨H₁', hH₁'_gen, H₂', hstep2', hiso_H₂⟩ := commute_nested_face pl hf hv₀ hn₀ hn₀_ub
            hn_R hn_R_ub hval₀ hlen₀ hndup₀ hH₁_eq.symm hsplit₀ haj_lt hbj_ge hbj_lt hp0 hpne hs0 hsne hinc₀
            hskip rfl (by rwa [← hv_eq])
          have pl₁' : inv H₁' := inv_inv_next_plane0 H H₁'
            (in_next_plane0I hH₁'_gen hf (by rw [← hv_eq]; exact hv) hn_R hn_R_ub) pl
          have pl₂' : inv H₂' := inv_inv_next_plane0 H₁' H₂' hstep2' pl₁'
          have pl₂ : inv H₂ := inv_inv_next_plane0 H₁ H₂ (in_next_plane0I hH₂_gen hR_nf hv_R hn_R hn_R_ub) pl₁
          obtain ⟨G₂, hr_G₂, hiso_G₂⟩ := PartialIso_rtrancl_next_plane0 pl₂ pl₂' (PartialIso_symm hiso_H₂) hr_G₁
          refine ⟨n_R, hn_R, hn_R_ub, H₁', by rwa [hv_eq], G₂, .succs hstep2' hr_G₂,
            (PartialIso_final hiso_G₂).symm.trans hfin_G₁, PartialIso_trans (PartialIso_symm hiso_G₂) hiso_G₁⟩
    · -- **Case 1: `f ≠ f₀`** -> IH + **Lemma 2 (`commute_disjoint_faces`)**!
      have hf_H₁ : f ∈ nonFinals H₁ := by
        have hH₁_gen' := hH₁_gen
        unfold generatePolygon at hH₁_gen'
        simp only [List.mem_map, List.mem_filter] at hH₁_gen'
        obtain ⟨_, ⟨is₀, ⟨his₀, _⟩, rfl⟩, hH₁_eq⟩ := hH₁_gen'
        have hf₀H : f₀ ∈ H.faces := (List.mem_filter.mp hf₀).1
        obtain ⟨hsteps₀_eq, hval₀, hlen₀⟩ := plan_of_mem_enumerator hn₀ (mgp_vertices3 (inv_mgp pl) hf₀H) his₀
        rw [← hsteps₀_eq] at hH₁_eq
        obtain ⟨_, _, hbwd_H₁, _, _⟩ := subdivFace_plan_spec pl hf₀ hv₀ hval₀ (by omega)
        rw [hH₁_eq] at hbwd_H₁
        exact List.mem_filter.mpr ⟨hbwd_H₁ f (List.mem_filter.mp hf).1 hfeq, (List.mem_filter.mp hf).2⟩
      obtain ⟨n₁, hn₁, hn₁_ub, H₂, hH₂_gen, G₁, hr_G₁, hfin_G₁, hiso_G₁⟩ := ih pl₁ hfin f hf_H₁ v hv
      obtain ⟨H₁', hH₁'_gen, H₂', hH₂'_gen, hiso_H₂⟩ := commute_disjoint_faces pl hf₀ hf (Ne.symm hfeq)
        hv₀ hv hn₀ hn₀_ub hn₁ hn₁_ub hH₁_gen hH₂_gen
      have hstep1' : H₁' ∈ next_plane0 p H := in_next_plane0I hH₁'_gen hf hv hn₁ hn₁_ub
      have pl₁' : inv H₁' := inv_inv_next_plane0 H H₁' hstep1' pl
      have hf₀_H₁' : f₀ ∈ nonFinals H₁' := by
        have hH₁'_gen' := hH₁'_gen
        unfold generatePolygon at hH₁'_gen'
        simp only [List.mem_map, List.mem_filter] at hH₁'_gen'
        obtain ⟨_, ⟨is₁, ⟨his₁, _⟩, rfl⟩, hH₁'_eq⟩ := hH₁'_gen'
        have hfH : f ∈ H.faces := (List.mem_filter.mp hf).1
        obtain ⟨hsteps₁_eq, hval₁, hlen₁⟩ := plan_of_mem_enumerator hn₁ (mgp_vertices3 (inv_mgp pl) hfH) his₁
        rw [← hsteps₁_eq] at hH₁'_eq
        obtain ⟨_, _, hbwd_H₁', _, _⟩ := subdivFace_plan_spec pl hf hv hval₁ (by omega)
        rw [hH₁'_eq] at hbwd_H₁'
        exact List.mem_filter.mpr ⟨hbwd_H₁' f₀ (List.mem_filter.mp hf₀).1 (Ne.symm hfeq), (List.mem_filter.mp hf₀).2⟩
      have hstep2' : H₂' ∈ next_plane0 p H₁' := in_next_plane0I hH₂'_gen hf₀_H₁' hv₀ hn₀ hn₀_ub
      have pl₂' : inv H₂' := inv_inv_next_plane0 H₁' H₂' hstep2' pl₁'
      have pl₂ : inv H₂ := inv_inv_next_plane0 H₁ H₂ (in_next_plane0I hH₂_gen hf_H₁ hv hn₁ hn₁_ub) pl₁
      obtain ⟨G₂, hr_G₂, hiso_G₂⟩ := PartialIso_rtrancl_next_plane0 pl₂ pl₂' (PartialIso_symm hiso_H₂) hr_G₁
      exact ⟨n₁, hn₁, hn₁_ub, H₁', hH₁'_gen, G₂, .succs hstep2' hr_G₂,
        (PartialIso_final hiso_G₂).symm.trans hfin_G₁, PartialIso_trans (PartialIso_symm hiso_G₂) hiso_G₁⟩

end Kepler.Graphs.IsoDag

