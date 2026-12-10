/-
Part 2B of the Iso-DAG soundness foundation:
Property (P2): Single-`(f, v)` peeling completeness for `RTranCl (next_plane0 p)`.

Given `inv H`, `RTranCl (next_plane0 p) H G` with `G.final = true`, and ANY
`f ∈ nonFinals H`, `v ∈ f.vertices`, there exists `n ∈ [3 .. p+3]`,
`H' ∈ generatePolygon n v f H`, and `G'` such that
`RTranCl (next_plane0 p) H' G' ∧ G'.final = true ∧ PartialIso G' G`.

Proved completely combinatorially inside `Kepler/Graphs/` (zero Jordan curve theorem,
zero `Text/` imports) via three local lemmas on `subdivFace_plan_spec`:
1. `generatePolygon_rotate_start`: rotating the starting vertex `v` when `(f.prevVertex v, v)`
   is already an edge of the first peeled face `F₀`.
2. `commute_disjoint_faces`: commuting two `generatePolygon` steps on distinct non-final faces.
3. `commute_nested_face`: commuting a `generatePolygon` step on `f` with a subsequent step
   on one of its residual non-final faces `R_j`.

Zero `sorry`, pure standard-three.
-/
import Kepler.Graphs.IsoDagSubdivSpec

namespace Kepler.Graphs.IsoDag
open Kepler.Graphs
open Kepler.Graphs.KernCert
open Classical

/-! ### Section 1: `permOfRangeList` & Edge Helpers for `subdivFace` -/

private theorem getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : Nat}
    (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) : l₁[i]'hi₁ = l₂[i]'hi₂ := by
  subst h; rfl

/-- Build an `Equiv.Perm Nat` fixing `< n` and `≥ n + M`, and mapping `n + i ↦ ys[i]`. -/
noncomputable def permOfRangeList (n M : Nat) (ys : List Nat)
    (hnd : ys.Nodup) (hlen : ys.length = M)
    (hbnd : ∀ y ∈ ys, n ≤ y ∧ y < n + M) : Equiv.Perm Nat := by
  let f : Nat → Nat := fun v => if n ≤ v ∧ v < n + M then ys.getD (v - n) 0 else v
  have hmaps_off : ∀ i < M, ys.getD i 0 - n < M ∧ n ≤ ys.getD i 0 := by
    intro i hi
    have hi' : i < ys.length := hlen.symm ▸ hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    have hb := hbnd _ (List.getElem_mem hi')
    exact ⟨by omega, hb.1⟩
  have hmaps_range : ∀ i < M, (ys.getD i 0 - n) < M := fun i hi => (hmaps_off i hi).1
  have hinj_range : Set.InjOn (fun i => ys.getD i 0 - n) {i | i < M} := by
    intro a ha b hb hab
    simp only [Set.mem_setOf_eq] at ha hb
    dsimp only at hab
    have ha' := (hmaps_off a ha).2
    have hb' := (hmaps_off b hb).2
    have heq : ys.getD a 0 = ys.getD b 0 := by omega
    exact injOn_getD_of_nodup hnd (hlen.symm ▸ ha) (hlen.symm ▸ hb) heq
  have hsurj_range := surj_range_of_inj hmaps_range hinj_range
  have hinj : Function.Injective f := by
    intro a b hab
    by_cases ha : n ≤ a ∧ a < n + M <;> by_cases hb : n ≤ b ∧ b < n + M
    · simp only [f, if_pos ha, if_pos hb] at hab
      have ha_lt : a - n < ys.length := by rw [hlen]; omega
      have hb_lt : b - n < ys.length := by rw [hlen]; omega
      have hsub := injOn_getD_of_nodup hnd ha_lt hb_lt hab
      omega
    · have ha' := hmaps_off (a - n) (by omega)
      have hfa : f a = ys.getD (a - n) 0 := if_pos ha
      have hfb : f b = b := if_neg hb
      rw [hfa, hfb] at hab; omega
    · have hb' := hmaps_off (b - n) (by omega)
      have hfa : f a = a := if_neg ha
      have hfb : f b = ys.getD (b - n) 0 := if_pos hb
      rw [hfa, hfb] at hab; omega
    · simp only [f, if_neg ha, if_neg hb] at hab
      exact hab
  have hsurj : Function.Surjective f := by
    intro w
    by_cases hw : n ≤ w ∧ w < n + M
    · obtain ⟨i, hi, hiw⟩ := hsurj_range (w - n) (by omega)
      have hge := (hmaps_off i hi).2
      refine ⟨n + i, ?_⟩
      simp only [f, if_pos (show n ≤ n + i ∧ n + i < n + M by omega), Nat.add_sub_cancel_left]
      omega
    · exact ⟨w, by simp [f, hw]⟩
  exact Equiv.ofBijective f ⟨hinj, hsurj⟩

theorem permOfRangeList_lt {n M : Nat} {ys : List Nat}
    {hnd : ys.Nodup} {hlen : ys.length = M} {hbnd : ∀ y ∈ ys, n ≤ y ∧ y < n + M}
    {v : Nat} (hv : v < n) :
    permOfRangeList n M ys hnd hlen hbnd v = v := by
  have hnot : ¬ (n ≤ v ∧ v < n + M) := by omega
  simp [permOfRangeList, hnot]

theorem permOfRangeList_in {n M : Nat} {ys : List Nat}
    {hnd : ys.Nodup} {hlen : ys.length = M} {hbnd : ∀ y ∈ ys, n ≤ y ∧ y < n + M}
    {i : Nat} (hi : i < M) :
    permOfRangeList n M ys hnd hlen hbnd (n + i) = ys[i]'(hlen.symm ▸ hi) := by
  have hcond : n ≤ n + i ∧ n + i < n + M := by omega
  simp only [permOfRangeList, Equiv.ofBijective_apply, if_pos hcond, Nat.add_sub_cancel_left,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen.symm ▸ hi), Option.getD_some]

theorem map_permOfRangeList_slice {n M : Nat} {ys : List Nat}
    {hnd : ys.Nodup} {hlen : ys.length = M} {hbnd : ∀ y ∈ ys, n ≤ y ∧ y < n + M}
    {off len : Nat} (hle : off + len ≤ M) :
    (List.range' (n + off) len).map (permOfRangeList n M ys hnd hlen hbnd) =
      (ys.drop off).take len := by
  apply List.ext_getElem
  · simp [hlen]; omega
  · intro i hi1 hi2
    simp only [List.length_map, List.length_range'] at hi1
    rw [List.getElem_map, List.getElem_range', List.getElem_take, List.getElem_drop]
    have hadd : n + off + 1 * i = n + (off + i) := by omega
    rw [hadd, permOfRangeList_in (by omega)]

/-- Helper: `ys = A ++ B ++ C` gives `(ys.drop A.length).take B.length = B`. -/
theorem take_drop_mid {α : Type _} (A B C : List α) :
    ((A ++ B ++ C).drop A.length).take B.length = B := by
  rw [List.append_assoc, List.drop_left, List.take_left]

/-- Helper: `A ++ B` is congruent to `B ++ A`. -/
theorem cong_append_comm {α : Type _} (A B : List α) : cong (A ++ B) (B ++ A) := by
  refine ⟨A.length, ?_⟩
  rw [List.rotate_eq_drop_append_take (by simp)]
  simp

/-- Helper: `planNewCount (l1 ++ l2) = planNewCount l1 + planNewCount l2`. -/
theorem planNewCount_append (l1 l2 : List (Nat × Nat)) :
    planNewCount (l1 ++ l2) = planNewCount l1 + planNewCount l2 := by
  induction l1 with
  | nil => simp [planNewCount]
  | cons s rest ih => simp [planNewCount, ih, Nat.add_assoc]

/-- Helper: `f.nextVertices k v ∈ f.vertices` for `v ∈ f.vertices`. -/
theorem nextVertices_mem {f : Face} {v : Vertex} (hv : v ∈ f.vertices) (k : Nat) :
    f.nextVertices k v ∈ f.vertices := by
  induction k with
  | zero => exact hv
  | succ j ih => exact nextVertex_in_face ih

/-- Helper: `f.nextVertices (a + b) v = f.nextVertices b (f.nextVertices a v)`. -/
theorem nextVertices_add (f : Face) (v : Vertex) (a b : Nat) :
    f.nextVertices (a + b) v = f.nextVertices b (f.nextVertices a v) := by
  induction b with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc]
    show f.nextVertex (f.nextVertices (a + j) v) = f.nextVertex (f.nextVertices j (f.nextVertices a v))
    rw [ih]

/-- Helper: `f.nextVertices L v = v` when `f.vertices.Nodup`, `v ∈ f.vertices`, `L = f.vertices.length`. -/
theorem nextVertices_length_eq {f : Face} (hd : f.vertices.Nodup)
    {v : Vertex} (hv : v ∈ f.vertices) :
    f.nextVertices f.vertices.length v = v := by
  have hne : f.vertices ≠ [] := List.ne_nil_of_mem hv
  have hpos : 1 ≤ f.vertices.length := List.length_pos_iff.mpr hne
  have h1 : f.vertices.length = (f.vertices.length - 1) + 1 := by omega
  rw [h1]
  show f.nextVertex (f.nextVertices (f.vertices.length - 1) v) = v
  rw [nextVertices_last_eq_prev hd hv hpos]
  exact nextElem_prevElem hd hv

/-- Helper: `f.nextVertices (k % L) v = f.nextVertices k v`. -/
theorem nextVertices_mod {f : Face} (hd : f.vertices.Nodup)
    {v : Vertex} (hv : v ∈ f.vertices) (k : Nat) :
    f.nextVertices (k % f.vertices.length) v = f.nextVertices k v := by
  have hpos : 0 < f.vertices.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hv)
  have aux : ∀ q r, f.nextVertices (f.vertices.length * q + r) v = f.nextVertices r v := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have h1 : f.vertices.length * (q + 1) + r = f.vertices.length + (f.vertices.length * q + r) := by
        rw [Nat.mul_succ]; omega
      rw [h1, nextVertices_add, nextVertices_length_eq hd hv, ih]
  have hdm := Nat.div_add_mod k f.vertices.length
  conv_rhs => rw [← hdm]
  exact (aux (k / f.vertices.length) (k % f.vertices.length)).symm

/-- Helper: `directedLength f (u a) (u b)` for `0 ≤ a < b < L` is `b - a`, and
`directedLength f (u b) (u a)` is `L - (b - a)`. -/
theorem directedLength_nextVertices {f : Face} (hd : f.vertices.Nodup)
    {v : Vertex} (hv : v ∈ f.vertices) {a b : Nat}
    (hab : a < b) (hbL : b < f.vertices.length) :
    directedLength f (f.nextVertices a v) (f.nextVertices b v) = b - a ∧
    directedLength f (f.nextVertices b v) (f.nextVertices a v) = f.vertices.length - (b - a) := by
  set L := f.vertices.length
  set u := fun k => f.nextVertices k v
  have hc : cong f.vertices ((List.range' 0 L).map u) := cong_map_nextVertices_range hd hv
  have hnd : ((List.range' 0 L).map u).Nodup := (cong_distinct hc).mp hd
  have hne : u a ≠ u b := fun e => by have := nextVertices_inj hd hv (by omega) hbL e; omega
  have hua : u a ∈ f.vertices := nextVertices_mem hv a
  have hub : u b ∈ f.vertices := nextVertices_mem hv b
  -- Rotate `(range' 0 L).map u` to start at `u a`: `(range' a (L - a)).map u ++ (range' 0 a).map u`
  have hrot_a : cong f.vertices ((List.range' a (L - a)).map u ++ (List.range' 0 a).map u) := by
    refine cong_trans hc ?_
    have hsp : List.range' 0 L = List.range' 0 a ++ List.range' a (L - a) := by
      have hlen : L = a + (L - a) := by omega
      conv_lhs => rw [hlen, ← List.range'_append]
      simp only [Nat.zero_add, Nat.one_mul]
    rw [hsp, List.map_append]
    exact cong_append_comm _ _
  have hnd_a : ((List.range' a (L - a)).map u ++ (List.range' 0 a).map u).Nodup :=
    (cong_distinct hrot_a).mp hd
  have hbet := between_arc_append (u := u) (L := L) (built := (List.range' 0 a).map u) hab hbL hnd_a
  have hb1 : between f.vertices (u a) (u b) = (List.range' (a + 1) (b - a - 1)).map u := by
    rw [← between_eq_of_cong hd hrot_a hua hub]; exact hbet.1
  have hb2 : between f.vertices (u b) (u a) =
      (List.range' (b + 1) (L - b - 1)).map u ++ (List.range' 0 a).map u := by
    rw [← between_eq_of_cong hd hrot_a hub hua]; exact hbet.2
  unfold directedLength
  dsimp only [u] at hb1 hb2
  rw [show (f.nextVertices a v == f.nextVertices b v) = false from beq_eq_false_iff_ne.mpr hne,
      show (f.nextVertices b v == f.nextVertices a v) = false from beq_eq_false_iff_ne.mpr hne.symm]
  simp only [Bool.false_eq_true, ↓reduceIte, hb1, hb2, List.length_append, List.length_map, List.length_range']
  exact ⟨by omega, by omega⟩

/-- Helper: every element of `planChords a steps` lies inside `[a .. L - 1]`. -/
theorem planChords_bounds {L : Nat} :
    ∀ (steps : List (Nat × Nat)) (a : Nat), ValidPlan L a steps →
      ∀ p ∈ planChords a steps, a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < L := by
  intro steps
  induction steps with
  | nil => intro _ h; simp [ValidPlan] at h
  | cons s rest ih =>
    obtain ⟨m, b⟩ := s
    intro a hval p hp
    cases rest with
    | nil =>
      obtain ⟨hab, rfl⟩ := hval
      simp only [planChords, List.append_nil] at hp
      cases m with
      | zero =>
        rcases List.mem_singleton.mp hp with rfl
        exact ⟨le_refl _, hab, by omega⟩
      | succ _ => simp at hp
    | cons s' rest' =>
      obtain ⟨hab, hb_le, hval'⟩ := hval
      rw [planChords, List.mem_append] at hp
      rcases hp with h1 | h2
      · cases m with
        | zero =>
          rcases List.mem_singleton.mp h1 with rfl
          exact ⟨le_refl _, hab, by omega⟩
        | succ _ => simp at h1
      · obtain ⟨h1, h2, h3⟩ := ih b hval' p h2
        exact ⟨by omega, h2, h3⟩

/-- Helper: every edge `(x, y)` of `Face.mk (planFinalVerts u c a steps)` where BOTH
`x, y < c` (old vertices) is EITHER `(u (L - 1), u 0)` (the closing edge) OR `(u p.1, u p.2)`
for some `p ∈ planChords a steps`! -/
theorem planFinalVerts_old_edges {u : Nat → Vertex} {L c : Nat}
    (hu_lt : ∀ k < L, u k < c) :
    ∀ (steps : List (Nat × Nat)) (a : Nat) (x y : Vertex),
      ValidPlan L a steps →
      x < c → y < c →
      ∀ (as bs : List Vertex),
        planFinalVerts u c a steps = as ++ [x, y] ++ bs →
        ∃ p ∈ planChords a steps, x = u p.1 ∧ y = u p.2 := by
  intro steps
  induction steps generalizing c with
  | nil => intro _ _ _ h; simp [ValidPlan] at h
  | cons s rest ih =>
    obtain ⟨m, b⟩ := s
    intro a x y hval hx hy as bs heq
    have hrest_lt : ∀ k < L, u k < c + m := fun k hk => Nat.lt_of_lt_of_le (hu_lt k hk) (Nat.le_add_right _ _)
    cases rest with
    | nil =>
      obtain ⟨hab, rfl⟩ := hval
      simp only [planFinalVerts, List.cons_append] at heq
      cases m with
      | zero =>
        simp only [List.range'_zero, List.nil_append] at heq
        -- `[u a, u (L - 1)] = as ++ [x, y] ++ bs`
        cases as with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl, _⟩ := heq
          exact ⟨(a, L - 1), by simp [planChords], rfl, rfl⟩
        | cons z zs =>
          have hlen := congrArg List.length heq
          simp at hlen; omega
      | succ k =>
        exfalso
        have hlen_eq : (u a :: (List.range' c (k + 1) ++ [u (L - 1)])).length = as.length + 2 + bs.length := by
          rw [heq]; simp; omega
        have hi0 : as.length < (u a :: (List.range' c (k + 1) ++ [u (L - 1)])).length := by omega
        have hi1 : as.length + 1 < (u a :: (List.range' c (k + 1) ++ [u (L - 1)])).length := by omega
        have hix : (u a :: (List.range' c (k + 1) ++ [u (L - 1)]))[as.length]'hi0 = x := by
          have h1 : (as ++ [x, y] ++ bs)[as.length]'(by simp) = x := by
            rw [List.getElem_append_left (by simp), List.getElem_append_right (le_refl _)]
            simp
          exact (getElem_eq_of_eq heq hi0 (by simp)).trans h1
        have hiy : (u a :: (List.range' c (k + 1) ++ [u (L - 1)]))[as.length + 1]'hi1 = y := by
          have h2 : (as ++ [x, y] ++ bs)[as.length + 1]'(by simp) = y := by
            rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]
            simp
          exact (getElem_eq_of_eq heq hi1 (by simp)).trans h2
        cases has : as.length with
        | zero =>
          simp only [has, Nat.zero_add, List.getElem_cons_succ,
            List.getElem_append_left (by simp : 0 < (List.range' c (k + 1)).length),
            List.getElem_range'] at hiy
          exact absurd hy (Nat.not_lt.mpr (by rw [← hiy]; exact Nat.le_add_right _ _))
        | succ j =>
          simp only [has, List.getElem_cons_succ] at hix
          have hj : j < (List.range' c (k + 1)).length := by simp [has] at hi1 ⊢; omega
          rw [List.getElem_append_left hj, List.getElem_range'] at hix
          exact absurd hx (Nat.not_lt.mpr (by rw [← hix]; exact Nat.le_add_right _ _))
    | cons s' rest' =>
      obtain ⟨hab, hb_le, hval'⟩ := hval
      rw [planFinalVerts] at heq
      cases m with
      | zero =>
        simp only [List.range'_zero, Nat.add_zero] at heq
        cases as with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, hy_rest⟩ := heq
          have hhd_b : (planFinalVerts u c b (s' :: rest')).head! = u b := by
            cases s'; simp [planFinalVerts]
          have hy_eq : y = u b := by
            have := congrArg List.head! hy_rest
            simpa [hhd_b] using this.symm
          exact ⟨(a, b), by rw [planChords]; simp, rfl, hy_eq⟩
        | cons z zs =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨_, htail⟩ := heq
          obtain ⟨p, hp, hpx, hpy⟩ := ih hu_lt b x y hval' hx hy zs bs htail
          exact ⟨p, by rw [planChords, List.mem_append]; exact Or.inr hp, hpx, hpy⟩
      | succ k =>
        -- `u a :: (range' c (k+1) ++ planFinalVerts u (c+k+1) b (s' :: rest')) = as ++ [x, y] ++ bs`
        -- Since `x, y < c` and every element of `range' c (k+1)` is `≥ c`, `[x, y]` MUST lie completely inside `planFinalVerts ...`!
        have hlen_as : k + 2 ≤ as.length := by
          by_contra hlt
          have hlt' : as.length ≤ k + 1 := by omega
          cases has : as with
          | nil =>
            rw [has] at heq
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
            have hy_mem : y = c := by
              have h1 := congrArg List.head! heq.2
              have h2 : (List.range' c (k + 1) ++ planFinalVerts u (c + (k + 1)) b (s' :: rest')).head! = c := by
                rw [List.range'_succ]; simp
              rw [h2] at h1
              exact h1.symm
            exact absurd hy (Nat.not_lt.mpr (by rw [hy_mem]))
          | cons z zs =>
            rw [has] at heq
            simp only [List.cons_append, List.cons.injEq] at heq
            have hzs : zs.length < k + 1 := by simp [has] at hlt'; omega
            have hx_eq : (List.range' c (k + 1) ++ planFinalVerts u (c + (k + 1)) b (s' :: rest'))[zs.length]'(by simp; omega) = x := by
              have h1 : (zs ++ x :: y :: bs)[zs.length]'(by simp) = x := by
                rw [List.getElem_append_right (le_refl _)]; simp
              exact (getElem_eq_of_eq (heq.2.trans (List.append_assoc zs [x, y] bs)) (by simp; omega) (by simp)).trans h1
            rw [List.getElem_append_left (by simp; omega), List.getElem_range'] at hx_eq
            exact absurd hx (Nat.not_lt.mpr (by rw [← hx_eq]; exact Nat.le_add_right _ _))
        have hdrop := congrArg (List.drop (k + 2)) heq
        have hlhs : (u a :: List.range' c (k + 1) ++ planFinalVerts u (c + (k + 1)) b (s' :: rest')).drop (k + 2) =
            planFinalVerts u (c + (k + 1)) b (s' :: rest') := by
          have h1 : u a :: List.range' c (k + 1) ++ planFinalVerts u (c + (k + 1)) b (s' :: rest') =
              (u a :: List.range' c (k + 1)) ++ planFinalVerts u (c + (k + 1)) b (s' :: rest') := rfl
          rw [h1, List.drop_append_of_le_length (by simp)]
          simp
        have hrhs : (as ++ [x, y] ++ bs).drop (k + 2) = as.drop (k + 2) ++ [x, y] ++ bs := by
          rw [List.append_assoc, List.drop_append_of_le_length hlen_as, List.append_assoc]
        rw [hlhs, hrhs] at hdrop
        obtain ⟨p, hp, hpx, hpy⟩ := ih hrest_lt b x y hval'
          (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
          (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ _))
          (as.drop (k + 2)) bs hdrop
        exact ⟨p, by rw [planChords, List.mem_append]; exact Or.inr hp, hpx, hpy⟩

/-- Every edge `(x, y)` added by `subdivFace H f (indexToVertexList f v (enumOfPlan steps))`
between TWO OLD vertices `x, y < H.countVertices` (that was NOT already in `H.edges`)
must be a chord `(u p.1, u p.2)` or `(u p.2, u p.1)` for some `p ∈ planChords 0 steps`! -/
theorem subdivFace_new_old_edge {H : Graph} {f : Face} {v : Vertex} {steps : List (Nat × Nat)}
    (pl : inv H) (hf : f ∈ nonFinals H) (hv : v ∈ f.vertices)
    (hval : ValidPlan f.vertices.length 0 steps) (hlen : 3 ≤ planLen steps)
    {x y : Vertex} (hx : x < H.countVertices) (hy : y < H.countVertices)
    (hnew : (x, y) ∈ (subdivFace H f (indexToVertexList f v (enumOfPlan steps))).edges)
    (hold : (x, y) ∉ H.edges) :
    ∃ p ∈ planChords 0 steps,
      (x = f.nextVertices p.1 v ∧ y = f.nextVertices p.2 v) ∨
      (x = f.nextVertices p.2 v ∧ y = f.nextVertices p.1 v) := by
  set H' := subdivFace H f (indexToVertexList f v (enumOfPlan steps))
  set u := fun k => f.nextVertices k v
  have hfg : f ∈ H.faces := (List.mem_filter.mp hf).1
  have hmgp := inv_mgp pl
  have hd : f.vertices.Nodup := minGraphProps3 hmgp hfg
  have hL : 3 ≤ f.vertices.length := mgp_vertices3 hmgp hfg
  have hu_lt : ∀ k < f.vertices.length, u k < H.countVertices := fun k _ =>
    minGraphProps9' hmgp hfg (nextVertices_mem hv k)
  obtain ⟨_, hfwd, _, _, _⟩ := subdivFace_plan_spec pl hf hv hval hlen
  -- `(x, y) ∈ f'.edges` for some `f' ∈ H'.faces`
  have ⟨f', hf', hxy⟩ : ∃ f' ∈ H'.faces, (x, y) ∈ f'.edges := by simpa [Graph.edges] using hnew
  rcases hfwd f' hf' with ⟨hf'H, _⟩ | hres | ⟨_, hcong_fin⟩
  · -- Old face `f' ∈ H.faces` -> contradicts `hold`!
    exact absurd ⟨f', hf'H, hxy⟩ hold
  · -- Residual face `f' ∈ planResidFaces u H.countVertices 0 steps`!
    -- Every edge of a residual face `ws.reverse ++ [u a, ..., u b]` with both endpoints `< H.countVertices`
    -- is EITHER an arc edge `(u k, u (k+1)) ∈ f.edges ⊆ H.edges` OR the chord `(u b, u a)` when `m = 0`!
    have aux : ∀ (s : List (Nat × Nat)) (c0 a0 : Nat), H.countVertices ≤ c0 →
        ValidPlan f.vertices.length a0 s →
        f' ∈ planResidFaces u c0 a0 s →
        ∃ p ∈ planChords a0 s, x = u p.2 ∧ y = u p.1 := by
      intro s
      induction s with
      | nil => intro _ _ _ _ h; simp [planResidFaces] at h
      | cons seg rest ih =>
        obtain ⟨m, b⟩ := seg
        intro c0 a0 hc0 hvs hr
        have hab : a0 < b := by cases rest <;> exact hvs.1
        have hbL : b < f.vertices.length := by
          cases rest with
          | nil => have := hvs.2; omega
          | cons _ _ => have := hvs.2.1; omega
        rw [planResidFaces] at hr
        split at hr
        · -- skipped
          have hvs' : ValidPlan f.vertices.length b rest := by
            cases rest with
            | nil => simp [planResidFaces] at hr
            | cons _ _ => exact hvs.2.2
          obtain ⟨p, hp, h1, h2⟩ := ih (c0 + m) b (by omega) hvs' hr
          exact ⟨p, by rw [planChords, List.mem_append]; exact Or.inr hp, h1, h2⟩
        · rcases List.mem_cons.mp hr with rfl | hr'
          · -- `f' = Face.mk ((range' c0 m).reverse ++ (range' a0 (b - a0 + 1)).map u) false`
            obtain ⟨hx_mem, hnv⟩ := hxy
            rcases nextElem_cases hnv with ⟨hnot, _⟩ | ⟨_, hlast, hhd, _⟩ | ⟨us, vs, hsp, _⟩
            · exact absurd hx_mem hnot
            · -- `(x, y) = (last, head)`!
              have hlast_eq : ((List.range' c0 m).reverse ++ (List.range' a0 (b - a0 + 1)).map u).getLast! = u b := by
                have h1 : List.range' a0 (b - a0 + 1) = List.range' a0 (b - a0) ++ [b] := by
                  conv_lhs => rw [← List.range'_append]
                  simp only [List.range'_one, Nat.one_mul]
                  have hadd : a0 + (b - a0) = b := by omega
                  rw [hadd]
                rw [h1, List.map_append, List.map_singleton, ← List.append_assoc, getLast!_concat]
              cases hm : m with
              | zero =>
                subst hm
                have hhd_eq : ((List.range' c0 0).reverse ++ (List.range' a0 (b - a0 + 1)).map u).head! = u a0 := by
                  have h1 : List.range' a0 (b - a0 + 1) = a0 :: List.range' (a0 + 1) (b - a0) := by
                    have hlen1 : b - a0 + 1 = 1 + (b - a0) := by omega
                    conv_lhs => rw [hlen1, ← List.range'_append]; simp
                  rw [h1]; simp
                rw [hlast_eq] at hlast
                rw [hhd_eq] at hhd
                exact ⟨(a0, b), by rw [planChords]; simp, hlast, hhd⟩
              | succ k =>
                subst hm
                -- head is in `(range' c0 (k+1)).reverse`, hence `≥ c0 ≥ H.countVertices`, contradicting `hy`!
                exfalso
                have hne_w : (List.range' c0 (k + 1)).reverse ≠ [] := by
                  intro e; have := congrArg List.length e; simp at this
                have hhd_mem : ((List.range' c0 (k + 1)).reverse ++ (List.range' a0 (b - a0 + 1)).map u).head! ∈
                    (List.range' c0 (k + 1)).reverse := by
                  cases hwr : (List.range' c0 (k + 1)).reverse with
                  | nil => exact absurd hwr hne_w
                  | cons z zs => simp
                change y = _ at hhd
                rw [← hhd] at hhd_mem
                obtain ⟨j, _, hj⟩ := List.mem_range'.mp (List.mem_reverse.mp hhd_mem)
                exact absurd hy (Nat.not_lt.mpr (Nat.le_trans hc0 (by rw [hj]; exact Nat.le_add_right _ _)))
            · exfalso
              have hlen_us : m ≤ us.length := by
                by_contra hlt
                have h1 : ((List.range' c0 m).reverse ++ (List.range' a0 (b - a0 + 1)).map u)[us.length]'(by simp; omega) = x := by
                  have h2 : (us ++ [x, y] ++ vs)[us.length]'(by simp) = x := by
                    rw [List.getElem_append_left (by simp), List.getElem_append_right (le_refl _)]; simp
                  exact (getElem_eq_of_eq hsp (by simp; omega) (by simp)).trans h2
                rw [List.getElem_append_left (by simp; omega), List.getElem_reverse, List.getElem_range'] at h1
                exact absurd hx (Nat.not_lt.mpr (Nat.le_trans hc0 (by rw [← h1]; exact Nat.le_add_right _ _)))
              have hdrop := congrArg (List.drop m) hsp
              rw [List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp), List.nil_append,
                  List.append_assoc, List.drop_append_of_le_length hlen_us, ← List.append_assoc] at hdrop
              set i := (us.drop m).length
              have hi_lt : i + 1 < b - a0 + 1 := by
                have := congrArg List.length hdrop
                simp only [List.length_map, List.length_range', List.length_append, List.length_cons,
                  List.length_nil] at this
                omega
              have hix : u (a0 + i) = x := by
                have h1 : (us.drop m ++ [x, y] ++ vs)[i]'(by simp [i]) = x := by
                  rw [List.getElem_append_left (by simp [i]), List.getElem_append_right (le_refl _)]; simp
                have h2 : ((List.range' a0 (b - a0 + 1)).map u)[i]'(by simp; omega) = u (a0 + i) := by
                  rw [List.getElem_map, List.getElem_range']; simp
                exact h2.symm.trans ((getElem_eq_of_eq hdrop (by simp; omega) (by simp [i])).trans h1)
              have hiy : u (a0 + i + 1) = y := by
                have h1 : (us.drop m ++ [x, y] ++ vs)[i + 1]'(by simp [i]) = y := by
                  rw [List.getElem_append_left (by simp [i]), List.getElem_append_right (by omega)]
                  simp only [i, Nat.add_sub_cancel_left]; rfl
                have h2 : ((List.range' a0 (b - a0 + 1)).map u)[i + 1]'(by simp; omega) = u (a0 + i + 1) := by
                  rw [List.getElem_map, List.getElem_range']; simp [Nat.add_assoc]
                exact h2.symm.trans ((getElem_eq_of_eq hdrop (by simp; omega) (by simp [i])).trans h1)
              have hed : (x, y) ∈ f.edges := by
                rw [← hix, ← hiy]
                exact ⟨nextVertices_mem hv _, rfl⟩
              exact hold ⟨f, hfg, hed⟩
          · have hvs' : ValidPlan f.vertices.length b rest := by
              cases rest with
              | nil => simp [planResidFaces] at hr'
              | cons _ _ => exact hvs.2.2
            obtain ⟨p, hp, h1, h2⟩ := ih (c0 + m) b (by omega) hvs' hr'
            exact ⟨p, by rw [planChords, List.mem_append]; exact Or.inr hp, h1, h2⟩
    obtain ⟨p, hp, h1, h2⟩ := aux steps H.countVertices 0 (le_refl _) hval hres
    exact ⟨p, hp, Or.inr ⟨h1, h2⟩⟩
  · -- New final face `F_new` congruent to `planFinalVerts u H.countVertices 0 steps`!
    -- Every vertex of `planFinalVerts u c 0 steps` is distinct (old vertices distinct by `hu_inj`,
    -- new vertices strictly increasing `≥ c`).
    have hpf_nd : (planFinalVerts u H.countVertices 0 steps).Nodup := by
      have aux : ∀ (s : List (Nat × Nat)) (c0 a0 : Nat), H.countVertices ≤ c0 →
          ValidPlan f.vertices.length a0 s →
          (planFinalVerts u c0 a0 s).Nodup ∧
          (∀ w ∈ planFinalVerts u c0 a0 s,
            (∃ k, a0 ≤ k ∧ k < f.vertices.length ∧ w = u k) ∨
            (c0 ≤ w ∧ w < c0 + planNewCount s)) := by
        intro s
        induction s with
        | nil => intro _ _ _ h; simp [ValidPlan] at h
        | cons seg rest ih =>
          obtain ⟨m, b⟩ := seg
          intro c0 a0 hc0 hvs
          cases rest with
          | nil =>
            obtain ⟨hab, rfl⟩ := hvs
            simp only [planFinalVerts, planNewCount, Nat.add_zero, List.cons_append]
            have h1 : (List.range' c0 m ++ [u (f.vertices.length - 1)]).Nodup := by
              refine List.nodup_append.mpr ⟨List.nodup_range', List.nodup_singleton _, ?_⟩
              intro z hz w hw heq
              obtain ⟨j, _, rfl⟩ := List.mem_range'.mp hz
              rcases List.mem_singleton.mp hw with rfl
              have hlt := hu_lt (f.vertices.length - 1) (by omega)
              have hge : c0 ≤ u (f.vertices.length - 1) := by rw [← heq]; exact Nat.le_add_right _ _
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
                · left; exact ⟨f.vertices.length - 1, by omega, by omega, rfl⟩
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
                have hge : c0 ≤ u k := by rw [← heq]; exact Nat.le_add_right _ _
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
                · have := nextVertices_inj hd hv (by omega) hkL heq; omega
                · have hlt := hu_lt a0 (by omega)
                  exact absurd (Nat.lt_of_lt_of_le hlt (by omega : H.countVertices ≤ c0 + m)) (Nat.not_lt.mpr hw1)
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
      exact (aux steps H.countVertices 0 (le_refl _) hval).1
    have hd_f' : f'.vertices.Nodup := (cong_distinct hcong_fin).mpr hpf_nd
    have hxy_pf : (x, y) ∈ (Face.mk (planFinalVerts u H.countVertices 0 steps) false).edges := by
      refine ⟨(cong_mem hcong_fin).mp hxy.1, ?_⟩
      rw [nextVertex_of_cong hd_f' hcong_fin hxy.1]
      exact hxy.2
    rcases nextElem_cases hxy_pf.2 with ⟨hnot, _⟩ | ⟨_, hlast, hhd, _⟩ | ⟨us, vs, hsp, _⟩
    · exact absurd hxy_pf.1 hnot
    · exfalso
      have hhd_pf : ∀ (s : List (Nat × Nat)) (c0 a0 : Nat),
          (planFinalVerts u c0 a0 s).head! = u a0 := by
        intro s c0 a0; cases s <;> simp [planFinalVerts]
      have hlast_pf : ∀ (s : List (Nat × Nat)) (c0 a0 : Nat),
          ValidPlan f.vertices.length a0 s →
          (planFinalVerts u c0 a0 s).getLast! = u (f.vertices.length - 1) := by
        intro s
        induction s with
        | nil => intro _ _ h; simp [ValidPlan] at h
        | cons seg rest ih =>
          obtain ⟨m, b⟩ := seg
          intro c0 a0 hvs
          cases rest with
          | nil =>
            obtain ⟨_, hbl⟩ := hvs
            rw [planFinalVerts, planFinalVerts, hbl, getLast!_concat]
          | cons s' rest' =>
            rw [planFinalVerts]
            have hne : planFinalVerts u (c0 + m) b (s' :: rest') ≠ [] := by
              cases s'; simp [planFinalVerts]
            rw [getLast!_append_right _ hne]
            exact ih (c0 + m) b hvs.2.2
      change x = _ at hlast
      change y = _ at hhd
      rw [hlast_pf steps H.countVertices 0 hval] at hlast
      rw [hhd_pf steps H.countVertices 0] at hhd
      have hed : (x, y) ∈ f.edges := by
        rw [hlast, hhd]
        change (f.nextVertices (f.vertices.length - 1) v, f.nextVertices 0 v) ∈ f.edges
        rw [nextVertices_last_eq_prev hd hv (by omega)]
        have hprev_mem : f.prevVertex v ∈ f.vertices := by
          rw [← nextVertices_last_eq_prev hd hv (by omega)]
          exact nextVertices_mem hv _
        exact ⟨hprev_mem, nextElem_prevElem hd hv⟩
      exact hold ⟨f, hfg, hed⟩
    · obtain ⟨p, hp, hpx, hpy⟩ := planFinalVerts_old_edges hu_lt steps 0 x y hval hx hy us vs hsp
      exact ⟨p, hp, Or.inl ⟨hpx, hpy⟩⟩

/-! ### Section 2: Lemma 1 — Rotating the Starting Vertex of One `generatePolygon` Step -/

/-- Shift all boundary targets in `steps` by `fn : Nat → Nat`. -/
def shiftPlan (fn : Nat → Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (m, b) :: rest => (m, fn b) :: shiftPlan fn rest

theorem shiftPlan_newCount (fn : Nat → Nat) (steps : List (Nat × Nat)) :
    planNewCount (shiftPlan fn steps) = planNewCount steps := by
  induction steps with
  | nil => rfl
  | cons s rest ih => simp [shiftPlan, planNewCount, ih]

theorem shiftPlan_len_sum (fn : Nat → Nat) (steps : List (Nat × Nat)) :
    ((shiftPlan fn steps).map (fun s => s.1 + 1)).sum = (steps.map (fun s => s.1 + 1)).sum := by
  induction steps with
  | nil => rfl
  | cons s rest ih => simp [shiftPlan, ih]

theorem getLast?_shiftPlan (fn : Nat → Nat) (l : List (Nat × Nat)) :
    (shiftPlan fn l).getLast? = l.getLast?.map (fun p => (p.1, fn p.2)) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      simp only [shiftPlan]
      rw [List.getLast?_cons_cons, List.getLast?_cons_cons]
      exact ih

/-- Decompose a valid plan `steps` at an edge index `s` (`0 < s < L`):
either `(s - 1, s)` is a skip edge `(0, s)` of `steps` (so `F_new` contains `(u (s - 1), u s)`),
OR there is a unique non-skipped segment `(a_j, b_j, m_j)` with `a_j < s ≤ b_j`
(so `(u (s - 1), u s)` lies on the residual face `R_j`). -/
theorem split_plan_at_edge {L : Nat} :
    ∀ (steps : List (Nat × Nat)) (a s : Nat),
      ValidPlan L a steps → a < s → s < L →
      ∃ (pref suff : List (Nat × Nat)) (aj bj mj : Nat),
        steps = pref ++ (mj, bj) :: suff ∧
        aj < s ∧ s ≤ bj ∧ bj < L ∧
        (pref = [] → aj = a) ∧
        (pref ≠ [] → pref.getLast?.map Prod.snd = some aj) ∧
        (suff = [] → bj = L - 1) ∧
        (suff ≠ [] → ValidPlan L bj suff ∧ bj ≤ L - 2) ∧
        StrictlyInc a (pref ++ [(mj, bj)]) := by
  intro steps
  induction steps with
  | nil => intro _ _ h; simp [ValidPlan] at h
  | cons seg rest ih =>
    obtain ⟨m, b⟩ := seg
    intro a s hval has hsL
    have hab : a < b := by cases rest <;> exact hval.1
    have hbL : b < L := by
      cases rest with
      | nil => have := hval.2; omega
      | cons _ _ => have := hval.2.1; omega
    by_cases hsb : s ≤ b
    · refine ⟨[], rest, a, b, m, rfl, has, hsb, hbL, fun _ => rfl, fun h => absurd rfl h,
        fun hr => by subst hr; exact hval.2,
        fun hr => by cases rest with | nil => exact absurd rfl hr | cons _ _ => exact ⟨hval.2.2, hval.2.1⟩,
        ⟨hab, trivial⟩⟩
    · cases rest with
      | nil => have := hval.2; omega
      | cons s' rest' =>
        obtain ⟨pref, suff, aj, bj, mj, heq, haj, hbj, hbjL, hp0, hpne, hs0, hsne, hinc⟩ :=
          ih b s hval.2.2 (by omega) hsL
        refine ⟨(m, b) :: pref, suff, aj, bj, mj, by rw [heq]; rfl, haj, hbj, hbjL,
          (fun h => by cases h), ?_, hs0, hsne, ⟨hab, hinc⟩⟩
        intro _
        cases pref with
        | nil => simp [hp0 rfl]
        | cons p ps =>
          rw [List.getLast?_cons_cons]; exact hpne (List.cons_ne_nil _ _)

/-- Helper: `planChords` of a shifted plan (for an additive shift `k ↦ k + off` or `k ↦ k - off`). -/
theorem planChords_shiftPlan (fn : Nat → Nat) (a : Nat) (steps : List (Nat × Nat)) :
    planChords (fn a) (shiftPlan fn steps) =
      (planChords a steps).map (fun p => (fn p.1, fn p.2)) := by
  induction steps generalizing a with
  | nil => simp [shiftPlan, planChords]
  | cons s rest ih =>
    obtain ⟨m, b⟩ := s
    rw [shiftPlan, planChords, planChords, List.map_append, ih b]
    cases m <;> simp

/-- Helper: `planFinalVerts` of a shifted plan. -/
theorem planFinalVerts_shiftPlan (u₁ u₂ : Nat → Vertex) (fn : Nat → Nat)
    (hu : ∀ k, u₂ (fn k) = u₁ k) (c a : Nat) (steps : List (Nat × Nat)) :
    planFinalVerts u₂ c (fn a) (shiftPlan fn steps) = planFinalVerts u₁ c a steps := by
  induction steps generalizing c a with
  | nil => simp [shiftPlan, planFinalVerts, hu]
  | cons s rest ih =>
    obtain ⟨m, b⟩ := s
    simp only [shiftPlan, planFinalVerts, hu, ih (c + m) b]

/-- Helper: `planResidFaces` of a shifted plan when `fn` is an order-preserving translation
`fn (k + 1) = fn k + 1` on `[a ..]`. -/
theorem planResidFaces_shiftPlan (u₁ u₂ : Nat → Vertex) (fn : Nat → Nat) :
    ∀ (steps : List (Nat × Nat)) (c a : Nat),
      StrictlyInc a steps →
      (∀ k, a ≤ k → fn (k + 1) = fn k + 1) →
      (∀ k, a ≤ k → u₂ (fn k) = u₁ k) →
      planResidFaces u₂ c (fn a) (shiftPlan fn steps) = planResidFaces u₁ c a steps := by
  intro steps
  induction steps with
  | nil => intro _ _ _ _ _; simp [shiftPlan, planResidFaces]
  | cons s rest ih =>
    obtain ⟨m, b⟩ := s
    intro c a ⟨hab, hinc⟩ hfn hu
    have hdiff : ∀ d, fn (a + d) = fn a + d := by
      intro d
      induction d with
      | zero => simp
      | succ j ihd =>
        rw [← Nat.add_assoc, hfn (a + j) (Nat.le_add_right _ _), ihd, Nat.add_assoc]
    have hfb : fn b = fn a + (b - a) := by
      calc fn b = fn (a + (b - a)) := by rw [show a + (b - a) = b by omega]
        _ = fn a + (b - a) := hdiff (b - a)
    have hcond : (m == 0 && fn b == fn a + 1) = (m == 0 && b == a + 1) := by
      cases m with
      | zero =>
        by_cases h : b = a + 1
        · have h2 : fn b = fn a + 1 := by rw [hfb, h]; omega
          rw [h2, h]; simp
        · have h2 : fn b ≠ fn a + 1 := by omega
          simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h2]
      | succ _ => simp
    rw [shiftPlan, planResidFaces, planResidFaces, hcond,
        ih (c + m) b hinc (fun k hk => hfn k (by omega)) (fun k hk => hu k (by omega))]
    by_cases hsk : (m == 0 && b == a + 1) = true
    · simp only [hsk, ↓reduceIte]
    · simp only [hsk, Bool.false_eq_true, ↓reduceIte]
      congr 1
      congr 1
      congr 1
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        rw [List.getElem_map, List.getElem_map, List.getElem_range', List.getElem_range']
        simp only [Nat.one_mul]
        rw [← hdiff i, hu (a + i) (Nat.le_add_right _ _)]

/-- Helper: `ValidPlan` of an append `l1 ++ l2` given endpoint compatibility. -/
theorem ValidPlan_append {L : Nat} :
    ∀ (l1 l2 : List (Nat × Nat)) (a : Nat),
      l2 ≠ [] →
      StrictlyInc a l1 →
      (∀ s ∈ l1, s.2 ≤ L - 2) →
      ValidPlan L (match l1.getLast? with | none => a | some s => s.2) l2 →
      ValidPlan L a (l1 ++ l2) := by
  intro l1
  induction l1 with
  | nil => intro l2 a _ _ _ hv2; simpa using hv2
  | cons seg rest ih =>
    obtain ⟨m, b⟩ := seg
    intro l2 a hl2 ⟨hab, hinc⟩ hle hv2
    have hne : rest ++ l2 ≠ [] := by intro e; exact hl2 (List.append_eq_nil_iff.mp e).2
    have hrec : ValidPlan L b (rest ++ l2) := by
      refine ih l2 b hl2 hinc (fun s hs => hle s (List.mem_cons_of_mem _ hs)) ?_
      cases rest with
      | nil => simpa using hv2
      | cons x xs =>
        rw [List.getLast?_cons_cons] at hv2
        exact hv2
    cases hrl : rest ++ l2 with
    | nil => exact absurd hrl hne
    | cons _ _ =>
      rw [List.cons_append, hrl]
      exact ⟨hab, hle (m, b) List.mem_cons_self, hrl ▸ hrec⟩

/-- **Lemma 1 (Sub-case 2a)**: If `(f.prevVertex v, v)` is a skip edge of `steps`
(`steps = pref ++ [(0, s)] ++ suff` with `pref` ending at `s - 1`), then there exists
`H₁' ∈ generatePolygon n₀ v f H` with `PartialIso H₁' H₁`. -/
theorem generatePolygon_rotate_start {H : Graph} {f : Face} {v₀ : Vertex}
    {n₀ : Nat} {steps pref suff : List (Nat × Nat)} {s : Nat}
    (pl : inv H) (hf : f ∈ nonFinals H) (hv₀ : v₀ ∈ f.vertices)
    (hn₀ : 3 ≤ n₀)
    (hval : ValidPlan f.vertices.length 0 steps) (hlen : planLen steps = n₀)
    (hndup : containsDuplicateEdge H f v₀ (enumOfPlan steps) = false)
    (hsplit : steps = pref ++ (0, s) :: suff)
    (hs_pos : 0 < s) (hs_lt : s < f.vertices.length)
    (hpref_end : (match pref.getLast? with | none => 0 | some seg => seg.2) = s - 1) :
    let v := f.nextVertices s v₀
    let H₁ := subdivFace H f (indexToVertexList f v₀ (enumOfPlan steps))
    ∃ H₁' ∈ generatePolygon n₀ v f H, PartialIso H₁' H₁ := by
  set L := f.vertices.length
  set u := fun k => f.nextVertices k v₀
  set v := u s
  set u' := fun k => f.nextVertices k v
  have hfg : f ∈ H.faces := (List.mem_filter.mp hf).1
  have hmgp := inv_mgp pl
  have hd : f.vertices.Nodup := minGraphProps3 hmgp hfg
  have hL : 3 ≤ L := mgp_vertices3 hmgp hfg
  have hv : v ∈ f.vertices := nextVertices_mem hv₀ s
  -- Relation between `u'` and `u`: `u' k = u ((s + k) % L)`
  have hu'_add : ∀ k, u' k = u ((s + k) % L) := by
    intro k
    show f.nextVertices k (f.nextVertices s v₀) = f.nextVertices ((s + k) % L) v₀
    rw [← nextVertices_add, nextVertices_mod hd hv₀]
  have hu'_sub : ∀ k, s ≤ k → k < L → u' (k - s) = u k := by
    intro k h1 h2
    rw [hu'_add, show s + (k - s) = k by omega, Nat.mod_eq_of_lt h2]
  have hu'_shift : ∀ k, k < s → u' (k + (L - s)) = u k := by
    intro k hk
    rw [hu'_add]
    have hmod : (s + (k + (L - s))) % L = k := by
      have : s + (k + (L - s)) = L + k := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
  -- Construct rotated plan `steps'` on `f` starting at `v = u s`!
  set suff' := shiftPlan (fun k => k - s) suff
  set pref' := shiftPlan (fun k => k + (L - s)) pref
  set steps' := suff' ++ (0, L - s) :: pref'
  -- Extract `StrictlyInc` and bounds for `pref` and `suff` from `hval`!
  have hinc_all : StrictlyInc 0 steps := hval.strictlyInc
  have hinc_split : ∀ (l1 l2 : List (Nat × Nat)) (a : Nat),
      StrictlyInc a (l1 ++ l2) →
      StrictlyInc a l1 ∧ StrictlyInc (match l1.getLast? with | none => a | some seg => seg.2) l2 := by
    intro l1
    induction l1 with
    | nil => intro l2 a h; exact ⟨trivial, h⟩
    | cons seg rest ih =>
      obtain ⟨m, b⟩ := seg
      intro l2 a ⟨hab, hrest⟩
      obtain ⟨h1, h2⟩ := ih l2 b hrest
      refine ⟨⟨hab, h1⟩, ?_⟩
      cases rest with
      | nil => exact h2
      | cons x xs =>
        rw [List.getLast?_cons_cons]; exact h2
  rw [hsplit] at hinc_all
  obtain ⟨hinc_pref, hinc_mid⟩ := hinc_split pref ((0, s) :: suff) 0 hinc_all
  rw [hpref_end] at hinc_mid
  have hinc_suff : StrictlyInc s suff := hinc_mid.2
  have hpref_lt : ∀ p ∈ pref, p.2 ≤ s - 1 := by
    have aux : ∀ (l : List (Nat × Nat)) (a : Nat), StrictlyInc a l →
        ∀ p ∈ l, p.2 ≤ (match l.getLast? with | none => a | some seg => seg.2) := by
      intro l
      induction l with
      | nil => intro _ _ _ h; simp at h
      | cons seg rest ih =>
        obtain ⟨m, b⟩ := seg
        intro a ⟨hab, hrest⟩ p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · cases rest with
          | nil => simp
          | cons x xs =>
            rw [List.getLast?_cons_cons]
            have h1 := ih b hrest x List.mem_cons_self
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)] at h1 ⊢
            have hbx : b < x.2 := hrest.1
            dsimp only at h1 ⊢
            omega
        · cases rest with
          | nil => simp at hp'
          | cons x xs =>
            rw [List.getLast?_cons_cons]; exact ih b hrest p hp'
    intro p hp
    have := aux pref 0 hinc_pref p hp
    rwa [hpref_end] at this
  have hsuff_val : suff ≠ [] → ValidPlan L s suff := by
    intro hne
    have aux : ∀ (l1 : List (Nat × Nat)) (a : Nat),
        ValidPlan L a (l1 ++ (0, s) :: suff) → ValidPlan L s suff := by
      intro l1
      induction l1 with
      | nil =>
        intro a hv
        cases hs : suff with
        | nil => exact absurd hs hne
        | cons _ _ => rw [hs] at hv; exact hv.2.2
      | cons seg rest ih =>
        intro a hv
        cases hr : rest ++ (0, s) :: suff with
        | nil => exact absurd hr (by simp)
        | cons _ _ =>
          rw [List.cons_append, hr] at hv
          exact ih seg.2 (hr ▸ hv.2.2)
    exact aux pref 0 (hsplit ▸ hval)
  have hsuff_end : suff = [] → s = L - 1 := by
    intro hnil
    have aux : ∀ (l1 : List (Nat × Nat)) (a : Nat),
        ValidPlan L a (l1 ++ [(0, s)]) → s = L - 1 := by
      intro l1
      induction l1 with
      | nil => intro a hv; exact hv.2
      | cons seg rest ih =>
        intro a hv
        cases hr : rest ++ [(0, s)] with
        | nil => exact absurd hr (by simp)
        | cons _ _ =>
          rw [List.cons_append, hr] at hv
          exact ih seg.2 (hr ▸ hv.2.2)
    exact aux pref 0 (by rw [hsplit, hnil] at hval; exact hval)
  have hsuff_bounds : ∀ p ∈ suff, s < p.2 ∧ p.2 < L := by
    intro p hp
    have hge : ∀ (l : List (Nat × Nat)) (a : Nat), StrictlyInc a l → ∀ q ∈ l, a < q.2 := by
      intro l; induction l with
      | nil => intro _ _ _ h; simp at h
      | cons seg rest ih =>
        intro a ⟨hab, hrest⟩ q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hab
        · have := ih seg.2 hrest q hq'; omega
    have hle : ∀ (l : List (Nat × Nat)) (a : Nat), ValidPlan L a l → ∀ q ∈ l, q.2 < L := by
      intro l; induction l with
      | nil => intro _ h; simp [ValidPlan] at h
      | cons seg rest ih =>
        intro a hv q hq
        cases rest with
        | nil => rcases List.mem_singleton.mp hq with rfl; have := hv.2; omega
        | cons _ _ =>
          rcases List.mem_cons.mp hq with rfl | hq'
          · have := hv.2.1; omega
          · exact ih seg.2 hv.2.2 q hq'
    have hne : suff ≠ [] := List.ne_nil_of_mem hp
    exact ⟨hge suff s hinc_suff p hp, hle suff s (hsuff_val hne) p hp⟩
  have hsuff'_gl : (suff'.getLast? = none ∧ L - 1 - s = 0) ∨
      (∃ seg, suff'.getLast? = some seg ∧ seg.2 = L - 1 - s) := by
    cases hs : suff with
    | nil =>
      have hsL1 := hsuff_end hs
      left; exact ⟨by simp [suff', hs, shiftPlan], by omega⟩
    | cons x xs =>
      have hlast_suff : (x :: xs).getLast? = some ((x :: xs).getLast (List.cons_ne_nil _ _)) :=
        List.getLast?_eq_some_getLast _
      have hlast_val : ((x :: xs).getLast (List.cons_ne_nil _ _)).2 = L - 1 := by
        have aux : ∀ (l : List (Nat × Nat)) (a : Nat) (hne : l ≠ []),
            ValidPlan L a l → (l.getLast hne).2 = L - 1 := by
          intro l; induction l with
          | nil => intro _ hne; exact absurd rfl hne
          | cons seg rest ih =>
            intro a _ hv
            cases rest with
            | nil => exact hv.2
            | cons y ys => exact ih seg.2 (List.cons_ne_nil _ _) hv.2.2
        exact aux (x :: xs) s (List.cons_ne_nil _ _) (hs ▸ hsuff_val (by simp [hs]))
      right
      refine ⟨(((x :: xs).getLast (List.cons_ne_nil _ _)).1, L - 1 - s), ?_, rfl⟩
      have h1 : suff' = shiftPlan (fun k => k - s) (x :: xs) := by simp only [suff', hs]
      rw [h1, getLast?_shiftPlan, hlast_suff, Option.map_some, hlast_val]
  have hpref_gl : (pref.getLast? = none ∧ s - 1 = 0) ∨
      (∃ seg, pref.getLast? = some seg ∧ seg.2 = s - 1) := by
    cases hgl : pref.getLast? with
    | none => left; rw [hgl] at hpref_end; exact ⟨rfl, hpref_end.symm⟩
    | some seg => right; rw [hgl] at hpref_end; exact ⟨seg, rfl, hpref_end⟩
  have hsuff'_last : (match suff'.getLast? with | none => 0 | some seg => seg.2) = L - 1 - s := by
    rcases hsuff'_gl with ⟨hgl, h0⟩ | ⟨seg, hgl, h2⟩
    · simp [hgl, h0]
    · simp [hgl, h2]
  -- Prove `ValidPlan L 0 steps'`!
  have hval' : ValidPlan L 0 steps' := by
    have hinc_suff' : StrictlyInc 0 suff' := by
      have aux : ∀ (l : List (Nat × Nat)) (a : Nat), s ≤ a → StrictlyInc a l →
          StrictlyInc (a - s) (shiftPlan (fun k => k - s) l) := by
        intro l; induction l with
        | nil => intro _ _ _; trivial
        | cons seg rest ih =>
          obtain ⟨m, b⟩ := seg
          intro a hsa ⟨hab, hr⟩
          exact ⟨by dsimp only; omega, ih b (by omega) hr⟩
      simpa using aux suff s (le_refl _) hinc_suff
    have hle_suff' : ∀ p ∈ suff', p.2 ≤ L - 2 := by
      intro p hp
      have hmem_sh : ∀ (fn : Nat → Nat) (l : List (Nat × Nat)) (q : Nat × Nat),
          q ∈ shiftPlan fn l → ∃ r ∈ l, q = (r.1, fn r.2) := by
        intro fn l; induction l with
        | nil => intro _ h; simp [shiftPlan] at h
        | cons seg rest ih =>
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨seg, List.mem_cons_self, rfl⟩
          · obtain ⟨r, hr, heq⟩ := ih q hq'; exact ⟨r, List.mem_cons_of_mem _ hr, heq⟩
      obtain ⟨r, hr, rfl⟩ := hmem_sh _ suff p hp
      have := (hsuff_bounds r hr).2; omega
    have hval_tail : ValidPlan L (L - 1 - s) ((0, L - s) :: pref') := by
      cases hp : pref with
      | nil =>
        have hs1 : s = 1 := by simp [hp] at hpref_end; omega
        simp only [pref', hp, shiftPlan, ValidPlan]
        omega
      | cons x xs =>
        have hs2 : 2 ≤ s := by
          have h1 : 0 < x.2 := by rw [hp] at hinc_pref; exact hinc_pref.1
          have h2 : x.2 ≤ s - 1 := hpref_lt x (by rw [hp]; exact List.mem_cons_self)
          omega
        have hpref'_ne : pref' ≠ [] := by simp [pref', hp, shiftPlan]
        have hval_pref' : ValidPlan L (L - s) pref' := by
          have aux : ∀ (l : List (Nat × Nat)) (a : Nat),
              l ≠ [] → StrictlyInc a l →
              (∀ p ∈ l, p.2 ≤ s - 1) →
              (l.getLast?.map Prod.snd = some (s - 1)) →
              ValidPlan L (a + (L - s)) (shiftPlan (fun k => k + (L - s)) l) := by
            intro l; induction l with
            | nil => intro _ hne; exact absurd rfl hne
            | cons seg rest ih =>
              obtain ⟨m, b⟩ := seg
              intro a _ ⟨hab, hinc⟩ hle hlast
              cases rest with
              | nil =>
                simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hlast
                simp only [shiftPlan, ValidPlan]
                exact ⟨Nat.add_lt_add_right hab _, by rw [hlast]; clear hsuff'_gl hpref_gl hsuff'_last; omega⟩
              | cons y ys =>
                have hblt : b < s - 1 := by
                  have hby : b < y.2 := hinc.1
                  have hyl : y.2 ≤ s - 1 := hle y (List.mem_cons_of_mem _ List.mem_cons_self)
                  omega
                rw [List.getLast?_cons_cons] at hlast
                have hrec := ih b (List.cons_ne_nil _ _) hinc
                  (fun q hq => hle q (List.mem_cons_of_mem _ hq)) hlast
                simp only [shiftPlan] at hrec ⊢
                exact ⟨by omega, by omega, hrec⟩
          have hgl_p : pref.getLast?.map Prod.snd = some (s - 1) := by
            rw [hp] at hpref_end ⊢
            cases hgl : (x :: xs).getLast? with
            | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) (List.cons_ne_nil _ _)
            | some seg => rw [hgl] at hpref_end; simp [hpref_end]
          simpa [pref'] using aux pref 0 (by simp [hp]) hinc_pref hpref_lt hgl_p
        cases hpf' : pref' with
        | nil => exact absurd hpf' hpref'_ne
        | cons y ys =>
          rw [hpf'] at hval_pref'
          exact ⟨by omega, by omega, hval_pref'⟩
    refine ValidPlan_append suff' ((0, L - s) :: pref') 0 (List.cons_ne_nil _ _) hinc_suff' hle_suff' ?_
    rwa [hsuff'_last]
  have hlen' : planLen steps' = n₀ := by
    unfold planLen at hlen ⊢
    rw [hsplit, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hlen
    simp only [steps', List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      suff', pref', shiftPlan_len_sum]
    omega
  have hnc' : planNewCount steps' = planNewCount steps := by
    rw [hsplit, planNewCount_append, planNewCount]
    simp only [planNewCount_append, planNewCount, suff', pref', shiftPlan_newCount]
    omega
  -- Verify `!containsDuplicateEdge H f v (enumOfPlan steps')`!
  have hndup' : containsDuplicateEdge H f v (enumOfPlan steps') = false := by
    cases hc : containsDuplicateEdge H f v (enumOfPlan steps') with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨⟨a, b⟩, hab_ch, hdup⟩ := (containsDuplicateEdge_enumOfPlan_iff H f v hval').mp hc
      -- Unpack `(a, b) ∈ planChords 0 steps'`
      rw [show steps' = suff' ++ (0, L - s) :: pref' from rfl, planChords_append] at hab_ch
      have hch_orig : planChords 0 steps = planChords 0 pref ++ (s - 1, s) :: planChords s suff := by
        rw [hsplit, planChords_append]
        rcases hpref_gl with ⟨hgl, h0⟩ | ⟨seg, hgl, h2⟩
        · rw [hgl]; dsimp only; rw [h0, planChords]; simp
        · rw [hgl]; dsimp only; rw [h2, planChords]; simp
      have hab_ch' : (a, b) ∈ planChords 0 suff' ∨ (a, b) = (L - 1 - s, L - s) ∨ (a, b) ∈ planChords (L - s) pref' := by
        rcases hsuff'_gl with ⟨hgl, h0⟩ | ⟨seg, hgl, h2⟩
        · rw [hgl] at hab_ch; dsimp only at hab_ch; rw [planChords] at hab_ch
          rw [h0]
          simpa [List.mem_append, List.mem_cons] using hab_ch
        · rw [hgl] at hab_ch; dsimp only at hab_ch; rw [h2, planChords] at hab_ch
          simpa [List.mem_append, List.mem_cons] using hab_ch
      rcases hab_ch' with h_suff | heq_close | h_pref
      · -- Chord from `suff'` -> corresponds to chord in `suff`!
        have hch_sh : planChords 0 suff' = (planChords s suff).map (fun p => (p.1 - s, p.2 - s)) := by
          have h1 := planChords_shiftPlan (fun k => k - s) s suff
          simpa [suff', Nat.sub_self] using h1
        rw [hch_sh] at h_suff
        obtain ⟨⟨a₁, b₁⟩, hp1, heqp⟩ := List.mem_map.mp h_suff
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heqp
        have hp1_in : (a₁, b₁) ∈ planChords 0 steps := by rw [hch_orig]; simp [hp1]
        have ⟨ha1, hb1⟩ : s ≤ a₁ ∧ b₁ < L := by
          have hb := planChords_bounds suff s (hsuff_val (by intro e; rw [e] at hp1; simp [planChords] at hp1)) (a₁, b₁) hp1
          exact ⟨hb.1, hb.2.2⟩
        have hba1 : a₁ < b₁ := (planChords_bounds steps 0 hval (a₁, b₁) hp1_in).2.1
        have heqa : f.nextVertices (a₁ - s) v = f.nextVertices a₁ v₀ := hu'_sub a₁ ha1 (by omega)
        have heqb : f.nextVertices (b₁ - s) v = f.nextVertices b₁ v₀ := hu'_sub b₁ (by omega) hb1
        rw [heqa, heqb] at hdup
        have hc1 := (containsDuplicateEdge_enumOfPlan_iff H f v₀ hval).mpr ⟨(a₁, b₁), hp1_in, hdup⟩
        rw [hndup] at hc1; cases hc1
      · -- Closing edge `(L - 1 - s, L - s)` -> `directedLength f = 1 < 2`, impossible!
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq_close
        unfold duplicateEdge at hdup
        rw [decide_eq_true_eq] at hdup
        have hdl := (directedLength_nextVertices hd hv (a := L - 1 - s) (b := L - s) (by omega) (by omega)).1
        dsimp only [u'] at hdup
        omega
      · -- Chord from `pref'` -> corresponds to chord in `pref`!
        have hch_sh : planChords (L - s) pref' = (planChords 0 pref).map (fun p => (p.1 + (L - s), p.2 + (L - s))) := by
          have h1 := planChords_shiftPlan (fun k => k + (L - s)) 0 pref
          simpa [pref'] using h1
        rw [hch_sh] at h_pref
        obtain ⟨⟨a₁, b₁⟩, hp1, heqp⟩ := List.mem_map.mp h_pref
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heqp
        have hp1_in : (a₁, b₁) ∈ planChords 0 steps := by rw [hch_orig]; simp [hp1]
        have hb := planChords_bounds steps 0 hval (a₁, b₁) hp1_in
        have hb1_lt : b₁ < s := by
          -- Every chord in `pref` has `b₁ ≤ s - 1`!
          have aux : ∀ (l : List (Nat × Nat)) (a0 : Nat),
              (∀ seg ∈ l, seg.2 ≤ s - 1) → ∀ q ∈ planChords a0 l, q.2 ≤ s - 1 := by
            intro l; induction l with
            | nil => intro _ _ _ h; simp [planChords] at h
            | cons seg rest ih =>
              obtain ⟨m, b0⟩ := seg
              intro a0 hle q hq
              rw [planChords, List.mem_append] at hq
              rcases hq with h1 | h2
              · cases m with
                | zero => rcases List.mem_singleton.mp h1 with rfl; exact hle (0, b0) List.mem_cons_self
                | succ _ => simp at h1
              · exact ih b0 (fun seg' hs' => hle seg' (List.mem_cons_of_mem _ hs')) q h2
          have := aux pref 0 hpref_lt (a₁, b₁) hp1; omega
        have heqa : f.nextVertices (a₁ + (L - s)) v = f.nextVertices a₁ v₀ := hu'_shift a₁ (by omega)
        have heqb : f.nextVertices (b₁ + (L - s)) v = f.nextVertices b₁ v₀ := hu'_shift b₁ hb1_lt
        rw [heqa, heqb] at hdup
        have hc1 := (containsDuplicateEdge_enumOfPlan_iff H f v₀ hval).mpr ⟨(a₁, b₁), hp1_in, hdup⟩
        rw [hndup] at hc1; cases hc1
  -- Build `H₁'` and prove `PartialIso H₁' H₁` via `permOfRangeList`!
  set H₁ := subdivFace H f (indexToVertexList f v₀ (enumOfPlan steps))
  set H₁' := subdivFace H f (indexToVertexList f v (enumOfPlan steps'))
  have hH₁'_gen : H₁' ∈ generatePolygon n₀ v f H := by
    unfold generatePolygon
    simp only [List.mem_map, List.mem_filter]
    exact ⟨indexToVertexList f v (enumOfPlan steps'),
      ⟨enumOfPlan steps', ⟨mem_enumerator_of_plan hn₀ hL hval' hlen', by simp [hndup']⟩, rfl⟩, rfl⟩
  obtain ⟨hc1, hfwd1, hbwd1, hres1, hfn1⟩ := subdivFace_plan_spec pl hf hv₀ hval (by omega)
  obtain ⟨hc1', hfwd1', hbwd1', hres1', hfn1'⟩ := subdivFace_plan_spec pl hf hv hval' (by omega)
  change H₁.countVertices = H.countVertices + planNewCount steps at hc1
  change H₁'.countVertices = H.countVertices + planNewCount steps' at hc1'
  set n := H.countVertices
  set M_pref := planNewCount pref
  set M_suff := planNewCount suff
  have hM_tot : planNewCount steps = M_pref + M_suff := by
    rw [hsplit, planNewCount_append, planNewCount]; omega
  set ys : List Nat := List.range' (n + M_pref) M_suff ++ List.range' n M_pref
  have hys_len : ys.length = M_pref + M_suff := by simp [ys]; omega
  have hys_bnd : ∀ y ∈ ys, n ≤ y ∧ y < n + (M_pref + M_suff) := by
    intro y hy
    rcases List.mem_append.mp hy with h1 | h2
    · obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp h1; exact ⟨by omega, by omega⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp h2; exact ⟨by omega, by omega⟩
  have hys_nd : ys.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_range', List.nodup_range', ?_⟩
    intro a ha b hb heq
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hb
    omega
  let φ : Equiv.Perm Vertex := permOfRangeList n (M_pref + M_suff) ys hys_nd hys_len hys_bnd
  have hφ_lt : ∀ w < n, φ w = w := fun w hw => permOfRangeList_lt hw
  have hφ_suff : ∀ c0 m0, M_suff ≥ c0 + m0 →
      (List.range' (n + c0) m0).map φ = List.range' (n + M_pref + c0) m0 := by
    intro c0 m0 hle
    rw [map_permOfRangeList_slice (by omega)]
    have h1 : (ys.drop c0).take m0 = List.range' (n + M_pref + c0) m0 := by
      simp only [ys]
      rw [List.drop_append_of_le_length (by simp; omega),
          List.take_append_of_le_length (by simp; omega)]
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        rw [List.getElem_take, List.getElem_drop, List.getElem_range', List.getElem_range']
        omega
    exact h1
  have hφ_pref : ∀ c0 m0, M_pref ≥ c0 + m0 →
      (List.range' (n + M_suff + c0) m0).map φ = List.range' (n + c0) m0 := by
    intro c0 m0 hle
    rw [Nat.add_assoc, map_permOfRangeList_slice (by omega)]
    have h1 : (ys.drop (M_suff + c0)).take m0 = List.range' (n + c0) m0 := by
      simp only [ys]
      have hd1 : (List.range' (n + M_pref) M_suff ++ List.range' n M_pref).drop (M_suff + c0) =
          (List.range' n M_pref).drop c0 := by
        rw [List.drop_append]
        have hnil : (List.range' (n + M_pref) M_suff).drop (M_suff + c0) = [] :=
          List.drop_eq_nil_of_le (by simp)
        rw [hnil, List.nil_append]
        simp
      rw [hd1]
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        rw [List.getElem_take, List.getElem_drop, List.getElem_range', List.getElem_range']
        omega
    exact h1
  -- Show `planFinalVerts` maps under `φ` to a rotation of `planFinalVerts u n 0 steps`!
  have hmap_pf_range : ∀ (fn : Nat → Nat) (u1 u2 : Nat → Vertex) (hi : Nat) (l : List (Nat × Nat))
      (off_src off_dst a0 : Nat) (hφ_r : ∀ c0 m0, c0 + m0 ≤ planNewCount l →
        (List.range' (off_src + c0) m0).map φ = List.range' (off_dst + c0) m0)
      (hu_eq : ∀ k, a0 ≤ k → k < hi → φ (u1 (fn k)) = u2 k)
      (ha0 : a0 < hi) (hl_lt : ∀ p ∈ l, p.2 < hi) (hinc : StrictlyInc a0 l),
      (planFinalVerts u1 off_src (fn a0) (shiftPlan fn l)).map φ =
        planFinalVerts u2 off_dst a0 l := by
    intro fn u1 u2 hi l
    induction l with
    | nil =>
      intro off_src off_dst a0 _ hu_eq ha0 _ _
      simp [shiftPlan, planFinalVerts, hu_eq a0 (le_refl _) ha0]
    | cons seg rest ih =>
      obtain ⟨m, b⟩ := seg
      intro off_src off_dst a0 hφ_r hu_eq ha0 hl_lt ⟨hab, hinc⟩
      simp only [shiftPlan, planFinalVerts, List.cons_append, List.map_cons, List.map_append]
      have hws : (List.range' off_src m).map φ = List.range' off_dst m := by
        simpa [Nat.add_zero] using hφ_r 0 m (by simp [planNewCount])
      have hrec := ih (off_src + m) (off_dst + m) b
        (fun c0 m0 hle => by
          have := hφ_r (m + c0) m0 (by simp [planNewCount]; omega)
          simpa [Nat.add_assoc] using this)
        (fun k hk hkL => hu_eq k (by omega) hkL)
        (hl_lt (m, b) List.mem_cons_self)
        (fun p hp => hl_lt p (List.mem_cons_of_mem _ hp))
        hinc
      rw [hu_eq a0 (le_refl _) ha0, hws, hrec]
  have hpf_suff_map : (planFinalVerts u' n 0 suff').map φ =
      planFinalVerts u (n + M_pref) s suff := by
    have h0 : (0 : Nat) = s - s := (Nat.sub_self s).symm
    rw [h0]
    exact hmap_pf_range (fun k => k - s) u' u L suff n (n + M_pref) s
      (fun c0 m0 hle => by simpa [Nat.add_assoc] using hφ_suff c0 m0 (by omega))
      (fun k hk hkL => by rw [hu'_sub k hk hkL, hφ_lt _ (minGraphProps9' hmgp hfg (nextVertices_mem hv₀ k))])
      hs_lt (fun p hp => (hsuff_bounds p hp).2) hinc_suff
  have hpf_pref_map : (planFinalVerts u' (n + M_suff) (L - s) pref').map φ =
      planFinalVerts u n 0 pref := by
    have h0 : L - s = 0 + (L - s) := (Nat.zero_add _).symm
    rw [h0]
    exact hmap_pf_range (fun k => k + (L - s)) u' u s pref (n + M_suff) n 0
      (fun c0 m0 hle => by simpa [Nat.add_assoc] using hφ_pref c0 m0 (by omega))
      (fun k _ hks => by rw [hu'_shift k hks, hφ_lt _ (minGraphProps9' hmgp hfg (nextVertices_mem hv₀ k))])
      hs_pos (fun p hp => by have := hpref_lt p hp; omega) hinc_pref
  -- Compute `planFinalVerts u' n 0 steps'` and `planFinalVerts u n 0 steps`!
  have hpf_cong : cong ((planFinalVerts u' n 0 steps').map φ) (planFinalVerts u n 0 steps) := by
    have h1 : planFinalVerts u' n 0 steps' =
        planFinalVerts u' n 0 suff' ++ planFinalVerts u' (n + M_suff) (L - s) pref' := by
      rw [show steps' = suff' ++ (0, L - s) :: pref' from rfl, planFinalVerts_append]
      rw [show planNewCount suff' = M_suff from shiftPlan_newCount _ _]
      have hne_s : planFinalVerts u' n 0 suff' ≠ [] := by cases suff' <;> simp [planFinalVerts]
      have hlast_s : (planFinalVerts u' n 0 suff').getLast! = u' (L - 1 - s) := by
        have aux : ∀ (l : List (Nat × Nat)) (c0 a0 : Nat),
            (planFinalVerts u' c0 a0 l).getLast! =
              u' (match l.getLast? with | none => a0 | some seg => seg.2) := by
          intro l; induction l with
          | nil => intro _ _; simp [planFinalVerts]
          | cons seg rest ih =>
            obtain ⟨m, b⟩ := seg
            intro c0 a0
            rw [planFinalVerts]
            have hne : planFinalVerts u' (c0 + m) b rest ≠ [] := by cases rest <;> simp [planFinalVerts]
            rw [getLast!_append_right _ hne, ih (c0 + m) b]
            cases rest with
            | nil => simp
            | cons y ys =>
              rw [List.getLast?_cons_cons]
              cases hgl' : (y :: ys).getLast? with
              | none => exact absurd (List.getLast?_eq_none_iff.mp hgl') (List.cons_ne_nil _ _)
              | some _ => rfl
        rw [aux suff' n 0, hsuff'_last]
      rcases hsuff'_gl with ⟨hgl, h0⟩ | ⟨seg, hgl, h2⟩
      · rw [hgl]; dsimp only; rw [planFinalVerts, List.range'_zero, Nat.add_zero]
        rw [h0] at hlast_s
        simp only [List.cons_append, List.nil_append]
        rw [← List.singleton_append (x := u' 0), ← List.append_assoc, ← hlast_s, dropLast_concat_getLast! hne_s]
      · rw [hgl]; dsimp only; rw [h2, planFinalVerts, List.range'_zero, Nat.add_zero]
        simp only [List.cons_append, List.nil_append]
        rw [← List.singleton_append (x := u' (L - 1 - s)), ← List.append_assoc, ← hlast_s, dropLast_concat_getLast! hne_s]
    have h2 : planFinalVerts u n 0 steps =
        planFinalVerts u n 0 pref ++ planFinalVerts u (n + M_pref) s suff := by
      rw [hsplit, planFinalVerts_append]
      have hne_p : planFinalVerts u n 0 pref ≠ [] := by cases pref <;> simp [planFinalVerts]
      have hlast_p : (planFinalVerts u n 0 pref).getLast! = u (s - 1) := by
        have aux : ∀ (l : List (Nat × Nat)) (c0 a0 : Nat),
            (planFinalVerts u c0 a0 l).getLast! =
              u (match l.getLast? with | none => a0 | some seg => seg.2) := by
          intro l; induction l with
          | nil => intro _ _; simp [planFinalVerts]
          | cons seg rest ih =>
            obtain ⟨m, b⟩ := seg
            intro c0 a0
            rw [planFinalVerts]
            have hne : planFinalVerts u (c0 + m) b rest ≠ [] := by cases rest <;> simp [planFinalVerts]
            rw [getLast!_append_right _ hne, ih (c0 + m) b]
            cases rest with
            | nil => simp
            | cons y ys =>
              rw [List.getLast?_cons_cons]
              cases hgl' : (y :: ys).getLast? with
              | none => exact absurd (List.getLast?_eq_none_iff.mp hgl') (List.cons_ne_nil _ _)
              | some _ => rfl
        rw [aux pref n 0, hpref_end]
      rcases hpref_gl with ⟨hgl, h0⟩ | ⟨seg, hgl, h2⟩
      · rw [hgl]; dsimp only; rw [planFinalVerts, List.range'_zero, Nat.add_zero]
        rw [h0] at hlast_p
        simp only [List.cons_append, List.nil_append]
        rw [← List.singleton_append (x := u 0), ← List.append_assoc, ← hlast_p, dropLast_concat_getLast! hne_p]
      · rw [hgl]; dsimp only; rw [h2, planFinalVerts, List.range'_zero, Nat.add_zero]
        simp only [List.cons_append, List.nil_append]
        rw [← List.singleton_append (x := u (s - 1)), ← List.append_assoc, ← hlast_p, dropLast_concat_getLast! hne_p]
    rw [h1, List.map_append, hpf_suff_map, hpf_pref_map, h2]
    exact cong_append_comm _ _
  -- Show `planResidFaces` maps bijectively under `φ`!
  have hmap_res_range : ∀ (fn : Nat → Nat) (u1 u2 : Nat → Vertex) (hi : Nat) (l : List (Nat × Nat))
      (off_src off_dst a0 : Nat) (hφ_r : ∀ c0 m0, c0 + m0 ≤ planNewCount l →
        (List.range' (off_src + c0) m0).map φ = List.range' (off_dst + c0) m0)
      (hfn : ∀ k, a0 ≤ k → k + 1 < hi → fn (k + 1) = fn k + 1)
      (hu_eq : ∀ k, a0 ≤ k → k < hi → φ (u1 (fn k)) = u2 k)
      (ha0 : a0 < hi) (hl_lt : ∀ p ∈ l, p.2 < hi) (hinc : StrictlyInc a0 l),
      (planResidFaces u1 off_src (fn a0) (shiftPlan fn l)).map
        (fun r => Face.mk (r.vertices.map φ) r.isFinal) =
      planResidFaces u2 off_dst a0 l := by
    intro fn u1 u2 hi l
    induction l with
    | nil => intro _ _ _ _ _ _ _ _ _; simp [shiftPlan, planResidFaces]
    | cons seg rest ih =>
      obtain ⟨m, b⟩ := seg
      intro off_src off_dst a0 hφ_r hfn hu_eq ha0 hl_lt ⟨hab, hinc⟩
      have hb_hi : b < hi := hl_lt (m, b) List.mem_cons_self
      have hdiff : ∀ d, a0 + d < hi → fn (a0 + d) = fn a0 + d := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ j ihd =>
          intro hlt
          rw [← Nat.add_assoc, hfn (a0 + j) (Nat.le_add_right _ _) (by omega), ihd (by omega), Nat.add_assoc]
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
        (fun c0 m0 hle => by
          have := hφ_r (m + c0) m0 (by simp [planNewCount]; omega)
          simpa [Nat.add_assoc] using this)
        (fun k hk hk1 => hfn k (by omega) hk1)
        (fun k hk hkL => hu_eq k (by omega) hkL)
        hb_hi (fun p hp => hl_lt p (List.mem_cons_of_mem _ hp)) hinc
      rw [shiftPlan, planResidFaces, planResidFaces, hcond]
      by_cases hsk : (m == 0 && b == a0 + 1) = true
      · simp only [hsk, ↓reduceIte]; exact hrec
      · simp only [hsk, Bool.false_eq_true, ↓reduceIte]
        simp only [List.map_cons, hrec]
        congr 1
        congr 1
        simp only [List.map_append, List.map_reverse]
        congr 1
        · congr 1
          simpa [Nat.add_zero] using hφ_r 0 m (by simp [planNewCount])
        · apply List.ext_getElem
          · simp; omega
          · intro i hi1 hi2
            simp only [List.length_map, List.length_range'] at hi2
            rw [List.getElem_map, List.getElem_map, List.getElem_map,
                List.getElem_range', List.getElem_range']
            simp only [Nat.one_mul]
            rw [← hdiff i (by omega), hu_eq (a0 + i) (Nat.le_add_right _ _) (by omega)]
  have hres_steps' :
      (planResidFaces u' n 0 steps').map (fun r => Face.mk (r.vertices.map φ) r.isFinal) =
      planResidFaces u (n + M_pref) s suff ++ planResidFaces u n 0 pref := by
    rw [show steps' = suff' ++ (0, L - s) :: pref' from rfl, planResidFaces_append]
    rw [show planNewCount suff' = M_suff from shiftPlan_newCount _ _]
    have hres_eq1 : planResidFaces u' (n + M_suff) (L - 1 - s) ((0, L - s) :: pref') =
        planResidFaces u' (n + M_suff) (L - s) pref' := by
      have heq : (L - s == L - 1 - s + 1) = true := beq_iff_eq.mpr (by omega)
      rw [planResidFaces]; simp [heq]
    have hmap_suff_res : (planResidFaces u' n 0 suff').map (fun r => Face.mk (r.vertices.map φ) r.isFinal) =
        planResidFaces u (n + M_pref) s suff := by
      have h1 := hmap_res_range (fun k => k - s) u' u L suff n (n + M_pref) s
        (fun c0 m0 hle => by simpa [Nat.add_assoc] using hφ_suff c0 m0 (by omega))
        (fun k hk _ => by omega)
        (fun k hk hkL => by rw [hu'_sub k hk hkL, hφ_lt _ (minGraphProps9' hmgp hfg (nextVertices_mem hv₀ k))])
        hs_lt (fun p hp => (hsuff_bounds p hp).2) hinc_suff
      simpa [suff', Nat.sub_self] using h1
    have hmap_pref_res : (planResidFaces u' (n + M_suff) (L - s) pref').map (fun r => Face.mk (r.vertices.map φ) r.isFinal) =
        planResidFaces u n 0 pref := by
      have h1 := hmap_res_range (fun k => k + (L - s)) u' u s pref (n + M_suff) n 0
        (fun c0 m0 hle => by simpa [Nat.add_assoc] using hφ_pref c0 m0 (by omega))
        (fun k _ _ => by omega)
        (fun k _ hks => by rw [hu'_shift k hks, hφ_lt _ (minGraphProps9' hmgp hfg (nextVertices_mem hv₀ k))])
        hs_pos (fun p hp => by have := hpref_lt p hp; omega) hinc_pref
      simpa [pref'] using h1
    rcases hsuff'_gl with ⟨hgl, h0⟩ | ⟨seg, hgl, h2⟩
    · rw [hgl]; dsimp only; rw [h0] at hres_eq1; rw [hres_eq1, List.map_append, hmap_suff_res, hmap_pref_res]
    · rw [hgl]; dsimp only; rw [h2, hres_eq1, List.map_append, hmap_suff_res, hmap_pref_res]
  have hres_steps : planResidFaces u n 0 steps =
      planResidFaces u n 0 pref ++ planResidFaces u (n + M_pref) s suff := by
    rw [hsplit, planResidFaces_append]
    have hres_eq2 : planResidFaces u (n + M_pref) (s - 1) ((0, s) :: suff) =
        planResidFaces u (n + M_pref) s suff := by
      have hs_eq : s = s - 1 + 1 := (Nat.sub_add_cancel hs_pos).symm
      have heq : (s == s - 1 + 1) = true := beq_iff_eq.mpr hs_eq
      rw [planResidFaces]; simp [heq]
    rcases hpref_gl with ⟨hgl, h0⟩ | ⟨seg, hgl, h2⟩
    · rw [hgl]; dsimp only; rw [h0] at hres_eq2; rw [hres_eq2]
    · rw [hgl]; dsimp only; rw [h2, hres_eq2]
  -- Assemble `PartialIso H₁' H₁`!
  have hc1_eq : H₁.countVertices = n + (M_pref + M_suff) := by rw [hc1, hM_tot]
  have hc1'_eq : H₁'.countVertices = n + (M_pref + M_suff) := by rw [hc1', hnc', hM_tot]
  refine ⟨H₁', hH₁'_gen, φ, false, ⟨by rw [hc1_eq, hc1'_eq], ?_, ?_, ?_⟩⟩
  · intro w hw
    rw [hc1'_eq] at hw
    rw [hc1_eq]
    by_cases hwn : w < n
    · rw [hφ_lt w hwn]; omega
    · have hge : n ≤ w := Nat.le_of_not_lt hwn
      have hlt : w - n < M_pref + M_suff := by omega
      have hw_eq : w = n + (w - n) := by omega
      rw [hw_eq, permOfRangeList_in hlt]
      exact (hys_bnd _ (List.getElem_mem (hys_len.symm ▸ hlt))).2
  · intro f' hf'
    rcases hfwd1' f' hf' with ⟨hf'H, hnef⟩ | hres | ⟨hfin', hcong'⟩
    · refine ⟨f', hbwd1 f' hf'H hnef, rfl, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmap_id : f'.vertices.map φ = f'.vertices := by
        conv_rhs => rw [← List.map_id f'.vertices]
        exact List.map_congr_left fun w hw => hφ_lt w (minGraphProps9' hmgp hf'H hw)
      rw [hmap_id]; exact cong_refl _
    · have hm : Face.mk (f'.vertices.map φ) f'.isFinal ∈ planResidFaces u n 0 steps := by
        have hm1 : Face.mk (f'.vertices.map φ) f'.isFinal ∈
            planResidFaces u (n + M_pref) s suff ++ planResidFaces u n 0 pref := by
          rw [← hres_steps']; exact List.mem_map_of_mem hres
        rw [hres_steps]
        rcases List.mem_append.mp hm1 with h1 | h2
        · exact List.mem_append_right _ h1
        · exact List.mem_append_left _ h2
      exact ⟨_, hres1 _ hm, rfl, by simp [cong_refl]⟩
    · obtain ⟨F₁, hF₁, hF₁_fin, hF₁_cong⟩ := hfn1
      refine ⟨F₁, hF₁, hfin'.trans hF₁_fin.symm, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact cong_trans (cong_trans (cong_map φ hcong') hpf_cong) (cong_sym hF₁_cong)
  · intro g' hg'
    rcases hfwd1 g' hg' with ⟨hg'H, hnef⟩ | hres | ⟨hfin', hcong'⟩
    · refine ⟨g', hbwd1' g' hg'H hnef, rfl, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmap_id : g'.vertices.map φ = g'.vertices := by
        conv_rhs => rw [← List.map_id g'.vertices]
        exact List.map_congr_left fun w hw => hφ_lt w (minGraphProps9' hmgp hg'H hw)
      rw [hmap_id]; exact cong_refl _
    · have hm : g' ∈ (planResidFaces u' n 0 steps').map
          (fun r => Face.mk (r.vertices.map φ) r.isFinal) := by
        rw [hres_steps', List.mem_append]
        rw [hres_steps, List.mem_append] at hres
        exact hres.symm
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hm
      exact ⟨r', hres1' r' hr', rfl, by simp [cong_refl]⟩
    · obtain ⟨F₁', hF₁', hF₁'_fin, hF₁'_cong⟩ := hfn1'
      refine ⟨F₁', hF₁', hF₁'_fin.trans hfin'.symm, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact cong_trans (cong_trans (cong_map φ hF₁'_cong) hpf_cong) (cong_sym hcong')

/-! ### Section 3: Lemma 2 — Commuting Two Disjoint Non-Final Faces -/

/-- **Lemma 2 (Case 1)**: If `f₀, f₁ ∈ nonFinals H` with `f₀ ≠ f₁`, `H₁ ∈ generatePolygon n₀ v₀ f₀ H`,
and `H₂ ∈ generatePolygon n₁ v₁ f₁ H₁`, then we can peel `f₁` FIRST:
`∃ H₁' ∈ generatePolygon n₁ v₁ f₁ H, ∃ H₂' ∈ generatePolygon n₀ v₀ f₀ H₁', PartialIso H₂' H₂`. -/
theorem commute_disjoint_faces {p : Nat} {H H₁ H₂ : Graph} {f₀ f₁ : Face} {v₀ v₁ : Vertex}
    {n₀ n₁ : Nat}
    (pl : inv H) (hf₀ : f₀ ∈ nonFinals H) (hf₁ : f₁ ∈ nonFinals H) (hne : f₀ ≠ f₁)
    (hv₀ : v₀ ∈ f₀.vertices) (hv₁ : v₁ ∈ f₁.vertices)
    (hn₀ : 3 ≤ n₀) (hn₀_ub : n₀ < 4 + p) (hn₁ : 3 ≤ n₁) (hn₁_ub : n₁ < 4 + p)
    (hH₁ : H₁ ∈ generatePolygon n₀ v₀ f₀ H)
    (hH₂ : H₂ ∈ generatePolygon n₁ v₁ f₁ H₁) :
    ∃ H₁' ∈ generatePolygon n₁ v₁ f₁ H,
    ∃ H₂' ∈ generatePolygon n₀ v₀ f₀ H₁',
      PartialIso H₂' H₂ := by
  have hf₀H : f₀ ∈ H.faces := (List.mem_filter.mp hf₀).1
  have hf₁H : f₁ ∈ H.faces := (List.mem_filter.mp hf₁).1
  have hmgp := inv_mgp pl
  have hL₀ : 3 ≤ f₀.vertices.length := mgp_vertices3 hmgp hf₀H
  have hL₁ : 3 ≤ f₁.vertices.length := mgp_vertices3 hmgp hf₁H
  have hstep1 : H₁ ∈ next_plane0 p H := in_next_plane0I hH₁ hf₀ hv₀ hn₀ hn₀_ub
  have pl₁ : inv H₁ := inv_inv_next_plane0 H H₁ hstep1 pl
  -- Unpack `steps₀` and `steps₁`
  unfold generatePolygon at hH₁ hH₂
  simp only [List.mem_map, List.mem_filter] at hH₁ hH₂
  obtain ⟨_, ⟨is₀, ⟨his₀, hndup₀_b⟩, rfl⟩, rfl⟩ := hH₁
  obtain ⟨_, ⟨is₁, ⟨his₁, hndup₁_b⟩, rfl⟩, rfl⟩ := hH₂
  have hndup₀ : containsDuplicateEdge H f₀ v₀ is₀ = false := by simpa using hndup₀_b
  have hndup₁ : containsDuplicateEdge (subdivFace H f₀ (indexToVertexList f₀ v₀ is₀)) f₁ v₁ is₁ = false := by
    simpa using hndup₁_b
  obtain ⟨hsteps₀_eq, hval₀, hlen₀⟩ := plan_of_mem_enumerator hn₀ hL₀ his₀
  obtain ⟨hsteps₁_eq, hval₁, hlen₁⟩ := plan_of_mem_enumerator hn₁ hL₁ his₁
  set steps₀ := planOfEnum is₀
  set steps₁ := planOfEnum is₁
  rw [← hsteps₀_eq] at hndup₀ hndup₁ hstep1 pl₁ ⊢
  rw [← hsteps₁_eq] at hndup₁ ⊢
  set H₁ := subdivFace H f₀ (indexToVertexList f₀ v₀ (enumOfPlan steps₀))
  set H₂ := subdivFace H₁ f₁ (indexToVertexList f₁ v₁ (enumOfPlan steps₁))
  -- 1. `!containsDuplicateEdge H f₁ v₁ (enumOfPlan steps₁)` (since `H.edges ⊆ H₁.edges`)
  have hndup₁_H : containsDuplicateEdge H f₁ v₁ (enumOfPlan steps₁) = false := by
    cases hc : containsDuplicateEdge H f₁ v₁ (enumOfPlan steps₁) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨⟨a, b⟩, hab_ch, hdup⟩ := (containsDuplicateEdge_enumOfPlan_iff H f₁ v₁ hval₁).mp hc
      unfold duplicateEdge at hdup
      rw [decide_eq_true_eq] at hdup
      have hua_H : f₁.nextVertices a v₁ ∈ H.vertices :=
        minGraphProps9 hmgp hf₁H (nextVertices_mem hv₁ a)
      have hed_H : (f₁.nextVertices a v₁, f₁.nextVertices b v₁) ∈ H.edges :=
        (neighbors_edges hmgp hua_H).mp hdup.2.2
      have hed_H₁ : (f₁.nextVertices a v₁, f₁.nextVertices b v₁) ∈ H₁.edges :=
        next_plane0_set_edges_subset hmgp hstep1 hed_H
      have hua_H₁ : f₁.nextVertices a v₁ ∈ H₁.vertices :=
        next_plane0_vertices_subset hstep1 hmgp _ hua_H
      have hnb_H₁ : f₁.nextVertices b v₁ ∈ neighbors H₁ (f₁.nextVertices a v₁) :=
        (neighbors_edges (inv_mgp pl₁) hua_H₁).mpr hed_H₁
      have hdup₁ : duplicateEdge H₁ f₁ (f₁.nextVertices a v₁) (f₁.nextVertices b v₁) = true := by
        unfold duplicateEdge; rw [decide_eq_true_eq]
        exact ⟨hdup.1, hdup.2.1, hnb_H₁⟩
      have hc1 := (containsDuplicateEdge_enumOfPlan_iff H₁ f₁ v₁ hval₁).mpr ⟨(a, b), hab_ch, hdup₁⟩
      rw [hndup₁] at hc1; cases hc1
  set H₁' := subdivFace H f₁ (indexToVertexList f₁ v₁ (enumOfPlan steps₁))
  have hH₁'_gen : H₁' ∈ generatePolygon n₁ v₁ f₁ H := by
    unfold generatePolygon
    simp only [List.mem_map, List.mem_filter]
    exact ⟨indexToVertexList f₁ v₁ (enumOfPlan steps₁),
      ⟨enumOfPlan steps₁, ⟨mem_enumerator_of_plan hn₁ hL₁ hval₁ hlen₁, by simp [hndup₁_H]⟩, rfl⟩, rfl⟩
  have hstep1' : H₁' ∈ next_plane0 p H := in_next_plane0I hH₁'_gen hf₁ hv₁ hn₁ hn₁_ub
  have pl₁' : inv H₁' := inv_inv_next_plane0 H H₁' hstep1' pl
  -- 2. `!containsDuplicateEdge H₁' f₀ v₀ (enumOfPlan steps₀)`!
  have hndup₀_H₁' : containsDuplicateEdge H₁' f₀ v₀ (enumOfPlan steps₀) = false := by
    cases hc : containsDuplicateEdge H₁' f₀ v₀ (enumOfPlan steps₀) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨⟨a, b⟩, hab_ch, hdup⟩ := (containsDuplicateEdge_enumOfPlan_iff H₁' f₀ v₀ hval₀).mp hc
      unfold duplicateEdge at hdup
      rw [decide_eq_true_eq] at hdup
      set x := f₀.nextVertices a v₀
      set y := f₀.nextVertices b v₀
      have hx_H : x ∈ H.vertices := minGraphProps9 hmgp hf₀H (nextVertices_mem hv₀ a)
      have hy_H : y ∈ H.vertices := minGraphProps9 hmgp hf₀H (nextVertices_mem hv₀ b)
      have hx_H₁' : x ∈ H₁'.vertices := next_plane0_vertices_subset hstep1' hmgp _ hx_H
      have hxy_H₁' : (x, y) ∈ H₁'.edges := (neighbors_edges (inv_mgp pl₁') hx_H₁').mp hdup.2.2
      by_cases hxy_H : (x, y) ∈ H.edges
      · -- Already an edge of `H`, contradicting `hndup₀`!
        have hnb_H : y ∈ neighbors H x := (neighbors_edges hmgp hx_H).mpr hxy_H
        have hdup₀ : duplicateEdge H f₀ x y = true := by
          unfold duplicateEdge; rw [decide_eq_true_eq]; exact ⟨hdup.1, hdup.2.1, hnb_H⟩
        have hc0 := (containsDuplicateEdge_enumOfPlan_iff H f₀ v₀ hval₀).mpr ⟨(a, b), hab_ch, hdup₀⟩
        rw [hndup₀] at hc0; cases hc0
      · -- New edge created by `H →(f₁) H₁'` between two old vertices `x, y`!
        obtain ⟨⟨a₁, b₁⟩, hab₁_ch, hpair⟩ := subdivFace_new_old_edge pl hf₁ hv₁ hval₁ (by omega)
          (List.mem_range.mp hx_H) (List.mem_range.mp hy_H) hxy_H₁' hxy_H
        -- Wait: `(x, y)` IS a chord of `steps₀`, so `(x, y) ∈ H₁.edges` (and `(y, x) ∈ H₁.edges`)!
        -- Prove `(u₀ a, u₀ b) ∈ H₁.edges` since `(a, b) ∈ planChords 0 steps₀`!
        have hxy_H₁ : (x, y) ∈ H₁.edges := by
          obtain ⟨_, _, _, _, ⟨F₀, hF₀_mem, _, hF₀_cong⟩⟩ :=
            subdivFace_plan_spec pl hf₀ hv₀ hval₀ (by omega)
          have hch_edge : ∀ (s : List (Nat × Nat)) (c0 a0 : Nat),
              (a, b) ∈ planChords a0 s →
              ∃ us vs, planFinalVerts (fun k => f₀.nextVertices k v₀) c0 a0 s = us ++ [x, y] ++ vs := by
            intro s; induction s with
            | nil => intro _ _ h; simp [planChords] at h
            | cons seg rest ih =>
              obtain ⟨m, b'⟩ := seg
              intro c0 a0 hch
              rw [planChords, List.mem_append] at hch
              rcases hch with h1 | h2
              · cases m with
                | zero =>
                  rcases List.mem_singleton.mp h1 with heq
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                  rw [planFinalVerts, List.range'_zero, Nat.add_zero]
                  cases rest with
                  | nil => exact ⟨[], [], by simp [planFinalVerts, x, y]⟩
                  | cons s' rest' =>
                    exact ⟨[], List.range' c0 s'.1 ++ planFinalVerts (fun k => f₀.nextVertices k v₀) (c0 + s'.1) s'.2 rest',
                      by simp [planFinalVerts, x, y]⟩
                | succ _ => simp at h1
              · obtain ⟨us, vs, hsp⟩ := ih (c0 + m) b' h2
                rw [planFinalVerts, hsp]
                exact ⟨f₀.nextVertices a0 v₀ :: List.range' c0 m ++ us, vs, by simp [List.append_assoc]⟩
          obtain ⟨us, vs, hsp⟩ := hch_edge steps₀ H.countVertices 0 hab_ch
          have hd_F₀ : F₀.vertices.Nodup := minGraphProps3 (inv_mgp pl₁) hF₀_mem
          have hd_pf : (planFinalVerts (fun k => f₀.nextVertices k v₀) H.countVertices 0 steps₀).Nodup :=
            (cong_distinct hF₀_cong).mp hd_F₀
          have hxy_pf : (x, y) ∈ (Face.mk (planFinalVerts (fun k => f₀.nextVertices k v₀) H.countVertices 0 steps₀) false).edges := by
            refine ⟨by rw [hsp]; simp, ?_⟩
            show nextElem _ _ x = y
            rw [hsp] at hd_pf ⊢
            have hnx2 : x ∉ us := by
              intro hm
              have h1 : (us ++ [x, y] ++ vs) = us ++ (x :: y :: vs) := by simp
              rw [h1] at hd_pf
              exact (List.nodup_append.mp hd_pf).2.2 x hm x List.mem_cons_self rfl
            rw [List.append_assoc, nextElem_append hnx2]
            simp [nextElem]
          have hxy_F₀ : (x, y) ∈ F₀.edges := by
            refine ⟨(cong_mem hF₀_cong).mpr hxy_pf.1, ?_⟩
            have hF₀_cong' : cong F₀.vertices (Face.mk (planFinalVerts (fun k => f₀.nextVertices k v₀) H.countVertices 0 steps₀) false).vertices := hF₀_cong
            rw [← nextVertex_of_cong hd_F₀ hF₀_cong' ((cong_mem hF₀_cong).mpr hxy_pf.1)]
            exact hxy_pf.2
          exact ⟨F₀, hF₀_mem, hxy_F₀⟩
        -- Thus `(u₁ a₁, u₁ b₁) ∈ H₁.edges` (by `edges_sym` if reversed)!
        have hab₁_H₁ : (f₁.nextVertices a₁ v₁, f₁.nextVertices b₁ v₁) ∈ H₁.edges := by
          rcases hpair with ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩
          · dsimp only at hx_eq hy_eq; rw [← hx_eq, ← hy_eq]; exact hxy_H₁
          · dsimp only at hx_eq hy_eq; rw [← hx_eq, ← hy_eq]; exact minGraphProps10 (inv_mgp pl₁) hxy_H₁
        -- And `2 ≤ directedLength f₁ (u₁ a₁) (u₁ b₁)` and `2 ≤ directedLength f₁ (u₁ b₁) (u₁ a₁)`
        -- (otherwise `(x, y)` or `(y, x)` would ALREADY be in `f₁.edges ⊆ H.edges`, contradicting `hxy_H`!)
        obtain ⟨_, ha₁b₁, hb₁L⟩ := planChords_bounds steps₁ 0 hval₁ (a₁, b₁) hab₁_ch
        dsimp only at ha₁b₁ hb₁L
        have hd₁ : f₁.vertices.Nodup := minGraphProps3 hmgp hf₁H
        obtain ⟨hdl1, hdl2⟩ := directedLength_nextVertices hd₁ hv₁ ha₁b₁ hb₁L
        have hge2_1 : 2 ≤ directedLength f₁ (f₁.nextVertices a₁ v₁) (f₁.nextVertices b₁ v₁) := by
          by_contra hlt
          have hb_eq : b₁ = a₁ + 1 := by omega
          have hed : (f₁.nextVertices a₁ v₁, f₁.nextVertices b₁ v₁) ∈ f₁.edges := by
            rw [hb_eq]; exact ⟨nextVertices_mem hv₁ a₁, rfl⟩
          have hed_H : (f₁.nextVertices a₁ v₁, f₁.nextVertices b₁ v₁) ∈ H.edges := ⟨f₁, hf₁H, hed⟩
          rcases hpair with ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩
          · dsimp only at hx_eq hy_eq; rw [← hx_eq, ← hy_eq] at hed_H; exact hxy_H hed_H
          · dsimp only at hx_eq hy_eq; rw [← hx_eq, ← hy_eq] at hed_H; exact hxy_H (minGraphProps10 hmgp hed_H)
        have hge2_2 : 2 ≤ directedLength f₁ (f₁.nextVertices b₁ v₁) (f₁.nextVertices a₁ v₁) := by
          by_contra hlt
          have ha0 : a₁ = 0 ∧ b₁ = f₁.vertices.length - 1 := by omega
          have hed : (f₁.nextVertices b₁ v₁, f₁.nextVertices a₁ v₁) ∈ f₁.edges := by
            rw [ha0.1, ha0.2, nextVertices_last_eq_prev hd₁ hv₁ (by omega)]
            have hpm : f₁.prevVertex v₁ ∈ f₁.vertices := by
              rw [← nextVertices_last_eq_prev hd₁ hv₁ (by omega)]; exact nextVertices_mem hv₁ _
            exact ⟨hpm, nextElem_prevElem hd₁ hv₁⟩
          have hed_H : (f₁.nextVertices b₁ v₁, f₁.nextVertices a₁ v₁) ∈ H.edges := ⟨f₁, hf₁H, hed⟩
          rcases hpair with ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩
          · dsimp only at hx_eq hy_eq; rw [← hx_eq, ← hy_eq] at hed_H; exact hxy_H (minGraphProps10 hmgp hed_H)
          · dsimp only at hx_eq hy_eq; rw [← hx_eq, ← hy_eq] at hed_H; exact hxy_H hed_H
        have hua₁_H₁ : f₁.nextVertices a₁ v₁ ∈ H₁.vertices :=
          next_plane0_vertices_subset hstep1 hmgp _ (minGraphProps9 hmgp hf₁H (nextVertices_mem hv₁ a₁))
        have hnb_H₁ : f₁.nextVertices b₁ v₁ ∈ neighbors H₁ (f₁.nextVertices a₁ v₁) :=
          (neighbors_edges (inv_mgp pl₁) hua₁_H₁).mpr hab₁_H₁
        have hdup₁ : duplicateEdge H₁ f₁ (f₁.nextVertices a₁ v₁) (f₁.nextVertices b₁ v₁) = true := by
          unfold duplicateEdge; rw [decide_eq_true_eq]; exact ⟨hge2_1, hge2_2, hnb_H₁⟩
        have hc1 := (containsDuplicateEdge_enumOfPlan_iff H₁ f₁ v₁ hval₁).mpr ⟨(a₁, b₁), hab₁_ch, hdup₁⟩
        rw [hndup₁] at hc1; cases hc1
  -- 3. Build `H₂'` and prove `PartialIso H₂' H₂` via `permOfRangeList` swapping the two new-vertex blocks!
  set H₂' := subdivFace H₁' f₀ (indexToVertexList f₀ v₀ (enumOfPlan steps₀))
  have hH₂'_gen : H₂' ∈ generatePolygon n₀ v₀ f₀ H₁' := by
    unfold generatePolygon
    simp only [List.mem_map, List.mem_filter]
    exact ⟨indexToVertexList f₀ v₀ (enumOfPlan steps₀),
      ⟨enumOfPlan steps₀, ⟨mem_enumerator_of_plan hn₀ hL₀ hval₀ hlen₀, by simp [hndup₀_H₁']⟩, rfl⟩, rfl⟩
  -- Apply `subdivFace_plan_spec` to all 4 steps!
  obtain ⟨hc_H₁, hfwd_H₁, hbwd_H₁, hres_H₁, hfn_H₁⟩ := subdivFace_plan_spec pl hf₀ hv₀ hval₀ (by omega)
  have hf₁_H₁ : f₁ ∈ nonFinals H₁ :=
    List.mem_filter.mpr ⟨hbwd_H₁ f₁ hf₁H hne.symm, (List.mem_filter.mp hf₁).2⟩
  obtain ⟨hc_H₂, hfwd_H₂, hbwd_H₂, hres_H₂, hfn_H₂⟩ := subdivFace_plan_spec pl₁ hf₁_H₁ hv₁ hval₁ (by omega)
  obtain ⟨hc_H₁', hfwd_H₁', hbwd_H₁', hres_H₁', hfn_H₁'⟩ := subdivFace_plan_spec pl hf₁ hv₁ hval₁ (by omega)
  have hf₀_H₁' : f₀ ∈ nonFinals H₁' :=
    List.mem_filter.mpr ⟨hbwd_H₁' f₀ hf₀H hne, (List.mem_filter.mp hf₀).2⟩
  obtain ⟨hc_H₂', hfwd_H₂', hbwd_H₂', hres_H₂', hfn_H₂'⟩ := subdivFace_plan_spec pl₁' hf₀_H₁' hv₀ hval₀ (by omega)
  change H₁.countVertices = H.countVertices + planNewCount steps₀ at hc_H₁
  change H₂.countVertices = H₁.countVertices + planNewCount steps₁ at hc_H₂
  change H₁'.countVertices = H.countVertices + planNewCount steps₁ at hc_H₁'
  change H₂'.countVertices = H₁'.countVertices + planNewCount steps₀ at hc_H₂'
  set n := H.countVertices
  set M₀ := planNewCount steps₀
  set M₁ := planNewCount steps₁
  -- Permutation `φ`: fixes `< n`, maps `[n ..< n + M₁]` → `[n + M₀ ..< n + M₀ + M₁]` and `[n + M₁ ..< n + M₁ + M₀]` → `[n ..< n + M₀]`!
  set ys : List Nat := List.range' (n + M₀) M₁ ++ List.range' n M₀
  have hys_len : ys.length = M₁ + M₀ := by simp [ys]
  have hys_bnd : ∀ y ∈ ys, n ≤ y ∧ y < n + (M₁ + M₀) := by
    intro y hy
    rcases List.mem_append.mp hy with h1 | h2
    · obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp h1; exact ⟨by omega, by omega⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp h2; exact ⟨by omega, by omega⟩
  have hys_nd : ys.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_range', List.nodup_range', ?_⟩
    intro a ha b hb heq
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hb
    omega
  let φ : Equiv.Perm Vertex := permOfRangeList n (M₁ + M₀) ys hys_nd hys_len hys_bnd
  have hφ_lt : ∀ w < n, φ w = w := fun w hw => permOfRangeList_lt hw
  -- Helper: `φ` shifts `range' (n + c0) m0` (for `steps₁`) to `range' (n + M₀ + c0) m0`,
  -- and `range' (n + M₁ + c0) m0` (for `steps₀`) to `range' (n + c0) m0`!
  have hφ_s1 : ∀ c0 m0, c0 + m0 ≤ M₁ → (List.range' (n + c0) m0).map φ = List.range' (n + M₀ + c0) m0 := by
    intro c0 m0 hle
    rw [map_permOfRangeList_slice (by omega)]
    simp only [ys]
    rw [List.drop_append_of_le_length (by simp; omega), List.take_append_of_le_length (by simp; omega)]
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2; rw [List.getElem_take, List.getElem_drop, List.getElem_range', List.getElem_range']; omega
  have hφ_s0 : ∀ c0 m0, c0 + m0 ≤ M₀ → (List.range' (n + M₁ + c0) m0).map φ = List.range' (n + c0) m0 := by
    intro c0 m0 hle
    rw [Nat.add_assoc, map_permOfRangeList_slice (by omega)]
    simp only [ys]
    have hd1 : (List.range' (n + M₀) M₁ ++ List.range' n M₀).drop (M₁ + c0) =
        (List.range' n M₀).drop c0 := by
      rw [List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append]
      simp
    rw [hd1]
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2; rw [List.getElem_take, List.getElem_drop, List.getElem_range', List.getElem_range']; omega
  have hmap_pf_id : ∀ (u : Nat → Vertex) (l : List (Nat × Nat)) (off_src off_dst a0 : Nat)
      (hu_lt : ∀ k, u k < n)
      (hφ_r : ∀ c0 m0, c0 + m0 ≤ planNewCount l →
        (List.range' (off_src + c0) m0).map φ = List.range' (off_dst + c0) m0),
      (planFinalVerts u off_src a0 l).map φ = planFinalVerts u off_dst a0 l := by
    intro u l; induction l with
    | nil => intro _ _ a0 hu _; simp [planFinalVerts, hφ_lt _ (hu a0)]
    | cons seg rest ih =>
      obtain ⟨m, b⟩ := seg
      intro off_src off_dst a0 hu hφ_r
      simp only [planFinalVerts, List.cons_append, List.map_cons, List.map_append, hφ_lt _ (hu a0)]
      have hws : (List.range' off_src m).map φ = List.range' off_dst m := by
        simpa [Nat.add_zero] using hφ_r 0 m (by simp [planNewCount])
      have hrec := ih (off_src + m) (off_dst + m) b hu (fun c0 m0 hle => by
        have := hφ_r (m + c0) m0 (by simp [planNewCount]; omega)
        simpa [Nat.add_assoc] using this)
      rw [hws, hrec]
  have hmap_res_id : ∀ (u : Nat → Vertex) (l : List (Nat × Nat)) (off_src off_dst a0 : Nat)
      (hu_lt : ∀ k, u k < n)
      (hφ_r : ∀ c0 m0, c0 + m0 ≤ planNewCount l →
        (List.range' (off_src + c0) m0).map φ = List.range' (off_dst + c0) m0),
      (planResidFaces u off_src a0 l).map (fun r => Face.mk (r.vertices.map φ) r.isFinal) =
        planResidFaces u off_dst a0 l := by
    intro u l; induction l with
    | nil => intro _ _ _ _ _; simp [planResidFaces]
    | cons seg rest ih =>
      obtain ⟨m, b⟩ := seg
      intro off_src off_dst a0 hu hφ_r
      have hrec := ih (off_src + m) (off_dst + m) b hu (fun c0 m0 hle => by
        have := hφ_r (m + c0) m0 (by simp [planNewCount]; omega)
        simpa [Nat.add_assoc] using this)
      rw [planResidFaces, planResidFaces]
      split
      · exact hrec
      · simp only [List.map_cons, hrec]
        congr 1
        simp only [List.map_append, List.map_reverse]
        have hws : (List.range' off_src m).map φ = List.range' off_dst m := by
          simpa [Nat.add_zero] using hφ_r 0 m (by simp [planNewCount])
        have harc : ((List.range' a0 (b - a0 + 1)).map u).map φ = (List.range' a0 (b - a0 + 1)).map u := by
          conv_rhs => rw [← List.map_id ((List.range' a0 (b - a0 + 1)).map u)]
          refine List.map_congr_left ?_
          intro w hw; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw
          exact hφ_lt _ (hu k)
        rw [hws, harc]
  have hu₀_lt : ∀ k, f₀.nextVertices k v₀ < n := fun k => minGraphProps9' hmgp hf₀H (nextVertices_mem hv₀ k)
  have hu₁_lt : ∀ k, f₁.nextVertices k v₁ < n := fun k => minGraphProps9' hmgp hf₁H (nextVertices_mem hv₁ k)
  have hpf₀_map : (planFinalVerts (fun k => f₀.nextVertices k v₀) H₁'.countVertices 0 steps₀).map φ =
      planFinalVerts (fun k => f₀.nextVertices k v₀) n 0 steps₀ := by
    rw [hc_H₁']
    exact hmap_pf_id _ steps₀ (n + M₁) n 0 hu₀_lt (fun c0 m0 hle => by simpa [Nat.add_assoc] using hφ_s0 c0 m0 hle)
  have hpf₁_map : (planFinalVerts (fun k => f₁.nextVertices k v₁) n 0 steps₁).map φ =
      planFinalVerts (fun k => f₁.nextVertices k v₁) H₁.countVertices 0 steps₁ := by
    rw [hc_H₁]
    exact hmap_pf_id _ steps₁ n (n + M₀) 0 hu₁_lt (fun c0 m0 hle => by simpa [Nat.add_assoc] using hφ_s1 c0 m0 hle)
  have hres₀_map : (planResidFaces (fun k => f₀.nextVertices k v₀) H₁'.countVertices 0 steps₀).map
        (fun r => Face.mk (r.vertices.map φ) r.isFinal) =
      planResidFaces (fun k => f₀.nextVertices k v₀) n 0 steps₀ := by
    rw [hc_H₁']
    exact hmap_res_id _ steps₀ (n + M₁) n 0 hu₀_lt (fun c0 m0 hle => by simpa [Nat.add_assoc] using hφ_s0 c0 m0 hle)
  have hres₁_map : (planResidFaces (fun k => f₁.nextVertices k v₁) n 0 steps₁).map
        (fun r => Face.mk (r.vertices.map φ) r.isFinal) =
      planResidFaces (fun k => f₁.nextVertices k v₁) H₁.countVertices 0 steps₁ := by
    rw [hc_H₁]
    exact hmap_res_id _ steps₁ n (n + M₀) 0 hu₁_lt (fun c0 m0 hle => by simpa [Nat.add_assoc] using hφ_s1 c0 m0 hle)
  -- Helper: no residual face of `f₀` equals `f₁`, and no residual face of `f₁` equals `f₀`,
  -- and no final face equals a non-final face!
  have hf₁_nf_b : f₁.isFinal = false := by simpa [Face.final] using (List.mem_filter.mp hf₁).2
  have hf₀_nf_b : f₀.isFinal = false := by simpa [Face.final] using (List.mem_filter.mp hf₀).2
  have hres₀_ne_f₁ : ∀ r ∈ planResidFaces (fun k => f₀.nextVertices k v₀) n 0 steps₀, r ≠ f₁ := by
    intro r hr heq
    -- `r` contains an edge `(u₀ a, u₀ (a + 1))` of `f₀` (if `b > a + 1`) OR a new vertex `≥ n` (if `m > 0`)!
    -- Neither is possible for `f₁ ∈ H.faces` (`f₁ ≠ f₀`)!
    have aux : ∀ (s : List (Nat × Nat)) (c0 a0 : Nat), n ≤ c0 →
        ValidPlan f₀.vertices.length a0 s →
        r ∈ planResidFaces (fun k => f₀.nextVertices k v₀) c0 a0 s → False := by
      intro s; induction s with
      | nil => intro _ _ _ _ h; simp [planResidFaces] at h
      | cons seg rest ih =>
        obtain ⟨m, b⟩ := seg
        intro c0 a0 hc0 hvs hr'
        have hab : a0 < b := by cases rest <;> exact hvs.1
        rw [planResidFaces] at hr'
        split at hr'
        · have hvs' : ValidPlan f₀.vertices.length b rest := by
            cases rest with | nil => simp [planResidFaces] at hr' | cons _ _ => exact hvs.2.2
          exact ih (c0 + m) b (by omega) hvs' hr'
        · rename_i hnot_skip
          rcases List.mem_cons.mp hr' with rfl | hr''
          · cases hm : m with
            | zero =>
              subst hm
              -- `b > a0 + 1`, so `f₁` contains directed edge `(u₀ a0, u₀ (a0 + 1)) ∈ f₀.edges`, contradicting `edges_disj`!
              have hab2 : a0 + 1 < b := by
                by_contra hle; apply hnot_skip; simp [show b = a0 + 1 by omega]
              have hr_edge : (f₀.nextVertices a0 v₀, f₀.nextVertices (a0 + 1) v₀) ∈
                  (Face.mk ((List.range' c0 0).reverse ++
                    (List.range' a0 (b - a0 + 1)).map (fun k => f₀.nextVertices k v₀)) false).edges := by
                have h1 : List.range' a0 (b - a0 + 1) = a0 :: (a0 + 1) :: List.range' (a0 + 2) (b - a0 - 1) := by
                  have hlen : b - a0 + 1 = (b - a0 - 1) + 1 + 1 := by omega
                  rw [hlen, List.range'_succ, List.range'_succ]
                simp only [List.range'_zero, List.reverse_nil, List.nil_append, h1, List.map_cons]
                exact ⟨List.mem_cons_self, by simp [Face.nextVertex, nextElem]⟩
              rw [heq] at hr_edge
              have hf₀_edge : (f₀.nextVertices a0 v₀, f₀.nextVertices (a0 + 1) v₀) ∈ f₀.edges :=
                ⟨nextVertices_mem hv₀ a0, rfl⟩
              exact hmgp.2.2.2.2.2.2.2.1 f₀ hf₀H f₁ hf₁H hne _ hf₀_edge hr_edge
            | succ k =>
              subst hm
              -- `c0 ∈ r.vertices = f₁.vertices`, contradicting `minGraphProps9'` (`< n`)!
              have hc0_in : c0 ∈ (Face.mk ((List.range' c0 (k + 1)).reverse ++
                  (List.range' a0 (b - a0 + 1)).map (fun k => f₀.nextVertices k v₀)) false).vertices := by
                refine List.mem_append_left _ (List.mem_reverse.mpr ?_)
                exact List.mem_range'.mpr ⟨0, by omega, by omega⟩
              rw [heq] at hc0_in
              exact absurd (minGraphProps9' hmgp hf₁H hc0_in) (Nat.not_lt.mpr hc0)
          · have hvs' : ValidPlan f₀.vertices.length b rest := by
              cases rest with | nil => simp [planResidFaces] at hr'' | cons _ _ => exact hvs.2.2
            exact ih (c0 + m) b (by omega) hvs' hr''
    exact aux steps₀ n 0 (le_refl _) hval₀ hr
  have hres₁_ne_f₀ : ∀ r ∈ planResidFaces (fun k => f₁.nextVertices k v₁) n 0 steps₁, r ≠ f₀ := by
    intro r hr heq
    have aux : ∀ (s : List (Nat × Nat)) (c0 a0 : Nat), n ≤ c0 →
        ValidPlan f₁.vertices.length a0 s →
        r ∈ planResidFaces (fun k => f₁.nextVertices k v₁) c0 a0 s → False := by
      intro s; induction s with
      | nil => intro _ _ _ _ h; simp [planResidFaces] at h
      | cons seg rest ih =>
        obtain ⟨m, b⟩ := seg
        intro c0 a0 hc0 hvs hr'
        have hab : a0 < b := by cases rest <;> exact hvs.1
        rw [planResidFaces] at hr'
        split at hr'
        · have hvs' : ValidPlan f₁.vertices.length b rest := by
            cases rest with | nil => simp [planResidFaces] at hr' | cons _ _ => exact hvs.2.2
          exact ih (c0 + m) b (by omega) hvs' hr'
        · rename_i hnot_skip
          rcases List.mem_cons.mp hr' with rfl | hr''
          · cases hm : m with
            | zero =>
              subst hm
              have hab2 : a0 + 1 < b := by
                by_contra hle; apply hnot_skip; simp [show b = a0 + 1 by omega]
              have hr_edge : (f₁.nextVertices a0 v₁, f₁.nextVertices (a0 + 1) v₁) ∈
                  (Face.mk ((List.range' c0 0).reverse ++
                    (List.range' a0 (b - a0 + 1)).map (fun k => f₁.nextVertices k v₁)) false).edges := by
                have h1 : List.range' a0 (b - a0 + 1) = a0 :: (a0 + 1) :: List.range' (a0 + 2) (b - a0 - 1) := by
                  have hlen : b - a0 + 1 = (b - a0 - 1) + 1 + 1 := by omega
                  rw [hlen, List.range'_succ, List.range'_succ]
                simp only [List.range'_zero, List.reverse_nil, List.nil_append, h1, List.map_cons]
                exact ⟨List.mem_cons_self, by simp [Face.nextVertex, nextElem]⟩
              rw [heq] at hr_edge
              have hf₁_edge : (f₁.nextVertices a0 v₁, f₁.nextVertices (a0 + 1) v₁) ∈ f₁.edges :=
                ⟨nextVertices_mem hv₁ a0, rfl⟩
              exact hmgp.2.2.2.2.2.2.2.1 f₁ hf₁H f₀ hf₀H hne.symm _ hf₁_edge hr_edge
            | succ k =>
              subst hm
              have hc0_in : c0 ∈ (Face.mk ((List.range' c0 (k + 1)).reverse ++
                  (List.range' a0 (b - a0 + 1)).map (fun k => f₁.nextVertices k v₁)) false).vertices := by
                refine List.mem_append_left _ (List.mem_reverse.mpr ?_)
                exact List.mem_range'.mpr ⟨0, by omega, by omega⟩
              rw [heq] at hc0_in
              exact absurd (minGraphProps9' hmgp hf₀H hc0_in) (Nat.not_lt.mpr hc0)
          · have hvs' : ValidPlan f₁.vertices.length b rest := by
              cases rest with | nil => simp [planResidFaces] at hr'' | cons _ _ => exact hvs.2.2
            exact ih (c0 + m) b (by omega) hvs' hr''
    exact aux steps₁ n 0 (le_refl _) hval₁ hr
  -- Assemble `PartialIso H₂' H₂`!
  have hc_H₂_eq : H₂.countVertices = n + (M₁ + M₀) := by rw [hc_H₂, hc_H₁]; omega
  have hc_H₂'_eq : H₂'.countVertices = n + (M₁ + M₀) := by rw [hc_H₂', hc_H₁']; omega
  refine ⟨H₁', hH₁'_gen, H₂', hH₂'_gen, φ, false, ⟨by rw [hc_H₂_eq, hc_H₂'_eq], ?_, ?_, ?_⟩⟩
  · intro w hw
    rw [hc_H₂'_eq] at hw
    rw [hc_H₂_eq]
    by_cases hwn : w < n
    · rw [hφ_lt w hwn]; omega
    · have hge : n ≤ w := Nat.le_of_not_lt hwn
      have hlt : w - n < M₁ + M₀ := by omega
      have hw_eq : w = n + (w - n) := by omega
      rw [hw_eq, permOfRangeList_in hlt]
      exact (hys_bnd _ (List.getElem_mem (hys_len.symm ▸ hlt))).2
  · intro g' hg'
    rcases hfwd_H₂' g' hg' with ⟨hg'1', hnef₀⟩ | hres₀ | ⟨hfin', hcong'⟩
    · rcases hfwd_H₁' g' hg'1' with ⟨hg'H, hnef₁⟩ | hres₁ | ⟨hfin₁, hcong₁⟩
      · refine ⟨g', hbwd_H₂ g' (hbwd_H₁ g' hg'H hnef₀) hnef₁, rfl, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hmap_id : g'.vertices.map φ = g'.vertices := by
          conv_rhs => rw [← List.map_id g'.vertices]
          exact List.map_congr_left fun w hw => hφ_lt w (minGraphProps9' hmgp hg'H hw)
        rw [hmap_id]; exact cong_refl _
      · have hm : Face.mk (g'.vertices.map φ) g'.isFinal ∈
            planResidFaces (fun k => f₁.nextVertices k v₁) H₁.countVertices 0 steps₁ := by
          rw [← hres₁_map]; exact List.mem_map_of_mem hres₁
        exact ⟨_, hres_H₂ _ hm, rfl, by simp [cong_refl]⟩
      · obtain ⟨F₁, hF₁, hF₁_fin, hF₁_cong⟩ := hfn_H₂
        refine ⟨F₁, hF₁, hfin₁.trans hF₁_fin.symm, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact cong_trans (hpf₁_map ▸ cong_map φ hcong₁) (cong_sym hF₁_cong)
    · have hm : Face.mk (g'.vertices.map φ) g'.isFinal ∈
          planResidFaces (fun k => f₀.nextVertices k v₀) n 0 steps₀ := by
        rw [← hres₀_map]; exact List.mem_map_of_mem hres₀
      exact ⟨_, hbwd_H₂ _ (hres_H₁ _ hm) (hres₀_ne_f₁ _ hm), rfl, by simp [cong_refl]⟩
    · obtain ⟨F₀, hF₀, hF₀_fin, hF₀_cong⟩ := hfn_H₁
      have hF₀_ne : F₀ ≠ f₁ := fun e => by rw [e, hf₁_nf_b] at hF₀_fin; cases hF₀_fin
      refine ⟨F₀, hbwd_H₂ F₀ hF₀ hF₀_ne, hfin'.trans hF₀_fin.symm, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact cong_trans (hpf₀_map ▸ cong_map φ hcong') (cong_sym hF₀_cong)
  · intro g₂ hg₂
    rcases hfwd_H₂ g₂ hg₂ with ⟨hg₂1, hnef₁⟩ | hres₁ | ⟨hfin₁, hcong₁⟩
    · rcases hfwd_H₁ g₂ hg₂1 with ⟨hg₂H, hnef₀⟩ | hres₀ | ⟨hfin₀, hcong₀⟩
      · refine ⟨g₂, hbwd_H₂' g₂ (hbwd_H₁' g₂ hg₂H hnef₁) hnef₀, rfl, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hmap_id : g₂.vertices.map φ = g₂.vertices := by
          conv_rhs => rw [← List.map_id g₂.vertices]
          exact List.map_congr_left fun w hw => hφ_lt w (minGraphProps9' hmgp hg₂H hw)
        rw [hmap_id]; exact cong_refl _
      · rw [← hres₀_map] at hres₀
        obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hres₀
        exact ⟨r₀, hres_H₂' r₀ hr₀, rfl, by simp [cong_refl]⟩
      · obtain ⟨F₀', hF₀', hF₀'_fin, hF₀'_cong⟩ := hfn_H₂'
        refine ⟨F₀', hF₀', hF₀'_fin.trans hfin₀.symm, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact cong_trans (hpf₀_map ▸ cong_map φ hF₀'_cong) (cong_sym hcong₀)
    · rw [← hres₁_map] at hres₁
      obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp hres₁
      exact ⟨r₁, hbwd_H₂' r₁ (hres_H₁' r₁ hr₁) (hres₁_ne_f₀ r₁ hr₁), rfl, by simp [cong_refl]⟩
    · obtain ⟨F₁', hF₁', hF₁'_fin, hF₁'_cong⟩ := hfn_H₁'
      have hF₁'_ne : F₁' ≠ f₀ := fun e => by rw [e, hf₀_nf_b] at hF₁'_fin; cases hF₁'_fin
      refine ⟨F₁', hbwd_H₂' F₁' hF₁' hF₁'_ne, hF₁'_fin.trans hfin₁.symm, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact cong_trans (hpf₁_map ▸ cong_map φ hF₁'_cong) (cong_sym hcong₁)

end Kepler.Graphs.IsoDag


