/-
Part 2A of the Iso-DAG soundness foundation:
- Segment-plan representation `planOfEnum` / `enumOfPlan` / `ValidPlan` / `planChords`
  bijecting with `enumerator n L` and giving an exact chord characterization of
  `containsDuplicateEdge`
- Exact face/vertex specification of `subdivFace`: `subdivFace_plan_spec`
- Property (P1): Single-step and `RTranCl` simulation of `next_plane0 p` under
  unrestricted `PartialIso` (for BOTH `mirror = false` and `mirror = true`!).

Zero `sorry`, pure standard-three.
-/
import Kepler.Graphs.IsoDagPartialIso

namespace Kepler.Graphs.IsoDag
open Kepler.Graphs
open Kepler.Graphs.KernCert
open Classical

/-! ### Permutation Helpers (`restrictPerm`, `revBlockPerm`, `blockPerm`) -/

/-- Restrict a permutation `φ` fixing `{v | v < n}` setwise so it is `id` on `{v | n ≤ v}`. -/
noncomputable def restrictPerm (n : Nat) (φ : Equiv.Perm Vertex)
    (hmaps : ∀ v < n, φ v < n) : Equiv.Perm Vertex := by
  let f : Vertex → Vertex := fun v => if v < n then φ v else v
  have hsurj_n : ∀ w < n, ∃ v < n, φ v = w :=
    surj_range_of_inj hmaps (fun _ _ _ _ h => φ.injective h)
  have hinj : Function.Injective f := by
    intro a b hab
    by_cases ha : a < n <;> by_cases hb : b < n
    · simp only [f, if_pos ha, if_pos hb] at hab
      exact φ.injective hab
    · have hfa := hmaps a ha
      have hfb : f b = b := if_neg hb
      have hfa' : f a = φ a := if_pos ha
      rw [hfa', hfb] at hab
      have : b < n := hab ▸ hfa
      exact absurd this hb
    · have hfb := hmaps b hb
      have hfa : f a = a := if_neg ha
      have hfb' : f b = φ b := if_pos hb
      rw [hfa, hfb'] at hab
      have : a < n := hab.symm ▸ hfb
      exact absurd this ha
    · simp only [f, if_neg ha, if_neg hb] at hab
      exact hab
  have hsurj : Function.Surjective f := by
    intro w
    by_cases hw : w < n
    · obtain ⟨v, hv, hfv⟩ := hsurj_n w hw
      exact ⟨v, by simp [f, hv, hfv]⟩
    · exact ⟨w, by simp [f, hw]⟩
  exact Equiv.ofBijective f ⟨hinj, hsurj⟩

theorem restrictPerm_lt {n : Nat} {φ : Equiv.Perm Vertex} {hmaps : ∀ v < n, φ v < n}
    {v : Vertex} (hv : v < n) : restrictPerm n φ hmaps v = φ v := by
  simp [restrictPerm, hv]

theorem restrictPerm_ge {n : Nat} {φ : Equiv.Perm Vertex} {hmaps : ∀ v < n, φ v < n}
    {v : Nat} (hv : n ≤ v) : restrictPerm n φ hmaps v = v := by
  have hnot : ¬ v < n := Nat.not_lt.mpr hv
  simp [restrictPerm, hnot]

/-- Involution reversing the contiguous block `[n ..< n + M]` and fixing everything else. -/
def revBlockPerm (n M : Nat) : Equiv.Perm Nat where
  toFun v := if n ≤ v ∧ v < n + M then n + (n + M - 1 - v) else v
  invFun v := if n ≤ v ∧ v < n + M then n + (n + M - 1 - v) else v
  left_inv v := by
    by_cases h : n ≤ v ∧ v < n + M
    · have h' : n ≤ n + (n + M - 1 - v) ∧ n + (n + M - 1 - v) < n + M := by omega
      simp only [if_pos h, if_pos h']
      omega
    · simp only [if_neg h]
  right_inv v := by
    by_cases h : n ≤ v ∧ v < n + M
    · have h' : n ≤ n + (n + M - 1 - v) ∧ n + (n + M - 1 - v) < n + M := by omega
      simp only [if_pos h, if_pos h']
      omega
    · simp only [if_neg h]

theorem revBlockPerm_lt {n M v : Nat} (hv : v < n) : revBlockPerm n M v = v := by
  have h : ¬ (n ≤ v ∧ v < n + M) := by omega
  simp [revBlockPerm, h]

theorem revBlockPerm_in {n M v : Nat} (h1 : n ≤ v) (h2 : v < n + M) :
    revBlockPerm n M v = n + (n + M - 1 - v) := by
  simp [revBlockPerm, h1, h2]

theorem map_revBlockPerm_range' (n M c m : Nat) (h1 : n ≤ c) (h2 : c + m ≤ n + M) :
    ((List.range' c m).map (revBlockPerm n M)).reverse =
      List.range' (n + (n + M - (c + m))) m := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_range'] at hi2
    rw [List.getElem_reverse, List.getElem_map, List.getElem_range', List.getElem_range']
    have hidx : List.length (List.map (⇑(revBlockPerm n M)) (List.range' c m)) - 1 - i = m - 1 - i := by
      simp
    simp only [hidx]
    rw [revBlockPerm_in (by omega) (by omega)]
    show n + (n + M - 1 - (c + 1 * (m - 1 - i))) = n + (n + M - (c + m)) + 1 * i
    omega

/-! ### Cycle Indexing (`nextVertices` on a `Nodup` Face) -/

theorem nextVertices_eq_getElem_rotate_to {f : Face} (hd : f.vertices.Nodup)
    {v : Vertex} (hv : v ∈ f.vertices) :
    ∀ (k : Nat) (hk : k < f.vertices.length),
      f.nextVertices k v = (rotate_to f.vertices v)[k]'(by
        have hlen := cong_length (cong_rotate_to hv)
        omega) := by
  have hc : cong f.vertices (rotate_to f.vertices v) := cong_rotate_to hv
  have hlen : (rotate_to f.vertices v).length = f.vertices.length := (cong_length hc).symm
  have hd_r : (rotate_to f.vertices v).Nodup := (cong_distinct hc).mp hd
  intro k
  induction k with
  | zero =>
    intro hk
    simp [Face.nextVertices, rotate_to]
  | succ j ih =>
    intro hj
    have hj' : j < f.vertices.length := by omega
    have hmem : f.nextVertices j v ∈ f.vertices := by
      rw [ih hj']
      exact (cong_mem hc).mpr (List.getElem_mem (by omega))
    simp only [Face.nextVertices]
    rw [← nextVertex_of_cong hd hc (f₂ := Face.mk (rotate_to f.vertices v) false) hmem]
    rw [ih hj']
    show nextElem (rotate_to f.vertices v) (rotate_to f.vertices v).head!
        ((rotate_to f.vertices v)[j]'(by omega)) = _
    rw [nextElem_nth _ hd_r (by omega)]
    have hne : ¬ (rotate_to f.vertices v).length = j + 1 := by omega
    rw [if_neg hne, getElem!_pos _ _ (by omega)]

theorem map_nextVertices_range_eq_rotate_to {f : Face} (hd : f.vertices.Nodup)
    {v : Vertex} (hv : v ∈ f.vertices) :
    (List.range' 0 f.vertices.length).map (fun k => f.nextVertices k v) =
      rotate_to f.vertices v := by
  have hlen : (rotate_to f.vertices v).length = f.vertices.length :=
    (cong_length (cong_rotate_to hv)).symm
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    rw [List.getElem_map, List.getElem_range']
    simp only [Nat.zero_add, Nat.one_mul]
    exact nextVertices_eq_getElem_rotate_to hd hv i (by simp at hi1; exact hi1)

theorem cong_map_nextVertices_range {f : Face} (hd : f.vertices.Nodup)
    {v : Vertex} (hv : v ∈ f.vertices) :
    cong f.vertices ((List.range' 0 f.vertices.length).map (fun k => f.nextVertices k v)) := by
  rw [map_nextVertices_range_eq_rotate_to hd hv]
  exact cong_rotate_to hv

theorem nextVertices_inj {f : Face} (hd : f.vertices.Nodup)
    {v : Vertex} (hv : v ∈ f.vertices) {i j : Nat}
    (hi : i < f.vertices.length) (hj : j < f.vertices.length)
    (heq : f.nextVertices i v = f.nextVertices j v) : i = j := by
  have hc := cong_rotate_to hv
  have hd_r : (rotate_to f.vertices v).Nodup := (cong_distinct hc).mp hd
  have hlen : (rotate_to f.vertices v).length = f.vertices.length := (cong_length hc).symm
  rw [nextVertices_eq_getElem_rotate_to hd hv i hi,
      nextVertices_eq_getElem_rotate_to hd hv j hj] at heq
  exact (List.Nodup.getElem_inj_iff hd_r).mp heq

theorem nextVertices_last_eq_prev {f : Face} (hd : f.vertices.Nodup)
    {v : Vertex} (hv : v ∈ f.vertices) (hpos : 1 ≤ f.vertices.length) :
    f.nextVertices (f.vertices.length - 1) v = f.prevVertex v := by
  have hlen : (rotate_to f.vertices v).length = f.vertices.length :=
    (cong_length (cong_rotate_to hv)).symm
  have hd_r : (rotate_to f.vertices v).Nodup := (cong_distinct (cong_rotate_to hv)).mp hd
  have hlt : f.vertices.length - 1 < f.vertices.length := by omega
  have hmem : f.nextVertices (f.vertices.length - 1) v ∈ f.vertices := by
    rw [nextVertices_eq_getElem_rotate_to hd hv _ hlt]
    exact (cong_mem (cong_rotate_to hv)).mpr (List.getElem_mem (by omega))
  have hnv : f.nextVertex (f.nextVertices (f.vertices.length - 1) v) = v := by
    rw [← nextVertex_of_cong hd (cong_rotate_to hv) (f₂ := Face.mk (rotate_to f.vertices v) false) hmem]
    rw [nextVertices_eq_getElem_rotate_to hd hv _ hlt]
    show nextElem (rotate_to f.vertices v) (rotate_to f.vertices v).head!
        ((rotate_to f.vertices v)[f.vertices.length - 1]'(by omega)) = v
    rw [nextElem_nth _ hd_r (by omega)]
    rw [if_pos (by omega)]
    simp [rotate_to]
  have hprev := prevElem_nextElem hd hmem
  show _ = nextElem f.vertices.reverse f.vertices.getLast! v
  conv_rhs => rw [← hnv]
  exact hprev.symm

theorem FaceRel_nextVertices_true {φ : Equiv.Perm Vertex} {f₁ f₂ : Face}
    (hd₁ : f₁.vertices.Nodup) (hr : FaceRel φ true f₁ f₂)
    {v : Vertex} (hv : v ∈ f₁.vertices) (hpos : 1 ≤ f₁.vertices.length) :
    ∀ k < f₁.vertices.length,
      f₂.nextVertices k (φ (f₁.prevVertex v)) =
        φ (f₁.nextVertices (f₁.vertices.length - 1 - k) v) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Face.nextVertices, Nat.sub_zero]
    rw [nextVertices_last_eq_prev hd₁ hv hpos]
  | succ j ih =>
    intro hj
    simp only [Face.nextVertices]
    rw [ih (by omega)]
    have hidx : f₁.vertices.length - 1 - j < f₁.vertices.length := by omega
    have hmem : f₁.nextVertices (f₁.vertices.length - 1 - j) v ∈ f₁.vertices := by
      rw [nextVertices_eq_getElem_rotate_to hd₁ hv _ hidx]
      exact (cong_mem (cong_rotate_to hv)).mpr (List.getElem_mem (by
        have := cong_length (cong_rotate_to hv); omega))
    rw [FaceRel_nextVertex_true hd₁ hr hmem]
    congr 1
    have hstep : f₁.nextVertex (f₁.nextVertices (f₁.vertices.length - 1 - (j + 1)) v) =
        f₁.nextVertices (f₁.vertices.length - 1 - j) v := by
      have heq : f₁.vertices.length - 1 - j = (f₁.vertices.length - 1 - (j + 1)) + 1 := by omega
      rw [heq]; rfl
    have hmem' : f₁.nextVertices (f₁.vertices.length - 1 - (j + 1)) v ∈ f₁.vertices := by
      rw [nextVertices_eq_getElem_rotate_to hd₁ hv _ (by omega)]
      exact (cong_mem (cong_rotate_to hv)).mpr (List.getElem_mem (by
        have := cong_length (cong_rotate_to hv); omega))
    rw [← hstep]
    exact prevElem_nextElem hd₁ hmem'

/-! ### Segment-Plan Representation of `enumerator n L` -/

/-- Convert `is.tail` into a list of `(numNewVerts, nextBoundaryIdx)` segments. -/
def planOfEnumAux (prev nones : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs =>
    if x == prev then planOfEnumAux prev (nones + 1) xs
    else (nones, x) :: planOfEnumAux x 0 xs

/-- Convert an enumerator index list into segments. -/
def planOfEnum : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => planOfEnumAux x 0 xs

/-- Reconstruct an enumerator index list from segments (tail part). -/
def enumOfPlanAux (prev : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (m, b) :: rest => List.replicate m prev ++ [b] ++ enumOfPlanAux b rest

/-- Reconstruct an enumerator index list from segments starting at `0`. -/
def enumOfPlan (steps : List (Nat × Nat)) : List Nat :=
  0 :: enumOfPlanAux 0 steps

/-- Total polygon length (number of vertices of the new final face) of a plan. -/
def planLen (steps : List (Nat × Nat)) : Nat :=
  1 + (steps.map (fun s => s.1 + 1)).sum

/-- Total number of new vertices created by a plan. -/
def planNewCount : List (Nat × Nat) → Nat
  | [] => 0
  | (m, _) :: rest => m + planNewCount rest

/-- Structural validity of a segment plan on an `L`-gon starting at index `prev`. -/
def ValidPlan (L : Nat) : Nat → List (Nat × Nat) → Prop
  | _, [] => False
  | prev, [(_, b)] => prev < b ∧ b = L - 1
  | prev, (_, b) :: rest => prev < b ∧ b ≤ L - 2 ∧ ValidPlan L b rest

/-- Boundary chord pairs `(a, b)` with `0` new vertices between them. -/
def planChords : Nat → List (Nat × Nat) → List (Nat × Nat)
  | _, [] => []
  | a, (m, b) :: rest =>
    (if m == 0 then [(a, b)] else []) ++ planChords b rest

/-- Reconstructing `mid ++ [L - 1]` from `planOfEnumAux`, plus `ValidPlan` and `planLen`. -/
theorem planOfEnumAux_spec {L : Nat} (hL : 3 ≤ L) :
    ∀ (mid : List Nat) (prev nones : Nat),
      prev ≤ L - 2 →
      (∀ z ∈ mid, prev ≤ z ∧ z ≤ L - 2) →
      increasing mid →
      let steps := planOfEnumAux prev nones (mid ++ [L - 1])
      enumOfPlanAux prev steps = List.replicate nones prev ++ mid ++ [L - 1] ∧
      ValidPlan L prev steps ∧
      (steps.map (fun s => s.1 + 1)).sum = nones + mid.length + 1 := by
  intro mid
  induction mid with
  | nil =>
    intro prev nones hprev _ _
    simp only [List.nil_append, planOfEnumAux]
    have hne : L - 1 ≠ prev := by omega
    have hbf : (L - 1 == prev) = false := beq_eq_false_iff_ne.mpr hne
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, enumOfPlanAux,
      List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_nil]
    exact ⟨trivial, ⟨by omega, rfl⟩, by omega⟩
  | cons x xs ih =>
    intro prev nones hprev hbound hinc
    simp only [List.cons_append, planOfEnumAux]
    have hx := hbound x List.mem_cons_self
    by_cases hxp : x = prev
    · subst hxp
      simp only [beq_self_eq_true, ↓reduceIte]
      have hbound' : ∀ z ∈ xs, x ≤ z ∧ z ≤ L - 2 := fun z hz => hbound z (List.mem_cons_of_mem _ hz)
      have hinc' : increasing xs := increasing5 (as := [x]) (bs := xs) hinc
      obtain ⟨heq, hval, hsum⟩ := ih x (nones + 1) hprev hbound' hinc'
      refine ⟨?_, hval, ?_⟩
      · rw [heq, List.replicate_succ']
        simp [List.append_assoc]
      · simp only [List.length_cons]; omega
    · have hbf : (x == prev) = false := beq_eq_false_iff_ne.mpr hxp
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hbound' : ∀ z ∈ xs, x ≤ z ∧ z ≤ L - 2 := by
        intro z hz
        refine ⟨increasing2 (as := [x]) (bs := xs) hinc List.mem_cons_self hz,
                (hbound z (List.mem_cons_of_mem _ hz)).2⟩
      have hinc' : increasing xs := increasing5 (as := [x]) (bs := xs) hinc
      obtain ⟨heq, hval, hsum⟩ := ih x 0 hx.2 hbound' hinc'
      have hne_nil : planOfEnumAux x 0 (xs ++ [L - 1]) ≠ [] := by
        intro hnil; rw [hnil] at hval; simp [ValidPlan] at hval
      refine ⟨?_, ?_, ?_⟩
      · simp only [enumOfPlanAux, heq, List.replicate_zero, List.nil_append, List.append_assoc]
        simp
      · cases hst : planOfEnumAux x 0 (xs ++ [L - 1]) with
        | nil => exact absurd hst hne_nil
        | cons s ss =>
          rw [hst] at hval
          exact ⟨by omega, hx.2, hval⟩
      · simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega

/-- Every `is ∈ enumerator n L` (`3 ≤ n`, `3 ≤ L`) comes from a valid plan of length `n`. -/
theorem plan_of_mem_enumerator {n L : Nat} {is : List Nat}
    (hn : 3 ≤ n) (hL : 3 ≤ L) (his : is ∈ enumerator n L) :
    let steps := planOfEnum is
    enumOfPlan steps = is ∧ ValidPlan L 0 steps ∧ planLen steps = n := by
  obtain ⟨mid, hmid, hmid_eq⟩ := mem_enumerator.mp his
  have hmid_len : mid.length = n - 2 := by
    have h1 := enumAppend_length1 hmid (fun l hl => enumBase_length hl)
    omega
  have hmid_bound : ∀ z ∈ mid, 0 ≤ z ∧ z ≤ L - 2 := by
    intro z hz
    exact ⟨Nat.zero_le _, enumAppend_bound_rec hmid enumBase_bound hz⟩
  have hmid_inc : increasing mid :=
    increasing3 (fun as bs hab x hx y hy => enumAppend_increase_rec hmid hab.symm x hx y hy)
  have his_cons : is = 0 :: (mid ++ [L - 1]) := by
    rw [← hmid_eq]; simp
  rw [his_cons]
  simp only [planOfEnum]
  obtain ⟨heq, hval, hsum⟩ := planOfEnumAux_spec hL mid 0 0 (by omega) hmid_bound hmid_inc
  refine ⟨?_, hval, ?_⟩
  · unfold enumOfPlan
    rw [heq]; simp
  · unfold planLen; omega

/-- Helper: any non-decreasing list of length `k + 1` bounded by `nmax` is in
`iterate (enumAppend nmax) k (enumBase nmax)`. -/
theorem mem_iterate_enumAppend_of_increasing {nmax : Nat} :
    ∀ (k : Nat) (mid : List Nat),
      mid.length = k + 1 →
      (∀ z ∈ mid, z ≤ nmax) →
      increasing mid →
      mid ∈ iterate (enumAppend nmax) k (enumBase nmax) := by
  intro k
  induction k with
  | zero =>
    intro mid hlen hbound _
    cases mid with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | cons _ _ => simp at hlen
      | nil =>
        have ha : a ≤ nmax := hbound a List.mem_cons_self
        unfold iterate enumBase
        exact List.mem_map.mpr ⟨a, List.mem_range.mpr (by omega), rfl⟩
  | succ k ih =>
    intro mid hlen hbound hinc
    induction mid using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton xs x _ =>
      have hxslen : xs.length = k + 1 := by simp at hlen; omega
      have hxsne : xs ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hxs_mem : xs ∈ iterate (enumAppend nmax) k (enumBase nmax) :=
        ih xs hxslen (fun z hz => hbound z (List.mem_append_left _ hz))
          (increasing4 hinc)
      have hlast_le : xs.getLast! ≤ x :=
        increasing2 hinc (getLast!_mem hxsne) List.mem_cons_self
      have hx_le : x ≤ nmax := hbound x (by simp)
      exact mem_enumAppend.mpr ⟨xs, hxs_mem, x, hlast_le, hx_le, rfl⟩

/-- Every valid plan of length `n ≥ 3` on an `L`-gon (`L ≥ 3`) yields a list in `enumerator n L`. -/
theorem enumOfPlanAux_props {L : Nat} (hL : 3 ≤ L) :
    ∀ {prev : Nat} {steps : List (Nat × Nat)},
      ValidPlan L prev steps →
      ∃ mid : List Nat,
        enumOfPlanAux prev steps = mid ++ [L - 1] ∧
        (∀ z ∈ mid, prev ≤ z ∧ z ≤ L - 2) ∧
        increasing mid ∧
        mid.length + 1 = (steps.map (fun s => s.1 + 1)).sum := by
  intro prev steps
  induction steps generalizing prev with
  | nil => intro h; simp [ValidPlan] at h
  | cons s rest ih =>
    obtain ⟨m, b⟩ := s
    cases rest with
    | nil =>
      intro hval
      obtain ⟨hpb, rfl⟩ := hval
      refine ⟨List.replicate m prev, ?_, ?_, ?_, ?_⟩
      · simp [enumOfPlanAux]
      · intro z hz
        have heq := List.eq_of_mem_replicate hz
        subst heq
        exact ⟨le_refl _, by omega⟩
      · intro x y as bs heq
        have hx : x ∈ List.replicate m prev := by rw [heq]; simp
        have hy : y ∈ List.replicate m prev := by rw [heq]; simp
        rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
      · simp
    | cons s' rest' =>
      intro hval
      obtain ⟨hpb, hb_le, hval'⟩ := hval
      obtain ⟨mid', heq', hbound', hinc', hlen'⟩ := ih hval'
      refine ⟨List.replicate m prev ++ [b] ++ mid', ?_, ?_, ?_, ?_⟩
      · rw [enumOfPlanAux, heq']; simp [List.append_assoc]
      · intro z hz
        simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with (hr | rfl) | hm
        · rw [List.eq_of_mem_replicate hr]; exact ⟨le_refl _, by omega⟩
        · exact ⟨by omega, hb_le⟩
        · exact ⟨by have := (hbound' z hm).1; omega, (hbound' z hm).2⟩
      · refine increasing3 ?_
        intro as bs hab x hx y hy
        have hidx : ∀ (i j : Nat) (hi : i < (List.replicate m prev ++ [b] ++ mid').length)
            (hj : j < (List.replicate m prev ++ [b] ++ mid').length), i ≤ j →
            (List.replicate m prev ++ [b] ++ mid')[i]'hi ≤
            (List.replicate m prev ++ [b] ++ mid')[j]'hj := by
          intro i j hi hj hij
          have hget : ∀ (k : Nat) (hk : k < (List.replicate m prev ++ [b] ++ mid').length),
              (k < m ∧ (List.replicate m prev ++ [b] ++ mid')[k]'hk = prev) ∨
              (k = m ∧ (List.replicate m prev ++ [b] ++ mid')[k]'hk = b) ∨
              (∃ (hk' : k - (m + 1) < mid'.length), m < k ∧
                (List.replicate m prev ++ [b] ++ mid')[k]'hk = mid'[k - (m + 1)]'hk') := by
            intro k hk
            by_cases h1 : k < m
            · left; refine ⟨h1, ?_⟩
              rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_left (by simp; omega), List.getElem_replicate]
            · by_cases h2 : k = m
              · right; left; refine ⟨h2, ?_⟩
                rw [List.getElem_append_left (by simp; omega),
                    List.getElem_append_right (by simp; omega)]
                simp
              · right; right
                have hk' : k - (m + 1) < mid'.length := by simp at hk; omega
                refine ⟨hk', by omega, ?_⟩
                rw [List.getElem_append_right (by simp; omega)]
                simp
          rcases hget i hi with ⟨hi1, hei⟩ | ⟨hi1, hei⟩ | ⟨hi', hi1, hei⟩ <;>
          rcases hget j hj with ⟨hj1, hej⟩ | ⟨hj1, hej⟩ | ⟨hj', hj1, hej⟩
          · rw [hei, hej]
          · rw [hei, hej]; omega
          · rw [hei, hej]; have := (hbound' _ (List.getElem_mem hj')).1; omega
          · omega
          · rw [hei, hej]
          · rw [hei, hej]; exact (hbound' _ (List.getElem_mem hj')).1
          · omega
          · omega
          · rw [hei, hej]
            by_cases heqij : i - (m + 1) = j - (m + 1)
            · simp [heqij]
            · have hlt : i - (m + 1) < j - (m + 1) := by omega
              have hsplit : mid' = mid'.take (i - (m + 1)) ++
                  mid'[i - (m + 1)]'hi' ::
                  ((mid'.drop (i - (m + 1) + 1)).take (j - (m + 1) - (i - (m + 1)) - 1) ++
                    mid'[j - (m + 1)]'hj' :: mid'.drop (j - (m + 1) + 1)) := by
                have h1 : mid' = mid'.take (i - (m + 1)) ++
                    mid'[i - (m + 1)]'hi' :: mid'.drop (i - (m + 1) + 1) := by
                  rw [← List.drop_eq_getElem_cons hi', List.take_append_drop]
                have hd_idx : j - (m + 1) - (i - (m + 1)) - 1 < (mid'.drop (i - (m + 1) + 1)).length := by
                  simp; omega
                have hget_d : (mid'.drop (i - (m + 1) + 1))[j - (m + 1) - (i - (m + 1)) - 1]'hd_idx =
                    mid'[j - (m + 1)]'hj' := by
                  rw [List.getElem_drop]; congr 1; omega
                have h2 : mid'.drop (i - (m + 1) + 1) =
                    (mid'.drop (i - (m + 1) + 1)).take (j - (m + 1) - (i - (m + 1)) - 1) ++
                    mid'[j - (m + 1)]'hj' :: mid'.drop (j - (m + 1) + 1) := by
                  rw [← hget_d]
                  have hdrop_eq : (mid'.drop (i - (m + 1) + 1)).drop (j - (m + 1) - (i - (m + 1)) - 1 + 1) =
                      mid'.drop (j - (m + 1) + 1) := by
                    rw [List.drop_drop]; congr 1; omega
                  rw [← hdrop_eq, ← List.drop_eq_getElem_cons hd_idx, List.take_append_drop]
                conv_lhs => rw [h1, h2]
              exact increasing1 hinc' hsplit
        obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp hx
        obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp hy
        have hi : ia < (List.replicate m prev ++ [b] ++ mid').length := by rw [hab, List.length_append]; omega
        have hj : as.length + ib < (List.replicate m prev ++ [b] ++ mid').length := by rw [hab, List.length_append]; omega
        have h1 := hidx ia (as.length + ib) hi hj (by omega)
        have he1 : (List.replicate m prev ++ [b] ++ mid')[ia]'hi = as[ia]'hia := by
          have : (as ++ bs)[ia]'(by rw [← hab]; exact hi) = as[ia]'hia := List.getElem_append_left hia
          simpa [← hab] using this
        have he2 : (List.replicate m prev ++ [b] ++ mid')[as.length + ib]'hj = bs[ib]'hib := by
          have : (as ++ bs)[as.length + ib]'(by rw [← hab]; exact hj) = bs[ib]'hib := by
            rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
          simpa [← hab] using this
        rw [he1, he2] at h1
        exact h1
      · rw [List.map_cons, List.sum_cons]
        simp only [List.length_append, List.length_replicate, List.length_singleton]
        omega

theorem mem_enumerator_of_plan {n L : Nat} {steps : List (Nat × Nat)}
    (hn : 3 ≤ n) (hL : 3 ≤ L) (hval : ValidPlan L 0 steps) (hlen : planLen steps = n) :
    enumOfPlan steps ∈ enumerator n L := by
  obtain ⟨mid, heq, hbound, hinc, hmlen⟩ := enumOfPlanAux_props hL hval
  unfold planLen at hlen
  have hmid_len : mid.length = (n - 3) + 1 := by omega
  have hmid_mem : mid ∈ iterate (enumAppend (L - 2)) (n - 3) (enumBase (L - 2)) :=
    mem_iterate_enumAppend_of_increasing (n - 3) mid hmid_len
      (fun z hz => (hbound z hz).2) hinc
  apply mem_enumerator.mpr
  refine ⟨mid, hmid_mem, ?_⟩
  unfold enumOfPlan
  rw [heq]; simp

/-! ### Exact Chord Characterization of `containsDuplicateEdge` -/

theorem containsUnacceptableEdgeSnd_replicate_same (N : Nat → Nat → Bool)
    (a : Nat) (m : Nat) (rest : List Nat) :
    containsUnacceptableEdgeSnd N a (List.replicate m a ++ rest) =
      containsUnacceptableEdgeSnd N a rest := by
  induction m with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    cases hr : List.replicate k a ++ rest with
    | nil =>
      have hrest : rest = [] := (List.append_eq_nil_iff.mp hr).2
      subst hrest; rfl
    | cons w ws =>
      rw [containsUnacceptableEdgeSnd]
      have hlt : ¬ (a < a ∧ a < w ∧ N a w = true) := by omega
      rw [if_neg hlt, ← hr]
      exact ih

/-- Strictly increasing segment indices from `a`. -/
def StrictlyInc : Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | a, (_, b) :: rest => a < b ∧ StrictlyInc b rest

theorem ValidPlan.strictlyInc {L prev : Nat} {steps : List (Nat × Nat)}
    (h : ValidPlan L prev steps) : StrictlyInc prev steps := by
  induction steps generalizing prev with
  | nil => simp [ValidPlan] at h
  | cons s rest ih =>
    obtain ⟨m, b⟩ := s
    cases rest with
    | nil => exact ⟨h.1, trivial⟩
    | cons s' rest' => exact ⟨h.1, ih h.2.2⟩

theorem containsUnacceptableEdgeSnd_cons_enumOfPlanAux (N : Nat → Nat → Bool) :
    ∀ (steps : List (Nat × Nat)) (v a : Nat),
      v < a → StrictlyInc a steps →
      (containsUnacceptableEdgeSnd N v (a :: enumOfPlanAux a steps) = true ↔
        ∃ p ∈ planChords a steps, N p.1 p.2 = true) := by
  intro steps
  induction steps with
  | nil =>
    intro v a _ _
    simp [enumOfPlanAux, containsUnacceptableEdgeSnd, planChords]
  | cons s rest ih =>
    obtain ⟨m, b⟩ := s
    intro v a hva ⟨hab, hinc⟩
    cases m with
    | zero =>
      rw [enumOfPlanAux, List.replicate_zero, List.nil_append, List.singleton_append]
      rw [containsUnacceptableEdgeSnd]
      rw [planChords]
      simp only [beq_self_eq_true, ↓reduceIte, List.singleton_append, List.mem_cons]
      by_cases hNab : N a b = true
      · simp [hva, hab, hNab]
      · have hcond : ¬ (v < a ∧ a < b ∧ N a b = true) := by intro ⟨_, _, h⟩; exact hNab h
        rw [if_neg hcond, ih a b hab hinc]
        constructor
        · intro ⟨p, hp, hN⟩; exact ⟨p, Or.inr hp, hN⟩
        · rintro ⟨p, rfl | hp, hN⟩
          · exact absurd hN hNab
          · exact ⟨p, hp, hN⟩
    | succ k =>
      rw [enumOfPlanAux, List.replicate_succ]
      simp only [List.cons_append, List.append_assoc, List.nil_append]
      rw [containsUnacceptableEdgeSnd]
      have hcond : ¬ (v < a ∧ a < a ∧ N a a = true) := by omega
      rw [if_neg hcond]
      have hrep : containsUnacceptableEdgeSnd N a (a :: (List.replicate k a ++ b :: enumOfPlanAux b rest)) =
          containsUnacceptableEdgeSnd N a (b :: enumOfPlanAux b rest) := by
        simpa [List.replicate_succ] using
          containsUnacceptableEdgeSnd_replicate_same N a (k + 1) (b :: enumOfPlanAux b rest)
      rw [hrep, ih a b hab hinc, planChords]
      simp

theorem containsUnacceptableEdge_enumOfPlan (N : Nat → Nat → Bool)
    {steps : List (Nat × Nat)} (hinc : StrictlyInc 0 steps) :
    containsUnacceptableEdge N (enumOfPlan steps) = true ↔
      ∃ p ∈ planChords 0 steps, N p.1 p.2 = true := by
  cases steps with
  | nil => simp [enumOfPlan, enumOfPlanAux, containsUnacceptableEdge, planChords]
  | cons s rest =>
    obtain ⟨m, b⟩ := s
    obtain ⟨h0b, hinc'⟩ := hinc
    cases m with
    | zero =>
      rw [enumOfPlan, enumOfPlanAux, List.replicate_zero, List.nil_append, List.singleton_append]
      rw [containsUnacceptableEdge, planChords]
      simp only [beq_self_eq_true, ↓reduceIte, List.singleton_append, List.mem_cons]
      by_cases hN0b : N 0 b = true
      · simp [h0b, hN0b]
      · have hcond : ¬ (0 < b ∧ N 0 b = true) := by intro ⟨_, h⟩; exact hN0b h
        rw [if_neg hcond, containsUnacceptableEdgeSnd_cons_enumOfPlanAux N rest 0 b h0b hinc']
        constructor
        · intro ⟨p, hp, hN⟩; exact ⟨p, Or.inr hp, hN⟩
        · rintro ⟨p, rfl | hp, hN⟩
          · exact absurd hN hN0b
          · exact ⟨p, hp, hN⟩
    | succ k =>
      rw [enumOfPlan, enumOfPlanAux, List.replicate_succ]
      simp only [List.cons_append, List.append_assoc, List.nil_append]
      rw [containsUnacceptableEdge, planChords]
      have hcond : ¬ (0 < 0 ∧ N 0 0 = true) := by omega
      rw [if_neg hcond]
      have h1 : containsUnacceptableEdgeSnd N 0 (0 :: (List.replicate k 0 ++ b :: enumOfPlanAux b rest)) =
          containsUnacceptableEdgeSnd N 0 (b :: enumOfPlanAux b rest) := by
        simpa [List.replicate_succ] using
          containsUnacceptableEdgeSnd_replicate_same N 0 (k + 1) (b :: enumOfPlanAux b rest)
      rw [h1, containsUnacceptableEdgeSnd_cons_enumOfPlanAux N rest 0 b h0b hinc']
      simp

theorem containsDuplicateEdge_enumOfPlan_iff (g : Graph) (f : Face) (v : Vertex)
    {L : Nat} {steps : List (Nat × Nat)} (hval : ValidPlan L 0 steps) :
    containsDuplicateEdge g f v (enumOfPlan steps) = true ↔
      ∃ p ∈ planChords 0 steps,
        duplicateEdge g f (f.nextVertices p.1 v) (f.nextVertices p.2 v) = true :=
  containsUnacceptableEdge_enumOfPlan _ hval.strictlyInc

/-! ### Exact Face & Vertex Specification of `subdivFace` -/

/-- Vertices of the new final face produced by a segment plan starting at `(c, a)`. -/
def planFinalVerts (u : Nat → Vertex) : Nat → Nat → List (Nat × Nat) → List Vertex
  | _, a, [] => [u a]
  | c, a, (m, b) :: rest => u a :: List.range' c m ++ planFinalVerts u (c + m) b rest

/-- Residual non-final faces produced by a segment plan starting at `(c, a)`. -/
def planResidFaces (u : Nat → Vertex) : Nat → Nat → List (Nat × Nat) → List Face
  | _, _, [] => []
  | c, a, (m, b) :: rest =>
    let restFs := planResidFaces u (c + m) b rest
    if m == 0 && b == a + 1 then restFs
    else
      let arc := (List.range' a (b - a + 1)).map u
      let ws := List.range' c m
      Face.mk (ws.reverse ++ arc) false :: restFs

/-- `hideDupsRec` on `enumOfPlanAux` mapped by an injective vertex function `u`. -/
theorem hideDupsRec_map_enumOfPlanAux {u : Nat → Vertex} {L : Nat}
    (hu_inj : ∀ i < L, ∀ j < L, u i = u j → i = j) :
    ∀ {a : Nat} {steps : List (Nat × Nat)},
      a < L → (∀ x ∈ enumOfPlanAux a steps, x < L) → StrictlyInc a steps →
      hideDupsRec (u a) ((enumOfPlanAux a steps).map u) =
        steps.flatMap (fun s => List.replicate s.1 none ++ [some (u s.2)]) := by
  intro a steps
  induction steps generalizing a with
  | nil =>
    intro _ _ _
    simp [enumOfPlanAux, hideDupsRec]
  | cons s rest ih =>
    obtain ⟨m, b⟩ := s
    intro ha hlt ⟨hab, hinc⟩
    have hb : b < L := hlt b (by simp [enumOfPlanAux])
    have hrest_lt : ∀ x ∈ enumOfPlanAux b rest, x < L :=
      fun x hx => hlt x (by simp [enumOfPlanAux, hx])
    simp only [enumOfPlanAux, List.map_append, List.map_replicate, List.map_singleton,
      List.flatMap_cons]
    have hrep : ∀ (k : Nat) (xs : List Vertex),
        hideDupsRec (u a) (List.replicate k (u a) ++ xs) =
          List.replicate k none ++ hideDupsRec (u a) xs := by
      intro k xs
      induction k with
      | zero => simp
      | succ j ihk =>
        simp only [List.replicate_succ, List.cons_append, hideDupsRec, beq_self_eq_true, ↓reduceIte, ihk]
    rw [List.append_assoc, hrep]
    simp only [List.singleton_append, hideDupsRec]
    have hne : u a ≠ u b := fun e => by have := hu_inj a ha b hb e; omega
    have hbf : (u a == u b) = false := beq_eq_false_iff_ne.mpr hne
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, ih hb hrest_lt hinc, List.append_assoc,
      List.singleton_append]

/-- Helper: `subdivFace'` consumes `m` leading `none`s by incrementing `n` by `m`. -/
theorem subdivFace'_replicate_none (g : Graph) (f : Face) (u : Vertex)
    (n m : Nat) (vos : List (Option Vertex)) :
    subdivFace' g f u n (List.replicate m none ++ vos) =
      subdivFace' g f u (n + m) vos := by
  induction m generalizing n with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, subdivFace']
    rw [ih (n + 1)]
    congr 1; omega

/-- Helper: `between` on `(range' a (L - a)).map u ++ built` for `a < b < L`. -/
theorem between_arc_append {u : Nat → Vertex} {L a b : Nat} {built : List Vertex}
    (hab : a < b) (hbL : b < L)
    (hnd : ((List.range' a (L - a)).map u ++ built).Nodup) :
    between ((List.range' a (L - a)).map u ++ built) (u a) (u b) =
      (List.range' (a + 1) (b - a - 1)).map u ∧
    between ((List.range' a (L - a)).map u ++ built) (u b) (u a) =
      (List.range' (b + 1) (L - b - 1)).map u ++ built := by
  -- Decompose `(range' a (L - a))` as `[a] ++ range' (a+1) (b-a-1) ++ [b] ++ range' (b+1) (L-b-1)`
  have hdecomp : List.range' a (L - a) =
      a :: (List.range' (a + 1) (b - a - 1) ++ b :: List.range' (b + 1) (L - b - 1)) := by
    have h1 : L - a = 1 + ((b - a - 1) + (1 + (L - b - 1))) := by omega
    rw [h1, ← List.range'_append, ← List.range'_append, ← List.range'_append]
    simp only [List.range'_one, List.singleton_append, Nat.one_mul]
    congr 2
    · congr 1
      · omega
      · congr 1; omega
  set mid := (List.range' (a + 1) (b - a - 1)).map u
  set tail := (List.range' (b + 1) (L - b - 1)).map u
  have heq : (List.range' a (L - a)).map u ++ built =
      u a :: (mid ++ u b :: (tail ++ built)) := by
    rw [hdecomp]; simp [mid, tail, List.append_assoc]
  rw [heq] at hnd ⊢
  have hsp_eq : ∀ (x : Vertex) (l w : List Vertex), x ∉ l → splitAt x (l ++ x :: w) = (l, w) := by
    intro x l w hnl
    unfold splitAt
    have aux : ∀ acc r, x ∉ r → splitAtRec x acc (r ++ x :: w) = (acc ++ r, w) := by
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
  have hnb_mid : u b ∉ mid := by
    intro hm
    have h1 := (List.nodup_cons.mp hnd).2
    exact (List.nodup_append.mp h1).2.2 _ hm _ List.mem_cons_self rfl
  have hna_rest : u a ∉ mid ++ u b :: (tail ++ built) := (List.nodup_cons.mp hnd).1
  have hnb_ua : u b ≠ u a := fun e => hna_rest (by simp [e])
  constructor
  · unfold between
    rw [splitAt_self_cons]
    have hmem : u b ∈ mid ++ u b :: (tail ++ built) := by simp
    simp only [List.contains_iff_mem, hmem, ↓reduceIte]
    rw [hsp_eq (u b) mid (tail ++ built) hnb_mid]
  · unfold between
    have hsp_b : splitAt (u b) (u a :: (mid ++ u b :: (tail ++ built))) =
        (u a :: mid, tail ++ built) := by
      have hnb' : u b ∉ u a :: mid := by simp [hnb_ua, hnb_mid]
      simpa using hsp_eq (u b) (u a :: mid) (tail ++ built) hnb'
    rw [hsp_b]
    have hna_tb : u a ∉ tail ++ built := fun hm =>
      hna_rest (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
    simp only [List.contains_iff_mem, hna_tb, ↓reduceIte]
    rw [splitAt_self_cons]
    simp

/-- Helper: `f_cur.nextVertex (u a) = u (a + 1)` when `f_cur.vertices ≅ (range' a (L - a)).map u ++ built`
and `a + 1 < L`. -/
theorem nextVertex_arc_append {f_cur : Face} {u : Nat → Vertex} {L a : Nat} {built : List Vertex}
    (hL : a + 1 < L)
    (hd : ((List.range' a (L - a)).map u ++ built).Nodup)
    (hc : cong f_cur.vertices ((List.range' a (L - a)).map u ++ built)) :
    f_cur.nextVertex (u a) = u (a + 1) := by
  have hdecomp : List.range' a (L - a) = a :: (a + 1) :: List.range' (a + 2) (L - a - 2) := by
    have h1 : L - a = 1 + (1 + (L - a - 2)) := by omega
    conv_lhs => rw [h1, ← List.range'_append, ← List.range'_append]
    simp only [List.range'_one, List.singleton_append, Nat.one_mul]
  have hmem : u a ∈ (List.range' a (L - a)).map u ++ built := by
    rw [hdecomp]; simp
  have hd_f : f_cur.vertices.Nodup := (cong_distinct hc).mpr hd
  rw [← nextVertex_of_cong hd_f hc (f₂ := Face.mk ((List.range' a (L - a)).map u ++ built) false)
    ((cong_mem hc).mpr hmem)]
  show nextElem ((List.range' a (L - a)).map u ++ built) _ (u a) = u (a + 1)
  rw [hdecomp]
  simp [nextElem]

/-- Helper: `replace f_cur [f₂] fs` membership when `f_cur` appears once in `fs` (no full `Nodup` needed). -/
theorem count_replace_singleton {α : Type _} [BEq α] [LawfulBEq α] {x y : α} {fs : List α}
    (hx : fs.count x = 1) (hy : y ∉ fs) :
    (replace x [y] fs).count y = 1 ∧
    (∀ z, z ∈ replace x [y] fs ↔ z = y ∨ (z ∈ fs ∧ z ≠ x)) := by
  induction fs with
  | nil => simp at hx
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax
      have hna : a ∉ as := by
        have h1 : (a :: as).count a = as.count a + 1 := by simp
        rw [h1] at hx
        exact List.count_eq_zero.mp (by omega)
      have hrep : replace a [y] (a :: as) = y :: as := by
        simp [replace]
      have hy_as : y ∉ as := fun hm => hy (List.mem_cons_of_mem _ hm)
      rw [hrep]
      refine ⟨by simp [List.count_eq_zero.mpr hy_as], ?_⟩
      intro z
      simp only [List.mem_cons]
      constructor
      · rintro (rfl | hz)
        · exact Or.inl rfl
        · exact Or.inr ⟨Or.inr hz, fun e => hna (e ▸ hz)⟩
      · rintro (rfl | ⟨rfl | hz, hne⟩)
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact Or.inr hz
    · have hxa : (a == x) = false := beq_eq_false_iff_ne.mpr hax
      have hcnt : as.count x = 1 := by
        have h1 : (a :: as).count x = as.count x := by simp [hax]
        rwa [h1] at hx
      have hy_as : y ∉ as := fun hm => hy (List.mem_cons_of_mem _ hm)
      have hya : a ≠ y := fun e => hy (e ▸ List.mem_cons_self)
      have hrep : replace x [y] (a :: as) = a :: replace x [y] as := by
        simp [replace, hxa]
      obtain ⟨hc, hmem⟩ := ih hcnt hy_as
      rw [hrep]
      refine ⟨by simp [hya, hc], ?_⟩
      intro z
      simp only [List.mem_cons, hmem]
      constructor
      · rintro (rfl | rfl | ⟨hz, hne⟩)
        · exact Or.inr ⟨Or.inl rfl, hax⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨Or.inr hz, hne⟩
      · rintro (rfl | ⟨rfl | hz, hne⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hz, hne⟩)

/-- Helper: `(u (L - 1), u 0)` is an edge of any `Nodup` list of the form
`(range' b (L - b)).map u ++ (built ++ u a :: ws)` when `b < L` and either
`(built = [] ∧ a = 0)` or `(built = u 0 :: _)`. -/
theorem edge_last_zero_mem {u : Nat → Vertex} {L a b : Nat} {built ws : List Vertex}
    (hbL : b < L)
    (hhead : (built = [] ∧ a = 0) ∨ ∃ t, built = u 0 :: t)
    (hnd : ((List.range' b (L - b)).map u ++ (built ++ u a :: ws)).Nodup) :
    (u (L - 1), u 0) ∈ (Face.mk ((List.range' b (L - b)).map u ++ (built ++ u a :: ws)) false).edges := by
  have hr : List.range' b (L - b) = List.range' b (L - 1 - b) ++ [L - 1] := by
    have h1 : L - b = (L - 1 - b) + 1 := by omega
    rw [h1, ← List.range'_append]
    simp only [List.range'_one, Nat.one_mul]
    congr 2; omega
  set pre := (List.range' b (L - 1 - b)).map u
  have hform : (List.range' b (L - b)).map u ++ (built ++ u a :: ws) =
      pre ++ u (L - 1) :: (built ++ u a :: ws) := by
    rw [hr]; simp [pre, List.append_assoc]
  have hmem : u (L - 1) ∈ (List.range' b (L - b)).map u ++ (built ++ u a :: ws) := by
    rw [hform]; simp
  refine ⟨hmem, ?_⟩
  show nextElem ((List.range' b (L - b)).map u ++ (built ++ u a :: ws)) _ (u (L - 1)) = u 0
  rw [hform] at hnd ⊢
  have hnot : u (L - 1) ∉ pre := by
    intro hm
    exact (List.nodup_append.mp hnd).2.2 _ hm _ List.mem_cons_self rfl
  rw [nextElem_append hnot]
  rcases hhead with ⟨rfl, rfl⟩ | ⟨t, rfl⟩
  · simp [nextElem]
  · simp [nextElem]

/-- Core loop invariant for `subdivFace'` over a segment plan: characterizes `countVertices`
and the exact face list (modulo `cong` on the single newly-finalized face). -/
theorem subdivFace'_plan_spec {u : Nat → Vertex} {L : Nat} (hL : 3 ≤ L)
    (hu_inj : ∀ i < L, ∀ j < L, u i = u j → i = j) :
    ∀ (steps : List (Nat × Nat)) (g : Graph) (f_cur : Face) (a : Nat) (built : List Vertex),
      a < L →
      (steps = [] → a = L - 1) →
      (steps ≠ [] → ValidPlan L a steps) →
      2 ≤ built.length + (steps.map (fun s => s.1 + 1)).sum →
      ((built = [] ∧ a = 0) ∨ ∃ t, built = u 0 :: t) →
      g.faces.count f_cur = 1 →
      f_cur.isFinal = false →
      (∀ f' ∈ g.faces, f' ≠ f_cur → (u (L - 1), u 0) ∉ f'.edges) →
      (∀ v ∈ (List.range' a (L - a)).map u ++ built, v < g.countVertices) →
      ((List.range' a (L - a)).map u ++ built).Nodup →
      cong f_cur.vertices ((List.range' a (L - a)).map u ++ built) →
      let vos := steps.flatMap (fun s => List.replicate s.1 none ++ [some (u s.2)])
      let g' := subdivFace' g f_cur (u a) 0 vos
      g'.countVertices = g.countVertices + planNewCount steps ∧
      (∀ f' ∈ g'.faces,
        (f' ∈ g.faces ∧ f' ≠ f_cur) ∨
        f' ∈ planResidFaces u g.countVertices a steps ∨
        (f'.isFinal = true ∧
          cong f'.vertices (built ++ planFinalVerts u g.countVertices a steps))) ∧
      (∀ f' ∈ g.faces, f' ≠ f_cur → f' ∈ g'.faces) ∧
      (∀ r ∈ planResidFaces u g.countVertices a steps, r ∈ g'.faces) ∧
      (∃ F_new ∈ g'.faces, F_new.isFinal = true ∧
        cong F_new.vertices (built ++ planFinalVerts u g.countVertices a steps)) := by
  intro steps
  induction steps with
  | nil =>
    intro g f_cur a built ha hlast _ _ _ hcnt_f hnf _ _ hnd_vs hcong
    have haL : a = L - 1 := hlast rfl
    have hLa : L - a = 1 := by omega
    simp only [List.flatMap_nil, subdivFace', planNewCount, Nat.add_zero, planResidFaces,
      List.not_mem_nil, false_or, planFinalVerts]
    have hcong_fin : cong f_cur.vertices (built ++ [u a]) := by
      rw [hLa] at hcong
      simp only [List.range'_one, List.map_singleton, List.singleton_append] at hcong
      refine cong_trans hcong ?_
      refine ⟨1, ?_⟩
      rw [List.rotate_cons_succ, List.rotate_zero]
    have hcnt : (makeFaceFinal f_cur g).countVertices = g.countVertices := rfl
    have hfaces : (makeFaceFinal f_cur g).faces = replace f_cur [setFinal f_cur] g.faces := rfl
    have hmem_rep : ∀ z, z ∈ replace f_cur [setFinal f_cur] g.faces ↔
        z = setFinal f_cur ∨ (z ∈ g.faces ∧ z ≠ f_cur) := by
      have aux : ∀ (fs : List Face), fs.count f_cur = 1 →
          ∀ z, z ∈ replace f_cur [setFinal f_cur] fs ↔ z = setFinal f_cur ∨ (z ∈ fs ∧ z ≠ f_cur) := by
        intro fs hcf
        induction fs with
        | nil => simp at hcf
        | cons x xs ihf =>
          by_cases hxf : x = f_cur
          · subst hxf
            have hnx : x ∉ xs := List.count_eq_zero.mp (by
              have : (x :: xs).count x = xs.count x + 1 := by simp
              omega)
            simp only [replace, beq_self_eq_true, ↓reduceIte, List.singleton_append, List.mem_cons]
            intro z
            constructor
            · rintro (rfl | hz)
              · exact Or.inl rfl
              · exact Or.inr ⟨Or.inr hz, fun e => hnx (e ▸ hz)⟩
            · rintro (rfl | ⟨rfl | hz, hne⟩)
              · exact Or.inl rfl
              · exact absurd rfl hne
              · exact Or.inr hz
          · have hbf : (x == f_cur) = false := beq_eq_false_iff_ne.mpr hxf
            have hcf' : xs.count f_cur = 1 := by
              have : (x :: xs).count f_cur = xs.count f_cur := by simp [hxf]
              rwa [this] at hcf
            simp only [replace, hbf, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ihf hcf']
            intro z
            constructor
            · rintro (rfl | rfl | ⟨hz, hne⟩)
              · exact Or.inr ⟨Or.inl rfl, hxf⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨Or.inr hz, hne⟩
            · rintro (rfl | ⟨rfl | hz, hne⟩)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr ⟨hz, hne⟩)
      exact aux g.faces hcnt_f
    refine ⟨hcnt, ?_, ?_, fun _ h => False.elim h, ?_⟩
    · intro f' hf'
      rw [hfaces, hmem_rep] at hf'
      rcases hf' with rfl | ⟨hf'g, hne⟩
      · right; exact ⟨rfl, hcong_fin⟩
      · left; exact ⟨hf'g, hne⟩
    · intro f' hf' hne
      rw [hfaces, hmem_rep]
      exact Or.inr ⟨hf', hne⟩
    · refine ⟨setFinal f_cur, ?_, rfl, hcong_fin⟩
      rw [hfaces, hmem_rep]
      exact Or.inl rfl
  | cons s rest ih =>
    obtain ⟨m, b⟩ := s
    intro g f_cur a built ha _ hval_ne hlen_tot hhead hcnt_f hnf hedg_disj hlt_vs hnd_vs hcong
    have hval := hval_ne (List.cons_ne_nil _ _)
    have hab : a < b := by
      cases rest with
      | nil => exact hval.1
      | cons _ _ => exact hval.1
    have hbL : b < L := by
      cases rest with
      | nil => have := hval.2; omega
      | cons _ _ => have := hval.2.1; omega
    have hrest_last : rest = [] → b = L - 1 := by
      intro hr; subst hr; exact hval.2
    have hrest_val : rest ≠ [] → ValidPlan L b rest := by
      intro hr; cases rest with
      | nil => exact absurd rfl hr
      | cons _ _ => exact hval.2.2
    simp only [List.flatMap_cons, List.append_assoc, List.singleton_append]
    rw [subdivFace'_replicate_none, Nat.zero_add]
    simp only [subdivFace']
    have hnv : f_cur.nextVertex (u a) = u (a + 1) :=
      nextVertex_arc_append (by omega) hnd_vs hcong
    have hdecomp_a : List.range' a (L - a) = a :: List.range' (a + 1) (L - (a + 1)) := by
      have h1 : L - a = 1 + (L - (a + 1)) := by omega
      rw [h1, ← List.range'_append]; simp
    have hhead_next : ∃ t, built ++ u a :: List.range' g.countVertices m = u 0 :: t := by
      rcases hhead with ⟨rfl, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨List.range' g.countVertices m, rfl⟩
      · exact ⟨t ++ u a :: List.range' g.countVertices m, rfl⟩
    by_cases hskip : m = 0 ∧ b = a + 1
    · obtain ⟨rfl, rfl⟩ := hskip
      simp only [hnv, beq_self_eq_true, Bool.and_self, ↓reduceIte, planNewCount, Nat.zero_add,
        planResidFaces, planFinalVerts, List.range'_zero, List.cons_append]
      have hcong' : cong f_cur.vertices ((List.range' (a + 1) (L - (a + 1))).map u ++ (built ++ [u a])) := by
        rw [hdecomp_a] at hcong
        simp only [List.map_cons, List.cons_append] at hcong
        refine cong_trans hcong ?_
        refine ⟨1, ?_⟩
        rw [List.rotate_cons_succ, List.rotate_zero, List.append_assoc]
      have hnd_vs' : ((List.range' (a + 1) (L - (a + 1))).map u ++ (built ++ [u a])).Nodup :=
        (cong_distinct hcong').mp ((cong_distinct hcong).mpr hnd_vs)
      have hlt_vs' : ∀ v ∈ (List.range' (a + 1) (L - (a + 1))).map u ++ (built ++ [u a]),
          v < g.countVertices := by
        intro v hv
        exact hlt_vs v ((cong_mem hcong).mp ((cong_mem hcong').mpr hv))
      have hhead' : (built ++ [u a] = [] ∧ a + 1 = 0) ∨ ∃ t, built ++ [u a] = u 0 :: t :=
        Or.inr (by simpa using hhead_next)
      have hlen' : 2 ≤ (built ++ [u a]).length + (rest.map (fun s => s.1 + 1)).sum := by
        simp only [List.length_append, List.length_singleton]
        simp only [List.map_cons, List.sum_cons] at hlen_tot
        omega
      have hrec := ih g f_cur (a + 1) (built ++ [u a]) hbL hrest_last hrest_val hlen' hhead'
        hcnt_f hnf hedg_disj hlt_vs' hnd_vs' hcong'
      simpa [List.append_assoc] using hrec
    · have hcond_false : (f_cur.nextVertex (u a) == u b && (m == 0)) = false := by
        by_cases hm0 : m = 0
        · have hbne : b ≠ a + 1 := fun e => hskip ⟨hm0, e⟩
          have hune : u (a + 1) ≠ u b := fun e => hbne (hu_inj (a + 1) (by omega) b hbL e).symm
          rw [hnv, beq_eq_false_iff_ne.mpr hune]; simp
        · rw [beq_eq_false_iff_ne.mpr hm0]; simp
      have hcond_plan : (m == 0 && b == a + 1) = false := by
        by_cases hm0 : m = 0
        · have hbne : b ≠ a + 1 := fun e => hskip ⟨hm0, e⟩
          rw [beq_eq_false_iff_ne.mpr hbne]; simp
        · rw [beq_eq_false_iff_ne.mpr hm0]; simp
      rw [hcond_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      set ws := List.range' g.countVertices m
      set f₁ := (splitFace g (u a) (u b) f_cur ws).1
      set f₂ := (splitFace g (u a) (u b) f_cur ws).2.1
      set g₁ := (splitFace g (u a) (u b) f_cur ws).2.2
      have hcnt1 : g₁.countVertices = g.countVertices + m := by
        simp [g₁, splitFace, ws]
      have hfaces1 : g₁.faces = replace f_cur [f₂] g.faces ++ [f₁] := by
        simp [g₁, splitFace, f₁, f₂]
      have hd_fcur : f_cur.vertices.Nodup := (cong_distinct hcong).mpr hnd_vs
      have hua_mem : u a ∈ (List.range' a (L - a)).map u ++ built := by
        rw [hdecomp_a]; simp
      have hub_mem : u b ∈ (List.range' a (L - a)).map u ++ built := by
        refine List.mem_append_left _ (List.mem_map.mpr ⟨b, ?_, rfl⟩)
        exact List.mem_range'.mpr ⟨b - a, by omega, by omega⟩
      have hbet1 : between f_cur.vertices (u a) (u b) =
          (List.range' (a + 1) (b - a - 1)).map u := by
        rw [← between_eq_of_cong hd_fcur hcong ((cong_mem hcong).mpr hua_mem)
          ((cong_mem hcong).mpr hub_mem)]
        exact (between_arc_append hab hbL hnd_vs).1
      have hbet2 : between f_cur.vertices (u b) (u a) =
          (List.range' (b + 1) (L - b - 1)).map u ++ built := by
        rw [← between_eq_of_cong hd_fcur hcong ((cong_mem hcong).mpr hub_mem)
          ((cong_mem hcong).mpr hua_mem)]
        exact (between_arc_append hab hbL hnd_vs).2
      have hf1_eq : f₁ = Face.mk (ws.reverse ++ (List.range' a (b - a + 1)).map u) false := by
        have harc : [u a] ++ (List.range' (a + 1) (b - a - 1)).map u ++ [u b] =
            (List.range' a (b - a + 1)).map u := by
          have hr1 : List.range' a (b - a + 1) =
              a :: (List.range' (a + 1) (b - a - 1) ++ [b]) := by
            have hlen : b - a + 1 = 1 + ((b - a - 1) + 1) := by omega
            conv_lhs => rw [hlen, ← List.range'_append, ← List.range'_append]
            simp only [List.range'_one, List.singleton_append, Nat.one_mul]
            have hadd : a + 1 + (b - a - 1) = b := by omega
            rw [hadd]
          rw [hr1]; simp
        simp only [f₁, splitFace, split_face, hbet1, harc]
      have hf2_eq : f₂ = Face.mk
          ((List.range' b (L - b)).map u ++ (built ++ u a :: ws)) false := by
        have htail : [u b] ++ (List.range' (b + 1) (L - b - 1)).map u =
            (List.range' b (L - b)).map u := by
          have hr2 : List.range' b (L - b) = b :: List.range' (b + 1) (L - b - 1) := by
            have hlen : L - b = 1 + (L - b - 1) := by omega
            conv_lhs => rw [hlen, ← List.range'_append]
            simp
          rw [hr2]; simp
        simp only [f₂, splitFace, split_face, hbet2]
        congr 1
        rw [← List.append_assoc, ← List.append_assoc, htail]
        simp [List.append_assoc]
      have hnd_vs2 : ((List.range' b (L - b)).map u ++ (built ++ u a :: ws)).Nodup := by
        have hsub : ((List.range' b (L - b)).map u ++ (built ++ [u a])).Nodup := by
          have hrot : cong ((List.range' a (L - a)).map u ++ built)
              ((List.range' (a + 1) (L - (a + 1))).map u ++ (built ++ [u a])) := by
            rw [hdecomp_a]
            simp only [List.map_cons, List.cons_append]
            refine ⟨1, ?_⟩
            rw [List.rotate_cons_succ, List.rotate_zero, List.append_assoc]
          have hnd_rot : ((List.range' (a + 1) (L - (a + 1))).map u ++ (built ++ [u a])).Nodup :=
            (cong_distinct hrot).mp hnd_vs
          have hsp : List.range' (a + 1) (L - (a + 1)) =
              List.range' (a + 1) (b - a - 1) ++ List.range' b (L - b) := by
            have hlen : L - (a + 1) = (b - a - 1) + (L - b) := by omega
            conv_lhs => rw [hlen, ← List.range'_append]
            simp only [Nat.one_mul]
            have hadd : a + 1 + (b - a - 1) = b := by omega
            rw [hadd]
          rw [hsp, List.map_append, List.append_assoc] at hnd_rot
          exact (List.nodup_append.mp hnd_rot).2.1
        have hws_nd : ws.Nodup := List.nodup_range'
        have hdisj : ∀ x ∈ (List.range' b (L - b)).map u ++ (built ++ [u a]),
            ∀ y ∈ ws, x ≠ y := by
          intro x hx y hy heq
          have hx_old : x ∈ (List.range' a (L - a)).map u ++ built := by
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with h1 | h2 | rfl
            · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h1
              rw [List.mem_range'] at hk
              refine List.mem_append_left _ (List.mem_map.mpr ⟨k, ?_, rfl⟩)
              exact List.mem_range'.mpr ⟨k - a, by omega, by omega⟩
            · exact List.mem_append_right _ h2
            · exact hua_mem
          have hx_lt : x < g.countVertices := hlt_vs x hx_old
          obtain ⟨j, _, hy_eq⟩ := List.mem_range'.mp hy
          dsimp only [Vertex] at hx_lt hy_eq heq
          omega
        have hrearr : (List.range' b (L - b)).map u ++ (built ++ u a :: ws) =
            ((List.range' b (L - b)).map u ++ (built ++ [u a])) ++ ws := by
          simp [List.append_assoc]
        rw [hrearr]
        exact List.nodup_append.mpr ⟨hsub, hws_nd, hdisj⟩
      have hlt_vs2 : ∀ v ∈ (List.range' b (L - b)).map u ++ (built ++ u a :: ws),
          v < g₁.countVertices := by
        intro v hv
        rw [hcnt1]
        simp only [List.mem_append, List.mem_cons] at hv
        rcases hv with h1 | h2 | rfl | h3
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h1
          obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hk
          have hmem : u (b + 1 * i) ∈ (List.range' a (L - a)).map u ++ built :=
            List.mem_append_left _ (List.mem_map.mpr ⟨b + 1 * i,
              List.mem_range'.mpr ⟨b + i - a, by omega, by omega⟩, rfl⟩)
          have hlt' := hlt_vs _ hmem
          exact Nat.lt_of_lt_of_le hlt' (Nat.le_add_right _ _)
        · exact Nat.lt_of_lt_of_le (hlt_vs v (List.mem_append_right _ h2)) (Nat.le_add_right _ _)
        · exact Nat.lt_of_lt_of_le (hlt_vs (u a) hua_mem) (Nat.le_add_right _ _)
        · obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp h3
          dsimp only [Vertex]; omega
      have hf2_edge : (u (L - 1), u 0) ∈ f₂.edges := by
        rw [hf2_eq]
        exact edge_last_zero_mem hbL hhead hnd_vs2
      have hf1_no_edge : (u (L - 1), u 0) ∉ f₁.edges := by
        rw [hf1_eq]
        intro ⟨hmem_last, hnv_last⟩
        have huL_lt := hlt_vs (u (L - 1)) (List.mem_append_left _ (List.mem_map.mpr ⟨L - 1,
          List.mem_range'.mpr ⟨L - 1 - a, by omega, by omega⟩, rfl⟩))
        have hb_eq : b = L - 1 := by
          simp only [List.mem_append, List.mem_reverse, List.mem_map] at hmem_last
          rcases hmem_last with hws | ⟨k, hk, hku⟩
          · obtain ⟨j, _, hj⟩ := List.mem_range'.mp hws
            have : g.countVertices ≤ u (L - 1) := by rw [hj]; exact Nat.le_add_right _ _
            exact absurd huL_lt (Nat.not_lt.mpr this)
          · rw [List.mem_range'] at hk
            have keq := hu_inj k (by omega) (L - 1) (by omega) hku
            omega
        have harc_nd : (ws.reverse ++ (List.range' a (b - a + 1)).map u).Nodup := by
          have h1 : ((List.range' a (b - a + 1)).map u).Nodup := by
            have hsp : List.range' a (L - a) =
                List.range' a (b - a + 1) ++ List.range' (b + 1) (L - b - 1) := by
              have hlen : L - a = (b - a + 1) + (L - b - 1) := by omega
              conv_lhs => rw [hlen, ← List.range'_append]
              simp only [Nat.one_mul]
              have hadd : a + (b - a + 1) = b + 1 := by omega
              rw [hadd]
            have hsub := (List.nodup_append.mp hnd_vs).1
            rw [hsp, List.map_append] at hsub
            exact (List.nodup_append.mp hsub).1
          have h2 : ws.reverse.Nodup := List.nodup_reverse.mpr List.nodup_range'
          refine List.nodup_append.mpr ⟨h2, h1, ?_⟩
          intro x hx y hy heq
          obtain ⟨j, _, rfl⟩ := List.mem_range'.mp (List.mem_reverse.mp hx)
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
          rw [List.mem_range'] at hk
          have hmem_k : u k ∈ (List.range' a (L - a)).map u ++ built :=
            List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range'.mpr ⟨k - a, by omega, by omega⟩, rfl⟩)
          have hlt' := hlt_vs _ hmem_k
          have hge' : g.countVertices ≤ u k := by rw [← heq]; exact Nat.le_add_right _ _
          exact absurd hlt' (Nat.not_lt.mpr hge')
        have hlast_f1 : (ws.reverse ++ (List.range' a (b - a + 1)).map u).getLast! = u (L - 1) := by
          have hr : List.range' a (b - a + 1) = List.range' a (b - a) ++ [b] := by
            conv_lhs => rw [← List.range'_append]
            simp only [List.range'_one, Nat.one_mul]
            have hadd : a + (b - a) = b := by omega
            rw [hadd]
          rw [hr, List.map_append, List.map_singleton, ← List.append_assoc,
              getLast!_concat, hb_eq]
        have hnv_eq : nextElem (ws.reverse ++ (List.range' a (b - a + 1)).map u)
            (ws.reverse ++ (List.range' a (b - a + 1)).map u).head! (u (L - 1)) =
            (ws.reverse ++ (List.range' a (b - a + 1)).map u).head! := by
          rw [← hlast_f1]
          exact nextElem_last harc_nd
        have hhd_eq : (ws.reverse ++ (List.range' a (b - a + 1)).map u).head! = u 0 := by
          exact hnv_eq.symm.trans hnv_last
        cases hm : m with
        | zero =>
          subst hm
          simp only [ws, List.range'_zero, List.reverse_nil, List.nil_append] at hhd_eq
          have hhd_arc : ((List.range' a (b - a + 1)).map u).head! = u a := by
            have h1 : List.range' a (b - a + 1) = a :: List.range' (a + 1) (b - a) := by
              have hlen : b - a + 1 = 1 + (b - a) := by omega
              conv_lhs => rw [hlen, ← List.range'_append]
              simp
            rw [h1]; simp
          rw [hhd_arc] at hhd_eq
          have ha0 : a = 0 := hu_inj a ha 0 (by omega) hhd_eq
          have hrest_nil : rest = [] := by
            cases rest with
            | nil => rfl
            | cons _ _ => have := hval.2.1; omega
          have hbuilt_nil : built = [] := by
            rcases hhead with ⟨hb0, _⟩ | ⟨t, hbt⟩
            · exact hb0
            · exfalso
              have h0_left : u 0 ∈ (List.range' a (L - a)).map u := by
                rw [ha0]
                exact List.mem_map.mpr ⟨0, List.mem_range'.mpr ⟨0, by omega, rfl⟩, rfl⟩
              have h0_right : u 0 ∈ built := by rw [hbt]; simp
              exact (List.nodup_append.mp hnd_vs).2.2 _ h0_left _ h0_right rfl
          rw [hrest_nil, hbuilt_nil] at hlen_tot
          simp at hlen_tot
        | succ k =>
          have hws_ne : ws.reverse ≠ [] := by
            intro hnil
            have := congrArg List.length hnil
            simp [ws, hm] at this
          have hhd_mem : (ws.reverse ++ (List.range' a (b - a + 1)).map u).head! ∈ ws.reverse := by
            cases hwr : ws.reverse with
            | nil => exact absurd hwr hws_ne
            | cons z zs => simp
          rw [hhd_eq] at hhd_mem
          obtain ⟨j, _, hj⟩ := List.mem_range'.mp (List.mem_reverse.mp hhd_mem)
          have hu0_lt : u 0 < g.countVertices := by
            rcases hhead with ⟨_, ha0⟩ | ⟨t, hbt⟩
            · subst ha0; exact hlt_vs _ hua_mem
            · exact hlt_vs _ (List.mem_append_right _ (by rw [hbt]; simp))
          have hge' : g.countVertices ≤ u 0 := by rw [hj]; exact Nat.le_add_right _ _
          exact absurd hu0_lt (Nat.not_lt.mpr hge')
      have hf2_ne_fcur : f₂ ≠ f_cur := by
        intro heq
        by_cases hm0 : m = 0
        · have hab2 : a + 1 < b := by
            by_contra hc; exact hskip ⟨hm0, by omega⟩
          have hmem_fcur : u (a + 1) ∈ f_cur.vertices := by
            refine (cong_mem hcong).mpr (List.mem_append_left _ (List.mem_map.mpr ⟨a + 1, ?_, rfl⟩))
            exact List.mem_range'.mpr ⟨1, by omega, by omega⟩
          rw [← heq, hf2_eq] at hmem_fcur
          simp only [ws, hm0, List.range'_zero, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at hmem_fcur
          rcases hmem_fcur with h1 | h2 | h3
          · obtain ⟨k, hk, hku⟩ := List.mem_map.mp h1
            rw [List.mem_range'] at hk
            have := hu_inj k (by omega) (a + 1) (by omega) hku; omega
          · have h1_in : u (a + 1) ∈ (List.range' a (L - a)).map u :=
              List.mem_map.mpr ⟨a + 1, List.mem_range'.mpr ⟨1, by omega, by omega⟩, rfl⟩
            exact (List.nodup_append.mp hnd_vs).2.2 _ h1_in _ h2 rfl
          · have := hu_inj (a + 1) (by omega) a ha h3; omega
        · have hmem_new : g.countVertices ∈ f₂.vertices := by
            rw [hf2_eq]
            refine List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ ?_))
            exact List.mem_range'.mpr ⟨0, by omega, by omega⟩
          rw [heq] at hmem_new
          have hlt' : g.countVertices < g.countVertices := hlt_vs _ ((cong_mem hcong).mp hmem_new)
          omega
      have hf2_notin_g : f₂ ∉ g.faces := by
        intro hmem
        exact hedg_disj f₂ hmem hf2_ne_fcur hf2_edge
      have hf1_ne_f2 : f₁ ≠ f₂ := fun e => hf1_no_edge (e ▸ hf2_edge)
      obtain ⟨hcnt_rep, hmem_rep⟩ := count_replace_singleton hcnt_f hf2_notin_g
      have hcnt_f2 : g₁.faces.count f₂ = 1 := by
        rw [hfaces1, List.count_append, hcnt_rep]
        have hc0 : [f₁].count f₂ = 0 := List.count_eq_zero.mpr (by simp [hf1_ne_f2.symm])
        omega
      have hedg_disj1 : ∀ f' ∈ g₁.faces, f' ≠ f₂ → (u (L - 1), u 0) ∉ f'.edges := by
        intro f' hf' hne
        rw [hfaces1, List.mem_append, hmem_rep, List.mem_singleton] at hf'
        rcases hf' with (rfl | ⟨hf'g, hne_c⟩) | rfl
        · exact absurd rfl hne
        · exact hedg_disj f' hf'g hne_c
        · exact hf1_no_edge
      have hlen2 : 2 ≤ (built ++ u a :: ws).length + (rest.map (fun s => s.1 + 1)).sum := by
        simp only [List.length_append, List.length_cons, List.length_range', ws]
        simp only [List.map_cons, List.sum_cons] at hlen_tot
        omega
      have hrec := ih g₁ f₂ b (built ++ u a :: ws) hbL hrest_last hrest_val hlen2
        (Or.inr hhead_next) hcnt_f2 (by simp [hf2_eq]) hedg_disj1 hlt_vs2 hnd_vs2
        (by rw [hf2_eq]; exact cong_refl _)
      obtain ⟨hrcnt, hrfwd, hrbwd_g1, hrbwd_res, hrfnew⟩ := hrec
      simp only [planNewCount, planResidFaces, hcond_plan, Bool.false_eq_true, ↓reduceIte,
        planFinalVerts]
      rw [hcnt1] at hrcnt hrfwd hrbwd_res hrfnew
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · intro f' hf'
        rcases hrfwd f' hf' with ⟨hf'1, hnef2⟩ | hres | hfin
        · rw [hfaces1, List.mem_append, hmem_rep, List.mem_singleton] at hf'1
          rcases hf'1 with (rfl | ⟨hf'g, hnec⟩) | rfl
          · exact absurd rfl hnef2
          · exact Or.inl ⟨hf'g, hnec⟩
          · exact Or.inr (Or.inl (by rw [hf1_eq]; exact List.mem_cons_self))
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ hres))
        · exact Or.inr (Or.inr (by simpa [List.append_assoc] using hfin))
      · intro f' hf' hnec
        have hf'1 : f' ∈ g₁.faces := by
          rw [hfaces1, List.mem_append, hmem_rep]
          exact Or.inl (Or.inr ⟨hf', hnec⟩)
        have hnef2 : f' ≠ f₂ := fun e => hf2_notin_g (e ▸ hf')
        exact hrbwd_g1 f' hf'1 hnef2
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · have hf1_in : f₁ ∈ g₁.faces := by rw [hfaces1]; simp
          rw [← hf1_eq]
          exact hrbwd_g1 f₁ hf1_in hf1_ne_f2
        · exact hrbwd_res r hr'
      · obtain ⟨F_new, hFn_mem, hFn_fin, hFn_cong⟩ := hrfnew
        exact ⟨F_new, hFn_mem, hFn_fin, by simpa [List.append_assoc] using hFn_cong⟩

/-- Top-level exact specification of `subdivFace g f (indexToVertexList f v (enumOfPlan steps))`. -/
theorem subdivFace_plan_spec {g : Graph} {f : Face} {v : Vertex} {steps : List (Nat × Nat)}
    (pl : inv g) (hf : f ∈ nonFinals g) (hv : v ∈ f.vertices)
    (hval : ValidPlan f.vertices.length 0 steps) (hlen : 3 ≤ planLen steps) :
    let u := fun k => f.nextVertices k v
    let g' := subdivFace g f (indexToVertexList f v (enumOfPlan steps))
    g'.countVertices = g.countVertices + planNewCount steps ∧
    (∀ f' ∈ g'.faces,
      (f' ∈ g.faces ∧ f' ≠ f) ∨
      f' ∈ planResidFaces u g.countVertices 0 steps ∨
      (f'.isFinal = true ∧
        cong f'.vertices (planFinalVerts u g.countVertices 0 steps))) ∧
    (∀ f' ∈ g.faces, f' ≠ f → f' ∈ g'.faces) ∧
    (∀ r ∈ planResidFaces u g.countVertices 0 steps, r ∈ g'.faces) ∧
    (∃ F_new ∈ g'.faces, F_new.isFinal = true ∧
      cong F_new.vertices (planFinalVerts u g.countVertices 0 steps)) := by
  have hfg : f ∈ g.faces := (List.mem_filter.mp hf).1
  have hnf : f.isFinal = false := by
    have := (List.mem_filter.mp hf).2
    simpa [Face.final] using this
  have hmgp := inv_mgp pl
  have hd : f.vertices.Nodup := minGraphProps3 hmgp hfg
  have hL : 3 ≤ f.vertices.length := mgp_vertices3 hmgp hfg
  set u : Nat → Vertex := fun k => f.nextVertices k v
  have hu_inj : ∀ i < f.vertices.length, ∀ j < f.vertices.length, u i = u j → i = j :=
    fun i hi j hj heq => nextVertices_inj hd hv hi hj heq
  -- Express `indexToVertexList f v (enumOfPlan steps)` via `hideDupsRec_map_enumOfPlanAux`
  obtain ⟨mid, hmid_eq, hmid_bound, _, _⟩ := enumOfPlanAux_props hL hval
  have haux_lt : ∀ x ∈ enumOfPlanAux 0 steps, x < f.vertices.length := by
    intro x hx
    rw [hmid_eq, List.mem_append, List.mem_singleton] at hx
    rcases hx with hm | rfl
    · have := (hmid_bound x hm).2; omega
    · omega
  have hvos : indexToVertexList f v (enumOfPlan steps) =
      some (u 0) :: steps.flatMap (fun s => List.replicate s.1 none ++ [some (u s.2)]) := by
    unfold indexToVertexList enumOfPlan
    simp only [List.map_cons, hideDups]
    congr 1
    exact hideDupsRec_map_enumOfPlanAux hu_inj (by omega) haux_lt hval.strictlyInc
  have hsubdiv_eq : subdivFace g f (indexToVertexList f v (enumOfPlan steps)) =
      subdivFace' g f (u 0) 0 (steps.flatMap (fun s => List.replicate s.1 none ++ [some (u s.2)])) := by
    unfold subdivFace
    rw [hvos]
    rfl
  have hcong0 : cong f.vertices ((List.range' 0 (f.vertices.length - 0)).map u ++ []) := by
    simp only [Nat.sub_zero, List.append_nil]
    exact cong_map_nextVertices_range hd hv
  have hnd0 : ((List.range' 0 (f.vertices.length - 0)).map u ++ []).Nodup :=
    (cong_distinct hcong0).mp hd
  have hlt0 : ∀ x ∈ (List.range' 0 (f.vertices.length - 0)).map u ++ [], x < g.countVertices := by
    intro x hx
    exact minGraphProps9' hmgp hfg ((cong_mem hcong0).mpr hx)
  have hcnt_f : g.faces.count f = 1 :=
    (List.count_eq_one_of_mem (minGraphProps11' hmgp) hfg)
  have hedg_disj : ∀ f' ∈ g.faces, f' ≠ f → (u (f.vertices.length - 1), u 0) ∉ f'.edges := by
    intro f' hf' hne hed
    have hf_edge : (u (f.vertices.length - 1), u 0) ∈ f.edges := by
      have hlast : u (f.vertices.length - 1) = f.prevVertex v :=
        nextVertices_last_eq_prev hd hv (by omega)
      have hmem_p : f.prevVertex v ∈ f.vertices := by
        have h1 : f.prevVertex v ∈ f.vertices.getLast! :: f.vertices.reverse := nextElem_in
        rcases List.mem_cons.mp h1 with hgl | hrev
        · rw [hgl]; exact getLast!_mem (mgp_vertices_nonempty hmgp hfg)
        · exact List.mem_reverse.mp hrev
      refine ⟨hlast ▸ hmem_p, ?_⟩
      rw [hlast]
      exact nextElem_prevElem hd hv
    exact hmgp.2.2.2.2.2.2.2.1 f hfg f' hf' hne.symm _ hf_edge hed
  have hlen_tot : 2 ≤ ([] : List Vertex).length + (steps.map (fun s => s.1 + 1)).sum := by
    unfold planLen at hlen
    simp only [List.length_nil, Nat.zero_add]
    omega
  have hspec := subdivFace'_plan_spec hL hu_inj steps g f 0 [] (by omega)
    (fun hnil => by rw [hnil] at hval; simp [ValidPlan] at hval)
    (fun _ => hval) hlen_tot (Or.inl ⟨rfl, rfl⟩) hcnt_f hnf hedg_disj hlt0 hnd0 hcong0
  simpa only [hsubdiv_eq, List.nil_append] using hspec

/-! ### Plan Reversal (for Mirror `PartialIso` Simulation) -/

/-- Convert a segment plan into explicit `(a, b, m)` triples. -/
def planTriples : Nat → List (Nat × Nat) → List (Nat × Nat × Nat)
  | _, [] => []
  | a, (m, b) :: rest => (a, b, m) :: planTriples b rest

/-- Reverse a segment plan on an `L`-gon: segment `(a, b, m)` becomes `(L - 1 - b, L - 1 - a, m)`. -/
def revPlanAux (L : Nat) (a : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (m, b) :: rest => revPlanAux L b rest ++ [(m, L - 1 - a)]

def revPlan (L : Nat) (steps : List (Nat × Nat)) : List (Nat × Nat) :=
  revPlanAux L 0 steps

theorem revPlanAux_props {L : Nat} :
    ∀ (steps : List (Nat × Nat)) (a : Nat),
      ValidPlan L a steps →
      planNewCount (revPlanAux L a steps) = planNewCount steps ∧
      (revPlanAux L a steps).map (fun s => s.1 + 1) = (steps.map (fun s => s.1 + 1)).reverse := by
  intro steps
  induction steps with
  | nil => intro _ h; simp [ValidPlan] at h
  | cons s rest ih =>
    obtain ⟨m, b⟩ := s
    intro a hval
    cases rest with
    | nil => simp [revPlanAux, planNewCount]
    | cons s' rest' =>
      obtain ⟨hnc, hmap⟩ := ih b hval.2.2
      have hnc_app : ∀ l1 l2, planNewCount (l1 ++ l2) = planNewCount l1 + planNewCount l2 := by
        intro l1 l2; induction l1 with
        | nil => simp [planNewCount]
        | cons x xs ihl => simp [planNewCount, ihl, Nat.add_assoc]
      rw [revPlanAux, hnc_app, List.map_append, List.map_singleton, List.map_cons, List.reverse_cons]
      rw [planNewCount, planNewCount, planNewCount, Nat.add_zero]
      exact ⟨by omega, by rw [hmap]⟩

/-- Generalized validity of `revPlanAux` for any suffix ending at `L - 1`. -/
theorem revPlanAux_valid {L : Nat} :
    ∀ (steps : List (Nat × Nat)) (a : Nat) (tail : List (Nat × Nat)),
      ValidPlan L a steps →
      (tail = [] → a = 0) →
      (tail ≠ [] → ValidPlan L (L - 1 - a) tail ∧ a ≥ 1) →
      ValidPlan L 0 (revPlanAux L a steps ++ tail) := by
  intro steps
  induction steps with
  | nil => intro _ _ h; simp [ValidPlan] at h
  | cons s rest ih =>
    obtain ⟨m, b⟩ := s
    intro a tail hval htail0 htail_ne
    cases rest with
    | nil =>
      obtain ⟨hab, rfl⟩ := hval
      simp only [revPlanAux, List.nil_append, List.singleton_append]
      cases tail with
      | nil =>
        have ha0 := htail0 rfl
        subst ha0
        exact ⟨by omega, by omega⟩
      | cons t ts =>
        obtain ⟨hvt, ha1⟩ := htail_ne (List.cons_ne_nil _ _)
        exact ⟨by omega, by omega, hvt⟩
    | cons s' rest' =>
      obtain ⟨hab, hb_le, hval'⟩ := hval
      rw [revPlanAux, List.append_assoc, List.singleton_append]
      refine ih b ((m, L - 1 - a) :: tail) hval' (fun h => by cases h) ?_
      intro _
      refine ⟨?_, by omega⟩
      cases tail with
      | nil =>
        have ha0 := htail0 rfl
        subst ha0
        exact ⟨by omega, by omega⟩
      | cons t ts =>
        obtain ⟨hvt, ha1⟩ := htail_ne (List.cons_ne_nil _ _)
        exact ⟨by omega, by omega, hvt⟩

theorem revPlan_valid {L : Nat} {steps : List (Nat × Nat)} (hval : ValidPlan L 0 steps) :
    ValidPlan L 0 (revPlan L steps) := by
  simpa [revPlan] using revPlanAux_valid steps 0 [] hval (fun _ => rfl) (fun h => absurd rfl h)

theorem revPlan_len {L : Nat} {steps : List (Nat × Nat)} (hval : ValidPlan L 0 steps) :
    planLen (revPlan L steps) = planLen steps := by
  unfold planLen revPlan
  rw [(revPlanAux_props steps 0 hval).2, List.sum_reverse]

theorem revPlan_newCount {L : Nat} {steps : List (Nat × Nat)} (hval : ValidPlan L 0 steps) :
    planNewCount (revPlan L steps) = planNewCount steps :=
  (revPlanAux_props steps 0 hval).1

theorem planChords_append :
    ∀ (a : Nat) (l1 l2 : List (Nat × Nat)),
      planChords a (l1 ++ l2) =
        planChords a l1 ++ planChords (match l1.getLast? with | none => a | some s => s.2) l2 := by
  intro a l1
  induction l1 generalizing a with
  | nil => intro l2; simp [planChords]
  | cons s rest ih =>
    obtain ⟨m, b⟩ := s
    intro l2
    simp only [List.cons_append, planChords, List.append_assoc]
    congr 1
    rw [ih b l2]
    cases rest with
    | nil => simp
    | cons x xs =>
      have h1 : ((m, b) :: x :: xs).getLast? = (x :: xs).getLast? := by
        simp [List.getLast?_cons]
      rw [h1]
      cases hgl : (x :: xs).getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) (List.cons_ne_nil _ _)
      | some _ => rfl

theorem revPlanAux_last {L : Nat} :
    ∀ (steps : List (Nat × Nat)) (a : Nat),
      steps ≠ [] →
      (revPlanAux L a steps).getLast? = some (steps.head!.1, L - 1 - a) := by
  intro steps a hne
  cases steps with
  | nil => exact absurd rfl hne
  | cons s rest =>
    obtain ⟨m, b⟩ := s
    simp [revPlanAux]

theorem planChords_revPlanAux {L : Nat} :
    ∀ (steps : List (Nat × Nat)) (a : Nat),
      ValidPlan L a steps →
      planChords 0 (revPlanAux L a steps) =
        ((planChords a steps).map (fun p => (L - 1 - p.2, L - 1 - p.1))).reverse := by
  intro steps
  induction steps with
  | nil => intro _ h; simp [ValidPlan] at h
  | cons s rest ih =>
    obtain ⟨m, b⟩ := s
    intro a hval
    cases rest with
    | nil =>
      obtain ⟨_, rfl⟩ := hval
      simp only [revPlanAux, List.nil_append, planChords, List.append_nil]
      cases m <;> simp
    | cons s' rest' =>
      have hne : s' :: rest' ≠ [] := List.cons_ne_nil _ _
      rw [revPlanAux, planChords_append, revPlanAux_last (s' :: rest') b hne, ih b hval.2.2]
      simp only [planChords, List.append_nil, List.map_append, List.reverse_append]
      cases m <;> simp

/-- `planFinalVerts` under `revPlan`: exact reversal under `revBlockPerm`! -/
theorem planFinalVerts_append (u : Nat → Vertex) :
    ∀ (c a : Nat) (l1 l2 : List (Nat × Nat)),
      planFinalVerts u c a (l1 ++ l2) =
        (planFinalVerts u c a l1).dropLast ++
        planFinalVerts u (c + planNewCount l1)
          (match l1.getLast? with | none => a | some s => s.2) l2 := by
  intro c a l1
  induction l1 generalizing c a with
  | nil => intro l2; simp [planFinalVerts, planNewCount]
  | cons s rest ih =>
    obtain ⟨m, b⟩ := s
    intro l2
    simp only [List.cons_append, planFinalVerts, planNewCount]
    have hne : planFinalVerts u (c + m) b rest ≠ [] := by
      cases rest <;> simp [planFinalVerts]
    have hdrop : (u a :: (List.range' c m ++ planFinalVerts u (c + m) b rest)).dropLast =
        u a :: (List.range' c m ++ (planFinalVerts u (c + m) b rest).dropLast) := by
      rw [List.dropLast_cons_of_ne_nil (by simp [hne]), List.dropLast_append_of_ne_nil hne]
    rw [hdrop, ih (c + m) b l2, Nat.add_assoc]
    simp only [List.cons_append, List.append_assoc]
    cases rest with
    | nil => simp
    | cons x xs =>
      have h1 : ((m, b) :: x :: xs).getLast? = (x :: xs).getLast? := by
        simp [List.getLast?_cons]
      rw [h1]
      cases hgl : (x :: xs).getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) (List.cons_ne_nil _ _)
      | some _ => rfl

theorem planFinalVerts_revPlanAux {L n M : Nat} {u₁ u₂ : Nat → Vertex} {φ : Equiv.Perm Vertex}
    (hu : ∀ k < L, u₂ k = φ (u₁ (L - 1 - k)))
    (hu_lt : ∀ k < L, u₁ k < n)
    (hφ_id : ∀ v ≥ n, φ v = v) :
    ∀ (steps : List (Nat × Nat)) (a c : Nat),
      ValidPlan L a steps →
      n ≤ c → c + planNewCount steps ≤ n + M →
      let ψ := φ.trans (revBlockPerm n M)
      planFinalVerts u₂ (n + (n + M - (c + planNewCount steps))) 0 (revPlanAux L a steps) =
        ((planFinalVerts u₁ c a steps).map ψ).reverse := by
  intro steps
  induction steps with
  | nil => intro _ _ h; simp [ValidPlan] at h
  | cons s rest ih =>
    obtain ⟨m, b⟩ := s
    intro a c hval hc1 hc2
    let ψ := φ.trans (revBlockPerm n M)
    have hψ_old : ∀ k < L, ψ (u₁ k) = φ (u₁ k) := by
      intro k hk
      show revBlockPerm n M (φ (u₁ k)) = φ (u₁ k)
      have hlt : (φ (u₁ k) : Nat) < n := by
        by_contra hge
        have hge' : n ≤ (φ (u₁ k) : Nat) := Nat.le_of_not_lt hge
        have hfix : φ (φ (u₁ k)) = φ (u₁ k) := hφ_id (φ (u₁ k)) hge'
        have heq_u : φ (u₁ k) = u₁ k := φ.injective hfix
        have hlt_u : (u₁ k : Nat) < n := hu_lt k hk
        rw [heq_u] at hge'; exact absurd hlt_u (Nat.not_lt.mpr hge')
      exact revBlockPerm_lt hlt
    have hψ_new : ∀ v, n ≤ v → ψ v = revBlockPerm n M v := by
      intro v hv
      show revBlockPerm n M (φ v) = revBlockPerm n M v
      rw [hφ_id v hv]
    cases rest with
    | nil =>
      obtain ⟨hab, rfl⟩ := hval
      rw [revPlanAux, revPlanAux, List.nil_append]
      simp only [planNewCount, Nat.add_zero, planFinalVerts,
        List.cons_append, List.map_cons, List.map_append, List.reverse_cons,
        List.reverse_append, List.append_assoc]
      have hmap_ws : (List.range' c m).map ψ = (List.range' c m).map (revBlockPerm n M) := by
        refine List.map_congr_left ?_
        intro v hv
        obtain ⟨j, _, rfl⟩ := List.mem_range'.mp hv
        exact hψ_new _ (by omega)
      have h0 : u₂ 0 = ψ (u₁ (L - 1)) := by
        rw [hu 0 (by omega), hψ_old (L - 1) (by omega)]; simp
      have ha : u₂ (L - 1 - a) = ψ (u₁ a) := by
        rw [hu (L - 1 - a) (by omega), hψ_old a (by omega)]
        congr 2; omega
      change u₂ 0 :: (List.range' (n + (n + M - (c + m))) m ++ [u₂ (L - 1 - a)]) =
          ψ (u₁ (L - 1)) :: (((List.range' c m).map ψ).reverse ++ [ψ (u₁ a)])
      rw [hmap_ws, map_revBlockPerm_range' n M c m hc1 (by simpa [planNewCount] using hc2), h0, ha]
    | cons s' rest' =>
      obtain ⟨hab, hb_le, hval'⟩ := hval
      have hne : s' :: rest' ≠ [] := List.cons_ne_nil _ _
      have hc2' : c + m + planNewCount (s' :: rest') ≤ n + M := by
        rw [planNewCount] at hc2; omega
      rw [revPlanAux, planFinalVerts_append, revPlanAux_last (s' :: rest') b hne]
      have hnc_rev := (revPlanAux_props (s' :: rest') b hval').1
      have hstart_eq : n + (n + M - (c + planNewCount ((m, b) :: s' :: rest'))) =
          n + (n + M - ((c + m) + planNewCount (s' :: rest'))) := by
        rw [planNewCount]; omega
      have hrec := ih b (c + m) hval' (by omega) hc2'
      rw [hstart_eq, hrec, hnc_rev]
      have hmid_eq : n + (n + M - (c + m + planNewCount (s' :: rest'))) + planNewCount (s' :: rest') =
          n + (n + M - (c + m)) := by omega
      rw [hmid_eq]
      change (((planFinalVerts u₁ (c + m) b (s' :: rest')).map ψ).reverse).dropLast ++
          planFinalVerts u₂ (n + (n + M - (c + m))) (L - 1 - b) [(m, L - 1 - a)] =
          ((planFinalVerts u₁ c a ((m, b) :: s' :: rest')).map ψ).reverse
      simp only [planFinalVerts, List.cons_append, List.map_cons, List.map_append,
        List.reverse_cons, List.reverse_append, List.append_assoc]
      have hdrop_rev :
          (ψ (u₁ b) :: (List.map (⇑ψ) (List.range' (c + m) s'.1) ++
            List.map (⇑ψ) (planFinalVerts u₁ (c + m + s'.1) s'.2 rest'))).reverse.dropLast ++
          [ψ (u₁ b)] =
          (ψ (u₁ b) :: (List.map (⇑ψ) (List.range' (c + m) s'.1) ++
            List.map (⇑ψ) (planFinalVerts u₁ (c + m + s'.1) s'.2 rest'))).reverse := by
        rw [List.reverse_cons, List.dropLast_concat]
      have hb_eq : u₂ (L - 1 - b) = ψ (u₁ b) := by
        rw [hu (L - 1 - b) (by omega), hψ_old b (by omega)]
        congr 2; omega
      have ha_eq : u₂ (L - 1 - a) = ψ (u₁ a) := by
        rw [hu (L - 1 - a) (by omega), hψ_old a (by omega)]
        congr 2; omega
      have hmap_ws : (List.range' c m).map ψ = (List.range' c m).map (revBlockPerm n M) := by
        refine List.map_congr_left ?_
        intro v hv
        obtain ⟨j, _, rfl⟩ := List.mem_range'.mp hv
        exact hψ_new _ (by omega)
      rw [hmap_ws, map_revBlockPerm_range' n M c m hc1 (by omega)]
      rw [hb_eq, ha_eq]
      simp [List.append_assoc]

/-- Residual faces under `revPlan`: bijective correspondence via `FaceRel ψ true`! -/
theorem planResidFaces_append (u : Nat → Vertex) :
    ∀ (c a : Nat) (l1 l2 : List (Nat × Nat)),
      planResidFaces u c a (l1 ++ l2) =
        planResidFaces u c a l1 ++
        planResidFaces u (c + planNewCount l1)
          (match l1.getLast? with | none => a | some s => s.2) l2 := by
  intro c a l1
  induction l1 generalizing c a with
  | nil => intro l2; simp [planResidFaces, planNewCount]
  | cons s rest ih =>
    obtain ⟨m, b⟩ := s
    intro l2
    simp only [List.cons_append, planResidFaces, planNewCount]
    rw [ih (c + m) b l2, Nat.add_assoc]
    split <;>
    · cases rest with
      | nil => simp
      | cons x xs =>
        have h1 : ((m, b) :: x :: xs).getLast? = (x :: xs).getLast? := by
          simp [List.getLast?_cons]
        rw [h1]
        cases hgl : (x :: xs).getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) (List.cons_ne_nil _ _)
        | some _ => simp

theorem planResidFaces_revPlanAux {L n M : Nat} {u₁ u₂ : Nat → Vertex} {φ : Equiv.Perm Vertex}
    (hu : ∀ k < L, u₂ k = φ (u₁ (L - 1 - k)))
    (hu_lt : ∀ k < L, u₁ k < n)
    (hφ_id : ∀ v ≥ n, φ v = v) :
    ∀ (steps : List (Nat × Nat)) (a c : Nat),
      ValidPlan L a steps →
      n ≤ c → c + planNewCount steps ≤ n + M →
      let ψ := φ.trans (revBlockPerm n M)
      (∀ r₁ ∈ planResidFaces u₁ c a steps,
        ∃ r₂ ∈ planResidFaces u₂ (n + (n + M - (c + planNewCount steps))) 0 (revPlanAux L a steps),
          FaceRel ψ true r₁ r₂) ∧
      (∀ r₂ ∈ planResidFaces u₂ (n + (n + M - (c + planNewCount steps))) 0 (revPlanAux L a steps),
        ∃ r₁ ∈ planResidFaces u₁ c a steps,
          FaceRel ψ true r₁ r₂) := by
  intro steps
  induction steps with
  | nil => intro _ _ h; simp [ValidPlan] at h
  | cons s rest ih =>
    obtain ⟨m, b⟩ := s
    intro a c hval hc1 hc2
    let ψ := φ.trans (revBlockPerm n M)
    have hψ_old : ∀ k < L, ψ (u₁ k) = φ (u₁ k) := by
      intro k hk
      show revBlockPerm n M (φ (u₁ k)) = φ (u₁ k)
      have hlt : (φ (u₁ k) : Nat) < n := by
        by_contra hge
        have hge' : n ≤ (φ (u₁ k) : Nat) := Nat.le_of_not_lt hge
        have hfix : φ (φ (u₁ k)) = φ (u₁ k) := hφ_id (φ (u₁ k)) hge'
        have heq_u : φ (u₁ k) = u₁ k := φ.injective hfix
        have hlt_u : (u₁ k : Nat) < n := hu_lt k hk
        rw [heq_u] at hge'; exact absurd hlt_u (Nat.not_lt.mpr hge')
      exact revBlockPerm_lt hlt
    have hψ_new : ∀ v, n ≤ v → ψ v = revBlockPerm n M v := by
      intro v hv
      show revBlockPerm n M (φ v) = revBlockPerm n M v
      rw [hφ_id v hv]
    -- Helper: the single residual face for segment `(a, b, m)` maps to `(L - 1 - b, L - 1 - a, m)`!
    have hseg_rel : ∀ (hab : a < b) (hbL : b < L) (hcm : c + m ≤ n + M),
        FaceRel ψ true
          (Face.mk ((List.range' c m).reverse ++ (List.range' a (b - a + 1)).map u₁) false)
          (Face.mk ((List.range' (n + (n + M - (c + m))) m).reverse ++
            (List.range' (L - 1 - b) ((L - 1 - a) - (L - 1 - b) + 1)).map u₂) false) := by
      intro hab hbL hcm
      refine ⟨rfl, ?_⟩
      simp only [↓reduceIte, List.map_append, List.map_reverse, List.reverse_append,
        List.reverse_reverse]
      have hmap_ws : (List.range' c m).map ψ = (List.range' c m).map (revBlockPerm n M) := by
        refine List.map_congr_left ?_
        intro v hv; obtain ⟨j, _, rfl⟩ := List.mem_range'.mp hv
        exact hψ_new _ (by omega)
      have hws_eq : (List.range' c m).map ψ =
          (List.range' (n + (n + M - (c + m))) m).reverse := by
        rw [hmap_ws]
        have := congrArg List.reverse (map_revBlockPerm_range' n M c m hc1 hcm)
        simpa using this
      have harc_eq : (((List.range' a (b - a + 1)).map u₁).map ψ).reverse =
          (List.range' (L - 1 - b) ((L - 1 - a) - (L - 1 - b) + 1)).map u₂ := by
        apply List.ext_getElem
        · simp; omega
        · intro i hi1 hi2
          rw [List.getElem_reverse, List.getElem_map, List.getElem_map, List.getElem_map,
              List.getElem_range', List.getElem_range']
          simp only [List.length_map, List.length_range'] at hi2 ⊢
          rw [hu _ (by omega), hψ_old _ (by omega)]
          congr 2; omega
      rw [hws_eq, harc_eq]
      -- `A ++ B` is congruent to `B ++ A`!
      set A := (List.range' (L - 1 - b) ((L - 1 - a) - (L - 1 - b) + 1)).map u₂
      set B := (List.range' (n + (n + M - (c + m))) m).reverse
      refine ⟨A.length, ?_⟩
      rw [List.rotate_eq_drop_append_take (by simp)]
      simp
    cases rest with
    | nil =>
      obtain ⟨hab, rfl⟩ := hval
      rw [revPlanAux, revPlanAux, List.nil_append]
      simp only [planNewCount, Nat.add_zero, planResidFaces]
      have hcond_eq : (m == 0 && L - 1 == a + 1) = (m == 0 && L - 1 - a == 0 + 1) := by
        cases m with
        | zero =>
          by_cases h : L - 1 = a + 1
          · have h2 : L - 1 - a = 1 := by omega
            simp [h]
          · have h2 : L - 1 - a ≠ 1 := by omega
            simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h2]
        | succ _ => simp
      rw [hcond_eq]
      split
      · simp
      · have hr := hseg_rel hab (by omega) (by simpa [planNewCount] using hc2)
        have hsub0 : L - 1 - (L - 1) = 0 := Nat.sub_self _
        have hr' : FaceRel ψ true
            (Face.mk ((List.range' c m).reverse ++ (List.range' a (L - 1 - a + 1)).map u₁) false)
            (Face.mk ((List.range' (n + (n + M - (c + m))) m).reverse ++
              (List.range' 0 (L - 1 - a - 0 + 1)).map u₂) false) := by
          simpa only [hsub0] using hr
        constructor
        · intro r₁ hr₁
          rcases List.mem_singleton.mp hr₁ with rfl
          exact ⟨_, List.mem_singleton_self _, hr'⟩
        · intro r₂ hr₂
          rcases List.mem_singleton.mp hr₂ with rfl
          exact ⟨_, List.mem_singleton_self _, hr'⟩
    | cons s' rest' =>
      obtain ⟨hab, hb_le, hval'⟩ := hval
      have hne : s' :: rest' ≠ [] := List.cons_ne_nil _ _
      have hc2' : c + m + planNewCount (s' :: rest') ≤ n + M := by
        rw [planNewCount] at hc2; omega
      rw [revPlanAux, planResidFaces_append, revPlanAux_last (s' :: rest') b hne]
      have hnc_rev := (revPlanAux_props (s' :: rest') b hval').1
      have hstart_eq : n + (n + M - (c + planNewCount ((m, b) :: s' :: rest'))) =
          n + (n + M - ((c + m) + planNewCount (s' :: rest'))) := by
        rw [planNewCount]; omega
      have hmid_eq : n + (n + M - (c + m + planNewCount (s' :: rest'))) + planNewCount (s' :: rest') =
          n + (n + M - (c + m)) := by omega
      obtain ⟨ih_fwd, ih_bwd⟩ := ih b (c + m) hval' (by omega) hc2'
      rw [hstart_eq, hnc_rev, hmid_eq]
      have hcond_eq : (m == 0 && b == a + 1) = (m == 0 && L - 1 - a == (L - 1 - b) + 1) := by
        cases m with
        | zero =>
          by_cases h : b = a + 1
          · have h2 : L - 1 - a = L - 1 - b + 1 := by omega
            simp [h, h2]
          · have h2 : L - 1 - a ≠ L - 1 - b + 1 := by omega
            simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h2]
        | succ _ => simp
      dsimp only
      have hlhs_unfold : planResidFaces u₁ c a ((m, b) :: s' :: rest') =
          if (m == 0 && b == a + 1) = true then planResidFaces u₁ (c + m) b (s' :: rest')
          else Face.mk ((List.range' c m).reverse ++ (List.range' a (b - a + 1)).map u₁) false ::
            planResidFaces u₁ (c + m) b (s' :: rest') := rfl
      have hrhs_unfold : planResidFaces u₂ (n + (n + M - (c + m))) (L - 1 - b) [(m, L - 1 - a)] =
          if (m == 0 && L - 1 - a == (L - 1 - b) + 1) = true then []
          else [Face.mk ((List.range' (n + (n + M - (c + m))) m).reverse ++
            (List.range' (L - 1 - b) ((L - 1 - a) - (L - 1 - b) + 1)).map u₂) false] := rfl
      rw [hlhs_unfold, hrhs_unfold, ← hcond_eq]
      split
      · simp only [List.append_nil]
        exact ⟨ih_fwd, ih_bwd⟩
      · have hr := hseg_rel hab (by omega) (by omega)
        constructor
        · intro r₁ hr₁
          rcases List.mem_cons.mp hr₁ with rfl | hr₁'
          · exact ⟨_, List.mem_append_right _ List.mem_cons_self, hr⟩
          · obtain ⟨r₂, hr₂, hrel⟩ := ih_fwd r₁ hr₁'
            exact ⟨r₂, List.mem_append_left _ hr₂, hrel⟩
        · intro r₂ hr₂
          rcases List.mem_append.mp hr₂ with hr₂' | hr₂s
          · obtain ⟨r₁, hr₁, hrel⟩ := ih_bwd r₂ hr₂'
            exact ⟨r₁, List.mem_cons_of_mem _ hr₁, hrel⟩
          · rcases List.mem_singleton.mp hr₂s with rfl
            exact ⟨_, List.mem_cons_self, hr⟩

/-! ### Property (P1): `PartialIso` Simulation of `next_plane0 p` -/

/-- Single-step `PartialIso` simulation of `next_plane0 p` (BOTH `mirror = false` and `mirror = true`!). -/
theorem PartialIso_next_plane0_step {p : Nat} {H₁ H₂ H₁' : Graph}
    (pl₁ : inv H₁) (pl₂ : inv H₂) (hiso : PartialIso H₁ H₂)
    (hstep : H₁' ∈ next_plane0 p H₁) :
    ∃ H₂' ∈ next_plane0 p H₂, PartialIso H₁' H₂' := by
  obtain ⟨φ₀, m, hw₀⟩ := hiso
  -- Normalize `φ₀` to `φ` fixing all `v ≥ H₁.countVertices`
  let n := H₁.countVertices
  have hn_eq : H₂.countVertices = n := hw₀.count_eq.symm
  let φ : Equiv.Perm Vertex := restrictPerm n φ₀ (fun v hv => by
    have hlt := hw₀.maps_lt v hv
    rw [hn_eq] at hlt; exact hlt)
  have hφ_lt : ∀ v < n, φ v = φ₀ v := fun v hv => restrictPerm_lt hv
  have hφ_ge : ∀ v ≥ n, φ v = v := fun v hv => restrictPerm_ge hv
  have hFaceRel_φ : ∀ f₁ ∈ H₁.faces, ∀ f₂, FaceRel φ₀ m f₁ f₂ ↔ FaceRel φ m f₁ f₂ := by
    intro f₁ hf₁ f₂
    have hmap : f₁.vertices.map φ₀ = f₁.vertices.map φ := by
      refine List.map_congr_left ?_
      intro v hv
      exact (hφ_lt v (minGraphProps9' (inv_mgp pl₁) hf₁ hv)).symm
    simp [FaceRel, hmap]
  have hw : PartialIsoWit φ m H₁ H₂ :=
    ⟨hw₀.count_eq,
     fun v hv => by rw [hφ_lt v hv]; exact hw₀.maps_lt v hv,
     fun f₁ hf₁ => by
       obtain ⟨f₂, hf₂, hr⟩ := hw₀.fwd f₁ hf₁
       exact ⟨f₂, hf₂, (hFaceRel_φ f₁ hf₁ f₂).mp hr⟩,
     fun f₂ hf₂ => by
       obtain ⟨f₁, hf₁, hr⟩ := hw₀.bwd f₂ hf₂
       exact ⟨f₁, hf₁, (hFaceRel_φ f₁ hf₁ f₂).mp hr⟩⟩
  -- Unpack `H₁' ∈ next_plane0 p H₁`
  have hnf1 : H₁.final = false := by
    cases hf : H₁.final with
    | false => rfl
    | true => simp [next_plane0, hf] at hstep
  unfold next_plane0 at hstep
  rw [hnf1] at hstep
  simp only [Bool.false_eq_true, ↓reduceIte, List.mem_flatMap] at hstep
  obtain ⟨f₁, hf₁_nf, v₁, hv₁, k, hk_range, hgen⟩ := hstep
  have hf₁ : f₁ ∈ H₁.faces := (List.mem_filter.mp hf₁_nf).1
  have hf₁_fin : f₁.isFinal = false := by simpa [Face.final] using (List.mem_filter.mp hf₁_nf).2
  have hk3 : 3 ≤ k := by
    obtain ⟨j, _, rfl⟩ := List.mem_range'.mp hk_range; omega
  have hL : 3 ≤ f₁.vertices.length := mgp_vertices3 (inv_mgp pl₁) hf₁
  have hd₁ : f₁.vertices.Nodup := minGraphProps3 (inv_mgp pl₁) hf₁
  unfold generatePolygon at hgen
  simp only [List.mem_map, List.mem_filter] at hgen
  obtain ⟨vos, ⟨is₁, ⟨his₁_enum, hndup₁⟩, rfl⟩, rfl⟩ := hgen
  have hndup₁_false : containsDuplicateEdge H₁ f₁ v₁ is₁ = false := by
    simpa using hndup₁
  -- Convert `is₁` to a valid plan `steps`
  obtain ⟨hsteps_eq, hsteps_val, hsteps_len⟩ := plan_of_mem_enumerator hk3 hL his₁_enum
  set steps := planOfEnum is₁
  rw [← hsteps_eq] at hndup₁_false ⊢
  -- Image face `f₂ ∈ nonFinals H₂`
  obtain ⟨f₂, hf₂, hrf⟩ := hw.fwd f₁ hf₁
  have hf₂_fin : f₂.isFinal = false := hrf.1.symm.trans hf₁_fin
  have hf₂_nf : f₂ ∈ nonFinals H₂ := List.mem_filter.mpr ⟨hf₂, by simp [Face.final, hf₂_fin]⟩
  have hL_eq : f₂.vertices.length = f₁.vertices.length := (FaceRel_length hrf).symm
  -- Split on `m = false` vs `m = true`
  cases m with
  | false =>
    set v₂ := φ v₁
    have hv₂ : v₂ ∈ f₂.vertices := (FaceRel_mem_iff hrf v₁).mp hv₁
    have hval₂ : ValidPlan f₂.vertices.length 0 steps := hL_eq.symm ▸ hsteps_val
    have his₂_enum : enumOfPlan steps ∈ enumerator k f₂.vertices.length :=
      mem_enumerator_of_plan hk3 (hL_eq.symm ▸ hL) hval₂ hsteps_len
    have hndup₂ : containsDuplicateEdge H₂ f₂ v₂ (enumOfPlan steps) = false := by
      cases hc : containsDuplicateEdge H₂ f₂ v₂ (enumOfPlan steps) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨⟨a, b⟩, hab_ch, hdup2⟩ := (containsDuplicateEdge_enumOfPlan_iff H₂ f₂ v₂ hval₂).mp hc
        have hch_lt : ∀ (s : List (Nat × Nat)) (p0 : Nat), ValidPlan f₁.vertices.length p0 s →
            ∀ q ∈ planChords p0 s, q.1 < f₁.vertices.length ∧ q.2 < f₁.vertices.length := by
          intro s
          induction s with
          | nil => intro _ h; simp [ValidPlan] at h
          | cons x xs ihs =>
            obtain ⟨mx, bx⟩ := x
            intro p0 hvs q hq
            cases xs with
            | nil =>
              simp only [planChords, List.append_nil] at hq
              cases mx with
              | zero =>
                rcases List.mem_singleton.mp hq with rfl
                exact ⟨by have := hvs.1; have := hvs.2; omega, by have := hvs.2; omega⟩
              | succ _ => simp at hq
            | cons y ys =>
              rw [planChords, List.mem_append] at hq
              rcases hq with h1 | h2
              · cases mx with
                | zero =>
                  rcases List.mem_singleton.mp h1 with rfl
                  exact ⟨by have := hvs.1; have := hvs.2.1; omega, by have := hvs.2.1; omega⟩
                | succ _ => simp at h1
              · exact ihs bx hvs.2.2 q h2
        obtain ⟨haL, hbL⟩ := hch_lt steps 0 hsteps_val (a, b) hab_ch
        have hua_mem : f₁.nextVertices a v₁ ∈ f₁.vertices := by
          rw [nextVertices_eq_getElem_rotate_to hd₁ hv₁ a haL]
          exact (cong_mem (cong_rotate_to hv₁)).mpr (List.getElem_mem (by
            have := cong_length (cong_rotate_to hv₁); omega))
        have hub_mem : f₁.nextVertices b v₁ ∈ f₁.vertices := by
          rw [nextVertices_eq_getElem_rotate_to hd₁ hv₁ b hbL]
          exact (cong_mem (cong_rotate_to hv₁)).mpr (List.getElem_mem (by
            have := cong_length (cong_rotate_to hv₁); omega))
        rw [FaceRel_nextVertices_false hd₁ hrf hv₁ a,
            FaceRel_nextVertices_false hd₁ hrf hv₁ b] at hdup2
        unfold duplicateEdge at hdup2
        rw [decide_eq_true_eq] at hdup2
        rw [FaceRel_directedLength_false hd₁ hrf hua_mem hub_mem,
            FaceRel_directedLength_false hd₁ hrf hub_mem hua_mem] at hdup2
        have hnb1 : f₁.nextVertices b v₁ ∈ neighbors H₁ (f₁.nextVertices a v₁) :=
          (hw.neighbors_iff pl₁ pl₂ (minGraphProps9 (inv_mgp pl₁) hf₁ hua_mem) _).mpr hdup2.2.2
        have hdup1 : duplicateEdge H₁ f₁ (f₁.nextVertices a v₁) (f₁.nextVertices b v₁) = true := by
          unfold duplicateEdge; rw [decide_eq_true_eq]
          exact ⟨hdup2.1, hdup2.2.1, hnb1⟩
        have hc1 := (containsDuplicateEdge_enumOfPlan_iff H₁ f₁ v₁ hsteps_val).mpr
          ⟨(a, b), hab_ch, hdup1⟩
        rw [hndup₁_false] at hc1; cases hc1
    set H₁' := subdivFace H₁ f₁ (indexToVertexList f₁ v₁ (enumOfPlan steps))
    set H₂' := subdivFace H₂ f₂ (indexToVertexList f₂ v₂ (enumOfPlan steps))
    have hH₂'_gen : H₂' ∈ generatePolygon k v₂ f₂ H₂ := by
      unfold generatePolygon
      simp only [List.mem_map, List.mem_filter]
      exact ⟨indexToVertexList f₂ v₂ (enumOfPlan steps),
        ⟨enumOfPlan steps, ⟨his₂_enum, by simp [hndup₂]⟩, rfl⟩, rfl⟩
    have hH₂'_step : H₂' ∈ next_plane0 p H₂ :=
      in_next_plane0I hH₂'_gen hf₂_nf hv₂ hk3 (by
        obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hk_range; unfold maxGon at hj; omega)
    -- Prove `PartialIso H₁' H₂'` using `φ` and `m = false`!
    obtain ⟨hc1, hfwd1, hbwd1, hres1, hfn1⟩ := subdivFace_plan_spec pl₁ hf₁_nf hv₁ hsteps_val (by omega)
    obtain ⟨hc2, hfwd2, hbwd2, hres2, hfn2⟩ := subdivFace_plan_spec pl₂ hf₂_nf hv₂ hval₂ (by omega)
    change H₁'.countVertices = H₁.countVertices + planNewCount steps at hc1
    change H₂'.countVertices = H₂.countVertices + planNewCount steps at hc2
    have hpf_eq : (planFinalVerts (fun k => f₁.nextVertices k v₁) n 0 steps).map φ =
        planFinalVerts (fun k => f₂.nextVertices k v₂) n 0 steps := by
      have aux : ∀ (s : List (Nat × Nat)) (c0 a0 : Nat), n ≤ c0 →
          (planFinalVerts (fun k => f₁.nextVertices k v₁) c0 a0 s).map φ =
            planFinalVerts (fun k => f₂.nextVertices k v₂) c0 a0 s := by
        intro s
        induction s with
        | nil =>
          intro c0 a0 _
          simp only [planFinalVerts, List.map_singleton]
          congr 1
          exact (FaceRel_nextVertices_false hd₁ hrf hv₁ a0).symm
        | cons x xs ihs =>
          obtain ⟨mx, bx⟩ := x
          intro c0 a0 hc0
          simp only [planFinalVerts, List.cons_append, List.map_cons, List.map_append]
          have hws : (List.range' c0 mx).map φ = List.range' c0 mx := by
            conv_rhs => rw [← List.map_id (List.range' c0 mx)]
            refine List.map_congr_left ?_
            intro w hw; obtain ⟨j, _, rfl⟩ := List.mem_range'.mp hw
            exact hφ_ge _ (by omega)
          rw [hws, (FaceRel_nextVertices_false hd₁ hrf hv₁ a0).symm, ihs (c0 + mx) bx (by omega)]
      exact aux steps n 0 (le_refl _)
    have hres_map : ∀ (s : List (Nat × Nat)) (c0 a0 : Nat), n ≤ c0 →
        (planResidFaces (fun k => f₁.nextVertices k v₁) c0 a0 s).map
          (fun r => Face.mk (r.vertices.map φ) r.isFinal) =
        planResidFaces (fun k => f₂.nextVertices k v₂) c0 a0 s := by
      intro s
      induction s with
      | nil => intro _ _ _; simp [planResidFaces]
      | cons x xs ihs =>
        obtain ⟨mx, bx⟩ := x
        intro c0 a0 hc0
        simp only [planResidFaces]
        split
        · exact ihs (c0 + mx) bx (by omega)
        · simp only [List.map_cons, ihs (c0 + mx) bx (by omega)]
          congr 1
          simp only [List.map_append, List.map_reverse, List.map_map]
          have hws_id : (List.range' c0 mx).map φ = List.range' c0 mx := by
            conv_rhs => rw [← List.map_id (List.range' c0 mx)]
            refine List.map_congr_left ?_
            intro w hw; obtain ⟨j, _, rfl⟩ := List.mem_range'.mp hw
            exact hφ_ge _ (by omega)
          have harc_eq : (List.range' a0 (bx - a0 + 1)).map (⇑φ ∘ fun k => f₁.nextVertices k v₁) =
              (List.range' a0 (bx - a0 + 1)).map (fun k => f₂.nextVertices k v₂) := by
            refine List.map_congr_left ?_
            intro j _
            exact (FaceRel_nextVertices_false hd₁ hrf hv₁ j).symm
          rw [hws_id, harc_eq]
    have hres_eq := hres_map steps n 0 (le_refl _)
    refine ⟨H₂', hH₂'_step, φ, false, ⟨by omega, ?_, ?_, ?_⟩⟩
    · intro v hv
      by_cases hvn : v < n
      · have hlt := hw.maps_lt v hvn
        exact Nat.lt_of_lt_of_le hlt (by rw [hc2]; exact Nat.le_add_right _ _)
      · have hge : n ≤ v := Nat.le_of_not_lt hvn
        rw [hφ_ge v hge]
        dsimp only [Vertex] at hv ⊢; omega
    · intro f' hf'
      rcases hfwd1 f' hf' with ⟨hf'g, hnef⟩ | hres | ⟨hfin', hcong'⟩
      · obtain ⟨g₂, hg₂, hrel⟩ := hw.fwd f' hf'g
        have hneg2 : g₂ ≠ f₂ := fun e => hnef (FaceRel_unique_left pl₁ hf'g hf₁ (e ▸ hrel) hrf)
        exact ⟨g₂, hbwd2 g₂ hg₂ hneg2, hrel⟩
      · have hr2 : Face.mk (f'.vertices.map φ) f'.isFinal ∈
            planResidFaces (fun k => f₂.nextVertices k v₂) H₂.countVertices 0 steps := by
          rw [hn_eq, ← hres_eq]
          exact List.mem_map_of_mem hres
        exact ⟨_, hres2 _ hr2, ⟨rfl, by simp [cong_refl]⟩⟩
      · obtain ⟨F₂, hF₂, hF₂_fin, hF₂_cong⟩ := hfn2
        refine ⟨F₂, hF₂, hfin'.trans hF₂_fin.symm, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hn_eq] at hF₂_cong
        exact cong_trans (hpf_eq ▸ cong_map φ hcong') (cong_sym hF₂_cong)
    · intro g' hg'
      rcases hfwd2 g' hg' with ⟨hg'2, hnef2⟩ | hres | ⟨hfin', hcong'⟩
      · obtain ⟨f', hf'1, hrel⟩ := hw.bwd g' hg'2
        have hnef1 : f' ≠ f₁ := fun e => hnef2 (FaceRel_unique_right pl₂ hg'2 hf₂ (e ▸ hrel) hrf)
        exact ⟨f', hbwd1 f' hf'1 hnef1, hrel⟩
      · rw [hn_eq, ← hres_eq] at hres
        obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp hres
        exact ⟨r₁, hres1 r₁ hr₁, ⟨rfl, by simp [cong_refl]⟩⟩
      · obtain ⟨F₁, hF₁, hF₁_fin, hF₁_cong⟩ := hfn1
        refine ⟨F₁, hF₁, hF₁_fin.trans hfin'.symm, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hn_eq] at hcong'
        exact cong_trans (hpf_eq ▸ cong_map φ hF₁_cong) (cong_sym hcong')
  | true =>
    set v₂ := φ (f₁.prevVertex v₁)
    have hprev_mem : f₁.prevVertex v₁ ∈ f₁.vertices := by
      rw [← nextVertices_last_eq_prev hd₁ hv₁ (by omega)]
      rw [nextVertices_eq_getElem_rotate_to hd₁ hv₁ (f₁.vertices.length - 1) (by omega)]
      exact (cong_mem (cong_rotate_to hv₁)).mpr (List.getElem_mem (by
        have := cong_length (cong_rotate_to hv₁); omega))
    have hv₂ : v₂ ∈ f₂.vertices := (FaceRel_mem_iff hrf _).mp hprev_mem
    set steps₂ := revPlan f₁.vertices.length steps
    have hval₂_1 : ValidPlan f₁.vertices.length 0 steps₂ := revPlan_valid hsteps_val
    have hval₂ : ValidPlan f₂.vertices.length 0 steps₂ := hL_eq.symm ▸ hval₂_1
    have hlen₂ : planLen steps₂ = k := (revPlan_len hsteps_val).trans hsteps_len
    have hnc₂ : planNewCount steps₂ = planNewCount steps := revPlan_newCount hsteps_val
    have his₂_enum : enumOfPlan steps₂ ∈ enumerator k f₂.vertices.length :=
      mem_enumerator_of_plan hk3 (hL_eq.symm ▸ hL) hval₂ hlen₂
    have hndup₂ : containsDuplicateEdge H₂ f₂ v₂ (enumOfPlan steps₂) = false := by
      cases hc : containsDuplicateEdge H₂ f₂ v₂ (enumOfPlan steps₂) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨⟨a, b⟩, hab_ch, hdup2⟩ := (containsDuplicateEdge_enumOfPlan_iff H₂ f₂ v₂ hval₂).mp hc
        have hch_rev := planChords_revPlanAux steps 0 hsteps_val
        rw [show planChords 0 steps₂ = _ from hch_rev] at hab_ch
        obtain ⟨⟨a₁, b₁⟩, hab1_ch, heq_pair⟩ := List.mem_map.mp (List.mem_reverse.mp hab_ch)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq_pair
        have hch_lt : ∀ (s : List (Nat × Nat)) (p0 : Nat), ValidPlan f₁.vertices.length p0 s →
            ∀ q ∈ planChords p0 s, q.1 < f₁.vertices.length ∧ q.2 < f₁.vertices.length := by
          intro s
          induction s with
          | nil => intro _ h; simp [ValidPlan] at h
          | cons x xs ihs =>
            obtain ⟨mx, bx⟩ := x
            intro p0 hvs q hq
            cases xs with
            | nil =>
              simp only [planChords, List.append_nil] at hq
              cases mx with
              | zero =>
                rcases List.mem_singleton.mp hq with rfl
                exact ⟨by have := hvs.1; have := hvs.2; omega, by have := hvs.2; omega⟩
              | succ _ => simp at hq
            | cons y ys =>
              rw [planChords, List.mem_append] at hq
              rcases hq with h1 | h2
              · cases mx with
                | zero =>
                  rcases List.mem_singleton.mp h1 with rfl
                  exact ⟨by have := hvs.1; have := hvs.2.1; omega, by have := hvs.2.1; omega⟩
                | succ _ => simp at h1
              · exact ihs bx hvs.2.2 q h2
        obtain ⟨ha1L, hb1L⟩ := hch_lt steps 0 hsteps_val (a₁, b₁) hab1_ch
        have hua_mem : f₁.nextVertices a₁ v₁ ∈ f₁.vertices := by
          rw [nextVertices_eq_getElem_rotate_to hd₁ hv₁ a₁ ha1L]
          exact (cong_mem (cong_rotate_to hv₁)).mpr (List.getElem_mem (by
            have := cong_length (cong_rotate_to hv₁); omega))
        have hub_mem : f₁.nextVertices b₁ v₁ ∈ f₁.vertices := by
          rw [nextVertices_eq_getElem_rotate_to hd₁ hv₁ b₁ hb1L]
          exact (cong_mem (cong_rotate_to hv₁)).mpr (List.getElem_mem (by
            have := cong_length (cong_rotate_to hv₁); omega))
        rw [FaceRel_nextVertices_true hd₁ hrf hv₁ (by omega) _ (by omega),
            FaceRel_nextVertices_true hd₁ hrf hv₁ (by omega) _ (by omega)] at hdup2
        have hsub_a : f₁.vertices.length - 1 - (f₁.vertices.length - 1 - a₁) = a₁ := by omega
        have hsub_b : f₁.vertices.length - 1 - (f₁.vertices.length - 1 - b₁) = b₁ := by omega
        rw [hsub_a, hsub_b] at hdup2
        unfold duplicateEdge at hdup2
        rw [decide_eq_true_eq] at hdup2
        rw [FaceRel_directedLength_true hd₁ hrf hua_mem hub_mem,
            FaceRel_directedLength_true hd₁ hrf hub_mem hua_mem] at hdup2
        have hnb1 : f₁.nextVertices a₁ v₁ ∈ neighbors H₁ (f₁.nextVertices b₁ v₁) :=
          (hw.neighbors_iff pl₁ pl₂ (minGraphProps9 (inv_mgp pl₁) hf₁ hub_mem) _).mpr hdup2.2.2
        have hnb1_sym : f₁.nextVertices b₁ v₁ ∈ neighbors H₁ (f₁.nextVertices a₁ v₁) := by
          rw [neighbors_edges (inv_mgp pl₁) (minGraphProps9 (inv_mgp pl₁) hf₁ hua_mem)]
          apply minGraphProps10 (inv_mgp pl₁)
          rwa [← neighbors_edges (inv_mgp pl₁) (minGraphProps9 (inv_mgp pl₁) hf₁ hub_mem)]
        have hdup1 : duplicateEdge H₁ f₁ (f₁.nextVertices a₁ v₁) (f₁.nextVertices b₁ v₁) = true := by
          unfold duplicateEdge; rw [decide_eq_true_eq]
          exact ⟨hdup2.1, hdup2.2.1, hnb1_sym⟩
        have hc1 := (containsDuplicateEdge_enumOfPlan_iff H₁ f₁ v₁ hsteps_val).mpr
          ⟨(a₁, b₁), hab1_ch, hdup1⟩
        rw [hndup₁_false] at hc1; cases hc1
    set H₁' := subdivFace H₁ f₁ (indexToVertexList f₁ v₁ (enumOfPlan steps))
    set H₂' := subdivFace H₂ f₂ (indexToVertexList f₂ v₂ (enumOfPlan steps₂))
    have hH₂'_gen : H₂' ∈ generatePolygon k v₂ f₂ H₂ := by
      unfold generatePolygon
      simp only [List.mem_map, List.mem_filter]
      exact ⟨indexToVertexList f₂ v₂ (enumOfPlan steps₂),
        ⟨enumOfPlan steps₂, ⟨his₂_enum, by simp [hndup₂]⟩, rfl⟩, rfl⟩
    have hH₂'_step : H₂' ∈ next_plane0 p H₂ :=
      in_next_plane0I hH₂'_gen hf₂_nf hv₂ hk3 (by
        obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hk_range; unfold maxGon at hj; omega)
    obtain ⟨hc1, hfwd1, hbwd1, hres1, hfn1⟩ := subdivFace_plan_spec pl₁ hf₁_nf hv₁ hsteps_val (by omega)
    obtain ⟨hc2, hfwd2, hbwd2, hres2, hfn2⟩ := subdivFace_plan_spec pl₂ hf₂_nf hv₂ hval₂ (by omega)
    change H₁'.countVertices = H₁.countVertices + planNewCount steps at hc1
    change H₂'.countVertices = H₂.countVertices + planNewCount steps₂ at hc2
    set M := planNewCount steps
    let ψ : Equiv.Perm Vertex := φ.trans (revBlockPerm n M)
    have hψ_old : ∀ v < n, ψ v = φ v := by
      intro v hv
      show revBlockPerm n M (φ v) = φ v
      exact revBlockPerm_lt (hn_eq ▸ hw.maps_lt v hv)
    have hu_rel : ∀ j < f₁.vertices.length,
        f₂.nextVertices j v₂ = φ (f₁.nextVertices (f₁.vertices.length - 1 - j) v₁) :=
      FaceRel_nextVertices_true hd₁ hrf hv₁ (by omega)
    have hu_lt : ∀ j < f₁.vertices.length, f₁.nextVertices j v₁ < n := by
      intro j hj
      have hmem : f₁.nextVertices j v₁ ∈ f₁.vertices := by
        rw [nextVertices_eq_getElem_rotate_to hd₁ hv₁ j hj]
        exact (cong_mem (cong_rotate_to hv₁)).mpr (List.getElem_mem (by
          have := cong_length (cong_rotate_to hv₁); omega))
      exact minGraphProps9' (inv_mgp pl₁) hf₁ hmem
    have hpf_rev : planFinalVerts (fun j => f₂.nextVertices j v₂) n 0 steps₂ =
        ((planFinalVerts (fun j => f₁.nextVertices j v₁) n 0 steps).map ψ).reverse := by
      have h := planFinalVerts_revPlanAux (n := n) (M := M) hu_rel hu_lt hφ_ge
        steps 0 n hsteps_val (le_refl _) (le_refl _)
      have hstart : n + (n + M - (n + M)) = n := by omega
      dsimp only at h
      rw [hstart] at h
      exact h
    obtain ⟨hres_fwd, hres_bwd⟩ :
        (∀ r₁ ∈ planResidFaces (fun j => f₁.nextVertices j v₁) n 0 steps,
          ∃ r₂ ∈ planResidFaces (fun j => f₂.nextVertices j v₂) n 0 steps₂, FaceRel ψ true r₁ r₂) ∧
        (∀ r₂ ∈ planResidFaces (fun j => f₂.nextVertices j v₂) n 0 steps₂,
          ∃ r₁ ∈ planResidFaces (fun j => f₁.nextVertices j v₁) n 0 steps, FaceRel ψ true r₁ r₂) := by
      have h := planResidFaces_revPlanAux (n := n) (M := M) hu_rel hu_lt hφ_ge
        steps 0 n hsteps_val (le_refl _) (le_refl _)
      have hstart : n + (n + M - (n + M)) = n := by omega
      dsimp only at h
      rw [hstart] at h
      exact h
    have hFaceRel_ψ : ∀ f' ∈ H₁.faces, ∀ g', FaceRel φ true f' g' ↔ FaceRel ψ true f' g' := by
      intro f' hf' g'
      have hmap : f'.vertices.map φ = f'.vertices.map ψ := by
        refine List.map_congr_left ?_
        intro v hv
        exact (hψ_old v (minGraphProps9' (inv_mgp pl₁) hf' hv)).symm
      simp [FaceRel, hmap]
    refine ⟨H₂', hH₂'_step, ψ, true, ⟨by omega, ?_, ?_, ?_⟩⟩
    · intro v hv
      by_cases hvn : v < n
      · rw [hψ_old v hvn]
        have hlt := hw.maps_lt v hvn
        exact Nat.lt_of_lt_of_le hlt (by rw [hc2]; exact Nat.le_add_right _ _)
      · show revBlockPerm n M (φ v) < H₂'.countVertices
        have hge : n ≤ v := Nat.le_of_not_lt hvn
        rw [hφ_ge v hge, revBlockPerm_in hge (by omega)]
        omega
    · intro f' hf'
      rcases hfwd1 f' hf' with ⟨hf'g, hnef⟩ | hres | ⟨hfin', hcong'⟩
      · obtain ⟨g₂, hg₂, hrel⟩ := hw.fwd f' hf'g
        have hneg2 : g₂ ≠ f₂ := fun e => hnef (FaceRel_unique_left pl₁ hf'g hf₁ (e ▸ hrel) hrf)
        exact ⟨g₂, hbwd2 g₂ hg₂ hneg2, (hFaceRel_ψ f' hf'g g₂).mp hrel⟩
      · obtain ⟨r₂, hr₂, hrel⟩ := hres_fwd f' hres
        exact ⟨r₂, hres2 r₂ (hn_eq.symm ▸ hr₂), hrel⟩
      · obtain ⟨F₂, hF₂, hF₂_fin, hF₂_cong⟩ := hfn2
        refine ⟨F₂, hF₂, hfin'.trans hF₂_fin.symm, ?_⟩
        simp only [↓reduceIte]
        rw [hn_eq] at hF₂_cong
        have hc_rev : cong (f'.vertices.map ψ).reverse
            ((planFinalVerts (fun j => f₁.nextVertices j v₁) n 0 steps).map ψ).reverse :=
          list_cong_rev_iff.mpr (cong_map ψ hcong')
        rw [← hpf_rev] at hc_rev
        exact cong_trans hc_rev (cong_sym hF₂_cong)
    · intro g' hg'
      rcases hfwd2 g' hg' with ⟨hg'2, hnef2⟩ | hres | ⟨hfin', hcong'⟩
      · obtain ⟨f', hf'1, hrel⟩ := hw.bwd g' hg'2
        have hnef1 : f' ≠ f₁ := fun e => hnef2 (FaceRel_unique_right pl₂ hg'2 hf₂ (e ▸ hrel) hrf)
        exact ⟨f', hbwd1 f' hf'1 hnef1, (hFaceRel_ψ f' hf'1 g').mp hrel⟩
      · obtain ⟨r₁, hr₁, hrel⟩ := hres_bwd g' (hn_eq ▸ hres)
        exact ⟨r₁, hres1 r₁ hr₁, hrel⟩
      · obtain ⟨F₁, hF₁, hF₁_fin, hF₁_cong⟩ := hfn1
        refine ⟨F₁, hF₁, hF₁_fin.trans hfin'.symm, ?_⟩
        simp only [↓reduceIte]
        rw [hn_eq] at hcong'
        have hc_rev : cong (F₁.vertices.map ψ).reverse
            ((planFinalVerts (fun j => f₁.nextVertices j v₁) n 0 steps).map ψ).reverse :=
          list_cong_rev_iff.mpr (cong_map ψ hF₁_cong)
        rw [← hpf_rev] at hc_rev
        exact cong_trans hc_rev (cong_sym hcong')

/-- Multi-step `PartialIso` simulation of `RTranCl (next_plane0 p)`. -/
theorem PartialIso_rtrancl_next_plane0 {p : Nat} {H₁ H₂ G₁ : Graph}
    (pl₁ : inv H₁) (pl₂ : inv H₂) (hiso : PartialIso H₁ H₂)
    (hr : RTranCl (next_plane0 p) H₁ G₁) :
    ∃ G₂, RTranCl (next_plane0 p) H₂ G₂ ∧ PartialIso G₁ G₂ := by
  induction hr generalizing H₂ with
  | refl =>
    exact ⟨H₂, .refl, hiso⟩
  | succs hstep hr_rest ih =>
    rename_i A B C
    obtain ⟨B₂, hstep₂, hisoB⟩ := PartialIso_next_plane0_step pl₁ pl₂ hiso hstep
    have plB₁ : inv B := inv_inv_next_plane0 A B hstep pl₁
    have plB₂ : inv B₂ := inv_inv_next_plane0 H₂ B₂ hstep₂ pl₂
    obtain ⟨C₂, hr₂, hisoC⟩ := ih plB₁ plB₂ hisoB
    exact ⟨C₂, .succs hstep₂ hr₂, hisoC⟩

end Kepler.Graphs.IsoDag



