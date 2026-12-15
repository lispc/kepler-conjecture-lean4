/-
  Stage M3.4: Exact Equivalence Between Fast Kernel Checkers (`Checker.lean`) and
  Reference Definitions (`Defs.lean`), plus `ArchTree` & `StaticCertMap` Lemmas
  (`Kepler.Graphs.StaticCert.SoundFastEq`).
  True Standard Three: ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import Kepler.Graphs.StaticCert.SoundMirror

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Graphs.StaticCert

open Classical
open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Text.Tame.Static

/-! ## §1 `ArchTree` & `StaticCertMap` Lemmas -/

theorem archTree_toListAux_append (t : ArchTree) (acc : List (List (List ℕ))) :
    t.toListAux acc = t.toListAux [] ++ acc := by
  induction t generalizing acc with
  | empty => rfl
  | leaf g => rfl
  | node l r ihl ihr =>
    simp only [ArchTree.toListAux]
    rw [ihl (r.toListAux acc), ihr acc, ihl (r.toListAux []), List.append_assoc]

theorem archTree_getAt_mem {d : ℕ} {t : ArchTree} {idx : ℕ} {a : List (List ℕ)}
    (h : t.getAt d idx = some a) : a ∈ t.toListAux [] := by
  induction d generalizing t idx with
  | zero =>
    cases t with
    | leaf g =>
      simp only [ArchTree.getAt, Option.some.injEq] at h
      subst h; simp [ArchTree.toListAux]
    | empty | node _ _ => simp [ArchTree.getAt] at h
  | succ d ih =>
    cases t with
    | node l r =>
      simp only [ArchTree.getAt] at h
      rw [ArchTree.toListAux, archTree_toListAux_append, List.mem_append]
      split at h
      · exact Or.inl (ih h)
      · exact Or.inr (ih h)
    | empty | leaf _ => simp [ArchTree.getAt] at h

private theorem buildArchTreeAux_spec (d : ℕ) (xs : List (List (List ℕ))) :
    (buildArchTreeAux d xs).1.toListAux (buildArchTreeAux d xs).2 = xs ∧
    (buildArchTreeAux d xs).2 = xs.drop (2 ^ d) := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [buildArchTreeAux, ArchTree.toListAux]
    | cons g rest => simp [buildArchTreeAux, ArchTree.toListAux]
  | succ d ih =>
    unfold buildArchTreeAux
    have h1 := ih xs
    rcases haux1 : buildArchTreeAux d xs with ⟨l, xs1⟩
    rw [haux1] at h1
    rcases h1 with ⟨hl, hxs1⟩
    dsimp only
    cases xs1 with
    | nil =>
      refine ⟨?_, ?_⟩
      · simpa [ArchTree.toListAux] using hl
      · have hlen : xs.length ≤ 2 ^ d := List.drop_eq_nil_iff.mp hxs1.symm
        have hlen2 : xs.length ≤ 2 ^ (d + 1) := le_trans hlen (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
        exact (List.drop_eq_nil_iff.mpr hlen2).symm
    | cons y ys =>
      have h2 := ih (y :: ys)
      rcases haux2 : buildArchTreeAux d (y :: ys) with ⟨r, xs2⟩
      rw [haux2] at h2
      rcases h2 with ⟨hr, hxs2⟩
      refine ⟨?_, ?_⟩
      · simp only [ArchTree.toListAux, hr, hl]
      · dsimp only at hxs1 hxs2 ⊢
        rw [hxs2, hxs1, List.drop_drop, Nat.pow_succ]; congr 1; omega

theorem buildArchTree_toList (d : ℕ) (xs : List (List (List ℕ))) (h : xs.length ≤ 2 ^ d) :
    (buildArchTree d xs).toListAux [] = xs := by
  have hs := buildArchTreeAux_spec d xs
  have hnil : (buildArchTreeAux d xs).2 = [] := by
    rw [hs.2]; exact List.drop_eq_nil_iff.mpr h
  have h1 := hs.1
  rw [hnil] at h1
  exact h1

theorem triArchTree_toList : triArchTree.toListAux [] = Kepler.Graphs.TriData :=
  buildArchTree_toList triArchDepth Kepler.Graphs.TriData (by decide)

theorem quadArchTree_toList : quadArchTree.toListAux [] = Kepler.Graphs.QuadData :=
  buildArchTree_toList quadArchDepth Kepler.Graphs.QuadData (by decide +kernel)

private theorem StaticCertMap.getAux_empty (fuel k : ℕ) :
    StaticCertMap.getAux fuel .empty k = none := by
  cases fuel <;> rfl

theorem StaticCertMap.getAux_setAux_mem {fuel : ℕ} {m : StaticCertMap} {k k' : ℕ} {P Q : PeelState}
    (h : (m.setAux fuel k P).getAux fuel k' = some Q) :
    Q = P ∨ m.getAux fuel k' = some Q := by
  induction fuel generalizing m k k' with
  | zero => simp [StaticCertMap.getAux] at h
  | succ f ih =>
    cases m with
    | empty =>
      simp only [StaticCertMap.setAux] at h
      by_cases hk0 : Nat.beq k 0 = true
      · rw [if_pos hk0] at h
        simp only [StaticCertMap.getAux] at h
        by_cases hk'0 : Nat.beq k' 0 = true
        · rw [if_pos hk'0] at h; cases h; exact Or.inl rfl
        · rw [if_neg hk'0] at h; split at h <;> rw [StaticCertMap.getAux_empty] at h <;> cases h
      · rw [if_neg hk0] at h
        by_cases hkodd : Nat.beq (Nat.mod k 2) 1 = true
        · rw [if_pos hkodd] at h
          simp only [StaticCertMap.getAux] at h
          by_cases hk'0 : Nat.beq k' 0 = true
          · rw [if_pos hk'0] at h; cases h
          · rw [if_neg hk'0] at h
            by_cases hk'odd : Nat.beq (Nat.mod k' 2) 1 = true
            · rw [if_pos hk'odd] at h
              rcases ih h with rfl | h0
              · exact Or.inl rfl
              · rw [StaticCertMap.getAux_empty] at h0; cases h0
            · rw [if_neg hk'odd] at h; rw [StaticCertMap.getAux_empty] at h; cases h
        · rw [if_neg hkodd] at h
          simp only [StaticCertMap.getAux] at h
          by_cases hk'0 : Nat.beq k' 0 = true
          · rw [if_pos hk'0] at h; cases h
          · rw [if_neg hk'0] at h
            by_cases hk'odd : Nat.beq (Nat.mod k' 2) 1 = true
            · rw [if_pos hk'odd] at h; rw [StaticCertMap.getAux_empty] at h; cases h
            · rw [if_neg hk'odd] at h
              rcases ih h with rfl | h0
              · exact Or.inl rfl
              · rw [StaticCertMap.getAux_empty] at h0; cases h0
    | node v l r =>
      simp only [StaticCertMap.setAux] at h
      by_cases hk0 : Nat.beq k 0 = true
      · rw [if_pos hk0] at h
        simp only [StaticCertMap.getAux] at h ⊢
        by_cases hk'0 : Nat.beq k' 0 = true
        · rw [if_pos hk'0] at h; cases h; exact Or.inl rfl
        · rw [if_neg hk'0] at h ⊢; exact Or.inr h
      · rw [if_neg hk0] at h
        by_cases hkodd : Nat.beq (Nat.mod k 2) 1 = true
        · rw [if_pos hkodd] at h
          simp only [StaticCertMap.getAux] at h ⊢
          by_cases hk'0 : Nat.beq k' 0 = true
          · rw [if_pos hk'0] at h ⊢; exact Or.inr h
          · rw [if_neg hk'0] at h ⊢
            by_cases hk'odd : Nat.beq (Nat.mod k' 2) 1 = true
            · rw [if_pos hk'odd] at h ⊢; exact ih h
            · rw [if_neg hk'odd] at h ⊢; exact Or.inr h
        · rw [if_neg hkodd] at h
          simp only [StaticCertMap.getAux] at h ⊢
          by_cases hk'0 : Nat.beq k' 0 = true
          · rw [if_pos hk'0] at h ⊢; exact Or.inr h
          · rw [if_neg hk'0] at h ⊢
            by_cases hk'odd : Nat.beq (Nat.mod k' 2) 1 = true
            · rw [if_pos hk'odd] at h ⊢; exact Or.inr h
            · rw [if_neg hk'odd] at h ⊢; exact ih h

theorem StaticCertMap.get_set_mem {m : StaticCertMap} {k k' : ℕ} {P Q : PeelState}
    (h : (m.set k P).get k' = some Q) : Q = P ∨ m.get k' = some Q :=
  StaticCertMap.getAux_setAux_mem h

theorem StaticCertMap.get_ofList_mem {entries : List (ℕ × PeelState)} {k : ℕ} {Q : PeelState}
    (h : (StaticCertMap.ofList entries).get k = some Q) : ∃ e ∈ entries, e.2 = Q := by
  induction entries with
  | nil =>
    simp only [StaticCertMap.ofList, StaticCertMap.get] at h
    rw [StaticCertMap.getAux_empty] at h; cases h
  | cons e rest ih =>
    rcases StaticCertMap.get_set_mem h with rfl | hr
    · exact ⟨e, List.mem_cons_self, rfl⟩
    · obtain ⟨e', he', rfl⟩ := ih hr; exact ⟨e', List.mem_cons_of_mem _ he', rfl⟩

/-! ## §2 `staticPeelSuccsFast = staticPeelSuccs` -/

private theorem faceHasEdgeAux_iff (first u v : ℕ) (xs : List ℕ) (hne : xs ≠ []) :
    faceHasEdgeAux first u v xs = true ↔
      ∃ e ∈ xs.zip (xs.drop 1 ++ [first]), (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u) := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [faceHasEdgeAux, List.drop_succ_cons, List.drop_zero, List.nil_append,
        List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, exists_eq_left]
      simp [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]
    | cons b tl =>
      simp only [faceHasEdgeAux, List.drop_succ_cons, List.drop_zero, List.cons_append,
        List.zip_cons_cons, List.mem_cons]
      have hih := ih (List.cons_ne_nil b tl)
      simp only [List.drop_succ_cons, List.drop_zero] at hih
      split
      · rename_i hhit
        simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hhit
        exact ⟨fun _ => ⟨(a, b), Or.inl rfl, hhit⟩, fun _ => rfl⟩
      · rename_i hmiss
        rw [hih]
        constructor
        · rintro ⟨e, he, hp⟩; exact ⟨e, Or.inr he, hp⟩
        · rintro ⟨e, rfl | he, hp⟩
          · exfalso; apply hmiss; simp [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]; exact hp
          · exact ⟨e, he, hp⟩

theorem faceHasEdgeFast_eq (f : List ℕ) (u v : ℕ) : faceHasEdgeFast f u v = faceHasEdge f u v := by
  apply Bool.eq_iff_iff.mpr
  have href : faceHasEdge f u v = true ↔
      ∃ e ∈ listPairsNat f, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u) := by
    simp [faceHasEdge, List.any_eq_true]
  rw [href]
  match f with
  | [] => simp [faceHasEdgeFast, listPairsNat]
  | [a] =>
    simp only [faceHasEdgeFast, faceHasEdgeAux, listPairsNat, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
      List.mem_singleton, exists_eq_left]
    simp [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]
  | [a, b] =>
    simp only [faceHasEdgeFast, faceHasEdgeAux, listPairsNat]
    simp [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]
  | [a, b, c] =>
    simp only [faceHasEdgeFast, listPairsNat]
    simp [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]; tauto
  | [a, b, c, d] =>
    simp only [faceHasEdgeFast, listPairsNat]
    simp [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]; tauto
  | a :: b :: c :: d :: e :: rest =>
    have haux := faceHasEdgeAux_iff a u v (a :: b :: c :: d :: e :: rest) (List.cons_ne_nil _ _)
    simpa [faceHasEdgeFast, listPairsNat] using haux

theorem hasEdgeFast_eq (P : PeelState) (u v : ℕ) : hasEdgeFast P u v = hasEdge P u v := by
  unfold hasEdgeFast hasEdge
  induction P.finals with
  | nil => rfl
  | cons f fs ih =>
    simp only [hasEdgeFastAux, List.any_cons, faceHasEdgeFast_eq]
    cases faceHasEdge f u v <;> simp [ih]

theorem rotateFast_eq (l : List ℕ) (r : ℕ) : rotateFast l r = rotateList l r := by
  cases l with
  | nil => simp [rotateFast, rotateList]
  | cons a xs =>
    unfold rotateFast rotateList
    simp only [listLenAux_eq, Nat.zero_add, List.length_cons, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, beq_iff_eq, ↓reduceIte, appendFast_eq, dropFast_eq, takeFast_eq]
    have hmod : Nat.mod r (xs.length + 1) = r % (xs.length + 1) := rfl
    rw [hmod]
    by_cases hk : Nat.beq (r % (xs.length + 1)) 0 = true
    · rw [if_pos hk]
      have h0 : r % (xs.length + 1) = 0 := Nat.eq_of_beq_eq_true hk
      simp [h0]
    · rw [if_neg hk]

theorem arcSliceFast_eq (C : List ℕ) (iStart iEnd : ℕ) :
    arcSliceFast C iStart iEnd = arcSlice C iStart iEnd := by
  cases C with
  | nil => simp [arcSliceFast, arcSlice, takeFast_eq, dropFast_eq]
  | cons a xs =>
    simp [arcSliceFast, arcSlice, appendFast_eq, takeFast_eq, dropFast_eq]

theorem freshRangeFastAux_eq (start n : ℕ) :
    freshRangeFastAux start n = freshRange start n := by
  unfold freshRange
  induction n generalizing start with
  | zero => rfl
  | succ k ih =>
    simp only [freshRangeFastAux, ih]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_add]
    congr 1; apply List.map_congr_left; intro x _; simp only [Function.comp]; omega

theorem freshRangeRevAux_eq (start n : ℕ) (acc : List ℕ) :
    freshRangeRevAux start n acc = (freshRange start n).reverse ++ acc := by
  rw [← freshRangeFastAux_eq]
  induction n generalizing start acc with
  | zero => simp [freshRangeRevAux, freshRangeFastAux]
  | succ k ih =>
    simp [freshRangeRevAux, freshRangeFastAux, ih]

theorem applyContactsFast_eq (C : List ℕ) (cs : List (ℕ × ℕ)) (lastCi nextV : ℕ)
    (faceAcc : List ℕ) (holesAcc : List (List ℕ)) :
    applyContactsFast C cs lastCi nextV faceAcc holesAcc =
      applyContacts C cs lastCi nextV faceAcc holesAcc := by
  induction cs generalizing lastCi nextV faceAcc holesAcc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨nextCi, p⟩
    simp only [applyContactsFast, applyContacts, freshRangeFastAux_eq, appendFast_eq,
      natGet_eq, arcSliceFast_eq, freshRangeRevAux_eq, List.append_nil]
    have hcond : (Nat.beq p 0 && Nat.beq nextCi (lastCi + 1)) = (p == 0 && nextCi == lastCi + 1) := by
      apply Bool.eq_iff_iff.mpr; simp [Nat.beq_eq]
    rw [hcond]
    exact ih _ _ _ _

theorem applyPeelSpecFastC_eq (P : PeelState) (holeIdx rot : ℕ) (sp : PeelSpec) :
    let h0 := match listGetOpt P.holes holeIdx with | some h => h | none => []
    let C := rotateFast h0 rot
    let m := listLenAux C 0
    let holesRest := eraseIdxFast P.holes holeIdx
    applyPeelSpecFastC P C m holesRest (natGet C 0) (natGet C 1) sp =
      applyPeelSpec P holeIdx rot sp := by
  dsimp only
  have hh0 : (match listGetOpt P.holes holeIdx with | some h => h | none => []) = P.holes.getD holeIdx [] := by
    rw [listGetOpt_eq, List.getD_eq_getElem?_getD]; cases P.holes[holeIdx]? <;> rfl
  rw [hh0, rotateFast_eq, listLenAux_eq, Nat.zero_add, eraseIdxFast_eq]
  unfold applyPeelSpecFastC applyPeelSpec
  rw [natGet_eq, natGet_eq, applyContactsFast_eq]
  simp only [freshRangeFastAux_eq, appendFast_eq, arcSliceFast_eq, freshRangeRevAux_eq, List.append_nil]
  have hcond : ∀ lastCi, (Nat.beq sp.pClose 0 && Nat.beq (rotateList (P.holes.getD holeIdx []) rot).length (lastCi + 1)) =
      (sp.pClose == 0 && (rotateList (P.holes.getD holeIdx []) rot).length == lastCi + 1) := fun _ =>
    Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq])
  simp only [hcond]

private theorem closeLoopFast_eq (P : PeelState) (C : List ℕ) (m lastCi count start : ℕ) (acc : List PeelSpec) :
    closeLoopFast P C m lastCi count start acc =
      ((List.range count).filterMap fun dp =>
        let p := start + dp
        if p == 0 && lastCi + 1 < m && hasEdge P (C.getD lastCi 0) (C.getD 0 0) then none
        else some (⟨[], p⟩ : PeelSpec)) ++ acc := by
  induction count generalizing start acc with
  | zero => simp [closeLoopFast]
  | succ k ih =>
    simp only [closeLoopFast, ih, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    have hcond : (Nat.beq start 0 && Nat.blt (lastCi + 1) m && hasEdgeFast P (natGet C lastCi) (natGet C 0)) =
        (start == 0 && decide (lastCi + 1 < m) && hasEdge P (C.getD lastCi 0) (C.getD 0 0)) := by
      rw [hasEdgeFast_eq, natGet_eq, natGet_eq]
      apply Bool.eq_iff_iff.mpr; simp [Nat.beq_eq, Nat.blt_eq]
    have htail : List.filterMap ((fun dp =>
        if start + dp == 0 && decide (lastCi + 1 < m) && hasEdge P (C.getD lastCi 0) (C.getD 0 0) then none
        else some (⟨[], start + dp⟩ : PeelSpec)) ∘ Nat.succ) (List.range k) =
        List.filterMap (fun dp =>
        if start + 1 + dp == 0 && decide (lastCi + 1 < m) && hasEdge P (C.getD lastCi 0) (C.getD 0 0) then none
        else some (⟨[], start + 1 + dp⟩ : PeelSpec)) (List.range k) := by
      congr 1; ext dp; simp only [Function.comp]
      have : start + (dp + 1) = start + 1 + dp := by omega
      rw [this]
    simp only [Nat.add_zero]
    rw [hcond, htail]
    split <;> simp

private theorem prependContact_eq (c : ℕ × ℕ) (sps tail : List PeelSpec) :
    prependContact c sps tail = (sps.map fun sp => (⟨c :: sp.contacts, sp.pClose⟩ : PeelSpec)) ++ tail := by
  induction sps with
  | nil => rfl
  | cons sp rest ih => simp [prependContact, ih]

private theorem contPLoopFast_eq (P : PeelState) (C : List ℕ) (lastCi nextCi curLen curFresh : ℕ)
    (recF : ℕ → ℕ → ℕ → List PeelSpec → List PeelSpec)
    (recRef : ℕ → ℕ → ℕ → List PeelSpec)
    (hrec : ∀ a b c t, recF a b c t = recRef a b c ++ t)
    (count start : ℕ) (tail : List PeelSpec) :
    contPLoopFast P C lastCi nextCi curLen curFresh recF count start tail =
      ((List.range count).flatMap fun dp =>
        let p := start + dp
        if p == 0 && lastCi + 1 < nextCi && hasEdge P (C.getD lastCi 0) (C.getD nextCi 0) then []
        else (recRef nextCi (curLen + p + 1) (curFresh + p)).map fun sp => (⟨(nextCi, p) :: sp.contacts, sp.pClose⟩ : PeelSpec)) ++ tail := by
  induction count generalizing start tail with
  | zero => simp [contPLoopFast]
  | succ k ih =>
    simp only [contPLoopFast, ih, prependContact_eq, hrec, List.append_nil,
      List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    have hcond : (Nat.beq start 0 && Nat.blt (lastCi + 1) nextCi && hasEdgeFast P (natGet C lastCi) (natGet C nextCi)) =
        (start == 0 && decide (lastCi + 1 < nextCi) && hasEdge P (C.getD lastCi 0) (C.getD nextCi 0)) := by
      rw [hasEdgeFast_eq, natGet_eq, natGet_eq]
      apply Bool.eq_iff_iff.mpr; simp [Nat.beq_eq, Nat.blt_eq]
    have htail : List.flatMap (fun a =>
        if start + a.succ == 0 && decide (lastCi + 1 < nextCi) && hasEdge P (C.getD lastCi 0) (C.getD nextCi 0) then []
        else (recRef nextCi (curLen + (start + a.succ) + 1) (curFresh + (start + a.succ))).map fun sp => (⟨(nextCi, start + a.succ) :: sp.contacts, sp.pClose⟩ : PeelSpec)) (List.range k) =
        List.flatMap (fun dp =>
        if start + 1 + dp == 0 && decide (lastCi + 1 < nextCi) && hasEdge P (C.getD lastCi 0) (C.getD nextCi 0) then []
        else (recRef nextCi (curLen + (start + 1 + dp) + 1) (curFresh + (start + 1 + dp))).map fun sp => (⟨(nextCi, start + 1 + dp) :: sp.contacts, sp.pClose⟩ : PeelSpec)) (List.range k) := by
      congr 1; ext dp
      have : start + dp.succ = start + 1 + dp := by omega
      rw [this]
    simp only [Nat.add_zero]
    rw [hcond, htail]
    split <;> simp [List.append_assoc]

private theorem contCiLoopFast_eq (P : PeelState) (C : List ℕ) (lastCi curLen curFresh maxP2 : ℕ)
    (recF : ℕ → ℕ → ℕ → List PeelSpec → List PeelSpec)
    (recRef : ℕ → ℕ → ℕ → List PeelSpec)
    (hrec : ∀ a b c t, recF a b c t = recRef a b c ++ t)
    (count start : ℕ) (tail : List PeelSpec) :
    contCiLoopFast P C lastCi curLen curFresh maxP2 recF count start tail =
      ((List.range count).flatMap fun dci =>
        let nextCi := start + dci
        (List.range (maxP2 + 1)).flatMap fun p =>
          if p == 0 && lastCi + 1 < nextCi && hasEdge P (C.getD lastCi 0) (C.getD nextCi 0) then []
          else (recRef nextCi (curLen + p + 1) (curFresh + p)).map fun sp => (⟨(nextCi, p) :: sp.contacts, sp.pClose⟩ : PeelSpec)) ++ tail := by
  induction count generalizing start tail with
  | zero => simp [contCiLoopFast]
  | succ k ih =>
    simp only [contCiLoopFast, ih, contPLoopFast_eq P C lastCi start curLen curFresh recF recRef hrec,
      List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.zero_add, Nat.add_zero, List.append_assoc]
    refine congrArg (_ ++ ·) (congrArg (_ ++ ·) (congrArg (· ++ tail) ?_))
    congr 1; ext dci
    have : start + dci.succ = start + 1 + dci := by omega
    rw [this]

theorem validPeelSpecsFast_eq (maxFace maxVerts : ℕ) (P : PeelState) (C : List ℕ) (m : ℕ)
    (fuel lastCi curLen curFresh : ℕ) (tail : List PeelSpec) :
    validPeelSpecsFast maxFace maxVerts P C m fuel lastCi curLen curFresh tail =
      validPeelSpecsAux maxFace maxVerts P C m fuel lastCi curLen curFresh ++ tail := by
  induction fuel generalizing lastCi curLen curFresh tail with
  | zero => simp [validPeelSpecsFast, validPeelSpecsAux]
  | succ f ih =>
    unfold validPeelSpecsFast validPeelSpecsAux
    have hmin : ∀ a b, natMin a b = if a ≤ b then a else b := fun a b => by
      unfold natMin; by_cases h : a ≤ b
      · rw [if_pos (Nat.ble_eq.mpr h), if_pos h]
      · have hb : Nat.ble a b = false := by cases h1 : Nat.ble a b; rfl; exact absurd (Nat.ble_eq.mp h1) h
        rw [if_neg (by rw [hb]; simp), if_neg h]
    have hc1 : (Nat.ble curLen maxFace && Nat.ble (P.nv + curFresh) maxVerts) =
        (decide (curLen ≤ maxFace) && decide (P.nv + curFresh ≤ maxVerts)) := by
      apply Bool.eq_iff_iff.mpr; simp [Nat.ble_eq]
    have hc2 : (Nat.ble (curLen + 1) maxFace && Nat.ble (P.nv + curFresh) maxVerts && Nat.blt (lastCi + 1) m) =
        (decide (curLen + 1 ≤ maxFace) && decide (P.nv + curFresh ≤ maxVerts) && decide (lastCi + 1 < m)) := by
      apply Bool.eq_iff_iff.mpr; simp [Nat.ble_eq, Nat.blt_eq]
    have hminP : (if Nat.blt curLen 3 then 3 - curLen else 0) = (if curLen < 3 then 3 - curLen else 0) := by
      by_cases h : curLen < 3
      · rw [if_pos (Nat.blt_eq.mpr h), if_pos h]
      · have hb : Nat.blt curLen 3 = false := by cases h1 : Nat.blt curLen 3; rfl; exact absurd (Nat.blt_eq.mp h1) h
        rw [if_neg (by rw [hb]; simp), if_neg h]
    simp only [hmin, hc1, hc2, hminP]
    rw [contCiLoopFast_eq P C lastCi curLen curFresh _ _ (validPeelSpecsAux maxFace maxVerts P C m f) ih]
    dsimp only
    by_cases h1 : (decide (curLen ≤ maxFace) && decide (P.nv + curFresh ≤ maxVerts)) = true
    · rw [if_pos h1, if_pos h1]
      by_cases hmp : (if curLen < 3 then 3 - curLen else 0) ≤
          (if maxFace - curLen ≤ maxVerts - (P.nv + curFresh) then maxFace - curLen else maxVerts - (P.nv + curFresh))
      · rw [if_pos (Nat.ble_eq.mpr hmp), if_pos hmp, closeLoopFast_eq]
        by_cases h2 : (decide (curLen + 1 ≤ maxFace) && decide (P.nv + curFresh ≤ maxVerts) && decide (lastCi + 1 < m)) = true
        · rw [if_pos h2, if_pos h2, List.append_assoc]
        · rw [if_neg h2, if_neg h2, List.append_nil]
      · have hbf : Nat.ble (if curLen < 3 then 3 - curLen else 0)
            (if maxFace - curLen ≤ maxVerts - (P.nv + curFresh) then maxFace - curLen else maxVerts - (P.nv + curFresh)) = false := by
          cases hb : Nat.ble _ _; rfl; exact absurd (Nat.ble_eq.mp hb) hmp
        rw [if_neg (by rw [hbf]; simp), if_neg hmp]
        by_cases h2 : (decide (curLen + 1 ≤ maxFace) && decide (P.nv + curFresh ≤ maxVerts) && decide (lastCi + 1 < m)) = true
        · rw [if_pos h2, if_pos h2, List.nil_append]
        · rw [if_neg h2, if_neg h2, List.nil_append, List.nil_append]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : (decide (curLen + 1 ≤ maxFace) && decide (P.nv + curFresh ≤ maxVerts) && decide (lastCi + 1 < m)) = true
      · rw [if_pos h2, if_pos h2, List.nil_append]
      · rw [if_neg h2, if_neg h2, List.nil_append, List.nil_append]

theorem staticPeelSuccsFast_eq (maxFace maxVerts : ℕ) (P : PeelState) (holeIdx rot : ℕ) :
    staticPeelSuccsFast maxFace maxVerts P holeIdx rot = staticPeelSuccs maxFace maxVerts P holeIdx rot := by
  unfold staticPeelSuccsFast staticPeelSuccs
  dsimp only
  have hmap : ∀ (sps : List PeelSpec),
      mapApplyPeelFastC P
        (rotateFast (match listGetOpt P.holes holeIdx with | some h => h | none => []) rot)
        (listLenAux (rotateFast (match listGetOpt P.holes holeIdx with | some h => h | none => []) rot) 0)
        (eraseIdxFast P.holes holeIdx)
        (natGet (rotateFast (match listGetOpt P.holes holeIdx with | some h => h | none => []) rot) 0)
        (natGet (rotateFast (match listGetOpt P.holes holeIdx with | some h => h | none => []) rot) 1)
        sps =
      sps.map (applyPeelSpec P holeIdx rot) := by
    intro sps; induction sps with
    | nil => rfl
    | cons sp rest ih => simp only [mapApplyPeelFastC, List.map_cons, ih, applyPeelSpecFastC_eq]
  refine (hmap _).trans ?_
  congr 1
  have hh0 : (match listGetOpt P.holes holeIdx with | some h => h | none => []) = P.holes.getD holeIdx [] := by
    rw [listGetOpt_eq, List.getD_eq_getElem?_getD]; cases P.holes[holeIdx]? <;> rfl
  rw [validPeelSpecsFast_eq, List.append_nil, listLenAux_eq, Nat.zero_add, rotateFast_eq]
  unfold validPeelSpecs
  have hmatch : (match listGetOpt P.holes holeIdx with | some h => h | none => []) = P.holes.getD holeIdx [] := hh0
  cases hopt : listGetOpt P.holes holeIdx with
  | none =>
    have hnone : P.holes.getD holeIdx [] = [] := by
      rw [List.getD_eq_getElem?_getD, ← listGetOpt_eq, hopt]; rfl
    rw [hnone]
  | some h =>
    have hsome : P.holes.getD holeIdx [] = h := by
      rw [List.getD_eq_getElem?_getD, ← listGetOpt_eq, hopt]; rfl
    rw [hsome]

/-! ## §3 Fast Squander & Scan Functions Match Reference Definitions -/

theorem squanderFaceFast_eq (k : ℕ) : squanderFaceFast k = squanderFace k := by
  unfold squanderFaceFast squanderFace
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | _ + 7 => rfl

theorem squanderVertexFast_eq (t q : ℕ) : squanderVertexFast t q = squanderVertex t q := by
  unfold squanderVertexFast squanderVertex
  match t, q with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, _ + 5
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, _ + 4
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, _ + 4
  | 3, 0 | 3, 1 | 3, 2 | 3, _ + 3
  | 4, 0 | 4, 1 | 4, _ + 2
  | 5, 0 | 5, 1 | 5, _ + 2
  | 6, 0 | 6, _ + 1
  | 7, 0 | 7, _ + 1
  | _ + 8, _ => rfl

theorem squanderVertexS7Fast_zero_eq (t q : ℕ) :
    squanderVertexS7Fast t q 0 0 = squanderVertexS7 t q 0 0 := by
  simpa [squanderVertexS7Fast, squanderVertexS7] using squanderVertexFast_eq t q

theorem faceSqSumAux_eq (fs : List (List ℕ)) (acc : ℕ) :
    faceSqSumAux fs acc = acc + (fs.map fun f => squanderFace f.length).sum := by
  induction fs generalizing acc with
  | nil => simp [faceSqSumAux]
  | cons f rest ih =>
    match f with
    | [a, b, c] => simp [faceSqSumAux, squanderFace, ih]
    | [a, b, c, d] => simp only [faceSqSumAux, List.map_cons, List.sum_cons, ih]; simp [squanderFace]; omega
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp only [faceSqSumAux, listLenAux_eq, Nat.zero_add, squanderFaceFast_eq, ih, List.map_cons, List.sum_cons]; omega

theorem faceSqSum_eq (fs : List (List ℕ)) :
    faceSqSum fs = (fs.map fun f => squanderFace f.length).sum := by
  simp [faceSqSum, faceSqSumAux_eq]

theorem vCountFinalsAux_eq (v : ℕ) (fs : List (List ℕ)) (t q r5 r6 : ℕ) :
    vCountFinalsAux v fs t q r5 r6 =
      ⟨t + (fs.filter fun f => decide (v ∈ f ∧ f.length = 3)).length,
       q + (fs.filter fun f => decide (v ∈ f ∧ f.length = 4)).length,
       r5 + (fs.filter fun f => decide (v ∈ f ∧ f.length = 5)).length,
       r6 + (fs.filter fun f => decide (v ∈ f ∧ f.length = 6)).length⟩ := by
  induction fs generalizing t q r5 r6 with
  | nil => simp [vCountFinalsAux]
  | cons f rest ih =>
    unfold vCountFinalsAux
    by_cases hv : v ∈ f
    · rw [if_pos ((natContains_eq v f).mpr hv), listLenAux_eq, Nat.zero_add]
      match hlen : f.length with
      | 3 => simp [ih, hv, hlen]; omega
      | 4 => simp [ih, hv, hlen]; omega
      | 5 => simp [ih, hv, hlen]; omega
      | 6 => simp [ih, hv, hlen]; omega
      | 0 | 1 | 2 | _ + 7 => simp [ih, hv, hlen]
    · have hfalse : natContains v f = false := by
        cases h : natContains v f; rfl; exact absurd ((natContains_eq v f).mp h) hv
      rw [if_neg (by rw [hfalse]; simp), ih]; simp [hv]

theorem vCountHolesAux_eq (v : ℕ) (hs : List (List ℕ)) (acc : ℕ) :
    vCountHolesAux v hs acc = acc + (hs.filter fun h => decide (v ∈ h)).length := by
  induction hs generalizing acc with
  | nil => simp [vCountHolesAux]
  | cons h rest ih =>
    unfold vCountHolesAux
    by_cases hv : v ∈ h
    · rw [if_pos ((natContains_eq v h).mpr hv), ih]; simp [hv]; omega
    · have hf : natContains v h = false := by
        cases hb : natContains v h; rfl; exact absurd ((natContains_eq v h).mp hb) hv
      rw [if_neg (by rw [hf]; simp), ih]; simp [hv]

theorem singleVScanFinals_eq (v : ℕ) (fs : List (List ℕ)) (fsq t q r5 r6 : ℕ) :
    singleVScanFinals v fs fsq t q r5 r6 =
      (faceSqSumAux fs fsq, vCountFinalsAux v fs t q r5 r6) := by
  induction fs generalizing fsq t q r5 r6 with
  | nil => rfl
  | cons f rest ih =>
    match f with
    | [a, b, c] =>
      have hm : (Nat.beq v a || Nat.beq v b || Nat.beq v c) = natContains v [a, b, c] := by
        apply Bool.eq_iff_iff.mpr; simp [natContains_eq, Nat.beq_eq, or_assoc]
      simp only [singleVScanFinals, faceSqSumAux, vCountFinalsAux, hm, listLenAux]
      split <;> exact ih _ _ _ _ _
    | [a, b, c, d] =>
      have hm : (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d) = natContains v [a, b, c, d] := by
        apply Bool.eq_iff_iff.mpr; simp [natContains_eq, Nat.beq_eq, or_assoc]
      simp only [singleVScanFinals, faceSqSumAux, vCountFinalsAux, hm, listLenAux]
      split <;> exact ih _ _ _ _ _
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp only [singleVScanFinals, faceSqSumAux, vCountFinalsAux]
      split
      · generalize listLenAux _ 0 = k; rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> exact ih _ _ _ _ _
      · exact ih _ _ _ _ _

private theorem pairVScanFinals_gen {u v : ℕ} {f : List ℕ} {rest : List (List ℕ)}
    {fsq tu qu r5u r6u tv qv r5v r6v : ℕ} {res : ℕ × VCountP × VCountP}
    (hstep :
      (if natContains u f && natContains v f then none
       else
         let k := listLenAux f 0
         let fsq' := fsq + squanderFaceFast k
         if natContains u f then
           match k with
           | 3 => pairVScanFinals u v rest fsq' (tu + 1) qu r5u r6u tv qv r5v r6v
           | 4 => pairVScanFinals u v rest fsq' tu (qu + 1) r5u r6u tv qv r5v r6v
           | 5 => pairVScanFinals u v rest fsq' tu qu (r5u + 1) r6u tv qv r5v r6v
           | 6 => pairVScanFinals u v rest fsq' tu qu r5u (r6u + 1) tv qv r5v r6v
           | _ => pairVScanFinals u v rest fsq' tu qu r5u r6u tv qv r5v r6v
         else if natContains v f then
           match k with
           | 3 => pairVScanFinals u v rest fsq' tu qu r5u r6u (tv + 1) qv r5v r6v
           | 4 => pairVScanFinals u v rest fsq' tu qu r5u r6u tv (qv + 1) r5v r6v
           | 5 => pairVScanFinals u v rest fsq' tu qu r5u r6u tv qv (r5v + 1) r6v
           | 6 => pairVScanFinals u v rest fsq' tu qu r5u r6u tv qv r5v (r6v + 1)
           | _ => pairVScanFinals u v rest fsq' tu qu r5u r6u tv qv r5v r6v
         else
           pairVScanFinals u v rest fsq' tu qu r5u r6u tv qv r5v r6v) = some res)
    (hfsq : faceSqSumAux (f :: rest) fsq = faceSqSumAux rest (fsq + squanderFaceFast (listLenAux f 0)))
    (ih : ∀ fsq' tu' qu' r5u' r6u' tv' qv' r5v' r6v',
      pairVScanFinals u v rest fsq' tu' qu' r5u' r6u' tv' qv' r5v' r6v' = some res →
      (∀ x ∈ rest, ¬(u ∈ x ∧ v ∈ x)) ∧
      res = (faceSqSumAux rest fsq', vCountFinalsAux u rest tu' qu' r5u' r6u', vCountFinalsAux v rest tv' qv' r5v' r6v')) :
    (∀ x ∈ f :: rest, ¬(u ∈ x ∧ v ∈ x)) ∧
    res = (faceSqSumAux (f :: rest) fsq, vCountFinalsAux u (f :: rest) tu qu r5u r6u, vCountFinalsAux v (f :: rest) tv qv r5v r6v) := by
  have hnotboth : ∀ (bu bv : Bool), natContains u f = bu → natContains v f = bv →
      ¬(bu = true ∧ bv = true) → (∀ x ∈ rest, ¬(u ∈ x ∧ v ∈ x)) →
      ∀ x ∈ f :: rest, ¬(u ∈ x ∧ v ∈ x) := by
    intro bu bv hbu hbv hnb hr x hx
    rcases List.mem_cons.mp hx with rfl | hxr
    · rintro ⟨hu1, hv1⟩
      exact hnb ⟨hbu ▸ (natContains_eq u x).mpr hu1, hbv ▸ (natContains_eq v x).mpr hv1⟩
    · exact hr x hxr
  cases hcu : natContains u f <;> cases hcv : natContains v f <;> simp only [hcu, hcv, Bool.and_self,
    Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hstep
  · obtain ⟨hr, hres⟩ := ih _ _ _ _ _ _ _ _ _ hstep
    refine ⟨hnotboth false false hcu hcv (by simp) hr, ?_⟩
    rw [hfsq]; simpa [vCountFinalsAux, hcu, hcv] using hres
  · generalize hk : listLenAux f 0 = k at hstep
    have hcase : ∀ tv' qv' r5v' r6v',
        pairVScanFinals u v rest (fsq + squanderFaceFast k) tu qu r5u r6u tv' qv' r5v' r6v' = some res →
        (∀ x ∈ f :: rest, ¬(u ∈ x ∧ v ∈ x)) ∧
        res = (faceSqSumAux (f :: rest) fsq, vCountFinalsAux u (f :: rest) tu qu r5u r6u, vCountFinalsAux v rest tv' qv' r5v' r6v') := by
      intro tv' qv' r5v' r6v' hp
      obtain ⟨hr, hres⟩ := ih _ _ _ _ _ _ _ _ _ hp
      exact ⟨hnotboth false true hcu hcv (by simp) hr, by rw [hfsq, hk]; simpa [vCountFinalsAux, hcu] using hres⟩
    rcases k with _ | _ | _ | _ | _ | _ | _ | k <;>
      simpa [vCountFinalsAux, hcu, hcv, hk] using hcase _ _ _ _ hstep
  · generalize hk : listLenAux f 0 = k at hstep
    have hcase : ∀ tu' qu' r5u' r6u',
        pairVScanFinals u v rest (fsq + squanderFaceFast k) tu' qu' r5u' r6u' tv qv r5v r6v = some res →
        (∀ x ∈ f :: rest, ¬(u ∈ x ∧ v ∈ x)) ∧
        res = (faceSqSumAux (f :: rest) fsq, vCountFinalsAux u rest tu' qu' r5u' r6u', vCountFinalsAux v (f :: rest) tv qv r5v r6v) := by
      intro tu' qu' r5u' r6u' hp
      obtain ⟨hr, hres⟩ := ih _ _ _ _ _ _ _ _ _ hp
      exact ⟨hnotboth true false hcu hcv (by simp) hr, by rw [hfsq, hk]; simpa [vCountFinalsAux, hcv] using hres⟩
    rcases k with _ | _ | _ | _ | _ | _ | _ | k <;>
      simpa [vCountFinalsAux, hcu, hcv, hk] using hcase _ _ _ _ hstep
  · cases hstep

theorem pairVScanFinals_eq {u v : ℕ} {fs : List (List ℕ)} {fsq tu qu r5u r6u tv qv r5v r6v : ℕ}
    {res : ℕ × VCountP × VCountP}
    (h : pairVScanFinals u v fs fsq tu qu r5u r6u tv qv r5v r6v = some res) :
    (∀ f ∈ fs, ¬(u ∈ f ∧ v ∈ f)) ∧
    res = (faceSqSumAux fs fsq, vCountFinalsAux u fs tu qu r5u r6u, vCountFinalsAux v fs tv qv r5v r6v) := by
  induction fs generalizing fsq tu qu r5u r6u tv qv r5v r6v with
  | nil =>
    simp only [pairVScanFinals, Option.some.injEq] at h
    exact ⟨fun _ hf => absurd hf (List.not_mem_nil), h.symm⟩
  | cons f rest ih =>
    have hnotboth : ∀ (bu bv : Bool), natContains u f = bu → natContains v f = bv →
        ¬(bu = true ∧ bv = true) → (∀ x ∈ rest, ¬(u ∈ x ∧ v ∈ x)) →
        ∀ x ∈ f :: rest, ¬(u ∈ x ∧ v ∈ x) := by
      intro bu bv hbu hbv hnb hr x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · rintro ⟨hu1, hv1⟩
        exact hnb ⟨hbu ▸ (natContains_eq u x).mpr hu1, hbv ▸ (natContains_eq v x).mpr hv1⟩
      · exact hr x hxr
    match f with
    | [a, b, c] =>
      have hhu : (Nat.beq u a || Nat.beq u b || Nat.beq u c) = natContains u [a, b, c] :=
        Bool.eq_iff_iff.mpr (by simp [natContains_eq, Nat.beq_eq, or_assoc])
      have hhv : (Nat.beq v a || Nat.beq v b || Nat.beq v c) = natContains v [a, b, c] :=
        Bool.eq_iff_iff.mpr (by simp [natContains_eq, Nat.beq_eq, or_assoc])
      simp only [pairVScanFinals, hhu, hhv] at h
      cases hcu : natContains u [a, b, c] <;> cases hcv : natContains v [a, b, c] <;>
        simp [hcu, hcv] at h
      · obtain ⟨hr, hres⟩ := ih h
        exact ⟨hnotboth false false hcu hcv (by simp) hr, by simpa [faceSqSumAux, vCountFinalsAux, listLenAux, hcu, hcv] using hres⟩
      · obtain ⟨hr, hres⟩ := ih h
        exact ⟨hnotboth false true hcu hcv (by simp) hr, by simpa [faceSqSumAux, vCountFinalsAux, listLenAux, hcu, hcv] using hres⟩
      · obtain ⟨hr, hres⟩ := ih h
        exact ⟨hnotboth true false hcu hcv (by simp) hr, by simpa [faceSqSumAux, vCountFinalsAux, listLenAux, hcu, hcv] using hres⟩
    | [a, b, c, d] =>
      have hhu : (Nat.beq u a || Nat.beq u b || Nat.beq u c || Nat.beq u d) = natContains u [a, b, c, d] :=
        Bool.eq_iff_iff.mpr (by simp [natContains_eq, Nat.beq_eq, or_assoc])
      have hhv : (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d) = natContains v [a, b, c, d] :=
        Bool.eq_iff_iff.mpr (by simp [natContains_eq, Nat.beq_eq, or_assoc])
      simp only [pairVScanFinals, hhu, hhv] at h
      cases hcu : natContains u [a, b, c, d] <;> cases hcv : natContains v [a, b, c, d] <;>
        simp [hcu, hcv] at h
      · obtain ⟨hr, hres⟩ := ih h
        exact ⟨hnotboth false false hcu hcv (by simp) hr, by simpa [faceSqSumAux, vCountFinalsAux, listLenAux, hcu, hcv] using hres⟩
      · obtain ⟨hr, hres⟩ := ih h
        exact ⟨hnotboth false true hcu hcv (by simp) hr, by simpa [faceSqSumAux, vCountFinalsAux, listLenAux, hcu, hcv] using hres⟩
      · obtain ⟨hr, hres⟩ := ih h
        exact ⟨hnotboth true false hcu hcv (by simp) hr, by simpa [faceSqSumAux, vCountFinalsAux, listLenAux, hcu, hcv] using hres⟩
    | [] => exact pairVScanFinals_gen h rfl (fun _ _ _ _ _ _ _ _ _ hp => ih hp)
    | [a] => exact pairVScanFinals_gen h rfl (fun _ _ _ _ _ _ _ _ _ hp => ih hp)
    | [a, b] => exact pairVScanFinals_gen h rfl (fun _ _ _ _ _ _ _ _ _ hp => ih hp)
    | a :: b :: c :: d :: e :: tl => exact pairVScanFinals_gen h rfl (fun _ _ _ _ _ _ _ _ _ hp => ih hp)

theorem pairVScanHoles_eq {u v : ℕ} {hs : List (List ℕ)} {hu0 hv0 : ℕ} {res : ℕ × ℕ}
    (h : pairVScanHoles u v hs hu0 hv0 = some res) :
    (∀ x ∈ hs, ¬(u ∈ x ∧ v ∈ x)) ∧ res = (vCountHolesAux u hs hu0, vCountHolesAux v hs hv0) := by
  induction hs generalizing hu0 hv0 with
  | nil =>
    simp only [pairVScanHoles, Option.some.injEq] at h
    exact ⟨fun _ hx => absurd hx (List.not_mem_nil), h.symm⟩
  | cons x rest ih =>
    simp only [pairVScanHoles] at h
    cases hcu : natContains u x <;> cases hcv : natContains v x <;> simp [hcu, hcv] at h
    · obtain ⟨hr, hres⟩ := ih h
      refine ⟨fun y hy => ?_, by simpa [vCountHolesAux, hcu, hcv] using hres⟩
      rcases List.mem_cons.mp hy with rfl | hyr
      · rintro ⟨hu1, _⟩; exact Bool.noConfusion (hcu.symm.trans ((natContains_eq u y).mpr hu1))
      · exact hr y hyr
    · obtain ⟨hr, hres⟩ := ih h
      refine ⟨fun y hy => ?_, by simpa [vCountHolesAux, hcu, hcv] using hres⟩
      rcases List.mem_cons.mp hy with rfl | hyr
      · rintro ⟨hu1, _⟩; exact Bool.noConfusion (hcu.symm.trans ((natContains_eq u y).mpr hu1))
      · exact hr y hyr
    · obtain ⟨hr, hres⟩ := ih h
      refine ⟨fun y hy => ?_, by simpa [vCountHolesAux, hcu, hcv] using hres⟩
      rcases List.mem_cons.mp hy with rfl | hyr
      · rintro ⟨_, hv1⟩; exact Bool.noConfusion (hcv.symm.trans ((natContains_eq v y).mpr hv1))
      · exact hr y hyr

end Kepler.Graphs.StaticCert
