/-
Zero-sorry, standard-three soundness proofs for `Kepler.Graphs.KernCertFast`.

Proves:
1. Zero-typeclass primitive specs (`natGet`, `faceListGet`, `natContains`, `listNatEqFast`,
   `nextNat`, `isFinalFaces`, `findMinimalNonFinal`, `minimalVertexFast`, `squanderFaceFast`,
   `squanderVertexFast`, `b2RowInfoFast`, `pruneB1Fast`, `b2FarkasCheckFast`).
2. GMP bitmask algebra (`bitOf`, `bitOf_add_pow2`, `maskOfList`, `natNodupMask_sound`).
3. Opt A soundness: `checkIsoWitnessFast_sound`.
4. Opt B soundness: `enumFast56_eq`, `buildBvs_spec`, `dupEdgeFast_imp_duplicateEdge`,
   `containsDupEdgeFast_imp`, `projDegExceeds_sound`.
5. Opt C soundness: `b2FarkasCheckForPoly_sound`, `checkSplitPolyBound_sound`.
6. Opt D soundness: `replaceNfFace_eq`, `splitBetweenFast_eq`, `updateFaceListAtMask_eq`,
   `splitFaceFast_false_eq`, `makeFaceFinalFast_eq`, `splitFaceFast_true_eq`,
   `subdivFaceFast_eq`.
7. Top-level soundness: `expandSplitFast_sound`, `runCertFast_sound`, `runCertFastChunk_append`,
   `runCertFastChunk_sound`, `same_p_tame_of_cert_fast`, `same_p_tame_of_cert_fast_root`.
-/
import Kepler.Graphs.KernCertFast
import Kepler.Graphs.KernCertSound

namespace Kepler.Graphs.KernCertFast
open Kepler.Graphs Kepler.Graphs.KernCert

/-! ### 1. Zero-Typeclass Primitive & Fast B1/B2 Specs -/

theorem natBeq_eq_beq (a b : Nat) : Nat.beq a b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp [Nat.beq_eq, beq_iff_eq]

theorem natBeq_false_iff (a b : Nat) : Nat.beq a b = false ↔ a ≠ b := by
  rw [natBeq_eq_beq]
  exact beq_eq_false_iff_ne

theorem natGet_eq_getD (xs : List Nat) (i : Nat) : natGet xs i = xs.getD i 0 := by
  induction xs generalizing i with
  | nil => simp [natGet]
  | cons a as ih =>
    cases i with
    | zero => simp [natGet]
    | succ n => simp [natGet, ih]

theorem natListGet_eq_getD (xs : List (List Nat)) (i : Nat) : natListGet xs i = xs.getD i [] := by
  induction xs generalizing i with
  | nil => simp [natListGet]
  | cons a as ih =>
    cases i with
    | zero => simp [natListGet]
    | succ n => simp [natListGet, ih]

theorem faceListGet_eq_getD (xs : List (List Face)) (i : Nat) : faceListGet xs i = xs.getD i [] := by
  induction xs generalizing i with
  | nil => simp [faceListGet]
  | cons a as ih =>
    cases i with
    | zero => simp [faceListGet]
    | succ n => simp [faceListGet, ih]

theorem natContains_iff (v : Nat) (xs : List Nat) : natContains v xs = true ↔ v ∈ xs := by
  induction xs with
  | nil => simp [natContains]
  | cons x xs ih =>
    simp only [natContains, List.mem_cons]
    by_cases h : x = v
    · subst h; simp
    · have hb : Nat.beq x v = false := (natBeq_false_iff x v).mpr h
      simp [hb, Ne.symm h, ih]

theorem natNodup_sound {xs : List Nat} (h : natNodup xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [natNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hmem
    have hc := (natContains_iff x xs).mpr hmem
    rw [h.1] at hc; cases hc

theorem listNatEqFast_iff (xs ys : List Nat) : listNatEqFast xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [listNatEqFast]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listNatEqFast]
    | cons y ys =>
      simp only [listNatEqFast, Bool.and_eq_true, Nat.beq_eq, List.cons.injEq, ih]

theorem nextNat_eq_nextElem (xs : List Nat) (b x : Nat) : nextNat xs b x = nextElem xs b x := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [nextNat, nextElem]
    have hbeq : Nat.beq x a = (x == a) := natBeq_eq_beq x a
    rw [hbeq]
    split
    · cases as <;> rfl
    · exact ih

theorem isFinalFaces_eq_final (g : Graph) : isFinalFaces g.faces = g.final := by
  have haux : ∀ fs : List Face, isFinalFaces fs = (fs.filter (fun f => !f.final)).isEmpty := by
    intro fs
    induction fs with
    | nil => rfl
    | cons f rest ih =>
      simp only [isFinalFaces, List.filter_cons, Face.final] at ih ⊢
      cases f.isFinal <;> simp [ih]
  exact haux g.faces

theorem minimal_cons_aux {α : Type _} [Inhabited α] (m : α → Nat) :
    ∀ (xs : List α) (best : α),
      (xs.foldl (fun b y => if m y < m b then y else b) best) = minimal m (best :: xs) := by
  intro xs
  induction xs with
  | nil => intro best; simp [minimal]
  | cons y ys ih =>
    intro best
    simp only [List.foldl_cons]
    have h1 := ih (if m y < m best then y else best)
    rw [h1]
    have hmin_cons : ∀ (a b : α) (l : List α),
        minimal m (a :: b :: l) = if m a ≤ m (minimal m (b :: l)) then a else minimal m (b :: l) := by
      intro a b l; simp [minimal]
    have hstep : ∀ (a b : α) (l : List α),
        minimal m ((if m b < m a then b else a) :: l) = minimal m (a :: b :: l) := by
      intro a b l
      induction l generalizing a b with
      | nil =>
        simp only [minimal, List.isEmpty_nil, List.isEmpty_cons, ↓reduceIte, Bool.false_eq_true]
        by_cases hba : m b < m a
        · rw [if_pos hba, if_neg (by omega)]
        · rw [if_neg hba, if_pos (by omega)]
      | cons c cs ihl =>
        rw [hmin_cons a b (c :: cs), hmin_cons b c cs]
        by_cases hba : m b < m a
        · rw [if_pos hba, hmin_cons b c cs]
          by_cases hbc : m b ≤ m (minimal m (c :: cs))
          · rw [if_pos hbc, if_neg (by omega)]
          · rw [if_neg hbc]
            have hlt : m (minimal m (c :: cs)) < m b := by omega
            rw [if_neg (by omega)]
        · rw [if_neg hba, hmin_cons a c cs]
          by_cases hbc : m b ≤ m (minimal m (c :: cs))
          · rw [if_pos hbc]
            have hac : m a ≤ m (minimal m (c :: cs)) := by omega
            rw [if_pos hac, if_pos (by omega)]
          · rw [if_neg hbc]
    exact hstep best y ys

theorem minimalNonFinalAux_eq (fs : List Face) (best : Face) (bestLen : Nat)
    (hlen : bestLen = best.vertices.length) :
    minimalNonFinalAux fs best bestLen = minimal (fun f => f.vertices.length) (best :: fs.filter (fun f => !f.final)) := by
  subst hlen
  have haux : ∀ (fs : List Face) (best : Face),
      minimalNonFinalAux fs best best.vertices.length =
        (fs.filter (fun f => !f.final)).foldl (fun b y => if y.vertices.length < b.vertices.length then y else b) best := by
    intro fs
    induction fs with
    | nil => intro best; rfl
    | cons f rest ih =>
      intro best
      simp only [minimalNonFinalAux, List.filter_cons, Face.final]
      cases f.isFinal with
      | true =>
        simp only [↓reduceIte, Bool.not_true]
        exact ih best
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.foldl_cons]
        cases hlt : Nat.blt f.vertices.length best.vertices.length with
        | true =>
          have hlt' := Nat.blt_eq.mp hlt
          simp only [↓reduceIte, hlt']
          exact ih f
        | false =>
          have hge : ¬ (f.vertices.length < best.vertices.length) := fun hc => by
            have := Nat.blt_eq.mpr hc; rw [hlt] at this; cases this
          simp only [Bool.false_eq_true, ↓reduceIte, hge]
          exact ih best
  rw [haux, minimal_cons_aux]

theorem findMinimalNonFinal_eq (g : Graph) :
    findMinimalNonFinal g.faces =
      if (nonFinals g).isEmpty then none else some (minimalFace (nonFinals g)) := by
  have haux : ∀ fs : List Face,
      findMinimalNonFinal fs =
        if (fs.filter (fun f => !f.final)).isEmpty then none
        else some (minimal (fun f => f.vertices.length) (fs.filter (fun f => !f.final))) := by
    intro fs
    induction fs with
    | nil => rfl
    | cons f rest ih =>
      simp only [findMinimalNonFinal, List.filter_cons, Face.final]
      cases f.isFinal with
      | true =>
        simp only [↓reduceIte, Bool.not_true]
        exact ih
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.isEmpty_cons]
        rw [minimalNonFinalAux_eq rest f f.vertices.length rfl]
        rfl
  exact haux g.faces

theorem minimalVertexFast_eq (g : Graph) (f : Face) (hne : f.vertices ≠ []) :
    minimalVertexFast g f = minimalVertex g f := by
  have haux : ∀ (vs : List Vertex) (best : Vertex),
      minimalVertexAux g.heights vs best (natGet g.heights best) =
        vs.foldl (fun b y => if height g y < height g b then y else b) best := by
    intro vs
    induction vs with
    | nil => intro best; rfl
    | cons v rest ih =>
      intro best
      simp only [minimalVertexAux, List.foldl_cons]
      have hv : natGet g.heights v = height g v := natGet_eq_getD g.heights v
      have hb : natGet g.heights best = height g best := natGet_eq_getD g.heights best
      cases hlt : Nat.blt (natGet g.heights v) (natGet g.heights best) with
      | true =>
        have hlt' : height g v < height g best := by rw [← hv, ← hb]; exact Nat.blt_eq.mp hlt
        simp only [↓reduceIte, hlt', ih]
      | false =>
        have hge : ¬ (height g v < height g best) := fun hc => by
          have : Nat.blt (natGet g.heights v) (natGet g.heights best) = true :=
            Nat.blt_eq.mpr (by rw [hv, hb]; exact hc)
          rw [hlt] at this; cases this
        simp only [Bool.false_eq_true, ↓reduceIte, hge, ih]
  cases hvs : f.vertices with
  | nil => exact absurd hvs hne
  | cons v vs =>
    simp only [minimalVertexFast, minimalVertex, hvs]
    rw [haux, minimal_cons_aux]

theorem squanderFaceFast_eq (n : Nat) : squanderFaceFast n = squanderFace n := by
  unfold squanderFaceFast squanderFace squanderTarget
  by_cases h3 : n = 3
  · subst h3; rfl
  · by_cases h4 : n = 4
    · subst h4; rfl
    · by_cases h5 : n = 5
      · subst h5; rfl
      · by_cases h6 : n = 6
        · subst h6; rfl
        · simp [(natBeq_false_iff _ _).mpr h3, (natBeq_false_iff _ _).mpr h4,
                (natBeq_false_iff _ _).mpr h5, (natBeq_false_iff _ _).mpr h6, h3, h4, h5, h6]

theorem squanderVertexFast_eq (p q : Nat) : squanderVertexFast p q = squanderVertex p q := by
  unfold squanderVertexFast squanderVertex squanderTarget
  rcases Nat.lt_or_ge q 5 with hq | hq
  · rcases Nat.lt_or_ge p 8 with hp | hp
    · rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4) with rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have hp0 : p ≠ 0 := by omega
      have hp1 : p ≠ 1 := by omega
      have hp2 : p ≠ 2 := by omega
      have hp3 : p ≠ 3 := by omega
      have hp4 : p ≠ 4 := by omega
      have hp5 : p ≠ 5 := by omega
      have hp6 : p ≠ 6 := by omega
      have hp7 : p ≠ 7 := by omega
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7,
              (natBeq_false_iff _ _).mpr hp0, (natBeq_false_iff _ _).mpr hp1,
              (natBeq_false_iff _ _).mpr hp2, (natBeq_false_iff _ _).mpr hp3,
              (natBeq_false_iff _ _).mpr hp4, (natBeq_false_iff _ _).mpr hp5,
              (natBeq_false_iff _ _).mpr hp6, (natBeq_false_iff _ _).mpr hp7]
  · have hq0 : q ≠ 0 := by omega
    have hq1 : q ≠ 1 := by omega
    have hq2 : q ≠ 2 := by omega
    have hq3 : q ≠ 3 := by omega
    have hq4 : q ≠ 4 := by omega
    simp [hq0, hq1, hq2, hq3, hq4,
          (natBeq_false_iff _ _).mpr hq0, (natBeq_false_iff _ _).mpr hq1,
          (natBeq_false_iff _ _).mpr hq2, (natBeq_false_iff _ _).mpr hq3,
          (natBeq_false_iff _ _).mpr hq4]

theorem faceSquanderFast2_eq (fs : List Face) (acc : Nat) :
    faceSquanderFast2 fs acc = faceSquanderFast fs acc := by
  induction fs generalizing acc with
  | nil => rfl
  | cons f rest ih =>
    simp only [faceSquanderFast2, faceSquanderFast, squanderFaceFast_eq]
    exact ih _

theorem faceStatsFastAux_eq (fs : List Face) (deg : Nat) (fin : Bool) (t q e : Nat) :
    faceStatsFastAux fs deg fin t q e = faceStatsAux fs deg fin t q e := by
  induction fs generalizing deg fin t q e with
  | nil => rfl
  | cons f rest ih =>
    simp only [faceStatsFastAux, faceStatsAux]
    cases hfin : f.isFinal with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih _ _ _ _ _
    | true =>
      simp only [↓reduceIte]
      have hb3 : Nat.beq f.vertices.length 3 = (f.vertices.length == 3) := natBeq_eq_beq _ _
      have hb4 : Nat.beq f.vertices.length 4 = (f.vertices.length == 4) := natBeq_eq_beq _ _
      rw [hb3, hb4]
      split
      · exact ih _ _ _ _ _
      · split
        · exact ih _ _ _ _ _
        · split <;> exact ih _ _ _ _ _

theorem faceStatsFast_eq (fs : List Face) : faceStatsFast fs = faceStats fs :=
  faceStatsFastAux_eq fs 0 true 0 0 0

theorem natMin_eq_min (a b : Nat) : natMin a b = min a b := by
  unfold natMin
  cases h : Nat.ble a b with
  | true => exact (Nat.min_eq_left (Nat.ble_eq.mp h)).symm
  | false =>
    have hgt : b ≤ a := by
      by_contra hc
      have := Nat.ble_eq.mpr (show a ≤ b by omega)
      rw [h] at this; cases this
    exact (Nat.min_eq_right hgt).symm

theorem minBTriFast_eq (t d : Nat) : minBTriFast t d = minBTri t d := rfl

theorem minBGenFast_eq (t q d : Nat) : minBGenFast t q d = minBGen t q d := by
  unfold minBGenFast minBGen
  have h0 : Nat.beq q 0 = (q == 0) := natBeq_eq_beq _ _
  have h1 : Nat.beq q 1 = (q == 1) := natBeq_eq_beq _ _
  have h2 : Nat.beq q 2 = (q == 2) := natBeq_eq_beq _ _
  have h3 : Nat.beq q 3 = (q == 3) := natBeq_eq_beq _ _
  have h4 : Nat.beq q 4 = (q == 4) := natBeq_eq_beq _ _
  have ht0 : Nat.beq t 0 = (t == 0) := natBeq_eq_beq _ _
  rw [h0, h1, h2, h3, h4, ht0, minBTriFast_eq]
  rfl

theorem b2RowInfoFast_eq (maxDeg : Nat) (noNewExc : Bool) (deg : Nat) (finV : Bool) (t q e : Nat) :
    b2RowInfoFast maxDeg noNewExc deg finV t q e = b2RowInfo maxDeg noNewExc deg finV t q e := by
  unfold b2RowInfoFast b2RowInfo
  have he0 : Nat.beq e 0 = (e == 0) := natBeq_eq_beq _ _
  have he1 : Nat.beq e 1 = (e == 1) := natBeq_eq_beq _ _
  have hd6 : Nat.beq deg 6 = (deg == 6) := natBeq_eq_beq _ _
  have ht5 : Nat.beq t 5 = (t == 5) := natBeq_eq_beq _ _
  have hq0 : Nat.beq q 0 = (q == 0) := natBeq_eq_beq _ _
  simp only [he0, he1, hd6, ht5, hq0, squanderVertexFast_eq, minBGenFast_eq, natMin_eq_min,
             excessTCount, squanderTarget]

theorem pruneB1VertsFast_eq (md : Nat) (hmd : md ≤ 7) (fs : List (List Face)) :
    pruneB1VertsFast md fs = pruneB1Verts md fs := by
  induction fs with
  | nil => rfl
  | cons l rest ih =>
    unfold pruneB1VertsFast pruneB1Verts
    rw [faceStatsFast_eq]
    dsimp only
    set s := faceStats l
    have he0 : Nat.beq s.2.2.2.2 0 = (s.2.2.2.2 == 0) := natBeq_eq_beq _ _
    have hene : (!Nat.beq s.2.2.2.2 0) = (s.2.2.2.2 != 0) := by
      simp [bne, natBeq_eq_beq]
    have hqne : (!Nat.beq s.2.2.2.1 0) = (s.2.2.2.1 != 0) := by
      simp [bne, natBeq_eq_beq]
    have hd6 : Nat.beq s.1 6 = (s.1 == 6) := natBeq_eq_beq _ _
    have ht5 : Nat.beq s.2.2.1 5 = (s.2.2.1 == 5) := natBeq_eq_beq _ _
    have hq0 : Nat.beq s.2.2.2.1 0 = (s.2.2.2.1 == 0) := natBeq_eq_beq _ _
    have he1 : Nat.beq s.2.2.2.2 1 = (s.2.2.2.2 == 1) := natBeq_eq_beq _ _
    have hlim : (if Nat.beq s.2.2.2.2 0 then md else natMin 6 md) =
        min (if s.2.2.2.2 == 0 then 7 else 6) md := by
      rw [he0, natMin_eq_min]
      cases s.2.2.2.2 == 0
      · simp
      · simp [Nat.min_eq_right hmd]
    rw [hlim, hene, hqne]
    simp only [he0, hd6, ht5, hq0, he1, squanderVertexFast_eq, squanderTarget]
    rw [ih]
    rfl

theorem maxDegOfFsq_le_7 (fsq : Nat) : maxDegOfFsq fsq ≤ 7 := by
  unfold maxDegOfFsq
  split
  · omega
  · split <;> omega

theorem pruneB1Fast_eq (g : Graph) : pruneB1Fast g = pruneB1 g := by
  unfold pruneB1Fast pruneB1
  rw [faceSquanderFast2_eq]
  simp only [squanderTarget]
  split
  · rfl
  · split
    · rfl
    · exact pruneB1VertsFast_eq _ (maxDegOfFsq_le_7 _) _

theorem buildActiveDualsFast_eq (maxDeg : Nat) (noNewExc : Bool) (g : Graph)
    (ds : List (Nat × Nat)) (acc : List (Nat × Nat × Bool)) (lhs : Nat) :
    buildActiveDualsFast maxDeg noNewExc g ds acc lhs =
      buildActiveDuals maxDeg noNewExc g ds acc lhs := by
  induction ds generalizing acc lhs with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨v, y⟩ := p
    unfold buildActiveDualsFast buildActiveDuals
    dsimp only
    split
    · rfl
    · rw [faceListGet_eq_getD, faceStatsFast_eq, b2RowInfoFast_eq]
      simp only [natBeq_eq_beq]
      split
      · exact ih _ _
      · split <;> exact ih _ _

theorem faceDualSumFast_eq (vs : List Nat) (triOrNf : Bool)
    (active : List (Nat × Nat × Bool)) (acc : Nat) :
    faceDualSumFast vs triOrNf active acc = faceDualSum vs triOrNf active acc := by
  induction active generalizing acc with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨v, y, isTri⟩ := entry
    unfold faceDualSumFast faceDualSum
    have hc : natContains v vs = containsNat v vs := by
      apply Bool.eq_iff_iff.mpr
      rw [natContains_iff, containsNat_iff]
    rw [hc]
    exact ih _

theorem checkFacesDualFast_eq (D : Nat) (active : List (Nat × Nat × Bool))
    (fs : List Face) (lhs : Nat) :
    checkFacesDualFast D active fs lhs = checkFacesDual D active fs lhs := by
  induction fs generalizing lhs with
  | nil => rfl
  | cons f rest ih =>
    unfold checkFacesDualFast checkFacesDual
    dsimp only
    have h3 : Nat.beq f.vertices.length 3 = (f.vertices.length == 3) := natBeq_eq_beq _ _
    rw [h3, faceDualSumFast_eq, squanderFaceFast_eq]
    split
    · rfl
    · exact ih _

theorem b2FarkasCheckFast_eq (p : Nat) (g : Graph) (D : Nat) (duals : List (Nat × Nat)) :
    b2FarkasCheckFast p g D duals = b2FarkasCheck p g D duals := by
  unfold b2FarkasCheckFast b2FarkasCheck
  have hD : Nat.beq D 0 = (D == 0) := natBeq_eq_beq _ _
  rw [hD, faceSquanderFast2_eq]
  split
  · rfl
  · dsimp only
    rw [buildActiveDualsFast_eq]
    cases buildActiveDuals _ _ g duals [] 0 with
    | none => rfl
    | some pair =>
      obtain ⟨active, lhs0⟩ := pair
      dsimp only
      rw [checkFacesDualFast_eq]
      cases checkFacesDual D active g.faces lhs0 with
      | none => rfl
      | some lhs => rfl

/-! ### 2. GMP Bitmask Algebra (`bitOf`, `maskOfList`, `natNodupMask`) -/

def bitOf (mask k : Nat) : Bool :=
  Nat.beq (mask / 2 ^ k % 2) 1

theorem bitOf_zero (k : Nat) : bitOf 0 k = false := by
  simp [bitOf]
  decide

theorem bitOf_div_two (mask k : Nat) : bitOf (Nat.div mask 2) k = bitOf mask (k + 1) := by
  unfold bitOf
  have h : mask / 2 / 2 ^ k = mask / 2 ^ (k + 1) := by
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
  exact congrArg (fun z => Nat.beq (z % 2) 1) h

theorem bitOf_add_pow2 {mask x : Nat} (h0 : bitOf mask x = false) (k : Nat) :
    bitOf (mask + Nat.pow 2 x) k = (Nat.beq k x || bitOf mask k) := by
  change Nat.beq ((mask + 2 ^ x) / 2 ^ k % 2) 1 = (Nat.beq k x || Nat.beq (mask / 2 ^ k % 2) 1)
  unfold bitOf at h0
  have hmod0 : mask / 2 ^ x % 2 = 0 := by
    have hne : mask / 2 ^ x % 2 ≠ 1 := (natBeq_false_iff _ _).mp h0
    omega
  rcases Nat.lt_trichotomy k x with hkx | rfl | hxk
  · -- k < x: 2^x = 2^(x-k) * 2^k with 2^(x-k) even
    have hkne : Nat.beq k x = false := (natBeq_false_iff _ _).mpr (by omega)
    rw [hkne, Bool.false_or]
    have hpow : 2 ^ x = 2 ^ (x - k) * 2 ^ k := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hdiv : (mask + 2 ^ x) / 2 ^ k = mask / 2 ^ k + 2 ^ (x - k) := by
      rw [hpow, Nat.add_mul_div_right _ _ hpos]
    have heven : 2 ^ (x - k) % 2 = 0 := by
      have h1 : x - k = (x - k - 1) + 1 := by omega
      rw [h1, Nat.pow_succ]; omega
    have hmod : (mask + 2 ^ x) / 2 ^ k % 2 = mask / 2 ^ k % 2 := by
      rw [hdiv]; omega
    exact congrArg (fun z => Nat.beq z 1) hmod
  · -- k = x
    simp only [Nat.beq_refl, Bool.true_or]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hdiv : (mask + 2 ^ k) / 2 ^ k = mask / 2 ^ k + 1 := Nat.add_div_right mask hpos
    have hmod : (mask + 2 ^ k) / 2 ^ k % 2 = 1 := by rw [hdiv]; omega
    exact Nat.beq_eq.mpr hmod
  · -- x < k: no carry into bit k because bit x of mask is 0
    have hkne : Nat.beq k x = false := (natBeq_false_iff _ _).mpr (by omega)
    rw [hkne, Bool.false_or]
    have hposk : 0 < 2 ^ k := Nat.two_pow_pos k
    have hposx : 0 < 2 ^ x := Nat.two_pow_pos x
    have hdiv_eq : (mask + 2 ^ x) / 2 ^ k = mask / 2 ^ k := by
      set a := mask / 2 ^ k
      set b := mask % 2 ^ k
      have hmb : mask = b + 2 ^ k * a := (Nat.mod_add_div mask (2 ^ k)).symm
      have hblt : b < 2 ^ k := Nat.mod_lt mask hposk
      have hpowk : 2 ^ k = 2 ^ (k - (x + 1)) * 2 ^ (x + 1) := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have hpowk2 : 2 ^ k = 2 ^ x * (2 * 2 ^ (k - (x + 1))) := by
        rw [hpowk, Nat.pow_succ]
        rw [Nat.mul_comm (2 ^ (k - (x + 1))), Nat.mul_assoc, Nat.mul_comm 2]
      have hbmod0 : b / 2 ^ x % 2 = 0 := by
        have h1 : mask / 2 ^ x = b / 2 ^ x + 2 * (2 ^ (k - (x + 1)) * a) := by
          conv_lhs => rw [hmb, hpowk2, Nat.mul_assoc]
          rw [Nat.add_mul_div_left _ _ hposx, Nat.mul_assoc]
        rw [h1, Nat.add_mul_mod_self_left] at hmod0
        exact hmod0
      have hpos1 : 0 < 2 ^ (x + 1) := Nat.two_pow_pos (x + 1)
      set q := b / 2 ^ (x + 1)
      set r := b % 2 ^ (x + 1)
      have hbr : b = r + 2 ^ (x + 1) * q := (Nat.mod_add_div b (2 ^ (x + 1))).symm
      have hrlt : r < 2 ^ (x + 1) := Nat.mod_lt b hpos1
      have hrlt_x : r < 2 ^ x := by
        have hbdiv : b / 2 ^ x = r / 2 ^ x + 2 * q := by
          conv_lhs => rw [hbr, Nat.pow_succ, Nat.mul_assoc]
          rw [Nat.add_mul_div_left _ _ hposx]
        rw [hbdiv, Nat.add_mul_mod_self_left] at hbmod0
        have hrdiv_lt : r / 2 ^ x < 2 := by
          rw [Nat.div_lt_iff_lt_mul hposx]
          rw [Nat.pow_succ, Nat.mul_comm] at hrlt
          exact hrlt
        rw [Nat.mod_eq_of_lt hrdiv_lt] at hbmod0
        exact (Nat.div_eq_zero_iff_lt hposx).mp hbmod0
      have hb_add_lt : b + 2 ^ x < 2 ^ k := by
        have hqlt : q < 2 ^ (k - (x + 1)) := by
          rw [Nat.div_lt_iff_lt_mul hpos1]
          rw [hpowk] at hblt
          exact hblt
        have hq1 : q + 1 ≤ 2 ^ (k - (x + 1)) := Nat.succ_le_of_lt hqlt
        have hstep1 : 2 ^ (x + 1) * (q + 1) ≤ 2 ^ k := by
          rw [hpowk, Nat.mul_comm (2 ^ (x + 1))]
          exact Nat.mul_le_mul_right (2 ^ (x + 1)) hq1
        have hdist : 2 ^ (x + 1) * (q + 1) = 2 ^ (x + 1) * q + 2 ^ (x + 1) := Nat.mul_succ _ _
        have h2x : 2 ^ (x + 1) = 2 ^ x + 2 ^ x := by rw [Nat.pow_succ]; omega
        omega
      have hm_add : mask + 2 ^ x = (b + 2 ^ x) + 2 ^ k * a := by omega
      rw [hm_add, Nat.add_mul_div_left _ _ hposk, Nat.div_eq_of_lt hb_add_lt, Nat.zero_add]
    exact congrArg (fun z => Nat.beq (z % 2) 1) hdiv_eq

theorem bitOf_two_pow_sub_one {m j : Nat} (hj : j < m) :
    bitOf (Nat.pow 2 m - 1) j = true := by
  change Nat.beq ((2 ^ m - 1) / 2 ^ j % 2) 1 = true
  have hposj : 0 < 2 ^ j := Nat.two_pow_pos j
  have hpow : 2 ^ m = 2 ^ (m - j) * 2 ^ j := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hge1 : 1 ≤ 2 ^ (m - j) := Nat.two_pow_pos (m - j)
  have hle : 2 ^ j ≤ 2 ^ m := by
    rw [hpow]
    exact Nat.le_mul_of_pos_left _ hge1
  have heq : 2 ^ m - 1 = (2 ^ j - 1) + 2 ^ j * (2 ^ (m - j) - 1) := by
    have hmul : 2 ^ j * (2 ^ (m - j) - 1) = 2 ^ m - 2 ^ j := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm, ← hpow]
    omega
  rw [heq, Nat.add_mul_div_left _ _ hposj, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have heven : 2 ^ (m - j) % 2 = 0 := by
    have h1 : m - j = (m - j - 1) + 1 := by omega
    rw [h1, Nat.pow_succ]; omega
  have hodd : (2 ^ (m - j) - 1) % 2 = 1 := by omega
  exact Nat.beq_eq.mpr hodd

theorem natNodupMask_sound {mask : Nat} {xs : List Nat}
    (h : natNodupMask mask xs = true) :
    (∀ v ∈ xs, bitOf mask v = false) ∧ xs.Nodup := by
  induction xs generalizing mask with
  | nil => exact ⟨by simp, List.nodup_nil⟩
  | cons x xs ih =>
    unfold natNodupMask at h
    dsimp only at h
    cases hb : bitOf mask x with
    | true =>
      have h1 : Nat.beq (Nat.mod (Nat.div mask (Nat.pow 2 x)) 2) 1 = true := hb
      rw [h1] at h; simp at h
    | false =>
      have h0 : Nat.beq (Nat.mod (Nat.div mask (Nat.pow 2 x)) 2) 1 = false := hb
      rw [h0] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hrest, hnd⟩ := ih h
      refine ⟨?_, List.nodup_cons.mpr ⟨?_, hnd⟩⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hb
        · have hv' := hrest v hv
          rw [bitOf_add_pow2 hb v] at hv'
          exact (Bool.or_eq_false_iff.mp hv').2
      · intro hmem
        have hx' := hrest x hmem
        rw [bitOf_add_pow2 hb x] at hx'
        simp at hx'

theorem bitOf_maskOfList {vs : List Nat} {acc : Nat}
    (hnd : vs.Nodup) (hdisj : ∀ v ∈ vs, bitOf acc v = false) (k : Nat) :
    bitOf (maskOfList vs acc) k = (natContains k vs || bitOf acc k) := by
  induction vs generalizing acc with
  | nil => simp [maskOfList, natContains]
  | cons v rest ih =>
    obtain ⟨hvnin, hnd_r⟩ := List.nodup_cons.mp hnd
    have hv0 : bitOf acc v = false := hdisj v List.mem_cons_self
    have hdisj' : ∀ w ∈ rest, bitOf (acc + Nat.pow 2 v) w = false := by
      intro w hw
      rw [bitOf_add_pow2 hv0 w]
      have hne : w ≠ v := fun e => hvnin (e ▸ hw)
      simp [(natBeq_false_iff _ _).mpr hne, hdisj w (List.mem_cons_of_mem _ hw)]
    unfold maskOfList
    rw [ih hnd_r hdisj', bitOf_add_pow2 hv0 k]
    by_cases hvk : v = k
    · subst hvk; simp [natContains]
    · have hb1 : Nat.beq v k = false := (natBeq_false_iff _ _).mpr hvk
      have hb2 : Nat.beq k v = false := (natBeq_false_iff _ _).mpr (Ne.symm hvk)
      conv_rhs => unfold natContains
      simp [hb1, hb2]

theorem bitOf_maskOfList_zero {vs : List Nat} (hnd : vs.Nodup) (k : Nat) :
    bitOf (maskOfList vs 0) k = natContains k vs := by
  rw [bitOf_maskOfList hnd (fun _ _ => bitOf_zero _), bitOf_zero, Bool.or_false]

/-! ### 3. Opt A Soundness (`checkIsoWitnessFast_sound`) -/

theorem revFast_eq (xs : List Nat) : revFast xs = xs.reverse := by
  unfold revFast
  split <;> rfl

theorem rotList_eq_rotate (k : Nat) (xs : List Nat) : rotList k xs = xs.rotate k := by
  induction k generalizing xs with
  | zero => simp [rotList]
  | succ k ih =>
    cases xs with
    | nil => simp [rotList]
    | cons x xs =>
      simp only [rotList, ih, List.rotate_cons_succ]

theorem cong_rotFast (k : Nat) (xs : List Nat) : cong xs (rotFast k xs) := by
  unfold rotFast
  split
  · exact ⟨0, by simp⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨k, rotList_eq_rotate k xs⟩

def getNatTreeSpec : Nat → NatTree → Nat → Nat
  | 0, .leaf v, _ => v
  | d + 1, .node l r, i =>
    if i < 2 ^ d then getNatTreeSpec d l i else getNatTreeSpec d r (i - 2 ^ d)
  | _, _, _ => 0

theorem buildNatTree_spec (d : Nat) (xs : List Nat) :
    (buildNatTree d xs).2 = xs.drop (2 ^ d) ∧
    ∀ i < 2 ^ d, getNatTreeSpec d (buildNatTree d xs).1 i = xs.getD i 0 := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil =>
      refine ⟨rfl, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0; rfl
    | cons a as =>
      refine ⟨rfl, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0; rfl
  | succ d ih =>
    unfold buildNatTree
    have h1 := ih xs
    have h2 := ih (buildNatTree d xs).2
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [h2.1, h1.1, List.drop_drop, Nat.pow_succ]
      congr 1; omega
    · intro i hi
      dsimp only [getNatTreeSpec]
      by_cases hlt : i < 2 ^ d
      · rw [if_pos hlt]; exact h1.2 i hlt
      · rw [if_neg hlt]
        have hi2 : i - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
        rw [h2.2 (i - 2 ^ d) hi2, h1.1]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
        congr 2; omega

theorem buildNatTree_isNode (d : Nat) (xs : List Nat) :
    ∃ l r, (buildNatTree (d + 1) xs).1 = .node l r ∧
      l = (buildNatTree d xs).1 ∧ r = (buildNatTree d (buildNatTree d xs).2).1 :=
  ⟨_, _, rfl, rfl, rfl⟩

theorem buildNatTree_zero_isLeaf (xs : List Nat) :
    ∃ v, (buildNatTree 0 xs).1 = .leaf v := by
  cases xs <;> exact ⟨_, rfl⟩

theorem getNatTree4_eq_spec_aux (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Nat)
    {i : Nat} (hi : i < 16) :
    let t := NatTree.node
      (NatTree.node
        (NatTree.node (NatTree.node (.leaf a0) (.leaf a1)) (NatTree.node (.leaf a2) (.leaf a3)))
        (NatTree.node (NatTree.node (.leaf a4) (.leaf a5)) (NatTree.node (.leaf a6) (.leaf a7))))
      (NatTree.node
        (NatTree.node (NatTree.node (.leaf a8) (.leaf a9)) (NatTree.node (.leaf a10) (.leaf a11)))
        (NatTree.node (NatTree.node (.leaf a12) (.leaf a13)) (NatTree.node (.leaf a14) (.leaf a15))))
    getNatTree4 t i = getNatTreeSpec 4 t i := by
  intro t
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem buildNatTree_1_shape (xs : List Nat) :
    ∃ a b, (buildNatTree 1 xs).1 = .node (.leaf a) (.leaf b) := by
  obtain ⟨a, ha⟩ := buildNatTree_zero_isLeaf xs
  obtain ⟨b, hb⟩ := buildNatTree_zero_isLeaf (buildNatTree 0 xs).2
  exact ⟨a, b, by show NatTree.node (buildNatTree 0 xs).1 (buildNatTree 0 (buildNatTree 0 xs).2).1 = _; rw [ha, hb]⟩

theorem buildNatTree_2_shape (xs : List Nat) :
    ∃ a0 a1 a2 a3, (buildNatTree 2 xs).1 =
      .node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)) := by
  obtain ⟨a0, a1, h1⟩ := buildNatTree_1_shape xs
  obtain ⟨a2, a3, h2⟩ := buildNatTree_1_shape (buildNatTree 1 xs).2
  exact ⟨a0, a1, a2, a3, by show NatTree.node (buildNatTree 1 xs).1 (buildNatTree 1 (buildNatTree 1 xs).2).1 = _; rw [h1, h2]⟩

theorem buildNatTree_3_shape (xs : List Nat) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7, (buildNatTree 3 xs).1 =
      .node (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
            (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7))) := by
  obtain ⟨a0, a1, a2, a3, h1⟩ := buildNatTree_2_shape xs
  obtain ⟨a4, a5, a6, a7, h2⟩ := buildNatTree_2_shape (buildNatTree 2 xs).2
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, by show NatTree.node (buildNatTree 2 xs).1 (buildNatTree 2 (buildNatTree 2 xs).2).1 = _; rw [h1, h2]⟩

theorem buildNatTree_succ_fst (d : Nat) (xs : List Nat) :
    (buildNatTree (d + 1) xs).1 = .node (buildNatTree d xs).1 (buildNatTree d (buildNatTree d xs).2).1 :=
  rfl

theorem getNatTree4_eq_spec (xs : List Nat) {i : Nat} (hi : i < 16) :
    getNatTree4 (buildNatTree 4 xs).1 i = xs.getD i 0 := by
  have hspec := (buildNatTree_spec 4 xs).2 i hi
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, hl⟩ := buildNatTree_3_shape xs
  obtain ⟨a8, a9, a10, a11, a12, a13, a14, a15, hr⟩ := buildNatTree_3_shape (buildNatTree 3 xs).2
  have h4 : (buildNatTree 4 xs).1 =
      .node (.node (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
                   (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7))))
            (.node (.node (.node (.leaf a8) (.leaf a9)) (.node (.leaf a10) (.leaf a11)))
                   (.node (.node (.leaf a12) (.leaf a13)) (.node (.leaf a14) (.leaf a15)))) := by
    rw [buildNatTree_succ_fst 3 xs, hl, hr]
  rw [h4] at hspec ⊢
  rw [← hspec]
  exact getNatTree4_eq_spec_aux a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 hi

def getFaceTreeSpec : Nat → FaceTree → Nat → Option (List Nat)
  | 0, .leaf f, _ => some f
  | d + 1, .node l r, i =>
    if i < 2 ^ d then getFaceTreeSpec d l i else getFaceTreeSpec d r (i - 2 ^ d)
  | _, _, _ => none

theorem getFaceTreeSpec_empty (d i : Nat) : getFaceTreeSpec d .empty i = none := by
  cases d <;> rfl

theorem buildFaceTree_spec (d : Nat) (fs : List (List Nat)) :
    (buildFaceTree d fs).2 = fs.drop (2 ^ d) ∧
    ∀ i < 2 ^ d, getFaceTreeSpec d (buildFaceTree d fs).1 i = fs[i]? := by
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
    unfold buildFaceTree
    dsimp only
    have h1 := ih fs
    cases hrem : (buildFaceTree d fs).2 with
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
        dsimp only [getFaceTreeSpec]
        by_cases hlt : i < 2 ^ d
        · rw [if_pos hlt]; exact h1.2 i hlt
        · rw [if_neg hlt, getFaceTreeSpec_empty]
          symm
          exact List.getElem?_eq_none (by omega)
    | cons x xs =>
      have h2 := ih (x :: xs)
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [h2.1, ← hrem, h1.1, List.drop_drop, Nat.pow_succ]
        congr 1; omega
      · intro i hi
        dsimp only [getFaceTreeSpec]
        by_cases hlt : i < 2 ^ d
        · rw [if_pos hlt]; exact h1.2 i hlt
        · rw [if_neg hlt]
          have hi2 : i - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
          rw [h2.2 (i - 2 ^ d) hi2, ← hrem, h1.1, List.getElem?_drop]
          congr 1; omega

theorem getFaceTreeSpec_node_step (d : Nat) (l r : FaceTree) (i : Nat) :
    getFaceTreeSpec (d + 1) (.node l r) i =
      let p := if Nat.blt i (2 ^ d) then (l, i) else (r, i - 2 ^ d)
      getFaceTreeSpec d p.1 p.2 := by
  simp only [getFaceTreeSpec]
  by_cases h : i < 2 ^ d
  · rw [if_pos h, Nat.blt_eq.mpr h]; rfl
  · have hf : Nat.blt i (2 ^ d) = false := by
      cases hb : Nat.blt i (2 ^ d); rfl; exact absurd (Nat.blt_eq.mp hb) h
    rw [if_neg h, hf]; rfl

theorem getFaceTree5_eq_spec (t : FaceTree) (i : Nat) :
    getFaceTree5 t i = getFaceTreeSpec 5 t i := by
  unfold getFaceTree5
  cases t with
  | empty => rfl
  | leaf _ => rfl
  | node l1 r1 =>
    rw [getFaceTreeSpec_node_step 4 l1 r1 i]
    dsimp only
    generalize (if Nat.blt i 16 then (l1, i) else (r1, i - 16)) = p1
    cases hp1 : p1.1 with
    | empty => rfl
    | leaf _ => rfl
    | node l2 r2 =>
      rw [getFaceTreeSpec_node_step 3 l2 r2 p1.2]
      dsimp only
      generalize (if Nat.blt p1.2 8 then (l2, p1.2) else (r2, p1.2 - 8)) = p2
      cases hp2 : p2.1 with
      | empty => rfl
      | leaf _ => rfl
      | node l3 r3 =>
        rw [getFaceTreeSpec_node_step 2 l3 r3 p2.2]
        dsimp only
        generalize (if Nat.blt p2.2 4 then (l3, p2.2) else (r3, p2.2 - 4)) = p3
        cases hp3 : p3.1 with
        | empty => rfl
        | leaf _ => rfl
        | node l4 r4 =>
          rw [getFaceTreeSpec_node_step 1 l4 r4 p3.2]
          dsimp only
          generalize (if Nat.blt p3.2 2 then (l4, p3.2) else (r4, p3.2 - 2)) = p4
          cases hp4 : p4.1 with
          | empty => rfl
          | leaf _ => rfl
          | node l5 r5 =>
            simp only [getFaceTreeSpec, Nat.pow_zero]
            by_cases h0 : p4.2 < 1
            · have heq0 : p4.2 = 0 := by omega
              rw [if_pos h0, heq0]
              cases l5 <;> rfl
            · have hne0 : Nat.beq p4.2 0 = false := (natBeq_false_iff _ _).mpr (by omega)
              rw [if_neg h0, hne0]
              cases r5 <;> rfl

theorem checkMappedEq_sound {n : Nat} {perm F G : List Nat}
    (h : checkMappedEq n perm F G = true) :
    (∀ v ∈ F, v < n) ∧ F.map (fun v => perm.getD v 0) = G := by
  induction F generalizing G with
  | nil => cases G <;> simp [checkMappedEq] at h ⊢
  | cons v vs ih =>
    cases G with
    | nil => simp [checkMappedEq] at h
    | cons w ws =>
      simp only [checkMappedEq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, natGet_eq_getD] at h
      obtain ⟨⟨hvn, hvw⟩, hrest⟩ := h
      obtain ⟨hvs, hmap⟩ := ih hrest
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hvn
        · exact hvs x hx
      · simp only [List.map_cons, hvw, hmap]

theorem checkMappedEqTree_sound {perm F G : List Nat} (hn : perm.length ≤ 16)
    (h : checkMappedEqTree perm.length (buildNatTree 4 perm).1 F G = true) :
    (∀ v ∈ F, v < perm.length) ∧ F.map (fun v => perm.getD v 0) = G := by
  induction F generalizing G with
  | nil => cases G <;> simp [checkMappedEqTree] at h ⊢
  | cons v vs ih =>
    cases G with
    | nil => simp [checkMappedEqTree] at h
    | cons w ws =>
      simp only [checkMappedEqTree, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
      obtain ⟨⟨hvn, hvw⟩, hrest⟩ := h
      rw [getNatTree4_eq_spec perm (by omega)] at hvw
      obtain ⟨hvs, hmap⟩ := ih hrest
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hvn
        · exact hvs x hx
      · simp only [List.map_cons, hvw, hmap]

theorem listGetOpt_eq_getElem? {α : Type _} (xs : List α) (n : Nat) :
    listGetOpt xs n = xs[n]? := by
  induction xs generalizing n with
  | nil => simp [listGetOpt]
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => simp [listGetOpt, ih]

theorem checkFaceMapTree_sound {perm : List Nat} {arch : List (List Nat)} {mirror : Bool}
    (hn : perm.length ≤ 16) (hm : arch.length ≤ 32)
    (Fs : List (List Nat)) (fm : List (Nat × Nat)) (mask : Nat)
    (h : checkFaceMapTree perm.length arch.length (buildNatTree 4 perm).1
          (buildFaceTree 5 arch).1 mirror Fs fm mask = true) :
    let target0 := if mirror then arch.map List.reverse else arch
    (∀ F ∈ Fs, (∀ v ∈ F, v < perm.length) ∧ ∃ G ∈ target0, cong (F.map (fun v => perm.getD v 0)) G) ∧
    (∀ j (hj : j < arch.length), bitOf mask j = false →
      ∃ F ∈ Fs, cong (F.map (fun v => perm.getD v 0))
        (if mirror then (arch[j]'hj).reverse else arch[j]'hj)) := by
  induction Fs generalizing fm mask with
  | nil =>
    cases fm with
    | cons _ _ => simp [checkFaceMapTree] at h
    | nil =>
      simp only [checkFaceMapTree, Nat.beq_eq] at h
      refine ⟨by simp, fun j hj h0 => ?_⟩
      rw [h, bitOf_two_pow_sub_one hj] at h0
      cases h0
  | cons F Fs ih =>
    cases fm with
    | nil => simp [checkFaceMapTree] at h
    | cons pr fm =>
      obtain ⟨idx, rot⟩ := pr
      unfold checkFaceMapTree at h
      dsimp only at h
      cases hge : Nat.ble arch.length idx with
      | true => rw [hge] at h; simp at h
      | false =>
        rw [hge] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hidx : idx < arch.length := by
          by_contra hc; have := Nat.ble_eq.mpr (show arch.length ≤ idx by omega)
          rw [hge] at this; cases this
        cases hbit : bitOf mask idx with
        | true =>
          have hb1 : Nat.beq (Nat.mod (Nat.div mask (Nat.pow 2 idx)) 2) 1 = true := hbit
          rw [hb1] at h; simp at h
        | false =>
          have hb0 : Nat.beq (Nat.mod (Nat.div mask (Nat.pow 2 idx)) 2) 1 = false := hbit
          rw [hb0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hft : getFaceTree5 (buildFaceTree 5 arch).1 idx = some arch[idx] := by
            rw [getFaceTree5_eq_spec, (buildFaceTree_spec 5 arch).2 idx (by omega),
                List.getElem?_eq_getElem hidx]
          rw [hft] at h; dsimp only at h
          cases hmap : checkMappedEqTree perm.length (buildNatTree 4 perm).1 F
              (rotFast rot (if mirror then revFast arch[idx] else arch[idx])) with
          | false => rw [hmap] at h; simp at h
          | true =>
            rw [hmap] at h; simp only [↓reduceIte] at h
            obtain ⟨hFlt, hFeq⟩ := checkMappedEqTree_sound hn hmap
            obtain ⟨hih1, hih2⟩ := ih fm (mask + Nat.pow 2 idx) h
            have hG0_eq : (if mirror then revFast arch[idx] else arch[idx]) =
                (if mirror then arch[idx].reverse else arch[idx]) := by
              cases mirror <;> simp [revFast_eq]
            have hcongF : cong (F.map (fun v => perm.getD v 0))
                (if mirror then arch[idx].reverse else arch[idx]) := by
              rw [hFeq, hG0_eq]
              exact cong_sym (cong_rotFast rot _)
            refine ⟨?_, ?_⟩
            · intro X hX
              rcases List.mem_cons.mp hX with rfl | hX
              · refine ⟨hFlt, if mirror then arch[idx].reverse else arch[idx], ?_, hcongF⟩
                cases mirror
                · simp [List.getElem_mem hidx]
                · exact List.mem_map.mpr ⟨arch[idx], List.getElem_mem hidx, rfl⟩
              · exact hih1 X hX
            · intro j hj hmaskj
              by_cases hji : j = idx
              · subst hji; exact ⟨F, List.mem_cons_self, hcongF⟩
              · have hmask' : bitOf (mask + Nat.pow 2 idx) j = false := by
                  rw [bitOf_add_pow2 hbit j, (natBeq_false_iff _ _).mpr hji, Bool.false_or, hmaskj]
                obtain ⟨X, hX, hcx⟩ := hih2 j hj hmask'
                exact ⟨X, List.mem_cons_of_mem _ hX, hcx⟩

theorem checkFaceMapAux_sound {perm : List Nat} {arch : List (List Nat)} {mirror : Bool}
    (Fs : List (List Nat)) (fm : List (Nat × Nat)) (seen : List Nat)
    (hseen : seen.Nodup)
    (h : checkFaceMapAux perm.length arch.length perm arch mirror Fs fm seen = true) :
    let target0 := if mirror then arch.map List.reverse else arch
    Fs.length = fm.length ∧
    (fm.map Prod.fst).Nodup ∧
    (∀ idx ∈ fm.map Prod.fst, idx < arch.length ∧ idx ∉ seen) ∧
    (∀ F ∈ Fs, (∀ v ∈ F, v < perm.length) ∧ ∃ G ∈ target0, cong (F.map (fun v => perm.getD v 0)) G) ∧
    (∀ j ∈ fm.map Prod.fst, ∃ (hj : j < arch.length) (F : List Nat), F ∈ Fs ∧
      cong (F.map (fun v => perm.getD v 0)) (if mirror then arch[j].reverse else arch[j])) := by
  induction Fs generalizing fm seen with
  | nil =>
    cases fm with
    | cons _ _ => simp [checkFaceMapAux] at h
    | nil => exact ⟨rfl, List.nodup_nil, by simp, by simp, by simp⟩
  | cons F Fs ih =>
    cases fm with
    | nil => simp [checkFaceMapAux] at h
    | cons pr fm =>
      obtain ⟨idx, rot⟩ := pr
      unfold checkFaceMapAux at h
      dsimp only at h
      cases hbad : (Nat.ble arch.length idx || natContains idx seen) with
      | true => rw [hbad] at h; simp at h
      | false =>
        rw [hbad] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hge, hns⟩ := Bool.or_eq_false_iff.mp hbad
        have hidx : idx < arch.length := by
          by_contra hc; have := Nat.ble_eq.mpr (show arch.length ≤ idx by omega)
          rw [hge] at this; cases this
        have hnin : idx ∉ seen := fun hm => by
          have := (natContains_iff idx seen).mpr hm; rw [hns] at this; cases this
        have hget : listGetOpt arch idx = some arch[idx] := by
          rw [listGetOpt_eq_getElem?, List.getElem?_eq_getElem hidx]
        rw [hget] at h; dsimp only at h
        cases hmap : checkMappedEq perm.length perm F
            (rotFast rot (if mirror then revFast arch[idx] else arch[idx])) with
        | false => rw [hmap] at h; simp at h
        | true =>
          rw [hmap] at h; simp only [↓reduceIte] at h
          obtain ⟨hFlt, hFeq⟩ := checkMappedEq_sound hmap
          obtain ⟨hlen, hnd_fm, hbounds, hfwd, hbwd⟩ :=
            ih fm (idx :: seen) (List.nodup_cons.mpr ⟨hnin, hseen⟩) h
          have hG0_eq : (if mirror then revFast arch[idx] else arch[idx]) =
              (if mirror then arch[idx].reverse else arch[idx]) := by
            cases mirror <;> simp [revFast_eq]
          have hcongF : cong (F.map (fun v => perm.getD v 0))
              (if mirror then arch[idx].reverse else arch[idx]) := by
            rw [hFeq, hG0_eq]
            exact cong_sym (cong_rotFast rot _)
          refine ⟨by simp [hlen], ?_, ?_, ?_, ?_⟩
          · refine List.nodup_cons.mpr ⟨?_, hnd_fm⟩
            intro hmem
            exact (hbounds idx hmem).2 List.mem_cons_self
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨hidx, hnin⟩
            · exact ⟨(hbounds x hx).1, fun hm => (hbounds x hx).2 (List.mem_cons_of_mem _ hm)⟩
          · intro X hX
            rcases List.mem_cons.mp hX with rfl | hX
            · refine ⟨hFlt, if mirror then arch[idx].reverse else arch[idx], ?_, hcongF⟩
              cases mirror
              · simp [List.getElem_mem hidx]
              · exact List.mem_map.mpr ⟨arch[idx], List.getElem_mem hidx, rfl⟩
            · exact hfwd X hX
          · intro j hj
            rcases List.mem_cons.mp hj with rfl | hj
            · exact ⟨hidx, F, List.mem_cons_self, hcongF⟩
            · obtain ⟨hjlt, X, hX, hcX⟩ := hbwd j hj
              exact ⟨hjlt, X, List.mem_cons_of_mem _ hX, hcX⟩

theorem checkIsoWitnessFast_sound {fg arch : fgraph Nat} {perm : List Nat}
    {faceMap : List (Nat × Nat)} {mirror : Bool}
    (h : checkIsoWitnessFast fg arch perm faceMap mirror = true) : fg ≃ arch := by
  unfold checkIsoWitnessFast at h
  dsimp only at h
  cases hlen : Nat.beq fg.length arch.length with
  | false => rw [hlen] at h; simp at h
  | true =>
    rw [hlen] at h; simp only [↓reduceIte] at h
    have hlen_eq : fg.length = arch.length := Nat.beq_eq.mp hlen
    set φ : Nat → Nat := fun v => perm.getD v 0
    set target0 : fgraph Nat := if mirror then arch.map List.reverse else arch
    have finish : perm.Nodup →
        (∀ F ∈ fg, (∀ v ∈ F, v < perm.length) ∧ ∃ G ∈ target0, cong (F.map φ) G) →
        (∀ j (hj : j < arch.length), ∃ F ∈ fg,
          cong (F.map φ) (if mirror then arch[j].reverse else arch[j])) →
        fg ≃ arch := by
      intro hnd hfwd hbwd
      have hinj : Set.InjOn φ (⋃ F ∈ {F | F ∈ fg}, {v | v ∈ F}) := by
        refine Set.InjOn.mono ?_ (injOn_getD_of_nodup hnd)
        intro v hv
        simp only [Set.mem_iUnion, Set.mem_setOf_eq] at hv ⊢
        obtain ⟨F, hF, hvF⟩ := hv
        exact (hfwd F hF).1 v hvF
      have hHom : is_pr_Hom φ {F | F ∈ fg} {F | F ∈ target0} := by
        constructor
        · intro F hF; exact (hfwd F hF).2
        · intro G hG
          cases mirror with
          | false =>
            simp only [target0, Bool.false_eq_true, ↓reduceIte, Set.mem_setOf_eq] at hG
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hG
            obtain ⟨F, hF, hc⟩ := hbwd j hj
            exact ⟨F, hF, by simpa using hc⟩
          | true =>
            simp only [target0, ↓reduceIte, Set.mem_setOf_eq, List.mem_map] at hG
            obtain ⟨G0, hG0, rfl⟩ := hG
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hG0
            obtain ⟨F, hF, hc⟩ := hbwd j hj
            exact ⟨F, hF, by simpa using hc⟩
      refine ⟨φ, ?_⟩
      cases mirror with
      | false => left; exact ⟨hHom, hinj⟩
      | true =>
        right
        have hset : {F | F ∈ arch.map List.reverse} = List.reverse '' {F | F ∈ arch} := by
          ext F; simp [List.mem_map, Set.mem_image]
        have hHom' : is_pr_Hom φ {F | F ∈ fg} (List.reverse '' {F | F ∈ arch}) := by
          rw [← hset]; exact hHom
        exact ⟨hHom', hinj⟩
    cases hsmall : (Nat.ble perm.length 16 && Nat.ble arch.length 32) with
    | true =>
      rw [hsmall] at h; simp only [↓reduceIte, Bool.and_eq_true] at h
      obtain ⟨hn16, hm32⟩ := Bool.and_eq_true_iff.mp hsmall
      have hn : perm.length ≤ 16 := Nat.ble_eq.mp hn16
      have hm : arch.length ≤ 32 := Nat.ble_eq.mp hm32
      have hnd : perm.Nodup := (natNodupMask_sound h.1).2
      obtain ⟨hfwd, hbwd⟩ := checkFaceMapTree_sound hn hm fg faceMap 0 h.2
      exact finish hnd hfwd (fun j hj => hbwd j hj (bitOf_zero j))
    | false =>
      rw [hsmall] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      have hnd : perm.Nodup := natNodup_sound h.1
      obtain ⟨hfl, hnd_fm, hbounds, hfwd, hbwd⟩ :=
        checkFaceMapAux_sound fg faceMap [] List.nodup_nil h.2
      apply finish hnd hfwd
      intro j hj
      have hsub : (faceMap.map Prod.fst).toFinset ⊆ Finset.range arch.length := by
        intro x hx
        exact Finset.mem_range.mpr (hbounds x (List.mem_toFinset.mp hx)).1
      have hcard : (faceMap.map Prod.fst).toFinset.card = (Finset.range arch.length).card := by
        rw [List.toFinset_card_of_nodup hnd_fm, List.length_map, Finset.card_range, ← hfl, hlen_eq]
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      have hjmem : j ∈ faceMap.map Prod.fst :=
        List.mem_toFinset.mp (heq ▸ Finset.mem_range.mpr hj)
      obtain ⟨_, F, hF, hc⟩ := hbwd j hjmem
      exact ⟨F, hF, hc⟩

/-! ### 4. Opt B Soundness (`enumFast56_eq`, `dupEdgeFast`, `projDegExceeds`) -/

theorem enumFastPent_eq (outer : Nat) :
    enumFastPent outer = (enumerator 5 outer).map (fun is => (is, countAdjDups is)) := by
  unfold enumFastPent
  split <;> rfl

theorem enumFastHex_eq (outer : Nat) :
    enumFastHex outer = (enumerator 6 outer).map (fun is => (is, countAdjDups is)) := by
  unfold enumFastHex
  split <;> rfl

theorem enumFast56_eq (inner outer : Nat) :
    enumFast56 inner outer = (enumerator inner outer).map (fun is => (is, countAdjDups is)) := by
  unfold enumFast56
  by_cases h3 : inner = 3
  · subst h3; simp [enumFastTri_eq]
  · by_cases h4 : inner = 4
    · subst h4; simp [enumFastQuad_eq]
    · by_cases h5 : inner = 5
      · subst h5; simp [enumFastPent_eq]
      · by_cases h6 : inner = 6
        · subst h6; simp [enumFastHex_eq]
        · simp [(natBeq_false_iff _ _).mpr h3, (natBeq_false_iff _ _).mpr h4,
                (natBeq_false_iff _ _).mpr h5, (natBeq_false_iff _ _).mpr h6]

theorem splitAtFastAux_eq (c : Nat) (acc xs : List Nat) :
    splitAtFastAux c acc xs = splitAtRec c acc.reverse xs := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a as ih =>
    unfold splitAtFastAux splitAtRec
    have hb : Nat.beq a c = (a == c) := natBeq_eq_beq _ _
    rw [hb]
    split
    · rfl
    · rw [ih, List.reverse_cons]

theorem splitAtFastAux_nil (c : Nat) (xs : List Nat) :
    splitAtFastAux c [] xs = splitAt c xs :=
  splitAtFastAux_eq c [] xs

theorem buildBvs_eq_verticesFrom (f : Face) (v : Vertex) :
    buildBvs f v = verticesFrom f v := by
  unfold buildBvs verticesFrom rotate_to
  rw [splitAtFastAux_nil]

theorem buildBvs_length {f : Face} {v : Vertex} (hv : v ∈ f.vertices) :
    (buildBvs f v).length = f.vertices.length := by
  rw [buildBvs_eq_verticesFrom]
  exact (cong_length (verticesFrom_congs hv)).symm

theorem buildBvs_nodup {f : Face} {v : Vertex} (hd : f.vertices.Nodup) (hv : v ∈ f.vertices) :
    (buildBvs f v).Nodup := by
  rw [buildBvs_eq_verticesFrom]
  exact verticesFrom_distinct hd hv

theorem natGet_buildBvs {f : Face} {v : Vertex} {k : Nat}
    (hd : f.vertices.Nodup) (hv : v ∈ f.vertices) (hk : k < f.vertices.length) :
    natGet (buildBvs f v) k = f.nextVertices k v := by
  rw [natGet_eq_getD, buildBvs_eq_verticesFrom]
  have hlen : k < (verticesFrom f v).length := by
    rw [← buildBvs_eq_verticesFrom, buildBvs_length hv]; exact hk
  have hget : (verticesFrom f v).getD k 0 = (verticesFrom f v)[k]! := by
    rw [← List.getElem_eq_getD (h := hlen), getElem!_pos (verticesFrom f v) k hlen]
  rw [hget]
  exact verticesFrom_nth hd hk hv

theorem nextVertices_inj_lt {f : Face} {v : Vertex} {i j : Nat}
    (hd : f.vertices.Nodup) (hv : v ∈ f.vertices)
    (hi : i < f.vertices.length) (hj : j < f.vertices.length)
    (heq : f.nextVertices i v = f.nextVertices j v) : i = j := by
  have h1 : (verticesFrom f v)[i]! = (verticesFrom f v)[j]! := by
    rw [verticesFrom_nth hd hi hv, verticesFrom_nth hd hj hv, heq]
  have hlen : (verticesFrom f v).length = f.vertices.length :=
    (cong_length (verticesFrom_congs hv)).symm
  exact (List.getElem!_inj (hlen.symm ▸ hi) (hlen.symm ▸ hj) (verticesFrom_distinct hd hv)).mp h1

theorem nextVertices_mod_len {f : Face} {v : Vertex}
    (hd : f.vertices.Nodup) (hv : v ∈ f.vertices) :
    f.nextVertices f.vertices.length v = v := by
  have hne : f.vertices ≠ [] := List.ne_nil_of_mem hv
  have hlen_pos : 0 < f.vertices.length := List.length_pos_iff.mpr hne
  have hm : f.vertices.length = (f.vertices.length - 1) + 1 := by omega
  rw [hm, Face.nextVertices]
  have hlast_idx : (verticesFrom f v)[f.vertices.length - 1]! = f.nextVertices (f.vertices.length - 1) v :=
    verticesFrom_nth hd (by omega) hv
  have hvf_len : (verticesFrom f v).length = f.vertices.length :=
    (cong_length (verticesFrom_congs hv)).symm
  have hvf_ne : verticesFrom f v ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast_eq : (verticesFrom f v).getLast! = f.nextVertices (f.vertices.length - 1) v := by
    rw [List.getLast!_eq_getElem!, hvf_len, hlast_idx]
  have hhd_eq : (verticesFrom f v).head! = v := by
    unfold verticesFrom rotate_to; rfl
  have hmem : f.nextVertices (f.vertices.length - 1) v ∈ f.vertices :=
    nextVertices_in_face hv _
  rw [show f.nextVertex (f.nextVertices (f.vertices.length - 1) v) =
      nextElem f.vertices f.vertices.head! (f.nextVertices (f.vertices.length - 1) v) from rfl]
  rw [← verticesFrom_nextElem_eq hd hv hmem, ← hlast_eq]
  rw [nextElem_last (verticesFrom_distinct hd hv), hhd_eq]

theorem neighborsFastAux_eq (v : Vertex) (fs : List Face) :
    neighborsFastAux v fs = fs.map (fun f => f.nextVertex v) := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    simp only [neighborsFastAux, List.map_cons, Face.nextVertex, nextNat_eq_nextElem, ih]

theorem buildNbrs_getD (g : Graph) (bvs : List Vertex) (i : Nat) (hi : i < bvs.length) :
    natListGet (buildNbrs g bvs) i = neighbors g (natGet bvs i) := by
  induction bvs generalizing i with
  | nil => simp at hi
  | cons u us ih =>
    cases i with
    | zero =>
      simp only [buildNbrs, natListGet, natGet, neighbors, Graph.facesAt,
                 neighborsFastAux_eq, faceListGet_eq_getD]
    | succ k =>
      simp only [buildNbrs, natListGet, natGet]
      exact ih k (by simpa using hi)

theorem dupEdgeFast_imp_duplicateEdge {g : Graph} {f : Face} {v : Vertex} {i j : Nat}
    (hd : f.vertices.Nodup) (hv : v ∈ f.vertices)
    (hi : i < f.vertices.length) (hj : j < f.vertices.length)
    (hfast : dupEdgeFast f.vertices.length (buildBvs f v) (buildNbrs g (buildBvs f v)) i j = true) :
    duplicateEdge g f (f.nextVertices i v) (f.nextVertices j v) = true := by
  unfold dupEdgeFast at hfast
  simp only [Bool.and_eq_true, Nat.ble_eq, natContains_iff] at hfast
  obtain ⟨⟨hij2, hjm⟩, hmem⟩ := hfast
  have hbvs_len : (buildBvs f v).length = f.vertices.length := buildBvs_length hv
  rw [buildNbrs_getD g (buildBvs f v) i (hbvs_len.symm ▸ hi),
      natGet_buildBvs hd hv hi, natGet_buildBvs hd hv hj] at hmem
  set a := f.nextVertices i v
  set b := f.nextVertices j v
  have ha : a ∈ f.vertices := nextVertices_in_face hv i
  have hb : b ∈ f.vertices := nextVertices_in_face hv j
  have hab : a ≠ b := fun e => by
    have := nextVertices_inj_lt hd hv hi hj e; omega
  have hdl_ab : 2 ≤ directedLength f a b := by
    unfold directedLength
    rw [if_neg (beq_ne_true_of_ne hab)]
    cases hbet : between f.vertices a b with
    | cons _ _ => simp
    | nil =>
      exfalso
      have hne_ab := is_nextElem_between_empty' hbet hd ha hb hab
      have hnv : f.nextVertex a = b := (nextElem_is_nextElem hd ha).mp hne_ab
      have hnv' : f.nextVertices (i + 1) v = f.nextVertices j v := hnv
      have := nextVertices_inj_lt hd hv (by omega) hj hnv'
      omega
  have hdl_ba : 2 ≤ directedLength f b a := by
    unfold directedLength
    rw [if_neg (beq_ne_true_of_ne hab.symm)]
    cases hbet : between f.vertices b a with
    | cons _ _ => simp
    | nil =>
      exfalso
      have hne_ba := is_nextElem_between_empty' hbet hd hb ha hab.symm
      have hnv : f.nextVertex b = a := (nextElem_is_nextElem hd hb).mp hne_ba
      have hnv' : f.nextVertices (j + 1) v = f.nextVertices i v := hnv
      by_cases hjm1 : j + 1 < f.vertices.length
      · have := nextVertices_inj_lt hd hv hjm1 hi hnv'; omega
      · have hjend : j + 1 = f.vertices.length := by omega
        rw [hjend, nextVertices_mod_len hd hv] at hnv'
        have := nextVertices_inj_lt hd hv (by omega) hi (show f.nextVertices 0 v = f.nextVertices i v from hnv')
        omega
  exact decide_eq_true ⟨hdl_ab, hdl_ba, hmem⟩

theorem containsDupEdgeSndFast_imp {g : Graph} {f : Face} {v : Vertex}
    (hd : f.vertices.Nodup) (hv : v ∈ f.vertices) (u : Nat) (ws : List Nat)
    (hbounds : ∀ k ∈ ws, k < f.vertices.length)
    (h : containsDupEdgeSndFast f.vertices.length (buildBvs f v) (buildNbrs g (buildBvs f v)) u ws = true) :
    containsUnacceptableEdgeSnd (fun i j => duplicateEdge g f (f.nextVertices i v) (f.nextVertices j v)) u ws = true := by
  induction ws generalizing u with
  | nil => simp [containsDupEdgeSndFast] at h
  | cons w rest ih =>
    cases rest with
    | nil => simp [containsDupEdgeSndFast] at h
    | cons w' rest' =>
      unfold containsDupEdgeSndFast at h
      unfold containsUnacceptableEdgeSnd
      dsimp only at h ⊢
      cases hcond : (Nat.blt u w && Nat.blt w w' &&
          dupEdgeFast f.vertices.length (buildBvs f v) (buildNbrs g (buildBvs f v)) w w') with
      | true =>
        simp only [Bool.and_eq_true, Nat.blt_eq] at hcond
        have hdup := dupEdgeFast_imp_duplicateEdge hd hv
          (hbounds w List.mem_cons_self)
          (hbounds w' (List.mem_cons_of_mem _ List.mem_cons_self)) hcond.2
        rw [if_pos ⟨hcond.1.1, hcond.1.2, hdup⟩]
      | false =>
        rw [hcond] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        split
        · rfl
        · exact ih w (fun k hk => hbounds k (List.mem_cons_of_mem _ hk)) h

theorem containsDupEdgeFast_imp {g : Graph} {f : Face} {v : Vertex} {is : List Nat}
    (hd : f.vertices.Nodup) (hv : v ∈ f.vertices)
    (hbounds : ∀ k ∈ is, k < f.vertices.length)
    (h : containsDupEdgeFast f.vertices.length (buildBvs f v) (buildNbrs g (buildBvs f v)) is = true) :
    containsDuplicateEdge g f v is = true := by
  cases is with
  | nil => simp [containsDupEdgeFast] at h
  | cons i0 rest =>
    cases rest with
    | nil => simp [containsDupEdgeFast] at h
    | cons i1 rest' =>
      unfold containsDupEdgeFast at h
      unfold containsDuplicateEdge containsUnacceptableEdge
      dsimp only at h ⊢
      cases hcond : (Nat.blt i0 i1 &&
          dupEdgeFast f.vertices.length (buildBvs f v) (buildNbrs g (buildBvs f v)) i0 i1) with
      | true =>
        simp only [Bool.and_eq_true, Nat.blt_eq] at hcond
        have hdup := dupEdgeFast_imp_duplicateEdge hd hv
          (hbounds i0 List.mem_cons_self)
          (hbounds i1 (List.mem_cons_of_mem _ List.mem_cons_self)) hcond.2
        rw [if_pos ⟨hcond.1, hdup⟩]
      | false =>
        rw [hcond] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        split
        · rfl
        · exact containsDupEdgeSndFast_imp hd hv i0 (i1 :: rest')
            (fun k hk => hbounds k (List.mem_cons_of_mem _ hk)) h

/-! ### 5. Opt D Soundness (`subdivFaceFast_eq`) -/

theorem replaceNfFace_eq {oldF : Face} (hfin : oldF.isFinal = false)
    (ys fs : List Face) :
    replaceNfFace oldF.vertices ys fs = replace oldF ys fs := by
  induction fs with
  | nil => rfl
  | cons z zs ih =>
    unfold replaceNfFace replace
    cases hzf : z.isFinal with
    | true =>
      have hne : (z == oldF) = false := by
        cases h : z == oldF
        · rfl
        · have heq := eq_of_beq h; subst heq; rw [hzf] at hfin; cases hfin
      simp only [↓reduceIte, hne, Bool.false_eq_true, ih]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hbeq : listNatEqFast z.vertices oldF.vertices = (z == oldF) := by
        apply Bool.eq_iff_iff.mpr
        rw [listNatEqFast_iff, beq_iff_eq]
        constructor
        · intro hv; cases z; cases oldF; simp_all
        · intro heq; rw [heq]
      rw [hbeq]
      split
      · rfl
      · rw [ih]

theorem splitAtOpt_spec (c : Nat) (acc xs : List Nat) :
    match splitAtOpt c acc xs with
    | none => c ∉ xs
    | some (pre, post) => c ∈ xs ∧ splitAtRec c acc.reverse xs = (pre, post) := by
  induction xs generalizing acc with
  | nil => simp [splitAtOpt]
  | cons a as ih =>
    unfold splitAtOpt
    by_cases hac : a = c
    · subst hac
      simp [splitAtRec]
    · have hb : Nat.beq a c = false := (natBeq_false_iff _ _).mpr hac
      have hb2 : (a == c) = false := beq_eq_false_iff_ne.mpr hac
      rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hih := ih (a :: acc)
      cases hopt : splitAtOpt c (a :: acc) as with
      | none =>
        rw [hopt] at hih
        simp [Ne.symm hac, hih]
      | some pr =>
        rw [hopt] at hih
        obtain ⟨hmem, heq⟩ := hih
        refine ⟨List.mem_cons_of_mem _ hmem, ?_⟩
        simp only [splitAtRec, hb2, Bool.false_eq_true, ↓reduceIte]
        rw [List.reverse_cons] at heq
        exact heq

theorem splitBetweenFast_eq {vs : List Nat} {ram₁ ram₂ : Nat}
    (hnd : vs.Nodup) (h1 : ram₁ ∈ vs) (h2 : ram₂ ∈ vs) (hne : ram₁ ≠ ram₂) :
    splitBetweenFast vs ram₁ ram₂ = (between vs ram₁ ram₂, between vs ram₂ ram₁) := by
  unfold splitBetweenFast
  rw [splitAtFastAux_nil]
  dsimp only
  have hsp1 := splitAt_ram h1
  set pre₁ := (splitAt ram₁ vs).1
  set post₁ := (splitAt ram₁ vs).2
  have hnd_split : (pre₁ ++ ram₁ :: post₁).Nodup := hsp1 ▸ hnd
  have hopt_spec := splitAtOpt_spec ram₂ [] post₁
  cases hopt : splitAtOpt ram₂ [] post₁ with
  | some pr =>
    obtain ⟨mid, tail⟩ := pr
    rw [hopt] at hopt_spec
    obtain ⟨h2post, hsp2_eq⟩ := hopt_spec
    have hsp2_eq' : splitAt ram₂ post₁ = (mid, tail) := hsp2_eq
    have hcont : post₁.contains ram₂ = true := List.contains_iff_mem.mpr h2post
    have hb1 : between vs ram₁ ram₂ = mid := by
      rw [between_def, if_pos hcont]
      show (splitAt ram₂ post₁).1 = mid
      rw [hsp2_eq']
    have hsp2 := splitAt_ram h2post
    have hsp2' : post₁ = mid ++ ram₂ :: tail := by
      rw [hsp2_eq'] at hsp2; exact hsp2
    have hvs_eq : vs = (pre₁ ++ ram₁ :: mid) ++ ram₂ :: tail := by
      rw [hsp1, hsp2']; simp [List.append_assoc]
    have hsp_r2 : (pre₁ ++ ram₁ :: mid, tail) = splitAt ram₂ vs :=
      splitAt_dist_ram hnd hvs_eq
    have h1not_tail : ram₁ ∉ tail := by
      have hd2 : ((pre₁ ++ ram₁ :: mid) ++ ram₂ :: tail).Nodup := hvs_eq ▸ hnd
      have hdisj := (List.nodup_append.mp hd2).2.2
      intro ht
      exact hdisj ram₁ (by simp) ram₁ (List.mem_cons_of_mem _ ht) rfl
    have hcont2 : (splitAt ram₂ vs).2.contains ram₁ = false := by
      rw [← hsp_r2]
      cases hc : tail.contains ram₁
      · rfl
      · exact absurd (List.contains_iff_mem.mp hc) h1not_tail
    have hsp_r1_in : (pre₁, mid) = splitAt ram₁ (pre₁ ++ ram₁ :: mid) := by
      have hd_pre : (pre₁ ++ ram₁ :: mid).Nodup := (List.nodup_append.mp (hvs_eq ▸ hnd)).1
      exact splitAt_dist_ram hd_pre rfl
    have hb2 : between vs ram₂ ram₁ = tail ++ pre₁ := by
      rw [between_def, if_neg (by rw [hcont2]; simp), ← hsp_r2, ← hsp_r1_in]
    rw [hb1, hb2]
  | none =>
    rw [hopt] at hopt_spec
    have h2not_post : ram₂ ∉ post₁ := hopt_spec
    have h2pre : ram₂ ∈ pre₁ := by
      have h2' := h2
      rw [hsp1] at h2'
      rcases List.mem_append.mp h2' with hm | hm
      · exact hm
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact absurd rfl hne
        · exact absurd hm h2not_post
    have hcont1 : post₁.contains ram₂ = false := by
      cases hc : post₁.contains ram₂
      · rfl
      · exact absurd (List.contains_iff_mem.mp hc) h2not_post
    rw [splitAtFastAux_nil]
    dsimp only
    set head := (splitAt ram₂ pre₁).1
    set mid := (splitAt ram₂ pre₁).2
    have hb1 : between vs ram₁ ram₂ = post₁ ++ head := by
      rw [between_def, if_neg (by rw [hcont1]; simp)]
    have hsp2 := splitAt_ram h2pre
    have hvs_eq : vs = head ++ ram₂ :: (mid ++ ram₁ :: post₁) := by
      calc vs = pre₁ ++ ram₁ :: post₁ := hsp1
        _ = (head ++ ram₂ :: mid) ++ ram₁ :: post₁ := by rw [hsp2]
        _ = head ++ ram₂ :: (mid ++ ram₁ :: post₁) := by simp [List.append_assoc]
    have hsp_r2 : (head, mid ++ ram₁ :: post₁) = splitAt ram₂ vs :=
      splitAt_dist_ram hnd hvs_eq
    have hcont2 : (splitAt ram₂ vs).2.contains ram₁ = true := by
      rw [← hsp_r2]
      exact List.contains_iff_mem.mpr (by simp)
    have hsp_r1_in : (mid, post₁) = splitAt ram₁ (mid ++ ram₁ :: post₁) := by
      have hd_post : (mid ++ ram₁ :: post₁).Nodup :=
        (List.nodup_cons.mp (List.nodup_append.mp (hvs_eq ▸ hnd)).2.1).2
      exact splitAt_dist_ram hd_post rfl
    have hb2 : between vs ram₂ ram₁ = mid := by
      rw [between_def, if_pos hcont2, ← hsp_r2, ← hsp_r1_in]
    rw [hb1, hb2]

theorem getElem_congr {α : Type _} {xs ys : List α} (h : xs = ys) (i : Nat) (hi : i < xs.length) :
    xs[i]'hi = ys[i]'(h ▸ hi) := by
  subst h; rfl

theorem mapAt_getElem {α : Type _} (ns : List Nat) (f : α → α) (as : List α)
    (hnd : ns.Nodup) (v : Nat) (hv : v < as.length) :
    (mapAt ns f as)[v]'(by rw [length_mapAt]; exact hv) =
      if v ∈ ns then f as[v] else as[v] := by
  induction ns generalizing as with
  | nil => simp [mapAt]
  | cons n ns ih =>
    obtain ⟨hnnin, hnd_ns⟩ := List.nodup_cons.mp hnd
    have hstep : mapAt (n :: ns) f as =
        if h : n < as.length then mapAt ns f (as.set n (f as[n])) else mapAt ns f as := rfl
    by_cases hnlt : n < as.length
    · have hstep' : mapAt (n :: ns) f as = mapAt ns f (as.set n (f as[n])) := by
        rw [hstep, dif_pos hnlt]
      have hv' : v < (as.set n (f as[n])).length := by simpa using hv
      rw [getElem_congr hstep' v _, ih (as.set n (f as[n])) hnd_ns hv']
      by_cases hvn : v = n
      · subst hvn
        simp [hnnin, List.getElem_set_self]
      · have hne : n ≠ v := Ne.symm hvn
        simp [hvn, List.getElem_set_ne hne]
    · have hstep' : mapAt (n :: ns) f as = mapAt ns f as := by
        rw [hstep, dif_neg hnlt]
      have hvn : v ≠ n := by omega
      rw [getElem_congr hstep' v _, ih as hnd_ns hv]
      simp [hvn]

theorem updateFaceListAtMask_length (oldVs : List Nat) (f₁ f₂ : Face) (ram₁ ram₂ : Vertex)
    (v0 m1 m2 : Nat) (Fs : List (List Face)) :
    (updateFaceListAtMask oldVs f₁ f₂ ram₁ ram₂ v0 m1 m2 Fs).length = Fs.length := by
  induction Fs generalizing v0 m1 m2 with
  | nil => rfl
  | cons fs rest ih =>
    unfold updateFaceListAtMask
    split
    · rfl
    · simp [ih]

theorem updateFaceListAtMask_getElem (oldVs : List Nat) (f₁ f₂ : Face) (ram₁ ram₂ : Vertex)
    (v0 m1 m2 : Nat) (Fs : List (List Face)) :
    (updateFaceListAtMask oldVs f₁ f₂ ram₁ ram₂ v0 m1 m2 Fs).length = Fs.length ∧
    ∀ k (hk : k < Fs.length),
      (updateFaceListAtMask oldVs f₁ f₂ ram₁ ram₂ v0 m1 m2 Fs)[k]'(by
        rw [updateFaceListAtMask_length]; exact hk) =
        let v := v0 + k
        if v = ram₁ then replaceNfFace oldVs [f₂, f₁] Fs[k]
        else if v = ram₂ then replaceNfFace oldVs [f₁, f₂] Fs[k]
        else if bitOf m1 k then replaceNfFace oldVs [f₁] Fs[k]
        else if bitOf m2 k then replaceNfFace oldVs [f₂] Fs[k]
        else Fs[k] := by
  refine ⟨updateFaceListAtMask_length _ _ _ _ _ _ _ _ _, ?_⟩
  induction Fs generalizing v0 m1 m2 with
  | nil => intro k hk; simp at hk
  | cons fs rest ih =>
    intro k hk
    by_cases hshort : (Nat.beq m1 0 && Nat.beq m2 0 && Nat.blt ram₁ v0 && Nat.blt ram₂ v0) = true
    · have heq : updateFaceListAtMask oldVs f₁ f₂ ram₁ ram₂ v0 m1 m2 (fs :: rest) = fs :: rest := by
        unfold updateFaceListAtMask; rw [if_pos hshort]
      rw [getElem_congr heq k _]
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hshort
      obtain ⟨⟨⟨hm1, hm2⟩, hr1⟩, hr2⟩ := hshort
      subst hm1; subst hm2
      have hne1 : v0 + k ≠ ram₁ := by omega
      have hne2 : v0 + k ≠ ram₂ := by omega
      simp [hne1, hne2, bitOf_zero]
    · have hshort' : (Nat.beq m1 0 && Nat.beq m2 0 && Nat.blt ram₁ v0 && Nat.blt ram₂ v0) = false := by
        cases h : (Nat.beq m1 0 && Nat.beq m2 0 && Nat.blt ram₁ v0 && Nat.blt ram₂ v0)
        · rfl
        · exact absurd h hshort
      let fs' :=
        if Nat.beq v0 ram₁ then replaceNfFace oldVs [f₂, f₁] fs
        else if Nat.beq v0 ram₂ then replaceNfFace oldVs [f₁, f₂] fs
        else if Nat.beq (Nat.mod m1 2) 1 then replaceNfFace oldVs [f₁] fs
        else if Nat.beq (Nat.mod m2 2) 1 then replaceNfFace oldVs [f₂] fs
        else fs
      have heq : updateFaceListAtMask oldVs f₁ f₂ ram₁ ram₂ v0 m1 m2 (fs :: rest) =
          fs' :: updateFaceListAtMask oldVs f₁ f₂ ram₁ ram₂ (v0 + 1) (Nat.div m1 2) (Nat.div m2 2) rest := by
        conv_lhs => unfold updateFaceListAtMask
        rw [hshort']; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
      rw [getElem_congr heq k _]
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_zero]
        have hb1 : bitOf m1 0 = Nat.beq (Nat.mod m1 2) 1 := by simp [bitOf]; rfl
        have hb2 : bitOf m2 0 = Nat.beq (Nat.mod m2 2) 1 := by simp [bitOf]; rfl
        rw [hb1, hb2]
        show fs' = _
        dsimp only [fs']
        by_cases hr1 : v0 = ram₁
        · subst hr1; simp
        · by_cases hr2 : v0 = ram₂
          · subst hr2; simp [(natBeq_false_iff _ _).mpr hr1, hr1]
          · simp [(natBeq_false_iff _ _).mpr hr1, (natBeq_false_iff _ _).mpr hr2, hr1, hr2]
      | succ k' =>
        simp only [List.getElem_cons_succ]
        rw [ih (v0 + 1) (Nat.div m1 2) (Nat.div m2 2) k' (by simpa using hk)]
        rw [bitOf_div_two, bitOf_div_two]
        have hadd : v0 + 1 + k' = v0 + (k' + 1) := by omega
        rw [hadd]

theorem updateFaceListAtMask_eq {oldF f₁ f₂ : Face} {ram₁ ram₂ : Vertex}
    (hnd : oldF.vertices.Nodup) (hfin : oldF.isFinal = false)
    (h1 : ram₁ ∈ oldF.vertices) (h2 : ram₂ ∈ oldF.vertices) (hne : ram₁ ≠ ram₂)
    (Fs : List (List Face)) :
    let vs₁ := between oldF.vertices ram₁ ram₂
    let vs₂ := between oldF.vertices ram₂ ram₁
    updateFaceListAtMask oldF.vertices f₁ f₂ ram₁ ram₂ 0 (maskOfList vs₁ 0) (maskOfList vs₂ 0) Fs =
      replacefacesAt [ram₂] oldF [f₁, f₂]
        (replacefacesAt [ram₁] oldF [f₂, f₁]
          (replacefacesAt vs₂ oldF [f₂]
            (replacefacesAt vs₁ oldF [f₁] Fs))) := by
  intro vs₁ vs₂
  have hpre1 : pre_between oldF.vertices ram₁ ram₂ := ⟨hnd, h1, h2, hne⟩
  have hnd1 : vs₁.Nodup := between_distinct hnd
  have hnd2 : vs₂.Nodup := between_distinct hnd
  have hr1_not1 : ram₁ ∉ vs₁ := between_not_r1 hnd
  have hr2_not1 : ram₂ ∉ vs₁ := between_not_r2 hnd
  have hr1_not2 : ram₁ ∉ vs₂ := between_not_r2 hnd
  have hr2_not2 : ram₂ ∉ vs₂ := between_not_r1 hnd
  have hdisj12 : ∀ x, x ∈ vs₁ → x ∉ vs₂ := fun x hx1 hx2 =>
    between_inter_empty hpre1 hx1 hx2
  obtain ⟨hlen_l, hget_l⟩ := updateFaceListAtMask_getElem oldF.vertices f₁ f₂ ram₁ ram₂
    0 (maskOfList vs₁ 0) (maskOfList vs₂ 0) Fs
  have hlen_r : (replacefacesAt [ram₂] oldF [f₁, f₂]
      (replacefacesAt [ram₁] oldF [f₂, f₁]
        (replacefacesAt vs₂ oldF [f₂]
          (replacefacesAt vs₁ oldF [f₁] Fs)))).length = Fs.length := by
    simp [replacefacesAt, length_mapAt]
  apply List.ext_getElem (by omega)
  intro v hv1 hv2
  have hv : v < Fs.length := by omega
  rw [hget_l v hv]
  simp only [Nat.zero_add, bitOf_maskOfList_zero hnd1, bitOf_maskOfList_zero hnd2,
             replaceNfFace_eq hfin]
  have hget_r :
      (replacefacesAt [ram₂] oldF [f₁, f₂]
        (replacefacesAt [ram₁] oldF [f₂, f₁]
          (replacefacesAt vs₂ oldF [f₂]
            (replacefacesAt vs₁ oldF [f₁] Fs))))[v]'hv2 =
      (mapAt [ram₂] (replace oldF [f₁, f₂])
        (mapAt [ram₁] (replace oldF [f₂, f₁])
          (mapAt vs₂ (replace oldF [f₂])
            (mapAt vs₁ (replace oldF [f₁]) Fs))))[v]'(by simp [length_mapAt, hv]) := rfl
  rw [hget_r]
  rw [mapAt_getElem [ram₂] _ _ (List.nodup_singleton ram₂) v (by simp [length_mapAt, hv])]
  rw [mapAt_getElem [ram₁] _ _ (List.nodup_singleton ram₁) v (by simp [length_mapAt, hv])]
  rw [mapAt_getElem vs₂ _ _ hnd2 v (by simp [length_mapAt, hv])]
  rw [mapAt_getElem vs₁ _ _ hnd1 v hv]
  by_cases hvr1 : v = ram₁
  · subst hvr1; simp [hne, hr1_not1, hr1_not2]
  · by_cases hvr2 : v = ram₂
    · subst hvr2; simp [hvr1, hr2_not1, hr2_not2]
    · by_cases hv1m : v ∈ vs₁
      · have hv2n : v ∉ vs₂ := hdisj12 v hv1m
        simp [hvr1, hvr2, hv1m, hv2n, (natContains_iff v vs₁).mpr hv1m]
      · have hnc1 : natContains v vs₁ = false := by
          cases h : natContains v vs₁; rfl; exact absurd ((natContains_iff v vs₁).mp h) hv1m
        by_cases hv2m : v ∈ vs₂
        · simp [hvr1, hvr2, hv1m, hv2m, hnc1, (natContains_iff v vs₂).mpr hv2m]
        · have hnc2 : natContains v vs₂ = false := by
            cases h : natContains v vs₂; rfl; exact absurd ((natContains_iff v vs₂).mp h) hv2m
          simp [hvr1, hvr2, hv1m, hv2m, hnc1, hnc2]

theorem splitFaceFast_false_eq {g : Graph} {ram₁ ram₂ : Vertex} {oldF : Face} {nNew : Nat}
    (hnd : oldF.vertices.Nodup) (hfin : oldF.isFinal = false)
    (h1 : ram₁ ∈ oldF.vertices) (h2 : ram₂ ∈ oldF.vertices) (hne : ram₁ ≠ ram₂) :
    splitFaceFast g ram₁ ram₂ oldF nNew false =
      ((splitFace g ram₁ ram₂ oldF (List.range' g.countVertices nNew)).2.1,
       (splitFace g ram₁ ram₂ oldF (List.range' g.countVertices nNew)).2.2) := by
  unfold splitFaceFast splitFace split_face
  dsimp only
  rw [splitBetweenFast_eq hnd h1 h2 hne]
  dsimp only
  cases nNew with
  | zero =>
    rw [updateFaceListAtMask_eq hnd hfin h1 h2 hne g.faceListAt, replaceNfFace_eq hfin]
    simp [heightsNewVertices, List.range']
  | succ k =>
    cases k with
    | zero =>
      simp only [List.range', List.length_cons, List.length_nil, List.reverse_cons,
                 List.reverse_nil, List.nil_append, List.cons_append,
                 List.append_assoc, List.replicate_succ, List.replicate_zero,
                 heightsNewVertices, List.range_succ, List.range_zero, List.map_cons,
                 List.map_nil, natGet_eq_getD, Nat.zero_add, Nat.add_zero, Nat.sub_zero]
      rw [updateFaceListAtMask_eq hnd hfin h1 h2 hne g.faceListAt, replaceNfFace_eq hfin]
    | succ k' =>
      cases k' with
      | zero =>
        simp only [List.range', List.length_cons, List.length_nil, List.reverse_cons,
                   List.reverse_nil, List.nil_append, List.cons_append,
                   List.append_assoc, List.replicate_succ, List.replicate_zero,
                   heightsNewVertices, List.range_succ, List.range_zero,
                   List.map_cons, List.map_nil, natGet_eq_getD, Nat.zero_add, Nat.add_zero, Nat.sub_zero]
        rw [updateFaceListAtMask_eq hnd hfin h1 h2 hne g.faceListAt, replaceNfFace_eq hfin]
        have h2a : g.heights.getD ram₂ 0 + (1 + 1) - 1 = g.heights.getD ram₂ 0 + 1 := by omega
        have h2b : g.heights.getD ram₁ 0 + 1 + 1 = g.heights.getD ram₁ 0 + 2 := by omega
        rw [h2a, h2b]
      | succ m =>
        simp only [List.length_range', natGet_eq_getD, List.cons_append, List.append_assoc]
        rw [updateFaceListAtMask_eq hnd hfin h1 h2 hne g.faceListAt, replaceNfFace_eq hfin]
        rfl

theorem makeFaceFinalAtMask_length (oldVs : List Nat) (finF : Face)
    (m : Nat) (Fs : List (List Face)) :
    (makeFaceFinalAtMask oldVs finF m Fs).length = Fs.length := by
  induction Fs generalizing m with
  | nil => rfl
  | cons _ _ ih =>
    unfold makeFaceFinalAtMask
    split
    · rfl
    · simp [ih]

theorem makeFaceFinalFast_eq {g : Graph} {f : Face}
    (mgp : minGraphProps g) (hf : f ∈ g.faces) (hfin : f.isFinal = false) :
    makeFaceFinalFast f g = makeFaceFinal f g := by
  have hnd : f.vertices.Nodup := minGraphProps3 mgp hf
  unfold makeFaceFinalFast makeFaceFinal makeFaceFinalFaceList
  dsimp only
  rw [replaceNfFace_eq hfin]
  congr 1
  have haux : ∀ (m : Nat) (Fs : List (List Face)),
      ∀ k (hk : k < Fs.length),
        (makeFaceFinalAtMask f.vertices (setFinal f) m Fs)[k]'(by
          rw [makeFaceFinalAtMask_length]; exact hk) =
          if bitOf m k then replaceNfFace f.vertices [setFinal f] Fs[k] else Fs[k] := by
    intro m Fs
    induction Fs generalizing m with
    | nil => intro k hk; simp at hk
    | cons fs rest ih =>
      intro k hk
      cases hm0 : Nat.beq m 0 with
      | true =>
        have hmz : m = 0 := Nat.beq_eq.mp hm0
        subst hmz
        have heq : makeFaceFinalAtMask f.vertices (setFinal f) 0 (fs :: rest) = fs :: rest := by
          unfold makeFaceFinalAtMask; rfl
        rw [getElem_congr heq k _]; simp [bitOf_zero]
      | false =>
        let fs' := if Nat.beq (Nat.mod m 2) 1 then replaceNfFace f.vertices [setFinal f] fs else fs
        have heq : makeFaceFinalAtMask f.vertices (setFinal f) m (fs :: rest) =
            fs' :: makeFaceFinalAtMask f.vertices (setFinal f) (Nat.div m 2) rest := by
          conv_lhs => unfold makeFaceFinalAtMask
          rw [hm0]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
        rw [getElem_congr heq k _]
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero]
          have hb0 : bitOf m 0 = Nat.beq (Nat.mod m 2) 1 := by simp [bitOf]; rfl
          rw [hb0]
        | succ k' =>
          simp only [List.getElem_cons_succ]
          rw [ih (Nat.div m 2) k' (by simpa using hk), bitOf_div_two]
  have hlen_l := makeFaceFinalAtMask_length f.vertices (setFinal f) (maskOfList f.vertices 0) g.faceListAt
  apply List.ext_getElem (by rw [hlen_l, List.length_map])
  intro v hv1 hv2
  have hv : v < g.faceListAt.length := by rw [hlen_l] at hv1; exact hv1
  rw [haux (maskOfList f.vertices 0) g.faceListAt v hv, List.getElem_map,
      bitOf_maskOfList_zero hnd, replaceNfFace_eq hfin]
  by_cases hvf : v ∈ f.vertices
  · rw [if_pos ((natContains_iff v f.vertices).mpr hvf)]
  · have hnc : natContains v f.vertices = false := by
      cases h : natContains v f.vertices; rfl; exact absurd ((natContains_iff v f.vertices).mp h) hvf
    rw [if_neg (by rw [hnc]; simp)]
    have hvg : v ∈ g.vertices := List.mem_range.mpr ((minGraphProps4 mgp).symm ▸ hv)
    have hfnin : f ∉ g.faceListAt[v] := by
      intro hmem
      have hmem' : f ∈ g.facesAt v := by
        show f ∈ g.faceListAt.getD v []
        rwa [← List.getElem_eq_getD (h := hv)]
      exact hvf (minGraphProps6 mgp hvg hmem')
    exact (replace2 hfnin).symm

theorem replace_replace_fresh {α : Type _} [BEq α] [LawfulBEq α]
    {a b c : α} {ys : List α} (hb_nin : b ∉ ys) :
    replace b [c] (replace a [b] ys) = replace a [c] ys := by
  induction ys with
  | nil => rfl
  | cons z zs ih =>
    unfold replace
    by_cases hza : z = a
    · subst hza
      simp [replace]
    · have hzb : z ≠ b := fun e => hb_nin (e ▸ List.mem_cons_self)
      simp [replace, beq_eq_false_iff_ne.mpr hza, beq_eq_false_iff_ne.mpr hzb,
            ih (fun hm => hb_nin (List.mem_cons_of_mem _ hm))]

theorem replace_replace_pair1 {α : Type _} [BEq α] [LawfulBEq α]
    {a b c d : α} {ys : List α} (hb_nin : b ∉ ys) :
    replace b [c] (replace a [b, d] ys) = replace a [c, d] ys := by
  induction ys with
  | nil => rfl
  | cons z zs ih =>
    unfold replace
    by_cases hza : z = a
    · subst hza; simp [replace]
    · have hzb : z ≠ b := fun e => hb_nin (e ▸ List.mem_cons_self)
      simp [replace, beq_eq_false_iff_ne.mpr hza, beq_eq_false_iff_ne.mpr hzb,
            ih (fun hm => hb_nin (List.mem_cons_of_mem _ hm))]

theorem replace_replace_pair2 {α : Type _} [BEq α] [LawfulBEq α]
    {a b c d : α} {ys : List α} (hb_nin : b ∉ ys) (hdb : d ≠ b) :
    replace b [c] (replace a [d, b] ys) = replace a [d, c] ys := by
  induction ys with
  | nil => rfl
  | cons z zs ih =>
    unfold replace
    by_cases hza : z = a
    · subst hza; simp [replace, beq_eq_false_iff_ne.mpr hdb]
    · have hzb : z ≠ b := fun e => hb_nin (e ▸ List.mem_cons_self)
      simp [replace, beq_eq_false_iff_ne.mpr hza, beq_eq_false_iff_ne.mpr hzb,
            ih (fun hm => hb_nin (List.mem_cons_of_mem _ hm))]

theorem replace_append_left_of_mem {α : Type _} [BEq α] [LawfulBEq α]
    {x : α} {ys xs zs : List α} (hx : x ∈ xs) :
    replace x ys (xs ++ zs) = replace x ys xs ++ zs := by
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
    unfold replace
    by_cases hax : a = x
    · subst hax; simp [List.append_assoc]
    · rcases List.mem_cons.mp hx with rfl | hmem
      · exact absurd rfl hax
      · simp [beq_eq_false_iff_ne.mpr hax, ih hmem]

theorem splitFaceFast_true_eq {g : Graph} {ram₁ ram₂ : Vertex} {oldF : Face} {nNew : Nat}
    (mgp : minGraphProps g) (hpre : pre_splitFace g ram₁ ram₂ oldF (List.range' g.countVertices nNew)) :
    let res := splitFace g ram₁ ram₂ oldF (List.range' g.countVertices nNew)
    (splitFaceFast g ram₁ ram₂ oldF nNew true).2 = makeFaceFinal res.2.1 res.2.2 := by
  have hpre_copy := hpre
  obtain ⟨hf_mem, hfin, -, -, -, -, h1, h2, hne, -⟩ := hpre_copy
  have hnd : oldF.vertices.Nodup := minGraphProps3 mgp hf_mem
  have hfalse := splitFaceFast_false_eq (g := g) (nNew := nNew) hnd hfin h1 h2 hne
  set ws := List.range' g.countVertices nNew
  set f₁ := (splitFace g ram₁ ram₂ oldF ws).1
  set f₂ := (splitFace g ram₁ ram₂ oldF ws).2.1
  set g' := (splitFace g ram₁ ram₂ oldF ws).2.2
  have hsf_eq : splitFaceFast g ram₁ ram₂ oldF nNew false = (f₂, g') := hfalse
  have mgp' : minGraphProps g' := splitFace_holds_minGraphProps hpre mgp
  have hd_g' : g'.faces.Nodup := minGraphProps11' mgp'
  have hf2_mem_rep : f₂ ∈ replace oldF [f₂] g.faces :=
    mem_replace_singleton_of_nodup (minGraphProps11' mgp) hf_mem |>.mpr (Or.inl rfl)
  have hf1_ne_f2 : f₁ ≠ f₂ := by
    intro heq
    have hfaces : g'.faces = replace oldF [f₂] g.faces ++ [f₁] := rfl
    rw [hfaces] at hd_g'
    have hdisj := (List.nodup_append.mp hd_g').2.2
    exact hdisj f₂ hf2_mem_rep f₁ List.mem_cons_self heq.symm
  have hf2_nin_g : f₂ ∉ g.faces := splitFace_new_f21 hpre mgp rfl
  have hf2_nin_at : ∀ v (hv : v < g.faceListAt.length), f₂ ∉ g.faceListAt[v] := by
    intro v hv hm
    have hvg : v ∈ g.vertices := List.mem_range.mpr ((minGraphProps4 mgp).symm ▸ hv)
    have hm' : f₂ ∈ g.facesAt v := by
      show f₂ ∈ g.faceListAt.getD v []; rwa [← List.getElem_eq_getD (h := hv)]
    exact hf2_nin_g (minGraphProps5 mgp hvg hm')
  -- Now compare the 4 fields of Graph directly!
  have hvs_eq := splitBetweenFast_eq hnd h1 h2 hne
  set vs₁ := between oldF.vertices ram₁ ram₂
  set vs₂ := between oldF.vertices ram₂ ram₁
  have hfin2 : setFinal f₂ = Face.mk (([ram₂] ++ vs₂ ++ [ram₁]) ++ ws) true := rfl
  have hfaces_eq : replace oldF [setFinal f₂] g.faces ++ [f₁] =
      makeFaceFinalFaceList f₂ (replace oldF [f₂] g.faces ++ [f₁]) := by
    unfold makeFaceFinalFaceList
    rw [replace_append_left_of_mem hf2_mem_rep, replace_replace_fresh hf2_nin_g]
  have hupd_eq :
      updateFaceListAtMask oldF.vertices f₁ (setFinal f₂) ram₁ ram₂ 0 (maskOfList vs₁ 0) (maskOfList vs₂ 0) g.faceListAt =
        (updateFaceListAtMask oldF.vertices f₁ f₂ ram₁ ram₂ 0 (maskOfList vs₁ 0) (maskOfList vs₂ 0) g.faceListAt).map
          (makeFaceFinalFaceList f₂) := by
    obtain ⟨hl1, hg1⟩ := updateFaceListAtMask_getElem oldF.vertices f₁ (setFinal f₂) ram₁ ram₂ 0
      (maskOfList vs₁ 0) (maskOfList vs₂ 0) g.faceListAt
    obtain ⟨hl2, hg2⟩ := updateFaceListAtMask_getElem oldF.vertices f₁ f₂ ram₁ ram₂ 0
      (maskOfList vs₁ 0) (maskOfList vs₂ 0) g.faceListAt
    apply List.ext_getElem (by rw [hl1, List.length_map, hl2])
    intro v hv1 hv2
    have hv : v < g.faceListAt.length := by rw [hl1] at hv1; exact hv1
    rw [hg1 v hv, List.getElem_map, hg2 v hv]
    simp only [Nat.zero_add, replaceNfFace_eq hfin, makeFaceFinalFaceList]
    have hnin := hf2_nin_at v hv
    split
    · exact (replace_replace_pair1 hnin).symm
    · split
      · exact (replace_replace_pair2 hnin hf1_ne_f2).symm
      · split
        · have hnin1 : f₂ ∉ replace oldF [f₁] g.faceListAt[v] := by
            intro hm
            by_cases ho : oldF ∈ g.faceListAt[v]
            · have hndv : g.faceListAt[v].Nodup := by
                have hvg : v ∈ g.vertices := List.mem_range.mpr ((minGraphProps4 mgp).symm ▸ hv)
                have hthis : (g.faceListAt.getD v []).Nodup := mgp_dist_facesAt mgp hvg
                rwa [← List.getElem_eq_getD (h := hv)] at hthis
              rcases (mem_replace_singleton_of_nodup hndv ho).mp hm with h12 | ⟨hmv, _⟩
              · exact hf1_ne_f2 h12.symm
              · exact hnin hmv
            · rw [replace2 ho] at hm; exact hnin hm
          exact (replace2 hnin1).symm
        · split
          · exact (replace_replace_fresh hnin).symm
          · exact (replace2 hnin).symm
  have hrep_map : List.replicate nNew [f₁, setFinal f₂] =
      (List.replicate nNew [f₁, f₂]).map (makeFaceFinalFaceList f₂) := by
    rw [List.map_replicate]
    congr 1
    simp [makeFaceFinalFaceList, replace, beq_eq_false_iff_ne.mpr hf1_ne_f2]
  -- Finish by rewriting both sides via hfalse and comparing fields
  have hg'_eq : (splitFaceFast g ram₁ ram₂ oldF nNew false).2 = g' := congrArg Prod.snd hsf_eq
  have hf2_eq : (splitFaceFast g ram₁ ram₂ oldF nNew false).1 = f₂ := congrArg Prod.fst hsf_eq
  change (splitFaceFast g ram₁ ram₂ oldF nNew true).2 = makeFaceFinal f₂ g'
  unfold makeFaceFinal
  rw [← hg'_eq]
  unfold splitFaceFast
  dsimp only
  rw [hvs_eq]
  dsimp only
  cases nNew with
  | zero =>
    simp only [replaceNfFace_eq hfin]
    have h1 : ({ vertices := ram₁ :: vs₁ ++ [ram₂], isFinal := false } : Face) = f₁ := by
      simp [f₁, splitFace, split_face, ws, vs₁]
    have h2 : ({ vertices := ram₂ :: vs₂ ++ [ram₁], isFinal := false } : Face) = f₂ := by
      simp [f₂, splitFace, split_face, ws, vs₂]
    have h2t : ({ vertices := ram₂ :: vs₂ ++ [ram₁], isFinal := true } : Face) = setFinal f₂ := by
      simp [f₂, setFinal, splitFace, split_face, ws, vs₂]
    rw [h1, h2, h2t, hfaces_eq, hupd_eq]
  | succ k =>
    cases k with
    | zero =>
      simp only [replaceNfFace_eq hfin, List.map_append]
      have h1 : ({ vertices := g.countVertices :: ram₁ :: vs₁ ++ [ram₂], isFinal := false } : Face) = f₁ := by
        simp [f₁, splitFace, split_face, ws, vs₁, List.range']
      have h2 : ({ vertices := ram₂ :: vs₂ ++ [ram₁, g.countVertices], isFinal := false } : Face) = f₂ := by
        simp [f₂, splitFace, split_face, ws, vs₂, List.range']
      have h2t : ({ vertices := ram₂ :: vs₂ ++ [ram₁, g.countVertices], isFinal := true } : Face) = setFinal f₂ := by
        simp [f₂, setFinal, splitFace, split_face, ws, vs₂, List.range']
      rw [h1, h2, h2t, hfaces_eq, hupd_eq]
      simp [makeFaceFinalFaceList, replace, beq_eq_false_iff_ne.mpr hf1_ne_f2]
    | succ k' =>
      cases k' with
      | zero =>
        simp only [replaceNfFace_eq hfin, List.map_append]
        have h1 : ({ vertices := (g.countVertices + 1) :: g.countVertices :: ram₁ :: vs₁ ++ [ram₂], isFinal := false } : Face) = f₁ := by
          simp [f₁, splitFace, split_face, ws, vs₁, List.range']
        have h2 : ({ vertices := ram₂ :: vs₂ ++ [ram₁, g.countVertices, g.countVertices + 1], isFinal := false } : Face) = f₂ := by
          simp [f₂, splitFace, split_face, ws, vs₂, List.range']
        have h2t : ({ vertices := ram₂ :: vs₂ ++ [ram₁, g.countVertices, g.countVertices + 1], isFinal := true } : Face) = setFinal f₂ := by
          simp [f₂, setFinal, splitFace, split_face, ws, vs₂, List.range']
        rw [h1, h2, h2t, hfaces_eq, hupd_eq]
        simp [makeFaceFinalFaceList, replace, beq_eq_false_iff_ne.mpr hf1_ne_f2]
      | succ m =>
        simp only [replaceNfFace_eq hfin, List.map_append]
        have h1 : ({ vertices := (List.range' g.countVertices (m + 1 + 1 + 1)).reverse ++ (ram₁ :: vs₁ ++ [ram₂]), isFinal := false } : Face) = f₁ := by
          simp [f₁, splitFace, split_face, ws, vs₁]
        have h2 : ({ vertices := ram₂ :: vs₂ ++ [ram₁] ++ List.range' g.countVertices (m + 1 + 1 + 1), isFinal := false } : Face) = f₂ := by
          simp [f₂, splitFace, split_face, ws, vs₂, List.append_assoc]
        have h2t : ({ vertices := ram₂ :: vs₂ ++ [ram₁] ++ List.range' g.countVertices (m + 1 + 1 + 1), isFinal := true } : Face) = setFinal f₂ := by
          simp [f₂, setFinal, splitFace, split_face, ws, vs₂, List.append_assoc]
        rw [h1, h2, h2t, hfaces_eq, hupd_eq, hrep_map]

theorem nextVertex_splitFace_preserve {f : Face} {u w : Vertex} {ws : List Vertex}
    {bvs : List Vertex} {prevIdx k : Nat}
    (hnd_f : f.vertices.Nodup) (hu : u ∈ f.vertices) (hw : w ∈ f.vertices) (hne : u ≠ w)
    (_hws_disj : ∀ x ∈ ws, x ∉ f.vertices)
    (hnd_bvs : bvs.Nodup) (hprev_lt : prevIdx < bvs.length) (hk_lt : k < bvs.length)
    (hpk : prevIdx < k)
    (hu_eq : bvs[prevIdx] = u) (hw_eq : bvs[k] = w)
    (hchain : ∀ j (hj : j + 1 < bvs.length), prevIdx ≤ j →
      bvs[j] ∈ f.vertices ∧ f.nextVertex bvs[j] = bvs[j + 1]) :
    let f₂ := (split_face f u w ws).2
    ∀ j (hj : j + 1 < bvs.length), k ≤ j →
      bvs[j] ∈ f₂.vertices ∧ f₂.nextVertex bvs[j] = bvs[j + 1] := by
  intro f₂ j hj hkj
  have hpre_b : pre_between f.vertices w u := ⟨hnd_f, hw, hu, hne.symm⟩
  have hpre_u : pre_between f.vertices u w := ⟨hnd_f, hu, hw, hne⟩
  have hmem_bet : ∀ t (ht : t < bvs.length), k < t → bvs[t] ∈ between f.vertices w u := by
    intro t ht hkt
    induction t with
    | zero => omega
    | succ t' ih =>
      by_cases htk : t' = k
      · subst t'
        have hstep := (hchain k ht (by omega)).2
        rw [hw_eq] at hstep
        have hne_u : bvs[k + 1] ≠ u := by
          rw [← hu_eq]; intro e
          have := (List.Nodup.getElem_inj_iff hnd_bvs).mp e; omega
        have hne_w : bvs[k + 1] ≠ w := by
          rw [← hw_eq]; intro e
          have := (List.Nodup.getElem_inj_iff hnd_bvs).mp e; omega
        have hne_is : is_nextElem f.vertices w bvs[k + 1] :=
          is_nextElem1 hnd_f hw hstep
        rcases is_nextElem_or hpre_b hne_is with ⟨as, bs, heq⟩ | ⟨as, bs, heq⟩
        · have hmem2 : bvs[k + 1] ∈ w :: between f.vertices w u ++ [u] := by
            rw [heq]; simp
          simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem2
          rcases hmem2 with h1 | hm | h1
          · exact absurd h1 hne_w
          · exact hm
          · exact absurd h1 hne_u
        · exfalso
          have hnd_u : (u :: between f.vertices u w ++ [w]).Nodup := between_distinct_r12 hnd_f hne
          have hw_last : (u :: between f.vertices u w ++ [w]).getLast! = w := getLast!_concat _ _
          have hlast_as : (as ++ [w, bvs[k + 1]] ++ bs).getLast! = (bvs[k + 1] :: bs).getLast! := by
            have h1 : as ++ [w, bvs[k + 1]] ++ bs = (as ++ [w]) ++ (bvs[k + 1] :: bs) := by simp [List.append_assoc]
            rw [h1]; exact getLast!_append_right _ (List.cons_ne_nil _ _)
          have hw_in_tail : w ∈ bvs[k + 1] :: bs := by
            rw [← hw_last, heq, hlast_as]; exact getLast!_mem (List.cons_ne_nil _ _)
          rw [heq] at hnd_u
          have h2 : (w :: bvs[k + 1] :: bs).Nodup := by
            have h1 : as ++ [w, bvs[k + 1]] ++ bs = as ++ (w :: bvs[k + 1] :: bs) := by simp [List.append_assoc]
            rw [h1] at hnd_u; exact (List.nodup_append.mp hnd_u).2.1
          exact (List.nodup_cons.mp h2).1 hw_in_tail
      · have hprev_bet := ih (by omega) (by omega)
        have hstep := (hchain t' ht (by omega)).2
        have hne_u : bvs[t' + 1] ≠ u := by
          rw [← hu_eq]; intro e
          have := (List.Nodup.getElem_inj_iff hnd_bvs).mp e; omega
        have hne_w : bvs[t' + 1] ≠ w := by
          rw [← hw_eq]; intro e
          have := (List.Nodup.getElem_inj_iff hnd_bvs).mp e; omega
        have hne_is : is_nextElem f.vertices bvs[t'] bvs[t' + 1] :=
          is_nextElem1 hnd_f (hchain t' ht (by omega)).1 hstep
        rcases is_nextElem_or hpre_b hne_is with ⟨as, bs, heq⟩ | ⟨as, bs, heq⟩
        · have hmem2 : bvs[t' + 1] ∈ w :: between f.vertices w u ++ [u] := by
            rw [heq]; simp
          simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem2
          rcases hmem2 with h1 | hm | h1
          · exact absurd h1 hne_w
          · exact hm
          · exact absurd h1 hne_u
        · exfalso
          have hmem1 : bvs[t'] ∈ u :: between f.vertices u w ++ [w] := by
            rw [heq]; simp
          simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem1
          have hne_tu : bvs[t'] ≠ u := by
            rw [← hu_eq]; intro e; have := (List.Nodup.getElem_inj_iff hnd_bvs).mp e; omega
          have hne_tw : bvs[t'] ≠ w := by
            rw [← hw_eq]; intro e; have := (List.Nodup.getElem_inj_iff hnd_bvs).mp e; omega
          rcases hmem1 with h1 | hm | h1
          · exact hne_tu h1
          · exact between_inter_empty hpre_u hm hprev_bet
          · exact hne_tw h1
  have hfj_mem : bvs[j] ∈ f₂.vertices := by
    show bvs[j] ∈ ([w] ++ between f.vertices w u ++ [u]) ++ ws
    by_cases hjk : j = k
    · subst hjk; rw [hw_eq]; simp
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (hmem_bet j (by omega) (by omega))))
  have hne_is : is_nextElem f.vertices bvs[j] bvs[j + 1] :=
    is_nextElem1 hnd_f (hchain j hj (by omega)).1 (hchain j hj (by omega)).2
  have hsub_pair : ∃ as bs, [w] ++ between f.vertices w u ++ [u] = as ++ bvs[j] :: bvs[j + 1] :: bs := by
    rcases is_nextElem_or hpre_b hne_is with ⟨as, bs, heq⟩ | ⟨as, bs, heq⟩
    · exact ⟨as, bs, by simpa [List.append_assoc] using heq⟩
    · exfalso
      have hne_ju : bvs[j] ≠ u := by
        rw [← hu_eq]; intro e; have := (List.Nodup.getElem_inj_iff hnd_bvs).mp e; omega
      by_cases hjk : j = k
      · subst hjk
        have hnd_u : (u :: between f.vertices u w ++ [w]).Nodup := between_distinct_r12 hnd_f hne
        have hw_last : (u :: between f.vertices u w ++ [w]).getLast! = w := getLast!_concat _ _
        have hlast_as : (as ++ [bvs[j], bvs[j + 1]] ++ bs).getLast! = (bvs[j + 1] :: bs).getLast! := by
          have h1 : as ++ [bvs[j], bvs[j + 1]] ++ bs = (as ++ [bvs[j]]) ++ (bvs[j + 1] :: bs) := by simp [List.append_assoc]
          rw [h1]; exact getLast!_append_right _ (List.cons_ne_nil _ _)
        have hw_in_tail : w ∈ bvs[j + 1] :: bs := by
          rw [← hw_last, heq, hlast_as]; exact getLast!_mem (List.cons_ne_nil _ _)
        rw [heq, hw_eq] at hnd_u
        have h2 : (w :: bvs[j + 1] :: bs).Nodup := by
          have h1 : as ++ [w, bvs[j + 1]] ++ bs = as ++ (w :: bvs[j + 1] :: bs) := by simp [List.append_assoc]
          rw [h1] at hnd_u; exact (List.nodup_append.mp hnd_u).2.1
        exact (List.nodup_cons.mp h2).1 hw_in_tail
      · have hmem1 : bvs[j] ∈ u :: between f.vertices u w ++ [w] := by
          rw [heq]; simp
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem1
        have hne_jw : bvs[j] ≠ w := by
          rw [← hw_eq]; intro e; have := (List.Nodup.getElem_inj_iff hnd_bvs).mp e; omega
        rcases hmem1 with h1 | hm | h1
        · exact hne_ju h1
        · exact between_inter_empty hpre_u hm (hmem_bet j (by omega) (by omega))
        · exact hne_jw h1
  obtain ⟨as, bs, hmid_eq⟩ := hsub_pair
  have hnd_mid : ([w] ++ between f.vertices w u ++ [u]).Nodup := between_distinct_r12 hnd_f hne.symm
  refine ⟨hfj_mem, ?_⟩
  show nextElem (([w] ++ between f.vertices w u ++ [u]) ++ ws) _ bvs[j] = bvs[j + 1]
  rw [hmid_eq, List.append_assoc]
  have hnin_as : bvs[j] ∉ as := by
    rw [hmid_eq] at hnd_mid
    intro hm
    exact (List.nodup_append.mp hnd_mid).2.2 bvs[j] hm bvs[j] List.mem_cons_self rfl
  rw [nextElem_append hnin_as]
  simp [nextElem]

theorem subdivFaceFastGo_eq (f0 : Face) (v0 : Vertex)
    (hd0 : f0.vertices.Nodup) (hv0 : v0 ∈ f0.vertices) :
    ∀ {g : Graph} {f : Face} {prevIdx n : Nat} {ks : List Nat},
      minGraphProps g →
      f ∈ g.faces → f.isFinal = false →
      prevIdx < f0.vertices.length →
      (∀ k ∈ ks, prevIdx ≤ k ∧ k < f0.vertices.length) →
      ks.Pairwise (· ≤ ·) →
      pre_subdivFace' g f v0 (f0.nextVertices prevIdx v0) n
        (hideDupsRec (f0.nextVertices prevIdx v0) (ks.map (fun k => f0.nextVertices k v0))) →
      (∀ j (hj : j + 1 < f0.vertices.length), prevIdx ≤ j →
        (buildBvs f0 v0)[j]'(by rw [buildBvs_length hv0]; omega) ∈ f.vertices ∧
        f.nextVertex ((buildBvs f0 v0)[j]'(by rw [buildBvs_length hv0]; omega)) =
          (buildBvs f0 v0)[j + 1]'(by rw [buildBvs_length hv0]; omega)) →
      subdivFaceFastGo (buildBvs f0 v0) g f (f0.nextVertices prevIdx v0) prevIdx n ks =
        subdivFace' g f (f0.nextVertices prevIdx v0) n
          (hideDupsRec (f0.nextVertices prevIdx v0) (ks.map (fun k => f0.nextVertices k v0))) := by
  intro g f prevIdx n ks
  induction ks generalizing g f prevIdx n with
  | nil =>
    intro mgp hf hfin _ _ _ _ _
    simp only [subdivFaceFastGo, List.map_nil, hideDupsRec, subdivFace']
    exact makeFaceFinalFast_eq mgp hf hfin
  | cons k ks ih =>
    intro mgp hf hfin hprev_lt hbounds hpw hpre hchain
    have hk_ge : prevIdx ≤ k := (hbounds k List.mem_cons_self).1
    have hk_lt : k < f0.vertices.length := (hbounds k List.mem_cons_self).2
    have hks_bounds : ∀ x ∈ ks, k ≤ x ∧ x < f0.vertices.length := by
      intro x hx
      exact ⟨(List.pairwise_cons.mp hpw).1 x hx, (hbounds x (List.mem_cons_of_mem _ hx)).2⟩
    have hks_pw : ks.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
    simp only [subdivFaceFastGo, List.map_cons, hideDupsRec, subdivFace']
    by_cases hkeq : k = prevIdx
    · subst hkeq
      simp only [Nat.beq_refl, ↓reduceIte, beq_self_eq_true]
      simp only [List.map_cons, hideDupsRec, beq_self_eq_true, ↓reduceIte] at hpre
      exact ih mgp hf hfin hprev_lt hks_bounds hks_pw (pre_subdivFace'_None hpre) hchain
    · have hkb : Nat.beq k prevIdx = false := (natBeq_false_iff _ _).mpr hkeq
      have hne_v : f0.nextVertices prevIdx v0 ≠ f0.nextVertices k v0 := fun e =>
        hkeq (nextVertices_inj_lt hd0 hv0 hprev_lt hk_lt e).symm
      have hvb : (f0.nextVertices prevIdx v0 == f0.nextVertices k v0) = false :=
        beq_eq_false_iff_ne.mpr hne_v
      rw [hkb, hvb]
      simp only [List.map_cons, hideDupsRec, hvb, Bool.false_eq_true, ↓reduceIte] at hpre
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hgetk : natGet (buildBvs f0 v0) k = f0.nextVertices k v0 :=
        natGet_buildBvs hd0 hv0 hk_lt
      rw [hgetk]
      have hprev_lt_k : prevIdx < k := by omega
      have hstep_next : f.nextVertex (f0.nextVertices prevIdx v0) = f0.nextVertices (prevIdx + 1) v0 := by
        have h1 := (hchain prevIdx (by omega) (le_refl _)).2
        have hb1 : (buildBvs f0 v0)[prevIdx]'(by rw [buildBvs_length hv0]; omega) = f0.nextVertices prevIdx v0 := by
          rw [List.getElem_eq_getD (0 : Nat), ← natGet_eq_getD, natGet_buildBvs hd0 hv0 hprev_lt]
        have hb2 : (buildBvs f0 v0)[prevIdx + 1]'(by rw [buildBvs_length hv0]; omega) = f0.nextVertices (prevIdx + 1) v0 := by
          rw [List.getElem_eq_getD (0 : Nat), ← natGet_eq_getD, natGet_buildBvs hd0 hv0 (by omega)]
        rwa [hb1, hb2] at h1
      have hadj_iff : (Nat.beq n 0 && Nat.beq (prevIdx + 1) k) =
          (f.nextVertex (f0.nextVertices prevIdx v0) == f0.nextVertices k v0 && n == 0) := by
        rw [hstep_next]
        have h1 : Nat.beq (prevIdx + 1) k = (f0.nextVertices (prevIdx + 1) v0 == f0.nextVertices k v0) := by
          apply Bool.eq_iff_iff.mpr
          rw [Nat.beq_eq, beq_iff_eq]
          exact ⟨fun e => by rw [e], fun e => nextVertices_inj_lt hd0 hv0 (by omega) hk_lt e⟩
        rw [h1, Bool.and_comm, natBeq_eq_beq]
      rw [hadj_iff]
      cases hadj : (f.nextVertex (f0.nextVertices prevIdx v0) == f0.nextVertices k v0 && n == 0) with
      | true =>
        simp only [↓reduceIte]
        have hn0 : n = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hadj).2
        subst hn0
        have hpre' := pre_subdivFace'_Some2 hpre
        exact ih mgp hf hfin hk_lt hks_bounds hks_pw hpre' (fun j hj hkj => hchain j hj (by omega))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnext_cond : f.nextVertex (f0.nextVertices prevIdx v0) = f0.nextVertices k v0 → n ≠ 0 := by
          intro h1 h2; rw [h1, h2] at hadj; simp at hadj
        have hsubg : ∀ x ∈ f.vertices, x ∈ g.vertices := fun x hx => minGraphProps9 mgp hf hx
        have hpre_sf : pre_splitFace g (f0.nextVertices prevIdx v0) (f0.nextVertices k v0) f
            (List.range' g.countVertices n) :=
          pre_subdivFace'_preFaceDiv hpre hf hnext_cond hsubg
        have hpre_sf_copy := hpre_sf
        obtain ⟨_, _, _, _, hws_disj, _, hu_f, hw_f, hne_uw, _⟩ := hpre_sf_copy
        cases ks with
        | nil =>
          simp only [List.map_nil, hideDupsRec, subdivFace']
          exact splitFaceFast_true_eq mgp hpre_sf
        | cons k2 ks2 =>
          have hsf_false := splitFaceFast_false_eq (g := g) (nNew := n)
            (minGraphProps3 mgp hf) hfin hu_f hw_f hne_uw
          rw [hsf_false]
          dsimp only
          have mgp' : minGraphProps (splitFace g (f0.nextVertices prevIdx v0) (f0.nextVertices k v0) f (List.range' g.countVertices n)).2.2 :=
            splitFace_holds_minGraphProps hpre_sf mgp
          have hf2_mem := splitFace_add_f21' (v := f0.nextVertices prevIdx v0) (a := f0.nextVertices k v0)
            (nvl := List.range' g.countVertices n) hf
          have hf2_fin : (splitFace g (f0.nextVertices prevIdx v0) (f0.nextVertices k v0) f (List.range' g.countVertices n)).2.1.isFinal = false := rfl
          have hpre' := pre_subdivFace'_Some1 hpre hf hnext_cond hsubg rfl rfl
          have hws_disj_f : ∀ x ∈ List.range' g.countVertices n, x ∉ f.vertices := fun x hx hxf =>
            hws_disj x (minGraphProps9 mgp hf hxf) hx
          have hb_prev : (buildBvs f0 v0)[prevIdx]'(by rw [buildBvs_length hv0]; omega) = f0.nextVertices prevIdx v0 := by
            rw [List.getElem_eq_getD (0 : Nat), ← natGet_eq_getD, natGet_buildBvs hd0 hv0 hprev_lt]
          have hb_k : (buildBvs f0 v0)[k]'(by rw [buildBvs_length hv0]; omega) = f0.nextVertices k v0 := by
            rw [List.getElem_eq_getD (0 : Nat), ← natGet_eq_getD, natGet_buildBvs hd0 hv0 hk_lt]
          have hchain' := nextVertex_splitFace_preserve (minGraphProps3 mgp hf) hu_f hw_f hne_uw
            hws_disj_f (buildBvs_nodup hd0 hv0) (by rw [buildBvs_length hv0]; exact hprev_lt)
            (by rw [buildBvs_length hv0]; exact hk_lt) hprev_lt_k hb_prev hb_k
            (fun j hj hpj => hchain j (by rw [buildBvs_length hv0] at hj; exact hj) hpj)
          exact ih mgp' hf2_mem hf2_fin hk_lt hks_bounds hks_pw hpre'
            (fun j hj hkj => hchain' j (by rw [buildBvs_length hv0]; exact hj) hkj)

theorem increasing_pairwise {xs : List Nat} (h : increasing xs) : xs.Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih (fun x y p q heq => h x y (a :: p) q (by simp [heq]))⟩
    intro b hb
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hb
    exact increasing1 h (as := []) (x := a) (cs := p) (y := b) (bs := q) (by simp)

theorem incrIndexList_props {is : List Nat} {m outer : Nat}
    (h : incrIndexList is m outer) :
    is ≠ [] ∧ is.head! = 0 ∧ (∀ k ∈ is, k < outer) ∧ is.Pairwise (· ≤ ·) := by
  obtain ⟨hm1, houter1, hhd, hlast, hlen, _, hinc⟩ := h
  have hne : is ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hpw : is.Pairwise (· ≤ ·) := increasing_pairwise hinc
  refine ⟨hne, hhd, ?_, hpw⟩
  intro k hk
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
  have hlast_idx : is[is.length - 1]'(by omega) = outer - 1 := by
    rw [← getElem!_pos is (is.length - 1) (by omega), ← List.getLast!_eq_getElem!, hlast]
  by_cases he : i = is.length - 1
  · subst he; omega
  · have hle : is[i]'hi ≤ is[is.length - 1]'(by omega) :=
      (List.pairwise_iff_getElem.mp hpw) i (is.length - 1) hi (by omega) (by omega)
    omega

theorem subdivFaceFast_eq {g : Graph} {f : Face} {v : Vertex} {k : Nat} {is : List Nat}
    (mgp : minGraphProps g) (hf : f ∈ g.faces) (hfin : f.isFinal = false)
    (hv : v ∈ f.vertices) (hk : 2 < k) (his : is ∈ enumerator k f.vertices.length)
    (hndup : containsDuplicateEdge g f v is ≠ true) :
    subdivFaceFast g f (buildBvs f v) is = subdivFace g f (indexToVertexList f v is) := by
  have hd : f.vertices.Nodup := minGraphProps3 mgp hf
  have hf2 : 2 < f.vertices.length := minGraphProps2 mgp hf
  have hlen_is : is.length = k := enumerator_length2 his hk
  have hincr : incrIndexList is is.length f.vertices.length := by
    have h := enumerator_correctness hk (by omega) his
    rwa [← hlen_is] at h
  obtain ⟨hne, hhd0, hbounds, hpw⟩ := incrIndexList_props hincr
  have hf_nf : f ∈ nonFinals g := List.mem_filter.mpr ⟨hf, by simp [Face.final, hfin]⟩
  have hpre_full : pre_subdivFace g f v (indexToVertexList f v is) :=
    pre_subdivFace_indexToVertexList mgp hf_nf hv his hndup hk
  cases is with
  | nil => exact absurd rfl hne
  | cons i0 ks =>
    simp only [List.head!_cons] at hhd0
    subst hhd0
    have hks_bounds : ∀ x ∈ ks, 0 ≤ x ∧ x < f.vertices.length := fun x hx =>
      ⟨Nat.zero_le _, hbounds x (List.mem_cons_of_mem _ hx)⟩
    have hks_pw : ks.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
    have hpre_sf' : pre_subdivFace' g f v v 0 (indexToVertexList f v (0 :: ks)).tail := by
      have h1 : pre_subdivFace g f v (some (f.nextVertices 0 v) ::
          hideDupsRec (f.nextVertices 0 v) (ks.map (fun k => f.nextVertices k v))) := by
        simpa [indexToVertexList, hideDups] using hpre_full
      have h2 := pre_subdivFace_pre_subdivFace' hv h1
      simpa [indexToVertexList, hideDups, Face.nextVertices] using h2
    have hchain0 : ∀ j (hj : j + 1 < f.vertices.length), 0 ≤ j →
        (buildBvs f v)[j]'(by rw [buildBvs_length hv]; omega) ∈ f.vertices ∧
        f.nextVertex ((buildBvs f v)[j]'(by rw [buildBvs_length hv]; omega)) =
          (buildBvs f v)[j + 1]'(by rw [buildBvs_length hv]; omega) := by
      intro j hj _
      have hjv : (buildBvs f v)[j]'(by rw [buildBvs_length hv]; omega) = f.nextVertices j v := by
        rw [List.getElem_eq_getD (0 : Nat), ← natGet_eq_getD, natGet_buildBvs hd hv (by omega)]
      have hj1v : (buildBvs f v)[j + 1]'(by rw [buildBvs_length hv]; omega) = f.nextVertices (j + 1) v := by
        rw [List.getElem_eq_getD (0 : Nat), ← natGet_eq_getD, natGet_buildBvs hd hv hj]
      rw [hjv, hj1v]
      exact ⟨nextVertices_in_face hv j, rfl⟩
    have h0_get : natGet (buildBvs f v) 0 = f.nextVertices 0 v := natGet_buildBvs hd hv (by omega)
    unfold subdivFaceFast subdivFace indexToVertexList
    simp only [List.map_cons, hideDups, List.head!_cons, Option.get!_some, List.tail_cons, h0_get]
    exact subdivFaceFastGo_eq f v hd hv mgp hf hfin (by omega) hks_bounds hks_pw hpre_sf' hchain0

/-! ### 6. Opt B Projected Degree Cap Soundness (`projDegExceeds_sound`) -/

theorem degHasExcAux_spec (fs : List Face) (d0 : Nat) (e0 : Bool) :
    degHasExcAux fs d0 e0 = (d0 + fs.length, e0 || fs.any (fun f => f.isFinal && Nat.ble 5 f.vertices.length)) := by
  induction fs generalizing d0 e0 with
  | nil => simp [degHasExcAux]
  | cons f rest ih =>
    unfold degHasExcAux
    cases hc : (f.isFinal && Nat.ble 5 f.vertices.length) with
    | true =>
      simp only [↓reduceIte, List.any_cons, hc, Bool.true_or, Bool.or_true]
      rw [ih]; simp; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.any_cons, hc, Bool.false_or]
      rw [ih]; simp; omega

theorem degExcGet_buildBdDegs (g : Graph) (bvs : List Vertex) (pos : Nat) (hpos : pos < bvs.length) :
    let u := natGet bvs pos
    degExcGet (buildBdDegs g bvs) pos = (degree g u, except g u != 0) := by
  induction bvs generalizing pos with
  | nil => simp at hpos
  | cons u us ih =>
    cases pos with
    | zero =>
      simp only [buildBdDegs, degExcGet, natGet, faceListGet_eq_getD, degHasExcAux_spec, Nat.zero_add, Bool.false_or]
      refine Prod.ext rfl ?_
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, bne_iff_ne, ne_eq, except,
                 List.length_eq_zero_iff, List.filter_eq_nil_iff, not_forall, Classical.not_not,
                 Face.final, decide_eq_true_eq, Graph.facesAt]
      constructor <;> rintro ⟨x, hx, h1, h2⟩ <;> exact ⟨x, hx, h1, h2⟩
    | succ k =>
      simp only [buildBdDegs, degExcGet, natGet]
      exact ih k (by simpa using hpos)

theorem degree_makeFaceFinal (f : Face) (g : Graph) (u : Vertex) (hu : u < g.faceListAt.length) :
    degree (makeFaceFinal f g) u = degree g u := by
  unfold degree Graph.facesAt makeFaceFinal makeFaceFinalFaceList
  have hlen : u < (g.faceListAt.map (replace f [setFinal f])).length := by simpa using hu
  rw [← List.getElem_eq_getD (h := hlen), List.getElem_map, ← List.getElem_eq_getD (h := hu)]
  have hrep : ∀ xs : List Face, (replace f [setFinal f] xs).length = xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons a as ih =>
      unfold replace
      by_cases h : a = f
      · subst h; simp
      · simp [beq_eq_false_iff_ne.mpr h, ih]
  exact hrep _

theorem degree_splitFace_ge {g : Graph} {u w : Vertex} {f : Face} {ws : List Vertex}
    (mgp : minGraphProps g) (hpre : pre_splitFace g u w f ws) (x : Vertex) (hx : x ∈ g.vertices) :
    let g' := (splitFace g u w f ws).2.2
    degree g x ≤ degree g' x ∧
    ((x = u ∨ x = w) → degree g x + 1 ≤ degree g' x) := by
  obtain ⟨hf_mem, hfin, -, -, -, -, hu_f, hw_f, hne, -⟩ := hpre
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
  have hFs0_val : Fs0[x]'hx_lt0 =
      if x = u then replace f [f₂, f₁] g.faceListAt[x]
      else if x = w then replace f [f₁, f₂] g.faceListAt[x]
      else if x ∈ vs₁ then replace f [f₁] g.faceListAt[x]
      else if x ∈ vs₂ then replace f [f₂] g.faceListAt[x]
      else g.faceListAt[x] := by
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
    · subst hxu; simp [hne, hr1_1, hr1_2]
    · by_cases hxw : x = w
      · subst hxw; simp [hxu, hr2_1, hr2_2]
      · by_cases h1 : x ∈ vs₁
        · simp [hxu, hxw, h1, hdisj x h1]
        · by_cases h2 : x ∈ vs₂
          · simp [hxu, hxw, h1, h2]
          · simp [hxu, hxw, h1, h2]
  have hrep1 : ∀ (a : Face) (xs : List Face), (replace f [a] xs).length = xs.length := by
    intro a xs; induction xs with
    | nil => rfl
    | cons z zs ih =>
      unfold replace
      by_cases h : z = f
      · subst h; simp
      · simp [beq_eq_false_iff_ne.mpr h, ih]
  have hrep2 : ∀ (a b : Face) (xs : List Face), f ∈ xs → (replace f [a, b] xs).length = xs.length + 1 := by
    intro a b xs hm; induction xs with
    | nil => simp at hm
    | cons z zs ih =>
      unfold replace
      by_cases hzf : z = f
      · subst hzf; simp
      · rcases List.mem_cons.mp hm with rfl | hm'
        · exact absurd rfl hzf
        · simp [beq_eq_false_iff_ne.mpr hzf, ih hm']
  have hdeg_g : degree g x = g.faceListAt[x].length := by
    unfold degree Graph.facesAt; rw [← List.getElem_eq_getD (h := hx_lt)]
  have hdeg_g' : degree (splitFace g u w f ws).2.2 x = (Fs0[x]'hx_lt0).length := by
    unfold degree; rw [hfacesAt_eq]
  dsimp only
  rw [hdeg_g, hdeg_g', hFs0_val]
  by_cases hxu : x = u
  · subst hxu
    have hfu : f ∈ g.faceListAt[x] := by
      have hthis : f ∈ g.faceListAt.getD x [] := minGraphProps7 mgp hf_mem hu_f
      rwa [← List.getElem_eq_getD (h := hx_lt)] at hthis
    rw [if_pos rfl, hrep2 _ _ _ hfu]
    exact ⟨by omega, fun _ => le_refl _⟩
  · by_cases hxw : x = w
    · subst hxw
      have hfw : f ∈ g.faceListAt[x] := by
        have hthis : f ∈ g.faceListAt.getD x [] := minGraphProps7 mgp hf_mem hw_f
        rwa [← List.getElem_eq_getD (h := hx_lt)] at hthis
      rw [if_neg hxu, if_pos rfl, hrep2 _ _ _ hfw]
      exact ⟨by omega, fun _ => le_refl _⟩
    · rw [if_neg hxu, if_neg hxw]
      refine ⟨?_, fun hor => by rcases hor with rfl | rfl <;> contradiction⟩
      split
      · rw [hrep1]
      · split
        · rw [hrep1]
        · exact le_refl _

theorem degree_subdivFace'_mono {v0 : Vertex} :
    ∀ {g : Graph} {f : Face} {u : Vertex} {n : Nat} {ovl : List (Option Vertex)},
      minGraphProps g → pre_subdivFace' g f v0 u n ovl → f ∈ g.faces →
      ∀ x ∈ g.vertices, degree g x ≤ degree (subdivFace' g f u n ovl) x := by
  intro g f u n ovl
  induction ovl generalizing g f u n with
  | nil =>
    intro mgp _ _ x hx
    rw [subdivFace'_nil, degree_makeFaceFinal f g x (minGraphProps4 mgp ▸ List.mem_range.mp hx)]
  | cons ov ovl ih =>
    intro mgp hpre hf x hx
    cases ov with
    | none =>
      rw [subdivFace'_cons_none]
      exact ih mgp (pre_subdivFace'_None hpre) hf x hx
    | some w =>
      rw [subdivFace'_cons_some]
      by_cases h : (f.nextVertex u == w && n == 0) = true
      · rw [if_pos h]
        have hn0 : n = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
        subst hn0
        exact ih mgp (pre_subdivFace'_Some2 hpre) hf x hx
      · rw [if_neg h]
        have hnext : f.nextVertex u = w → n ≠ 0 := by intro h1 h2; apply h; rw [h1, h2]; simp
        have hsubg : ∀ y ∈ f.vertices, y ∈ g.vertices := fun y hy => minGraphProps9 mgp hf hy
        have hpre_sf := pre_subdivFace'_preFaceDiv hpre hf hnext hsubg
        have mgp' := splitFace_holds_minGraphProps hpre_sf mgp
        have hf2 := splitFace_add_f21' (v := u) (a := w) (nvl := List.range' g.countVertices n) hf
        have hpre' := pre_subdivFace'_Some1 hpre hf hnext hsubg rfl rfl
        have hstep := (degree_splitFace_ge mgp hpre_sf x hx).1
        have hx' : x ∈ (splitFace g u w f (List.range' g.countVertices n)).2.2.vertices := by
          show x ∈ List.range (g.countVertices + (List.range' g.countVertices n).length)
          exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hx) (Nat.le_add_right _ _))
        exact le_trans hstep (ih mgp' hpre' hf2 x hx')

theorem projDegExceedsGo_sound (g0 : Graph) (f0 : Face) (v0 : Vertex) (md : Nat)
    (mgp0 : minGraphProps g0) (hf0 : f0 ∈ g0.faces) (hv0 : v0 ∈ f0.vertices) :
    let bvs := buildBvs f0 v0
    let bdDegs := buildBdDegs g0 bvs
    ∀ {g : Graph} {f : Face} {prevIdx n prevAdd : Nat} {hasGap : Bool} {ks : List Nat},
      minGraphProps g → f ∈ g.faces → f.isFinal = false →
      prevIdx < f0.vertices.length →
      (∀ k ∈ ks, prevIdx ≤ k ∧ k < f0.vertices.length) →
      ks.Pairwise (· ≤ ·) →
      (hasGap = true ↔ 0 < n) →
      (∀ pos < f0.vertices.length, degree g0 (natGet bvs pos) ≤ degree g (natGet bvs pos)) →
      degree g0 (natGet bvs prevIdx) + prevAdd ≤ degree g (natGet bvs prevIdx) →
      (∀ pos < f0.vertices.length, natGet bvs pos ∈ g.vertices) →
      pre_subdivFace' g f v0 (f0.nextVertices prevIdx v0) n
        (hideDupsRec (f0.nextVertices prevIdx v0) (ks.map (fun k => f0.nextVertices k v0))) →
      (∀ j (hj : j + 1 < f0.vertices.length), prevIdx ≤ j →
        bvs[j]'(by rw [buildBvs_length hv0]; omega) ∈ f.vertices ∧
        f.nextVertex (bvs[j]'(by rw [buildBvs_length hv0]; omega)) =
          bvs[j + 1]'(by rw [buildBvs_length hv0]; omega)) →
      projDegExceedsGo bdDegs md prevIdx hasGap prevAdd ks = true →
      ∃ pos < f0.vertices.length,
        let u := natGet bvs pos
        (if except g0 u != 0 then min 6 md else md) <
          degree (subdivFace' g f (f0.nextVertices prevIdx v0) n
            (hideDupsRec (f0.nextVertices prevIdx v0) (ks.map (fun k => f0.nextVertices k v0)))) u := by
  intro bvs bdDegs g f prevIdx n prevAdd hasGap ks
  have hd0 : f0.vertices.Nodup := minGraphProps3 mgp0 hf0
  have hbvs_len : bvs.length = f0.vertices.length := buildBvs_length hv0
  induction ks generalizing g f prevIdx n prevAdd hasGap with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ h; simp [projDegExceedsGo] at h
  | cons k ks ih =>
    intro mgp hf hfin hprev_lt hbounds hpw hgap hmono hprev_deg hverts hpre hchain hproj
    have hk_ge : prevIdx ≤ k := (hbounds k List.mem_cons_self).1
    have hk_lt : k < f0.vertices.length := (hbounds k List.mem_cons_self).2
    have hks_bounds : ∀ x ∈ ks, k ≤ x ∧ x < f0.vertices.length := fun x hx =>
      ⟨(List.pairwise_cons.mp hpw).1 x hx, (hbounds x (List.mem_cons_of_mem _ hx)).2⟩
    have hks_pw : ks.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
    unfold projDegExceedsGo at hproj
    simp only [List.map_cons, hideDupsRec, subdivFace']
    by_cases hkeq : k = prevIdx
    · subst hkeq
      simp only [Nat.beq_refl, ↓reduceIte, beq_self_eq_true] at hproj ⊢
      simp only [List.map_cons, hideDupsRec, beq_self_eq_true, ↓reduceIte] at hpre
      exact ih mgp hf hfin hprev_lt hks_bounds hks_pw (by simp) hmono hprev_deg hverts
        (pre_subdivFace'_None hpre) hchain hproj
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
      have hcheck_iff : ∀ pos (hpos : pos < f0.vertices.length) add,
          checkDegAdd bdDegs md pos add = true →
          (if except g0 (natGet bvs pos) != 0 then min 6 md else md) < degree g0 (natGet bvs pos) + add := by
        intro pos hpos add hc
        unfold checkDegAdd at hc
        rw [degExcGet_buildBdDegs g0 bvs pos (hbvs_len.symm ▸ hpos)] at hc
        exact Nat.blt_eq.mp hc
      cases hisSplit : (hasGap || !Nat.beq (prevIdx + 1) k) with
      | false =>
        -- Adjacent step (no splitFace)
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
        cases hc1 : checkDegAdd bdDegs md prevIdx prevAdd with
        | true =>
          have hlt := hcheck_iff prevIdx hprev_lt prevAdd hc1
          have hfin_deg := degree_subdivFace'_mono mgp hpre' hf (natGet bvs prevIdx) (hverts prevIdx hprev_lt)
          exact ⟨prevIdx, hprev_lt, by omega⟩
        | false =>
          rw [hc1] at hproj; simp only [Bool.false_eq_true, ↓reduceIte] at hproj
          cases ks with
          | nil =>
            have hlt := hcheck_iff k hk_lt 0 hproj
            have hfin_deg := degree_subdivFace'_mono mgp hpre' hf (natGet bvs k) (hverts k hk_lt)
            have hmk := hmono k hk_lt
            exact ⟨k, hk_lt, by omega⟩
          | cons k2 ks2 =>
            exact ih mgp hf hfin hk_lt hks_bounds hks_pw (by simp) hmono
              (by simpa using hmono k hk_lt) hverts hpre'
              (fun j hj hkj => hchain j hj (by omega)) hproj
      | true =>
        -- Split step!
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
        rw [hisSplit] at hproj
        simp only [↓reduceIte] at hproj
        cases hc1 : checkDegAdd bdDegs md prevIdx (prevAdd + 1) with
        | true =>
          have hlt := hcheck_iff prevIdx hprev_lt (prevAdd + 1) hc1
          have hfin_deg : degree g' (natGet bvs prevIdx) ≤
              degree (subdivFace' g' f₂ (f0.nextVertices k v0) 0
                (hideDupsRec (f0.nextVertices k v0) (ks.map (fun k => f0.nextVertices k v0)))) (natGet bvs prevIdx) :=
            degree_subdivFace'_mono mgp' hpre' hf2 (natGet bvs prevIdx) (hverts' prevIdx hprev_lt)
          exact ⟨prevIdx, hprev_lt, by omega⟩
        | false =>
          rw [hc1] at hproj; simp only [Bool.false_eq_true, ↓reduceIte] at hproj
          cases ks with
          | nil =>
            have hlt := hcheck_iff k hk_lt 1 hproj
            have hfin_deg : degree g' (natGet bvs k) ≤
                degree (subdivFace' g' f₂ (f0.nextVertices k v0) 0
                  (hideDupsRec (f0.nextVertices k v0) ([].map (fun k => f0.nextVertices k v0)))) (natGet bvs k) :=
              degree_subdivFace'_mono mgp' hpre' hf2 (natGet bvs k) (hverts' k hk_lt)
            exact ⟨k, hk_lt, by omega⟩
          | cons k2 ks2 =>
            have hws_disj_f : ∀ x ∈ List.range' g.countVertices n, x ∉ f.vertices := fun x hx hxf =>
              hws_disj x (minGraphProps9 mgp hf hxf) hx
            have hb_prev : bvs[prevIdx]'(by omega) = f0.nextVertices prevIdx v0 := by
              rw [List.getElem_eq_getD (0 : Nat), ← natGet_eq_getD, natGet_buildBvs hd0 hv0 hprev_lt]
            have hb_k : bvs[k]'(by omega) = f0.nextVertices k v0 := by
              rw [List.getElem_eq_getD (0 : Nat), ← natGet_eq_getD, natGet_buildBvs hd0 hv0 hk_lt]
            have hchain' := nextVertex_splitFace_preserve (minGraphProps3 mgp hf) hu_f hw_f hne_uw
              hws_disj_f (buildBvs_nodup hd0 hv0) (by rw [hbvs_len]; exact hprev_lt) (by rw [hbvs_len]; exact hk_lt)
              hprev_lt_k hb_prev hb_k
              (fun j hj hpj => hchain j (by rw [hbvs_len] at hj; exact hj) hpj)
            exact ih mgp' hf2 rfl hk_lt hks_bounds hks_pw (by simp) hmono' hdeg_k hverts' hpre'
              (fun j hj hkj => hchain' j (by rw [hbvs_len]; exact hj) hkj) hproj

theorem projDegExceeds_sound_plane0 {p k : Nat} {g c g' : Graph} {f : Face} {v : Vertex} {is : List Nat}
    (pl : inv g) (hf : f ∈ g.faces) (hfin : f.isFinal = false) (hv : v ∈ f.vertices)
    (hk : 2 < k) (his : is ∈ enumerator k f.vertices.length)
    (hndup : containsDuplicateEdge g f v is ≠ true)
    (hc_eq : c = subdivFace g f (indexToVertexList f v is))
    (hc_gen : c ∈ generatePolygon k v f g)
    (hc_nt : c ∈ next_plane0 p g)
    (hr0_cg' : RTranCl (next_plane0 p) c g') (hg'fin : g'.final = true) (ht : tame g') :
    projDegExceeds (buildBdDegs g (buildBvs f v))
      (maxDegOfFsq (faceSquanderFast2 g.faces 0 + squanderFaceFast k)) is = false := by
  by_contra htrue
  have hproj : projDegExceeds (buildBdDegs g (buildBvs f v))
      (maxDegOfFsq (faceSquanderFast2 g.faces 0 + squanderFaceFast k)) is = true := by
    cases h : projDegExceeds (buildBdDegs g (buildBvs f v))
        (maxDegOfFsq (faceSquanderFast2 g.faces 0 + squanderFaceFast k)) is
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
    obtain ⟨pos, hpos, hlt_deg⟩ := projDegExceedsGo_sound g f v
      (maxDegOfFsq (faceSquanderFast2 g.faces 0 + squanderFaceFast k)) mgp hf hv
      mgp hf hfin (by omega) hks_bounds hks_pw (by simp)
      (fun _ _ => le_refl _) (by simp) hverts hpre_sf' hchain0 hproj
    have hc_sf : subdivFace' g f (f.nextVertices 0 v) 0
        (hideDupsRec (f.nextVertices 0 v) (ks.map (fun x => f.nextVertices x v))) = c := by
      rw [hc_eq]; rfl
    rw [hc_sf] at hlt_deg
    -- Compare against tame g' upper bounds!
    set u := natGet (buildBvs f v) pos
    have hu_g : u ∈ g.vertices := hverts pos hpos
    have plc : inv c := inv_inv_next_plane0 g c hc_nt pl
    have hr0_gg' : RTranCl (next_plane0 p) g g' := RTranCl.succs hc_nt hr0_cg'
    have hu_c : u ∈ c.vertices := rtrancl_vertices_subset pl (RTranCl.succs hc_nt RTranCl.refl) u hu_g
    have hu_g' : u ∈ g'.vertices := rtrancl_vertices_subset plc hr0_cg' u hu_c
    have hdeg_le : degree c u ≤ degree g' u := rtrancl_degree_mono plc hr0_cg' hu_c
    have hexc_le : except g u ≤ except g' u := rtrancl_except_mono pl hr0_gg' hu_g
    -- faceSquanderLowerBound g + squanderFace k ≤ faceSquanderLowerBound c ≤ faceSquanderLowerBound g'
    obtain ⟨f_new, hf_new_in, hf_new_not, hf_new_len⟩ :=
    genPoly_new_face hc_gen mgp (List.mem_filter.mpr ⟨hf, by simp [Face.final, hfin]⟩) hv (by omega)
    have hfsq_c : faceSquanderLowerBound g + squanderFace k ≤ faceSquanderLowerBound c := by
      have hd_g : (finals g).Nodup := (minGraphProps11' mgp).filter _
      have hd_c : (finals c).Nodup := (minGraphProps11' (inv_mgp plc)).filter _
      unfold faceSquanderLowerBound
      rw [sum_map_eq_finset_sum hd_g, sum_map_eq_finset_sum hd_c]
      have hsub : insert f_new (finals g).toFinset ⊆ (finals c).toFinset := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact List.mem_toFinset.mpr hf_new_in
        · exact List.mem_toFinset.mpr (next_plane0_finals_incr hc_nt (List.mem_toFinset.mp hx))
      have hle := Finset.sum_le_sum_of_subset (f := fun x : Face => squanderFace x.vertices.length) hsub
      rw [Finset.sum_insert (by rw [List.mem_toFinset]; exact hf_new_not), hf_new_len] at hle
      omega
    have hfsq_g' : faceSquanderLowerBound g + squanderFace k ≤ faceSquanderLowerBound g' :=
      le_trans hfsq_c (rtrancl_faceSquander_mono plc hr0_cg')
    have hfsq_eq : faceSquanderFast2 g.faces 0 + squanderFaceFast k =
        faceSquanderLowerBound g + squanderFace k := by
      rw [faceSquanderFast2_eq, faceSquanderFast_graph, squanderFaceFast_eq]
    rw [hfsq_eq] at hlt_deg
    have hdeg_md : degree g' u ≤ maxDegOfFsq (faceSquanderLowerBound g + squanderFace k) :=
      tame_final_deg_le_maxDeg (rtrancl_inv pl hr0_gg') hg'fin ht hu_g' hfsq_g'
    have hdeg_11b : degree g' u ≤ if except g' u = 0 then 7 else 6 := tame11b_at ht hu_g'
    dsimp only at hlt_deg
    cases he : (except g u != 0) with
    | false =>
      rw [he] at hlt_deg; simp only [Bool.false_eq_true, ↓reduceIte] at hlt_deg
      omega
    | true =>
      rw [he] at hlt_deg; simp only [↓reduceIte] at hlt_deg
      have he_pos : except g u ≠ 0 := bne_iff_ne.mp he
      have he'_pos : except g' u ≠ 0 := by omega
      rw [if_neg he'_pos] at hdeg_11b
      omega

/-! ### 7. Opt C Soundness (`b2FarkasCheckForPoly_sound`, `checkSplitPolyBound_sound`) -/

theorem PullbackRel_subdivFace_exact_other {v0 : Vertex} :
    ∀ {g : Graph} {f : Face} {u : Vertex} {n : Nat} {ovl : List (Option Vertex)},
      minGraphProps g → pre_subdivFace' g f v0 u n ovl → f ∈ g.faces →
      ∀ W1 : Face → Nat, ∃ W : Face → Nat,
        (g.faces.map W).sum = ((subdivFace' g f u n ovl).faces.map W1).sum ∧
        (∀ x ∈ g.faces, x ≠ f → x ∈ (subdivFace' g f u n ovl).faces ∧ W x = W1 x) ∧
        (∀ v ∈ g.vertices,
          (((subdivFace' g f u n ovl).facesAt v).map W1).sum ≤ ((g.facesAt v).map W).sum ∧
          ((((subdivFace' g f u n ovl).facesAt v).filter isTriOrNf).map W1).sum ≤
            (((g.facesAt v).filter isTriOrNf).map W).sum) := by
  intro g f u n ovl
  induction ovl generalizing g f u n with
  | nil =>
    intro mgp hpre hf W1
    rw [subdivFace'_nil]
    let W : Face → Nat := fun x => if x == f then W1 (setFinal f) else W1 x
    have hWf : W f = W1 (setFinal f) := by simp [W]
    have hWne : ∀ z, z ≠ f → W1 z = W z := fun z hne => by simp [W, hne]
    -- Reuse PullbackRel_makeFaceFinal's witness construction (same W!)
    have hsum : (g.faces.map W).sum = ((makeFaceFinal f g).faces.map W1).sum := by
      have h := sum_map_replace_singleton (y := setFinal f) (minGraphProps11' mgp) hf W W1 0
        (by rw [hWf, Nat.add_zero]) (fun z _ hne => hWne z hne)
      simpa [makeFaceFinal, makeFaceFinalFaceList] using h.symm
    obtain ⟨_, hpull⟩ := PullbackRel_makeFaceFinal hf hpre.1 mgp
    -- Actually, PullbackRel_makeFaceFinal uses the EXACT same W! Let's prove the vertex bound directly via W:
    refine ⟨W, hsum, ?_, ?_⟩
    · intro x hx hne
      exact ⟨in_set_repl hx hne, (hWne x hne).symm⟩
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
      constructor
      · rw [h1]
        by_cases hfv : f ∈ g.facesAt v
        · have hs := sum_map_replace_singleton (y := setFinal f) hd_v hfv W W1 0
            (by rw [hWf, Nat.add_zero]) (fun z _ hne => hWne z hne)
          omega
        · rw [replace2 hfv]
          have hmap : (g.facesAt v).map W1 = (g.facesAt v).map W :=
            List.map_congr_left (fun z hz => hWne z (fun e => hfv (e ▸ hz)))
          rw [hmap]
      · rw [h1]
        have haux : ∀ fs : List Face, fs.Nodup →
            (((replace f [setFinal f] fs).filter isTriOrNf).map W1).sum ≤
              ((fs.filter isTriOrNf).map W).sum := by
          intro fs hfs
          induction fs with
          | nil => simp [replace]
          | cons a as iha =>
            obtain ⟨hanin, hdas⟩ := List.nodup_cons.mp hfs
            by_cases hax : a = f
            · subst hax
              have hP : isTriOrNf a = true := by simp [isTriOrNf, show a.isFinal = false from hpre.1]
              simp only [replace, beq_self_eq_true, ↓reduceIte, List.singleton_append,
                         List.filter_cons, hP, List.map_cons, List.sum_cons]
              have hmap : (as.filter isTriOrNf).map W1 = (as.filter isTriOrNf).map W :=
                List.map_congr_left (fun z hz => hWne z (fun e => hanin (e ▸ (List.mem_filter.mp hz).1)))
              cases isTriOrNf (setFinal a) <;> simp [hmap, hWf]
            · simp only [replace, beq_eq_false_iff_ne.mpr hax, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
              have hiha := iha hdas
              cases isTriOrNf a
              · exact hiha
              · simp only [↓reduceIte, List.map_cons, List.sum_cons, hWne a hax]; omega
        exact haux (g.facesAt v) hd_v
  | cons ov ovl ih =>
    intro mgp hpre hf W1
    cases ov with
    | none =>
      rw [subdivFace'_cons_none]
      exact ih mgp (pre_subdivFace'_None hpre) hf W1
    | some w =>
      rw [subdivFace'_cons_some]
      by_cases h : (f.nextVertex u == w && n == 0) = true
      · rw [if_pos h]
        have hn0 : n = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
        subst hn0
        exact ih mgp (pre_subdivFace'_Some2 hpre) hf W1
      · rw [if_neg h]
        have hnext : f.nextVertex u = w → n ≠ 0 := by intro h1 h2; apply h; rw [h1, h2]; simp
        have hsubg : ∀ x ∈ f.vertices, x ∈ g.vertices := fun x hx => minGraphProps9 mgp hf hx
        have hpre_sf := pre_subdivFace'_preFaceDiv hpre hf hnext hsubg
        set ws := List.range' g.countVertices n
        set f₁ := (split_face f u w ws).1
        set f₂ := (split_face f u w ws).2
        set g' := (splitFace g u w f ws).2.2
        have mgp' := splitFace_holds_minGraphProps hpre_sf mgp
        have hf2 := splitFace_add_f21' (v := u) (a := w) (nvl := ws) hf
        have hpre' := pre_subdivFace'_Some1 hpre hf hnext hsubg rfl rfl
        obtain ⟨W', hsum', hother', hvs'⟩ := ih mgp' hpre' hf2 W1
        -- Pull back W' through splitFace!
        let W : Face → Nat := fun x => if x == f then W' f₁ + W' f₂ else W' x
        have hWf : W f = W' f₁ + W' f₂ := by simp [W]
        have hWne : ∀ z, z ≠ f → W' z = W z := fun z hne => by simp [W, hne]
        have hfaces : g'.faces = replace f [f₂] g.faces ++ [f₁] := rfl
        have hsum_sf : (g.faces.map W).sum = (g'.faces.map W').sum := by
          rw [hfaces, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          have hs := sum_map_replace_singleton (y := f₂) (minGraphProps11' mgp) hf W W' (W' f₁)
            (by rw [hWf]; omega) (fun z _ hne => hWne z hne)
          exact hs.symm
        -- Vertex inequality from PullbackRel_splitFace (same W!)
        obtain ⟨_, hpull_sf⟩ := PullbackRel_splitFace hpre_sf mgp
        -- Notice PullbackRel_splitFace proves for W' that there exists W_sf, wait: we want the vertex bound for OUR W!
        -- Prove vertex bound for our W directly (same 20 lines as PullbackRel_splitFace, or factor out)!
        have hvs_sf : ∀ v ∈ g.vertices,
            v ∈ g'.vertices ∧
            ((g'.facesAt v).map W').sum ≤ ((g.facesAt v).map W).sum ∧
            (((g'.facesAt v).filter isTriOrNf).map W').sum ≤ (((g.facesAt v).filter isTriOrNf).map W).sum := by
          intro v hv
          have hvg' : v ∈ g'.vertices := by
            show v ∈ List.range (g.countVertices + ws.length)
            exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hv) (Nat.le_add_right _ _))
          have hgen : ∀ (P : Face → Bool), P f = true →
              (((g'.facesAt v).filter P).map W').sum ≤ (((g.facesAt v).filter P).map W).sum := by
            intro P hPf
            have hd_g : ((g.facesAt v).filter P).Nodup := (mgp_dist_facesAt mgp hv).filter P
            have hd_g' : ((g'.facesAt v).filter P).Nodup := (mgp_dist_facesAt mgp' hvg').filter P
            rw [sum_map_eq_finset_sum hd_g', sum_map_eq_finset_sum hd_g]
            set A := ((g'.facesAt v).filter P).toFinset
            set B := ((g.facesAt v).filter P).toFinset
            have hmemA : ∀ x ∈ A, (x = f₁ ∨ x = f₂ ∨ (x ∈ B ∧ x ≠ f)) := by
              intro x hx
              have hx' := List.mem_filter.mp (List.mem_toFinset.mp hx)
              have hxfg' := minGraphProps5 mgp' hvg' hx'.1
              have hvx := minGraphProps6 mgp' hvg' hx'.1
              rw [hfaces, List.mem_append] at hxfg'
              rcases hxfg' with h1 | h1
              · rw [mem_replace_singleton_of_nodup (minGraphProps11' mgp) hf] at h1
                rcases h1 with rfl | ⟨hxg, hxne⟩
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr ⟨List.mem_toFinset.mpr
                    (List.mem_filter.mpr ⟨minGraphProps7 mgp hxg hvx, hx'.2⟩), hxne⟩)
              · rw [List.mem_singleton] at h1; exact Or.inl h1
            by_cases hvf : v ∈ f.vertices
            · have hfB : f ∈ B := List.mem_toFinset.mpr (List.mem_filter.mpr ⟨minGraphProps7 mgp hf hvf, hPf⟩)
              have hsub : A ⊆ B.erase f ∪ {f₁, f₂} := by
                intro x hx; rcases hmemA x hx with rfl | rfl | ⟨hxB, hxne⟩
                · exact Finset.mem_union_right _ (by simp)
                · exact Finset.mem_union_right _ (by simp)
                · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxne, hxB⟩)
              have hpair : ∑ x ∈ ({f₁, f₂} : Finset Face), W' x ≤ W' f₁ + W' f₂ := by
                by_cases h12 : f₁ = f₂
                · rw [h12]; simp
                · rw [Finset.sum_pair h12]
              have heqB : ∑ x ∈ B.erase f, W' x = ∑ x ∈ B.erase f, W x :=
                Finset.sum_congr rfl (fun x hx => hWne x (Finset.mem_erase.mp hx).1)
              have hun : ∑ x ∈ B.erase f ∪ {f₁, f₂}, W' x ≤
                  (∑ x ∈ B.erase f, W' x) + ∑ x ∈ ({f₁, f₂} : Finset Face), W' x := by
                have := Finset.sum_union_inter (s₁ := B.erase f) (s₂ := ({f₁, f₂} : Finset Face)) (f := W'); omega
              calc ∑ x ∈ A, W' x ≤ ∑ x ∈ B.erase f ∪ {f₁, f₂}, W' x := Finset.sum_le_sum_of_subset hsub
                _ ≤ (∑ x ∈ B.erase f, W' x) + ∑ x ∈ ({f₁, f₂} : Finset Face), W' x := hun
                _ ≤ (∑ x ∈ B.erase f, W x) + (W' f₁ + W' f₂) := by rw [heqB]; omega
                _ = (∑ x ∈ B.erase f, W x) + W f := by rw [hWf]
                _ = ∑ x ∈ B, W x := Finset.sum_erase_add B W hfB
            · obtain ⟨_, _, _, _, hgnin, _, hu_f, hw_f, -, -⟩ := hpre_sf
              have hnotvs : v ∉ ws := hgnin v hv
              have hnot1 : v ∉ f₁.vertices := by
                intro hm
                have : f₁.vertices = ws.reverse ++ ([u] ++ between f.vertices u w ++ [w]) := rfl
                rw [this] at hm; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hm
                rcases hm with h1 | ((rfl | h1) | rfl)
                · exact hnotvs h1
                · exact hvf hu_f
                · exact hvf (inbetween_inset h1)
                · exact hvf hw_f
              have hnot2 : v ∉ f₂.vertices := by
                intro hm
                have : f₂.vertices = ([w] ++ between f.vertices w u ++ [u]) ++ ws := rfl
                rw [this] at hm; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with ((rfl | h1) | rfl) | h1
                · exact hvf hw_f
                · exact hvf (inbetween_inset h1)
                · exact hvf hu_f
                · exact hnotvs h1
              have hsub : A ⊆ B := by
                intro x hx
                have hvx := minGraphProps6 mgp' hvg' (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
                rcases hmemA x hx with rfl | rfl | ⟨hxB, _⟩
                · exact absurd hvx hnot1
                · exact absurd hvx hnot2
                · exact hxB
              have hcong : ∑ x ∈ A, W' x = ∑ x ∈ A, W x :=
                Finset.sum_congr rfl (fun x hx => hWne x (fun e => hvf (e ▸ minGraphProps6 mgp' hvg' (List.mem_filter.mp (List.mem_toFinset.mp hx)).1)))
              rw [hcong]; exact Finset.sum_le_sum_of_subset hsub
          refine ⟨hvg', by simpa using hgen (fun _ => true) rfl, hgen isTriOrNf (by simp [isTriOrNf, show f.isFinal = false from hpre.1])⟩
        refine ⟨W, hsum_sf.trans hsum', ?_, ?_⟩
        · intro x hx hne
          have hx_g' : x ∈ g'.faces := by
            rw [hfaces]; exact List.mem_append_left _ (in_set_repl hx hne)
          have hne_f2 : x ≠ f₂ := fun heq => by subst heq; exact splitFace_new_f21 hpre_sf mgp rfl hx
          obtain ⟨hx_end, hW'x⟩ := hother' x hx_g' hne_f2
          exact ⟨hx_end, (hWne x hne).symm.trans hW'x⟩
        · intro v hv
          obtain ⟨hvg', h1, h2⟩ := hvs_sf v hv
          obtain ⟨h1', h2'⟩ := hvs' v hvg'
          exact ⟨le_trans h1' h1, le_trans h2' h2⟩

theorem squanderFace_mono {a b : Nat} (ha : 3 ≤ a) (hab : a ≤ b) :
    squanderFace a ≤ squanderFace b := by
  unfold squanderFace squanderTarget
  rcases Nat.lt_or_ge a 7 with ha7 | ha7
  · rcases Nat.lt_or_ge b 7 with hb7 | hb7
    · rcases (by omega : a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6) with rfl | rfl | rfl | rfl <;>
      first | omega | decide
    · have hb3 : b ≠ 3 := by omega
      have hb4 : b ≠ 4 := by omega
      have hb5 : b ≠ 5 := by omega
      have hb6 : b ≠ 6 := by omega
      simp only [hb3, hb4, hb5, hb6, ↓reduceIte]
      rcases (by omega : a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6) with rfl | rfl | rfl | rfl <;> decide
  · have ha3 : a ≠ 3 := by omega
    have ha4 : a ≠ 4 := by omega
    have ha5 : a ≠ 5 := by omega
    have ha6 : a ≠ 6 := by omega
    have hb3 : b ≠ 3 := by omega
    have hb4 : b ≠ 4 := by omega
    have hb5 : b ≠ 5 := by omega
    have hb6 : b ≠ 6 := by omega
    simp [ha3, ha4, ha5, ha6, hb3, hb4, hb5, hb6]

theorem checkFacesDualPoly_sound (D : Nat) (active : List (Nat × Nat × Bool))
    (targetVs : List Nat) (extraW : Nat)
    (fs : List Face) (lhs0 lhsOut : Nat)
    (hres : checkFacesDualPoly D active targetVs extraW fs lhs0 = some lhsOut) :
    (∀ f ∈ fs, faceDualSum f.vertices (isTriOrNf f) active 0 ≤ D) ∧
    lhsOut = lhs0 + (fs.map (fun f =>
      (D - faceDualSum f.vertices (isTriOrNf f) active 0) *
      (if f.isFinal then squanderFace f.vertices.length
       else if listNatEqFast f.vertices targetVs then extraW else 0))).sum := by
  induction fs generalizing lhs0 with
  | nil =>
    simp only [checkFacesDualPoly, Option.some.injEq] at hres
    exact ⟨by simp, by simp [hres]⟩
  | cons f rest ih =>
    unfold checkFacesDualPoly at hres
    dsimp only at hres
    have h3 : Nat.beq f.vertices.length 3 = (f.vertices.length == 3) := natBeq_eq_beq _ _
    have htri : (!f.isFinal || f.vertices.length == 3) = isTriOrNf f := rfl
    rw [h3, htri, faceDualSumFast_eq] at hres
    cases hgt : Nat.blt D (faceDualSum f.vertices (isTriOrNf f) active 0) with
    | true => rw [hgt] at hres; simp at hres
    | false =>
      rw [hgt] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
      have hle : faceDualSum f.vertices (isTriOrNf f) active 0 ≤ D := by
        by_contra hnot
        have ht := Nat.blt_eq.mpr (show D < faceDualSum f.vertices (isTriOrNf f) active 0 by omega)
        rw [hgt] at ht; cases ht
      obtain ⟨hrest_le, hrest_eq⟩ := ih _ hres
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hle
        · exact hrest_le x hx
      · simp only [List.map_cons, List.sum_cons]
        rw [squanderFaceFast_eq] at hrest_eq
        cases hff : f.isFinal with
        | true =>
          simp only [hff, ↓reduceIte] at hrest_eq ⊢
          rw [hrest_eq]; omega
        | false =>
          simp only [hff, Bool.false_eq_true, ↓reduceIte] at hrest_eq ⊢
          cases hmatch : listNatEqFast f.vertices targetVs with
          | true =>
            simp only [hmatch, ↓reduceIte] at hrest_eq ⊢
            rw [hrest_eq]; omega
          | false =>
            simp only [hmatch, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add] at hrest_eq ⊢
            exact hrest_eq

theorem b2FarkasCheckForPoly_sound_plane0 {p k k0 : Nat} {g c g' : Graph} {f : Face} {v : Vertex}
    {D : Nat} {duals : List (Nat × Nat)}
    (pl : inv g) (hm : maxFinalLen p g)
    (hf : f ∈ g.faces) (hfin : f.isFinal = false) (hv : v ∈ f.vertices)
    (hk0 : 3 ≤ k0) (hkk0 : k0 ≤ k)
    (hc_gen : c ∈ generatePolygon k v f g)
    (hc_np0 : c ∈ next_plane0 p g)
    (hr_cg' : RTranCl (next_plane0 p) c g') (hg'fin : g'.final = true) (ht : tame g') :
    b2FarkasCheckForPoly p g f (squanderFaceFast k0) D duals = false := by
  by_contra htrue
  have hchk : b2FarkasCheckForPoly p g f (squanderFaceFast k0) D duals = true := by
    cases h : b2FarkasCheckForPoly p g f (squanderFaceFast k0) D duals
    · exact absurd h htrue
    · rfl
  have mgp := inv_mgp pl
  have plc : inv c := inv_inv_next_plane0 g c hc_np0 pl
  have hr_gg' : RTranCl (next_plane0 p) g g' := RTranCl.succs hc_np0 hr_cg'
  obtain ⟨w, adm, hwsum⟩ := ht.2.2.2.2.2
  -- Step 1: get new final face f_new ∈ finals c \ finals g with length k!
  obtain ⟨f_new, hf_new_in, hf_new_not, hf_new_len⟩ :=
    genPoly_new_face hc_gen mgp (List.mem_filter.mpr ⟨hf, by simp [Face.final, hfin]⟩) hv (by omega)
  have hf_new_faces : f_new ∈ c.faces := (List.mem_filter.mp hf_new_in).1
  have hf_new_fin : f_new.final = true := (List.mem_filter.mp hf_new_in).2
  have hf_new_not_g : f_new ∉ g.faces := fun hmem =>
    hf_new_not (List.mem_filter.mpr ⟨hmem, hf_new_fin⟩)
  -- Step 2: pull back w from g' to c giving W1
  obtain ⟨W1, hW1_sum, hW1_fin, hW1_at⟩ := weight_pullback_rtrancl plc hr_cg' w
  -- Step 3: pull back W1 from c to g along subdivFace giving W with W x = W1 x for x ≠ f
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
  -- Step 4: prove W1 f_new ≤ W f!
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
  -- Step 5: squanderFace k0 ≤ squanderFace k = squanderFace f_new.vertices.length ≤ w f_new = W1 f_new ≤ W f!
  obtain ⟨hf_new_g', hW1_fnew⟩ := hW1_fin f_new hf_new_faces hf_new_fin
  have hWf_lb : squanderFace k0 ≤ W f := by
    have h1 : squanderFace k0 ≤ squanderFace k := squanderFace_mono hk0 hkk0
    have h2 : squanderFace f_new.vertices.length ≤ w f_new := adm.1 f_new hf_new_g'
    rw [hf_new_len] at h2
    omega
  -- Step 6: run Farkas algebra exactly as in b2FarkasCheck_sound!
  have hW_sum : (g.faces.map W).sum = (g'.faces.map w).sum := hW_sum_c.trans hW1_sum
  unfold b2FarkasCheckForPoly at hchk
  cases hD0 : Nat.beq D 0 with
  | true => rw [hD0] at hchk; simp at hchk
  | false =>
    have hDpos : 0 < D := by
      have hne : D ≠ 0 := (natBeq_false_iff _ _).mp hD0
      omega
    rw [hD0] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    rw [faceSquanderFast2_eq, faceSquanderFast_graph, buildActiveDualsFast_eq] at hchk
    set fsq := faceSquanderLowerBound g
    set maxDeg := maxDegOfFsq fsq
    set noNewExc := Nat.ble p 1 || Nat.ble 10591 fsq
    cases hbuild : buildActiveDuals maxDeg noNewExc g duals [] 0 with
    | none => rw [hbuild] at hchk; simp at hchk
    | some pair =>
      obtain ⟨active, lhs0⟩ := pair
      rw [hbuild] at hchk; dsimp only at hchk
      cases hfaces : checkFacesDualPoly D active f.vertices (squanderFaceFast k0) g.faces lhs0 with
      | none => rw [hfaces] at hchk; simp at hchk
      | some lhs =>
        rw [hfaces] at hchk; dsimp only at hchk
        have hbound : squanderTarget * D ≤ lhs := Nat.ble_eq.mp hchk
        have hrow : ∀ x ∈ g.vertices,
            let (deg, finV, t, q, e) := faceStats (g.facesAt x)
            let (mode, rhs) := b2RowInfo maxDeg noNewExc deg finV t q e
            (mode = 1 → rhs ≤ ((g.facesAt x).map W).sum) ∧
            (mode = 2 → rhs ≤ (((g.facesAt x).filter isTriOrNf).map W).sum) := by
          intro x hx
          rw [faceStats_graph]
          have hri := b2RowInfo_sound pl hm hr_gg' hg'fin ht adm hwsum hx
          have hx_c : x ∈ c.vertices := rtrancl_vertices_subset pl (RTranCl.succs hc_np0 RTranCl.refl) x hx
          have hat1 := hW1_at x hx_c
          have hat2 := hW_at_c x hx
          exact ⟨fun h1 => le_trans (hri.1 h1) (le_trans hat1.1 hat2.1),
                 fun h2 => le_trans (hri.2 h2) (le_trans hat1.2 hat2.2)⟩
        obtain ⟨hact_v, hlhs0_le⟩ := buildActiveDuals_sound hrow duals [] 0 active lhs0
          (by simp) (by simp) hbuild
        have hswap := double_sum_active_eq mgp W active hact_v
        have hvert : lhs0 ≤ (g.faces.map (fun x => faceDualSum x.vertices (isTriOrNf x) active 0 * W x)).sum :=
          hswap ▸ hlhs0_le
        obtain ⟨hc_le, hlhs_eq⟩ := checkFacesDualPoly_sound D active f.vertices (squanderFaceFast k0) g.faces lhs0 lhs hfaces
        have hd_le : ∀ x ∈ g.faces,
            (if x.isFinal then squanderFace x.vertices.length
             else if listNatEqFast x.vertices f.vertices then squanderFaceFast k0 else 0) ≤ W x := by
          intro x hx
          cases hxf : x.isFinal with
          | true =>
            simp only [↓reduceIte]
            have hne_xf : x ≠ f := fun e => by subst e; rw [hxf] at hfin; cases hfin
            obtain ⟨hx_c, hWx⟩ := hW_other x hx hne_xf
            obtain ⟨hx_g', hW1x⟩ := hW1_fin x hx_c hxf
            rw [hWx, hW1x]
            exact adm.1 x hx_g'
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hveq : listNatEqFast x.vertices f.vertices with
            | false => simp
            | true =>
              simp only [↓reduceIte, squanderFaceFast_eq]
              have hxeqf : x = f := by
                have hv_eq := (listNatEqFast_iff x.vertices f.vertices).mp hveq
                cases x; cases f; simp_all
              rw [hxeqf]
              exact hWf_lb
        have htarget : squanderTarget ≤ (g.faces.map W).sum :=
          farkas_algebra_sound hDpos hc_le hd_le hvert (hlhs_eq ▸ hbound)
        omega

/-! ### 8. Top-Level Soundness (`expandSplitFast_sound`, `runCertFast_sound`) -/

theorem mem_generatePolygonFastGo {g c : Graph} {f : Face} {m : Nat}
    {bvs : List Vertex} {nbrs : List (List Vertex)} {bdDegs : List (Nat × Bool)}
    {maxAdd md : Nat} {xs : List (List Nat × Nat)} {is : List Nat} {add : Nat}
    (hmem : (is, add) ∈ xs)
    (hadd : add ≤ maxAdd)
    (hdup : containsDupEdgeFast m bvs nbrs is = false)
    (hproj : projDegExceeds bdDegs md is = false)
    (heq : c = subdivFaceFast g f bvs is)
    (hfin : isFinalFaces c.faces = true → isTameFastV2b c = true) :
    c ∈ generatePolygonFastGo g f m bvs nbrs bdDegs maxAdd md xs := by
  induction xs with
  | nil => exact absurd hmem List.not_mem_nil
  | cons x rest ih =>
    obtain ⟨is0, add0⟩ := x
    unfold generatePolygonFastGo
    rcases List.mem_cons.mp hmem with h1 | hrest
    · injection h1 with h1a h1b
      subst h1a; subst h1b
      have hblt : Nat.blt maxAdd add = false := by
        cases h : Nat.blt maxAdd add
        · rfl
        · have := Nat.blt_eq.mp h; omega
      rw [hblt, hdup, hproj]
      dsimp only
      rw [← heq]
      cases hcf : isFinalFaces c.faces with
      | false => simp
      | true => simp [hfin hcf]
    · have hih := ih hrest
      dsimp only
      split
      · exact hih
      · split
        · exact hih
        · split
          · exact hih
          · split
            · split
              · exact List.mem_cons_of_mem _ hih
              · exact hih
            · exact List.mem_cons_of_mem _ hih

theorem mem_expandPolyRange {g c : Graph} {f : Face} {m fsq maxAdd : Nat}
    {bvs : List Vertex} {nbrs : List (List Vertex)} {bdDegs : List (Nat × Bool)}
    {ks : List Nat} {i : Nat}
    (hi : i ∈ ks)
    (hfsq : fsq + squanderFaceFast i < 15410)
    (hgen : c ∈ generatePolygonFastGo g f m bvs nbrs bdDegs maxAdd (maxDegOfFsq (fsq + squanderFaceFast i)) (enumFast56 i m)) :
    c ∈ expandPolyRange g f m fsq maxAdd bvs nbrs bdDegs ks := by
  induction ks with
  | nil => exact absurd hi List.not_mem_nil
  | cons k rest ih =>
    unfold expandPolyRange
    rcases List.mem_cons.mp hi with rfl | hrest
    · have hble : Nat.ble 15410 (fsq + squanderFaceFast i) = false := by
        cases h : Nat.ble 15410 (fsq + squanderFaceFast i)
        · rfl
        · have := Nat.ble_eq.mp h; omega
      dsimp only
      rw [hble]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append]
      exact Or.inl hgen
    · dsimp only
      split
      · exact ih hrest
      · exact List.mem_append_right _ (ih hrest)

theorem expandSplitFast_sound {p : Nat} {g c g' : Graph} {maxPoly : Nat}
    {polyDual? : Option (Nat × List (Nat × Nat))} {ch : List Graph}
    (pl : inv g) (hm : maxFinalLen p g)
    (hexp : expandSplitFast p g maxPoly polyDual? = some ch)
    (hc : c ∈ next_tame p g)
    (hr : RTranCl (next_tame p) c g') (hg'fin : g'.final = true) (ht : tame g') :
    c ∈ ch := by
  have pl' : inv c := inv_inv_next_tame g c hc pl
  have hc_np0 : c ∈ next_plane0 p g := next_tame_subset_next_plane0 pl hc
  rw [next_tame, List.mem_filter] at hc
  obtain ⟨hc0, hcfin⟩ := hc
  unfold next_tame0 at hc0
  dsimp only at hc0
  unfold expandSplitFast at hexp
  rw [findMinimalNonFinal_eq] at hexp
  cases hnf : (nonFinals g).isEmpty with
  | true => rw [hnf] at hc0; simp at hc0
  | false =>
    rw [hnf] at hc0 hexp
    simp only [Bool.false_eq_true, ↓reduceIte] at hc0 hexp
    set f := minimalFace (nonFinals g)
    set v := minimalVertex g f
    have hnf_ne : nonFinals g ≠ [] := fun e => by rw [e] at hnf; simp at hnf
    have hf_nf : f ∈ nonFinals g := minimal_in_set _ hnf_ne
    have hf : f ∈ g.faces := (List.mem_filter.mp hf_nf).1
    have hfin : f.isFinal = false := by
      have h := (List.mem_filter.mp hf_nf).2
      cases hff : f.isFinal
      · rfl
      · simp [Face.final, hff] at h
    have hf_ne : f.vertices ≠ [] := mgp_vertices_nonempty (inv_mgp pl) hf
    have hv : v ∈ f.vertices := minimal_in_set _ hf_ne
    rw [List.mem_flatMap] at hc0
    obtain ⟨i, hi_poly, hcg⟩ := hc0
    obtain ⟨hi_range, hi_sq⟩ := mem_polysizes.mp hi_poly
    have hi_bounds : 3 ≤ i ∧ i ≤ maxGon p := by
      rw [List.mem_range'] at hi_range; unfold maxGon at *; omega
    rw [genPolyTame_spec, List.mem_filter] at hcg
    obtain ⟨hc_gen, hnt⟩ := hcg
    have hc_gen_mem := hc_gen
    simp only [generatePolygon, List.mem_map, List.mem_filter] at hc_gen_mem
    obtain ⟨_, ⟨is, ⟨his, hndup⟩, rfl⟩, hsub⟩ := hc_gen_mem
    -- Check split poly bound
    cases hpb : checkSplitPolyBound p g f (faceSquanderFast2 g.faces 0) maxPoly polyDual? with
    | false => rw [hpb] at hexp; simp at hexp
    | true =>
      rw [hpb] at hexp; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hexp
      -- Prove i ≤ maxPoly using Opt C!
      have hi_le_maxPoly : i ≤ maxPoly := by
        by_contra hgt
        have hlt_mp : maxPoly < i := by omega
        have hlt_mg : maxPoly < maxGon p := by omega
        unfold checkSplitPolyBound at hpb
        have hble_mg : Nat.ble (maxGon p) maxPoly = false := by
          cases h : Nat.ble (maxGon p) maxPoly; rfl; have := Nat.ble_eq.mp h; omega
        rw [hble_mg] at hpb; simp only [Bool.false_eq_true, ↓reduceIte] at hpb
        cases hlt2 : Nat.blt maxPoly 2 with
        | true => rw [hlt2] at hpb; simp at hpb
        | false =>
          rw [hlt2] at hpb; simp only [Bool.false_eq_true, ↓reduceIte] at hpb
          have hmp2 : 2 ≤ maxPoly := by
            by_contra hc; have := Nat.blt_eq.mpr (show maxPoly < 2 by omega)
            rw [hlt2] at this; cases this
          cases h0b : Nat.ble 15410 (faceSquanderFast2 g.faces 0 + squanderFaceFast (maxPoly + 1)) with
          | true =>
            have hge := Nat.ble_eq.mp h0b
            rw [faceSquanderFast2_eq, faceSquanderFast_graph, squanderFaceFast_eq] at hge
            have hmono : squanderFace (maxPoly + 1) ≤ squanderFace i :=
              squanderFace_mono (by omega) (by omega)
            have hle_slb : faceSquanderLowerBound g ≤ squanderLowerBound g := Nat.le_add_right _ _
            unfold squanderTarget at hi_sq; omega
          | false =>
            rw [h0b] at hpb; simp only [Bool.false_eq_true, ↓reduceIte] at hpb
            cases hpd : polyDual? with
            | none => rw [hpd] at hpb; simp at hpb
            | some pr =>
              obtain ⟨D, duals⟩ := pr
              rw [hpd] at hpb; dsimp only at hpb
              have hfalse := b2FarkasCheckForPoly_sound_plane0 (k0 := maxPoly + 1) (D := D) (duals := duals) pl hm hf hfin hv
                (by omega) (by omega) hc_gen hc_np0 (rtrancl_next_tame_to_plane0 pl' hr) hg'fin ht
              rw [hfalse] at hpb; cases hpb
      -- Now i ≤ maxPoly and 3 ≤ i ≤ maxGon p!
      have hnt_false : notame c = false := by
        cases h : notame c; rfl; rw [h] at hnt; simp at hnt
      have hcv_le15 : c.countVertices ≤ 15 := by
        unfold notame tame10ub at hnt_false
        cases h15 : decide (c.countVertices ≤ 15)
        · rw [h15] at hnt_false; simp at hnt_false
        · exact of_decide_eq_true h15
      have hcv_ge : g.countVertices + countAdjDups is ≤ c.countVertices := by
        rw [← hsub]; exact countVertices_subdivFace_ge (inv_mgp pl) hf hv (by omega) his
      have hg_le15 : g.countVertices ≤ 15 := by omega
      have hadd_le : countAdjDups is ≤ 15 - g.countVertices := by omega
      have hb15 : Nat.blt 15 g.countVertices = false := by
        cases h : Nat.blt 15 g.countVertices; rfl; have := Nat.blt_eq.mp h; omega
      rw [hb15] at hexp; simp only [Bool.false_eq_true, ↓reduceIte] at hexp
      have hhi_ge3 : 3 ≤ min maxPoly (maxGon p) := by omega
      have hb3 : Nat.blt (min maxPoly (maxGon p)) 3 = false := by
        cases h : Nat.blt (min maxPoly (maxGon p)) 3; rfl; have := Nat.blt_eq.mp h; omega
      rw [hb3] at hexp; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hexp
      rw [← hexp, minimalVertexFast_eq g f hf_ne]
      apply mem_expandPolyRange (i := i)
      · exact List.mem_range'.mpr ⟨i - 3, by omega, by omega⟩
      · rw [faceSquanderFast2_eq, faceSquanderFast_graph, squanderFaceFast_eq]
        have hle_slb : faceSquanderLowerBound g ≤ squanderLowerBound g := Nat.le_add_right _ _
        unfold squanderTarget at hi_sq; omega
      · have his_fast : (is, countAdjDups is) ∈ enumFast56 i f.vertices.length := by
          rw [enumFast56_eq]; exact List.mem_map.mpr ⟨is, his, rfl⟩
        have hdup_false : containsDupEdgeFast f.vertices.length (buildBvs f v) (buildNbrs g (buildBvs f v)) is = false := by
          cases h : containsDupEdgeFast f.vertices.length (buildBvs f v) (buildNbrs g (buildBvs f v)) is
          · rfl
          · exfalso
            have hd := minGraphProps3 (inv_mgp pl) hf
            have hf2 := minGraphProps2 (inv_mgp pl) hf
            have hlen_is : is.length = i := enumerator_length2 his (by omega)
            have hincr : incrIndexList is is.length f.vertices.length := by
              have h0 := enumerator_correctness (by omega) (by omega) his; rwa [← hlen_is] at h0
            have hbounds := (incrIndexList_props hincr).2.2.1
            have hdt := containsDupEdgeFast_imp hd hv hbounds h
            rw [hdt] at hndup; simp at hndup
        have hndup' : containsDuplicateEdge g f v is ≠ true := by
          intro h; rw [h] at hndup; simp at hndup
        have hproj_false : projDegExceeds (buildBdDegs g (buildBvs f v))
            (maxDegOfFsq (faceSquanderFast2 g.faces 0 + squanderFaceFast i)) is = false :=
          projDegExceeds_sound_plane0 pl hf hfin hv (by omega) his hndup' hsub.symm hc_gen hc_np0
            (rtrancl_next_tame_to_plane0 pl' hr) hg'fin ht
        have hsf_fast : c = subdivFaceFast g f (buildBvs f v) is := by
          rw [subdivFaceFast_eq (inv_mgp pl) hf hfin hv (by omega) his hndup', hsub]
        apply mem_generatePolygonFastGo his_fast hadd_le hdup_false hproj_false hsf_fast
        intro hcf
        rw [isFinalFaces_eq_final] at hcf
        simp only [hcf, Bool.not_true, Bool.false_or] at hcfin
        exact isTameFastV2b_of_is_tame (minGraphProps4 (inv_mgp pl')) hcfin

theorem runCertFastChunk_append (p : Nat) (arch : List (List (List Nat)))
    (c1 c2 : List CertStepFast) (gs : List Graph) :
    runCertFastChunk p arch (c1 ++ c2) gs =
      (runCertFastChunk p arch c1 gs).bind (runCertFastChunk p arch c2) := by
  induction c1 generalizing gs with
  | nil => simp [runCertFastChunk]
  | cons c cs ih =>
    cases gs with
    | nil => cases c <;> simp [runCertFastChunk]
    | cons g gs =>
      cases c with
      | prunedB1 =>
        simp only [List.cons_append, runCertFastChunk]
        split
        · exact ih gs
        · simp
      | prunedB2Greedy =>
        simp only [List.cons_append, runCertFastChunk]
        split
        · exact ih gs
        · simp
      | prunedB2 D duals =>
        simp only [List.cons_append, runCertFastChunk]
        split
        · exact ih gs
        · simp
      | final idx perm fm mir =>
        simp only [List.cons_append, runCertFastChunk]
        split
        · simp
        · cases listGetOpt arch idx with
          | none => simp
          | some a =>
            simp only []
            split
            · exact ih gs
            · simp
      | split maxPoly polyDual? =>
        simp only [List.cons_append, runCertFastChunk]
        cases expandSplitFast p g maxPoly polyDual? with
        | none => simp
        | some ch => exact ih (ch ++ gs)

theorem runCertFast_of_runCertFastChunk (p : Nat) (arch : List (List (List Nat)))
    (cs : List CertStepFast) (gs : List Graph)
    (h : runCertFastChunk p arch cs gs = some []) :
    runCertFast p arch cs gs = true := by
  induction cs generalizing gs with
  | nil => cases gs with | nil => rfl | cons _ _ => simp [runCertFastChunk] at h
  | cons c cs ih =>
    cases gs with
    | nil => cases c <;> simp [runCertFastChunk] at h
    | cons g gs =>
      cases c with
      | prunedB1 =>
        simp only [runCertFastChunk] at h; simp only [runCertFast]
        cases hb : pruneB1Fast g <;> simp [hb] at h ⊢; exact ih gs h
      | prunedB2Greedy =>
        simp only [runCertFastChunk] at h; simp only [runCertFast]
        cases hb : b2FarkasCheckFast p g 1 (greedyB2Duals p g) <;> simp [hb] at h ⊢; exact ih gs h
      | prunedB2 D duals =>
        simp only [runCertFastChunk] at h; simp only [runCertFast]
        cases hb : b2FarkasCheckFast p g D duals <;> simp [hb] at h ⊢; exact ih gs h
      | final idx perm fm mir =>
        simp only [runCertFastChunk] at h; simp only [runCertFast]
        cases hf : isFinalFaces g.faces <;> simp [hf] at h ⊢
        cases hget : listGetOpt arch idx with
        | none => rw [hget] at h; simp at h
        | some a =>
          rw [hget] at h; simp only [] at h ⊢
          cases hi : checkIsoWitnessFast (g.faces.map Face.vertices) a perm fm mir <;> simp [hi] at h ⊢
          exact ih gs h
      | split maxPoly polyDual? =>
        simp only [runCertFastChunk] at h; simp only [runCertFast]
        cases hexp : expandSplitFast p g maxPoly polyDual? with
        | none => rw [hexp] at h; simp at h
        | some ch => rw [hexp] at h; exact ih (ch ++ gs) h

theorem runCertFast_sound {p : Nat} {arch : List (fgraph Nat)}
    (harch : ∀ a ∈ arch, a ∈ Archive)
    (cs : List CertStepFast) :
    ∀ gs, runCertFast p arch cs gs = true →
      ∀ g ∈ gs, inv g → maxFinalLen p g →
        ∀ g', RTranCl (next_tame p) g g' → g'.final = true → tame g' →
          inIso g'.fgraph Archive := by
  induction cs with
  | nil =>
    intro gs hchk g hg
    cases gs with | nil => cases hg | cons _ _ => simp [runCertFast] at hchk
  | cons c cs ih =>
    intro gs hchk g hg pl hm g' hr hfin ht
    cases gs with
    | nil => cases c <;> simp [runCertFast] at hchk
    | cons x xs =>
      cases c with
      | prunedB1 =>
        simp only [runCertFast] at hchk
        cases hb : pruneB1Fast x with
        | false => simp [hb] at hchk
        | true =>
          simp only [hb, ↓reduceIte] at hchk
          rcases List.mem_cons.mp hg with rfl | hg
          · rw [pruneB1Fast_eq] at hb
            exact absurd ht (pruneB1_sound pl hb g' hr hfin)
          · exact ih xs hchk g hg pl hm g' hr hfin ht
      | prunedB2Greedy =>
        simp only [runCertFast] at hchk
        cases hb : b2FarkasCheckFast p x 1 (greedyB2Duals p x) with
        | false => simp [hb] at hchk
        | true =>
          simp only [hb, ↓reduceIte] at hchk
          rcases List.mem_cons.mp hg with rfl | hg
          · rw [b2FarkasCheckFast_eq] at hb
            exact absurd ht (b2FarkasCheck_sound pl hm hb g' hr hfin)
          · exact ih xs hchk g hg pl hm g' hr hfin ht
      | prunedB2 D duals =>
        simp only [runCertFast] at hchk
        cases hb : b2FarkasCheckFast p x D duals with
        | false => simp [hb] at hchk
        | true =>
          simp only [hb, ↓reduceIte] at hchk
          rcases List.mem_cons.mp hg with rfl | hg
          · rw [b2FarkasCheckFast_eq] at hb
            exact absurd ht (b2FarkasCheck_sound pl hm hb g' hr hfin)
          · exact ih xs hchk g hg pl hm g' hr hfin ht
      | final idx perm fm mir =>
        simp only [runCertFast] at hchk
        cases hxf : isFinalFaces x.faces with
        | false => simp [hxf] at hchk
        | true =>
          simp only [hxf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          cases hget : listGetOpt arch idx with
          | none => rw [hget] at hchk; simp at hchk
          | some a =>
            rw [hget] at hchk; simp only [] at hchk
            cases hiso : checkIsoWitnessFast (x.faces.map Face.vertices) a perm fm mir with
            | false => rw [hiso] at hchk; simp at hchk
            | true =>
              rw [hiso] at hchk; simp only [↓reduceIte] at hchk
              rcases List.mem_cons.mp hg with rfl | hg
              · have hxfin : g.final = true := by rwa [← isFinalFaces_eq_final]
                have hxeq : g' = g := by
                  cases hr with
                  | refl => rfl
                  | succs hstep _ =>
                    exfalso
                    rw [next_tame, List.mem_filter] at hstep
                    have hnt0 := hstep.1
                    unfold next_tame0 at hnt0
                    dsimp only at hnt0
                    have hemp : (nonFinals g).isEmpty = true := hxfin
                    rw [hemp] at hnt0; simp at hnt0
                subst hxeq
                have hiso' : g'.fgraph ≃ a := checkIsoWitnessFast_sound hiso
                exact ⟨a, harch a (List.mem_of_getElem? (listGetOpt_eq_getElem? arch idx ▸ hget)), hiso'⟩
              · exact ih xs hchk g hg pl hm g' hr hfin ht
      | split maxPoly polyDual? =>
        simp only [runCertFast] at hchk
        cases hexp : expandSplitFast p x maxPoly polyDual? with
        | none => rw [hexp] at hchk; simp at hchk
        | some ch =>
          rw [hexp] at hchk
          rcases List.mem_cons.mp hg with rfl | hg
          · cases hr with
            | refl =>
              exfalso
              unfold expandSplitFast at hexp
              rw [findMinimalNonFinal_eq] at hexp
              have hemp : (nonFinals g).isEmpty = true := hfin
              rw [hemp] at hexp; simp at hexp
            | succs hstep hr' =>
              rename_i mid
              have hmid_ch : mid ∈ ch := expandSplitFast_sound pl hm hexp hstep hr' hfin ht
              have hpl_mid : inv mid := inv_inv_next_tame g mid hstep pl
              have hhm_mid : maxFinalLen p mid :=
                maxFinalLen_next_plane0 pl (next_tame_subset_next_plane0 pl hstep) hm
              exact ih (ch ++ xs) hchk mid (List.mem_append_left _ hmid_ch) hpl_mid hhm_mid g' hr' hfin ht
          · exact ih (ch ++ xs) hchk g (List.mem_append_right _ hg) pl hm g' hr hfin ht

theorem runCertFastChunk_sound {p : Nat} {arch : List (fgraph Nat)}
    (harch : ∀ a ∈ arch, a ∈ Archive)
    {cs : List CertStepFast} {gs : List Graph}
    (hchk : runCertFastChunk p arch cs gs = some []) :
    ∀ g ∈ gs, inv g → maxFinalLen p g →
      ∀ g', RTranCl (next_tame p) g g' → g'.final = true → tame g' →
        inIso g'.fgraph Archive :=
  runCertFast_sound harch cs gs (runCertFast_of_runCertFastChunk p arch cs gs hchk)

theorem same_p_tame_of_cert_fast {p : Nat} {arch : List (fgraph Nat)} {cs : List CertStepFast}
    (harch : ∀ a ∈ arch, a ∈ Archive)
    (hchk : runCertFastChunk p arch cs [Seed p] = some []) :
    ∀ g, TameEnumP p g → tame g → inIso g.fgraph Archive := by
  intro g ⟨hr, hfin⟩ ht
  exact runCertFastChunk_sound harch hchk (Seed p) List.mem_cons_self inv_Seed (maxFinalLen_Seed p) g hr hfin ht

theorem same_p_tame_of_cert_fast_root {p : Nat} {arch : List (fgraph Nat)} {r : Graph}
    {cs : List CertStepFast}
    (harch : ∀ a ∈ arch, a ∈ Archive)
    (hr_seed : RTranCl (next_tame p) (Seed p) r)
    (hchk : runCertFastChunk p arch cs [r] = some []) :
    ∀ g, RTranCl (next_tame p) r g → g.final = true → tame g → inIso g.fgraph Archive := by
  intro g hr hfin ht
  have plr : inv r := rtrancl_inv_next_tame inv_Seed hr_seed
  have hmr : maxFinalLen p r := rtrancl_maxFinalLen_next_tame inv_Seed hr_seed (maxFinalLen_Seed p)
  exact runCertFastChunk_sound harch hchk r List.mem_cons_self plr hmr g hr hfin ht

end Kepler.Graphs.KernCertFast



