/-
Kepler.Text.TaylorCert.PackedAcceptOx — lane `taylor-cert-packed-sound-w1` (2026-12-02).

**Ox `vol_t` 93-node slice, 8 leaf boxes: `pCheck ⇒ ValidA`.**

Each of the 8 landed Ox certificates (`OxSlice.oxCert0..7`, tags `0`–`5`, one
shared DAG `oxNodes`) passes the packed recompute checker at `2^-96`.  The
generic reduction (`PackedCheck.pCheck_nliCheck`) yields `nliCheckWith` on the
packed recomputation, and the Ox semantic step (`S1Trace.sStepOx`, restricted
to nodes `≠ 7` since the slice has no literal) gives the semantic fold; the S1
envelope then becomes `ValidA` on the certificate box.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxRecDepth` /
`maxHeartbeats` are elaboration-only.
-/
import Kepler.Text.TaylorCert.PackedCheck
import Kepler.Text.TaylorCert.S1OxStep
import Kepler.Text.TaylorCert.OxSlice

namespace Kepler.Text.TaylorCert
namespace PackedAcceptOx

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dZeroI)
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.TaylorCert.OxSlice

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ## Shared glue -/

/-- Upward packing of a width `QR` to the packed grid. -/
def packQRup (q : QR) : PInt := (PQI.pack (Kepler.Text.TaylorSecond.Wt0Jet.QI.const q)).hi

theorem packQRup_le (q : QR) : q.toQ ≤ (packQRup q).toQ := by
  unfold packQRup
  simp only [PInt.toQ]
  rw [show (((PQI.pack (Kepler.Text.TaylorSecond.Wt0Jet.QI.const q)).hi).n : ℚ)
      = ⌈q.toQ * (pS : ℚ)⌉ from pack_hi_cast _]
  rw [le_div_iff₀ pS_pos]
  have h := Int.le_ceil (q.toQ * (pS : ℚ))
  linarith

/-- The packed width vector of a certificate. -/
def oxWP {n : Nat} (cert : NLICert n) : Fin n → PInt := fun i => packQRup (cert.wq i)

theorem oxW_le {n : Nat} (cert : NLICert n) :
    ∀ i, (cert.wq i).toQ ≤ (oxWP cert i).toQ := fun i => packQRup_le _

/-- The empty tag-7 table and its guard. -/
theorem none_lit7_guard {n : Nat} (nd : NNode n) (Rp : PJet n)
    (h : (fun _ => (none : Option (PJet n))) nd = some Rp) :
    ∃ Re : Jet n, stdLit7 nd = some Re ∧ coversJet Rp.toJet Re = true := by
  cases h

/-- The empty tag-7 table is valid (vacuously). -/
theorem none_lit7_wf {n : Nat} (nd : NNode n) (Rp : PJet n)
    (h : (fun _ => (none : Option (PJet n))) nd = some Rp) : wfP Rp := by
  cases h

/-- The slice's nodes are all in the S1 vocabulary. -/
theorem oxNodes_vocab : ∀ nd ∈ oxNodes, s1TagOK nd = true ∨ nd.op = 7 := by
  have hall : oxNodes.all (fun nd => s1TagOK nd || decide (nd.op = 7)) = true := by
    decide +kernel
  intro nd h
  have h' := List.all_eq_true.mp hall nd h
  rw [Bool.or_eq_true] at h'
  rcases h' with h | h
  · exact Or.inl h
  · exact Or.inr (of_decide_eq_true h)

/-- The slice's nodes satisfy the Ox shape predicate and are not tag `7`. -/
theorem oxNodes_pre : oxNodes.all (fun nd => s1PreX nd && decide (nd.op ≠ 7)) = true := by
  decide +kernel

/-! ## The restricted semantic step -/

/-- **Agreement of `sStepOx` with `evalStep` on non-literal nodes.**  This is
`S1Trace.sStepOx_sound` with the global tag-7 literal hypothesis replaced by
`nd.op ≠ 7` (the Ox slice has no literal). -/
theorem oxStep_sound (cert : NLICert 6) (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode 6) (X : Jet 6),
      s1PreX nd = true → nd.op ≠ 7 → evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, sStepOx cert ctx prev nd = some S ∧ S.X = X := by
  intro prev nd X hpre h7 h
  have hok : nodeOK nd = true := (Bool.and_eq_true_iff.mp hpre).1
  have hOKX : (s1TagOKX nd || decide (nd.op = 7)) = true :=
    (Bool.and_eq_true_iff.mp hpre).2
  have htag : s1TagOKX nd = true := by
    rcases Bool.or_eq_true_iff.mp hOKX with hh | hh
    · exact hh
    · rw [decide_eq_true_eq] at hh; exact absurd hh h7
  by_cases h8 : nd.op = 8
  · have hS : sStepOx cert ctx prev nd = sStepMN cert ctx prev nd := by
      simp only [sStepOx, if_neg h7, if_pos (Or.inl h8)]
    obtain ⟨S, hS', hX⟩ := stepMatan_soundN cert ctx prev nd X h8 h
    exact ⟨S, by rw [hS]; exact hS', hX⟩
  · by_cases h9 : nd.op = 9
    · have hS : sStepOx cert ctx prev nd = sStepMN cert ctx prev nd := by
        simp only [sStepOx, if_neg h7, if_pos (Or.inr h9)]
      obtain ⟨S, hS', hX⟩ := stepMatan9_soundN cert ctx prev nd X h9 h
      exact ⟨S, by rw [hS]; exact hS', hX⟩
    · have hop : nd.op ≤ 6 ∨ nd.op = 10 ∨ nd.op = 11 := by
        rcases (s1TagOKX_spec nd).mp htag with h | h | h | h | h
        · exact Or.inl h
        · exact absurd h h8
        · exact absurd h h9
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hS : sStepOx cert ctx prev nd = stdStep cert ctx prev nd := by
        unfold sStepOx
        rw [if_neg h7, if_neg (by rintro (h | h); exact h8 h; exact h9 h)]
      obtain ⟨S, hS', hX⟩ := stdStep_sound_atanW cert ctx prev nd X hok hop h
      exact ⟨S, by rw [hS]; exact hS', hX⟩

/-- The data fold succeeds with length `93` for a certificate whose DAG is the
slice. -/
theorem oxDataFold (cert : NLICert 6)
    (h : (Fold (evalStep cert) cert.nodes []).map List.length = some 93) :
    ∃ acc : List (Jet 6), Fold (evalStep cert) cert.nodes [] = some acc ∧ acc.length = 93 := by
  cases hF : Fold (evalStep cert) cert.nodes [] with
  | none => rw [hF] at h; simp at h
  | some acc => rw [hF] at h; exact ⟨acc, rfl, by simpa using h⟩

/-- **The Ox semantic fold exists** whenever the data fold does (all nodes
satisfy the Ox shape predicate and are not tag `7`). -/
theorem oxSemFold (cert : NLICert 6) (ctx : NLCtx cert)
    (hpre : ∀ nd ∈ cert.nodes, (s1PreX nd && decide (nd.op ≠ 7)) = true)
    {acc : List (Jet 6)} (hF : Fold (evalStep cert) cert.nodes [] = some acc)
    (hlen : acc.length = 93) :
    ∃ (r : SJet ctx.D ctx.c ctx.wQ) (rs : List (SJet ctx.D ctx.c ctx.wQ)),
      Fold (sStepOx cert ctx) cert.nodes [] = some (r :: rs) := by
  obtain ⟨prev', hfold', hmap⟩ :=
    NLI6.fold_sound (evalStep cert) (sStepOx cert ctx)
      (fun nd => s1PreX nd && decide (nd.op ≠ 7))
      (fun prev nd X hp hE => by
        rw [Bool.and_eq_true] at hp
        exact oxStep_sound cert ctx prev nd X hp.1 (of_decide_eq_true hp.2) hE)
      cert.nodes [] [] hpre rfl acc hF
  cases prev' with
  | nil =>
    simp only [List.map_nil] at hmap
    subst hmap
    simp at hlen
  | cons r rs => exact ⟨r, rs, hfold'⟩

/-- `s1TagOK` is exactly the S1 vocabulary `op ≤ 6 ∨ op = 10`. -/
theorem s1TagOK_spec {n : Nat} (nd : NNode n) (h : s1TagOK nd = true) :
    nd.op ≤ 6 ∨ nd.op = 10 := by
  simp only [s1TagOK] at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl (of_decide_eq_true h)
  · exact Or.inr (of_decide_eq_true h)

/-- **Per-node step for the Ox slice**: the default `π`-literal rule
(`nliRuleWith stdLit7`) against `sStepOx`.  Tag `7` is `π`; the slice's other
nodes are `0`–`5`, where `sStepOx = stdStep`. -/
theorem oxStep_holds (cert : NLICert 6) (ctx : NLCtx cert) :
    ∀ (preS : List (SJet ctx.D ctx.c ctx.wQ)) (preD : List (Jet 6))
      (nd : NNode 6) (R Z : Jet 6) (S : SJet ctx.D ctx.c ctx.wQ),
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet 6),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      nliRuleWith (stdLit7 (n := 6)) cert preD nd = some R →
      sStepOx cert ctx preS nd = some S → coversJet Z R = true →
      S1Encl ctx.D ctx.c ctx.wQ S.f Z := by
  intro preS preD nd R Z S hen hrule hS hcov
  have hrle : nliRule cert preD nd = some R := hrule
  have hs1 : s1rule cert preD nd = some R := nliRule_s1rule cert preD nd hrle
  by_cases h7 : nd.op = 7
  · have hSp : S = piSJetG cert ctx := by
      unfold sStepOx at hS
      rw [if_pos h7] at hS
      injection hS with h
      exact h.symm
    subst hSp
    simpa only [piSJetG] using s1step_pi cert ctx hs1 h7 hcov
  · have hok : s1TagOK nd = true := by
      by_contra hk
      simp only [nliRule, nliRuleWith, if_neg h7, if_neg hk] at hrle
      cases hrle
    have hop := s1TagOK_spec nd hok
    have hSstd : stdStep cert ctx preS nd = some S := by
      unfold sStepOx at hS
      by_cases h8 : nd.op = 8
      · rw [if_neg h7, if_pos (Or.inl h8)] at hS
        omega
      · by_cases h9 : nd.op = 9
        · rw [if_neg h7, if_pos (Or.inr h9)] at hS
          omega
        · rw [if_neg h7, if_neg (by rintro (h | h); exact h8 h; exact h9 h)] at hS
          exact hS
    exact s1step_std cert ctx hen hs1 hSstd hcov

/-! ## Certificate 0 -/

theorem oxW0_nonneg : ∀ i, 0 ≤ (oxCert0.wq i).toQ := by
  intro i; fin_cases i <;> norm_num [oxCert0, oxWq0, QR.toQ]

noncomputable def oxCtx0 : NLCtx oxCert0 :=
  mkCtx oxCert0
    (by intro i; fin_cases i <;> norm_num [QR.toQ, oxCert0, oxLo0, oxCq0])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, oxCert0, oxCq0, oxHi0])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, oxCert0, oxCq0, oxLo0, oxWq0])
    (by intro i; fin_cases i <;> norm_num [QR.toQ, oxCert0, oxHi0, oxCq0, oxWq0])

theorem ox0Packed : pCheck (fun _ => (none : Option (PJet 6))) (oxWP oxCert0) oxCert0 = true := by
  decide +kernel

theorem ox0Valid :
    ∃ (r : SJet oxCtx0.D oxCtx0.c oxCtx0.wQ) (root : Jet 6),
      ValidA r.f (nliBox oxCert0) (nliData oxCert0 root) := by
  obtain ⟨acc, hF, hlen⟩ := oxDataFold oxCert0 oxFoldLen0
  obtain ⟨r, rs, hfold⟩ := oxSemFold oxCert0 oxCtx0
    (List.all_eq_true.mp oxNodes_pre) hF hlen
  obtain ⟨outP, hP, hcheck⟩ :=
    pCheck_nliCheck (fun _ => (none : Option (PJet 6))) (stdLit7 (n := 6))
      none_lit7_guard none_lit7_wf oxCert0 (oxWP oxCert0) (oxW_le oxCert0) oxW0_nonneg
      oxNodes_vocab ox0Packed
  have hn93 : oxCert0.nodes.length = 93 := by decide
  have hlenP : outP.length = 93 := by
    have h := S1Trace.Fold_length (pRuleWith (fun _ => (none : Option (PJet 6))) (oxWP oxCert0) oxCert0)
      oxCert0.nodes [] outP hP
    simpa [hn93] using h
  cases outP with
  | nil => simp at hlenP
  | cons root rest =>
    refine ⟨r, root.toJet, ?_⟩
    have hV := nliValidAWith (stdLit7 (n := 6))
      ⟨oxCert0, (root :: rest).map PJet.toJet⟩ oxCtx0 (sStepOx oxCert0 oxCtx0)
      (oxStep_holds oxCert0 oxCtx0) hcheck rfl hfold (by rfl)
    exact hV

/-! ## Certificate 1 -/

theorem oxW1_nonneg : ∀ j, 0 ≤ (oxCert1.wq j).toQ := by
  intro j; fin_cases j <;> norm_num [oxCert1, oxWq1, QR.toQ]

noncomputable def oxCtx1 : NLCtx oxCert1 :=
  mkCtx oxCert1
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert1, oxLo1, oxCq1])
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert1, oxCq1, oxHi1])
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert1, oxCq1, oxLo1, oxWq1])
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert1, oxHi1, oxCq1, oxWq1])

theorem ox1Packed : pCheck (fun _ => (none : Option (PJet 6))) (oxWP oxCert1) oxCert1 = true := by
  decide +kernel

theorem ox1Valid :
    ∃ (r : SJet oxCtx1.D oxCtx1.c oxCtx1.wQ) (root : Jet 6),
      ValidA r.f (nliBox oxCert1) (nliData oxCert1 root) := by
  obtain ⟨acc, hF, hlen⟩ := oxDataFold oxCert1 oxFoldLen1
  obtain ⟨r, rs, hfold⟩ := oxSemFold oxCert1 oxCtx1
    (List.all_eq_true.mp oxNodes_pre) hF hlen
  obtain ⟨outP, hP, hcheck⟩ :=
    pCheck_nliCheck (fun _ => (none : Option (PJet 6))) (stdLit7 (n := 6))
      none_lit7_guard none_lit7_wf oxCert1 (oxWP oxCert1) (oxW_le oxCert1) oxW1_nonneg
      oxNodes_vocab ox1Packed
  have hn93 : oxCert1.nodes.length = 93 := by decide
  have hlenP : outP.length = 93 := by
    have h := S1Trace.Fold_length (pRuleWith (fun _ => (none : Option (PJet 6))) (oxWP oxCert1) oxCert1)
      oxCert1.nodes [] outP hP
    simpa [hn93] using h
  cases outP with
  | nil => simp at hlenP
  | cons root rest =>
    refine ⟨r, root.toJet, ?_⟩
    have hV := nliValidAWith (stdLit7 (n := 6))
      ⟨oxCert1, (root :: rest).map PJet.toJet⟩ oxCtx1 (sStepOx oxCert1 oxCtx1)
      (oxStep_holds oxCert1 oxCtx1) hcheck rfl hfold (by rfl)
    exact hV


/-! ## Certificate 2 -/

theorem oxW2_nonneg : ∀ j, 0 ≤ (oxCert2.wq j).toQ := by
  intro j; fin_cases j <;> norm_num [oxCert2, oxWq2, QR.toQ]

noncomputable def oxCtx2 : NLCtx oxCert2 :=
  mkCtx oxCert2
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert2, oxLo2, oxCq2])
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert2, oxCq2, oxHi2])
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert2, oxCq2, oxLo2, oxWq2])
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert2, oxHi2, oxCq2, oxWq2])

theorem ox2Packed : pCheck (fun _ => (none : Option (PJet 6))) (oxWP oxCert2) oxCert2 = true := by
  decide +kernel

theorem ox2Valid :
    ∃ (r : SJet oxCtx2.D oxCtx2.c oxCtx2.wQ) (root : Jet 6),
      ValidA r.f (nliBox oxCert2) (nliData oxCert2 root) := by
  obtain ⟨acc, hF, hlen⟩ := oxDataFold oxCert2 oxFoldLen2
  obtain ⟨r, rs, hfold⟩ := oxSemFold oxCert2 oxCtx2
    (List.all_eq_true.mp oxNodes_pre) hF hlen
  obtain ⟨outP, hP, hcheck⟩ :=
    pCheck_nliCheck (fun _ => (none : Option (PJet 6))) (stdLit7 (n := 6))
      none_lit7_guard none_lit7_wf oxCert2 (oxWP oxCert2) (oxW_le oxCert2) oxW2_nonneg
      oxNodes_vocab ox2Packed
  have hn93 : oxCert2.nodes.length = 93 := by decide
  have hlenP : outP.length = 93 := by
    have h := S1Trace.Fold_length (pRuleWith (fun _ => (none : Option (PJet 6))) (oxWP oxCert2) oxCert2)
      oxCert2.nodes [] outP hP
    simpa [hn93] using h
  cases outP with
  | nil => simp at hlenP
  | cons root rest =>
    refine ⟨r, root.toJet, ?_⟩
    have hV := nliValidAWith (stdLit7 (n := 6))
      ⟨oxCert2, (root :: rest).map PJet.toJet⟩ oxCtx2 (sStepOx oxCert2 oxCtx2)
      (oxStep_holds oxCert2 oxCtx2) hcheck rfl hfold (by rfl)
    exact hV


/-! ## Certificate 3 -/

theorem oxW3_nonneg : ∀ j, 0 ≤ (oxCert3.wq j).toQ := by
  intro j; fin_cases j <;> norm_num [oxCert3, oxWq3, QR.toQ]

noncomputable def oxCtx3 : NLCtx oxCert3 :=
  mkCtx oxCert3
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert3, oxLo3, oxCq3])
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert3, oxCq3, oxHi3])
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert3, oxCq3, oxLo3, oxWq3])
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert3, oxHi3, oxCq3, oxWq3])

theorem ox3Packed : pCheck (fun _ => (none : Option (PJet 6))) (oxWP oxCert3) oxCert3 = true := by
  decide +kernel

theorem ox3Valid :
    ∃ (r : SJet oxCtx3.D oxCtx3.c oxCtx3.wQ) (root : Jet 6),
      ValidA r.f (nliBox oxCert3) (nliData oxCert3 root) := by
  obtain ⟨acc, hF, hlen⟩ := oxDataFold oxCert3 oxFoldLen3
  obtain ⟨r, rs, hfold⟩ := oxSemFold oxCert3 oxCtx3
    (List.all_eq_true.mp oxNodes_pre) hF hlen
  obtain ⟨outP, hP, hcheck⟩ :=
    pCheck_nliCheck (fun _ => (none : Option (PJet 6))) (stdLit7 (n := 6))
      none_lit7_guard none_lit7_wf oxCert3 (oxWP oxCert3) (oxW_le oxCert3) oxW3_nonneg
      oxNodes_vocab ox3Packed
  have hn93 : oxCert3.nodes.length = 93 := by decide
  have hlenP : outP.length = 93 := by
    have h := S1Trace.Fold_length (pRuleWith (fun _ => (none : Option (PJet 6))) (oxWP oxCert3) oxCert3)
      oxCert3.nodes [] outP hP
    simpa [hn93] using h
  cases outP with
  | nil => simp at hlenP
  | cons root rest =>
    refine ⟨r, root.toJet, ?_⟩
    have hV := nliValidAWith (stdLit7 (n := 6))
      ⟨oxCert3, (root :: rest).map PJet.toJet⟩ oxCtx3 (sStepOx oxCert3 oxCtx3)
      (oxStep_holds oxCert3 oxCtx3) hcheck rfl hfold (by rfl)
    exact hV


/-! ## Certificate 4 -/

theorem oxW4_nonneg : ∀ j, 0 ≤ (oxCert4.wq j).toQ := by
  intro j; fin_cases j <;> norm_num [oxCert4, oxWq4, QR.toQ]

noncomputable def oxCtx4 : NLCtx oxCert4 :=
  mkCtx oxCert4
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert4, oxLo4, oxCq4])
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert4, oxCq4, oxHi4])
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert4, oxCq4, oxLo4, oxWq4])
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert4, oxHi4, oxCq4, oxWq4])

theorem ox4Packed : pCheck (fun _ => (none : Option (PJet 6))) (oxWP oxCert4) oxCert4 = true := by
  decide +kernel

theorem ox4Valid :
    ∃ (r : SJet oxCtx4.D oxCtx4.c oxCtx4.wQ) (root : Jet 6),
      ValidA r.f (nliBox oxCert4) (nliData oxCert4 root) := by
  obtain ⟨acc, hF, hlen⟩ := oxDataFold oxCert4 oxFoldLen4
  obtain ⟨r, rs, hfold⟩ := oxSemFold oxCert4 oxCtx4
    (List.all_eq_true.mp oxNodes_pre) hF hlen
  obtain ⟨outP, hP, hcheck⟩ :=
    pCheck_nliCheck (fun _ => (none : Option (PJet 6))) (stdLit7 (n := 6))
      none_lit7_guard none_lit7_wf oxCert4 (oxWP oxCert4) (oxW_le oxCert4) oxW4_nonneg
      oxNodes_vocab ox4Packed
  have hn93 : oxCert4.nodes.length = 93 := by decide
  have hlenP : outP.length = 93 := by
    have h := S1Trace.Fold_length (pRuleWith (fun _ => (none : Option (PJet 6))) (oxWP oxCert4) oxCert4)
      oxCert4.nodes [] outP hP
    simpa [hn93] using h
  cases outP with
  | nil => simp at hlenP
  | cons root rest =>
    refine ⟨r, root.toJet, ?_⟩
    have hV := nliValidAWith (stdLit7 (n := 6))
      ⟨oxCert4, (root :: rest).map PJet.toJet⟩ oxCtx4 (sStepOx oxCert4 oxCtx4)
      (oxStep_holds oxCert4 oxCtx4) hcheck rfl hfold (by rfl)
    exact hV


/-! ## Certificate 5 -/

theorem oxW5_nonneg : ∀ j, 0 ≤ (oxCert5.wq j).toQ := by
  intro j; fin_cases j <;> norm_num [oxCert5, oxWq5, QR.toQ]

noncomputable def oxCtx5 : NLCtx oxCert5 :=
  mkCtx oxCert5
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert5, oxLo5, oxCq5])
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert5, oxCq5, oxHi5])
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert5, oxCq5, oxLo5, oxWq5])
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert5, oxHi5, oxCq5, oxWq5])

theorem ox5Packed : pCheck (fun _ => (none : Option (PJet 6))) (oxWP oxCert5) oxCert5 = true := by
  decide +kernel

theorem ox5Valid :
    ∃ (r : SJet oxCtx5.D oxCtx5.c oxCtx5.wQ) (root : Jet 6),
      ValidA r.f (nliBox oxCert5) (nliData oxCert5 root) := by
  obtain ⟨acc, hF, hlen⟩ := oxDataFold oxCert5 oxFoldLen5
  obtain ⟨r, rs, hfold⟩ := oxSemFold oxCert5 oxCtx5
    (List.all_eq_true.mp oxNodes_pre) hF hlen
  obtain ⟨outP, hP, hcheck⟩ :=
    pCheck_nliCheck (fun _ => (none : Option (PJet 6))) (stdLit7 (n := 6))
      none_lit7_guard none_lit7_wf oxCert5 (oxWP oxCert5) (oxW_le oxCert5) oxW5_nonneg
      oxNodes_vocab ox5Packed
  have hn93 : oxCert5.nodes.length = 93 := by decide
  have hlenP : outP.length = 93 := by
    have h := S1Trace.Fold_length (pRuleWith (fun _ => (none : Option (PJet 6))) (oxWP oxCert5) oxCert5)
      oxCert5.nodes [] outP hP
    simpa [hn93] using h
  cases outP with
  | nil => simp at hlenP
  | cons root rest =>
    refine ⟨r, root.toJet, ?_⟩
    have hV := nliValidAWith (stdLit7 (n := 6))
      ⟨oxCert5, (root :: rest).map PJet.toJet⟩ oxCtx5 (sStepOx oxCert5 oxCtx5)
      (oxStep_holds oxCert5 oxCtx5) hcheck rfl hfold (by rfl)
    exact hV


/-! ## Certificate 6 -/

theorem oxW6_nonneg : ∀ j, 0 ≤ (oxCert6.wq j).toQ := by
  intro j; fin_cases j <;> norm_num [oxCert6, oxWq6, QR.toQ]

noncomputable def oxCtx6 : NLCtx oxCert6 :=
  mkCtx oxCert6
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert6, oxLo6, oxCq6])
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert6, oxCq6, oxHi6])
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert6, oxCq6, oxLo6, oxWq6])
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert6, oxHi6, oxCq6, oxWq6])

theorem ox6Packed : pCheck (fun _ => (none : Option (PJet 6))) (oxWP oxCert6) oxCert6 = true := by
  decide +kernel

theorem ox6Valid :
    ∃ (r : SJet oxCtx6.D oxCtx6.c oxCtx6.wQ) (root : Jet 6),
      ValidA r.f (nliBox oxCert6) (nliData oxCert6 root) := by
  obtain ⟨acc, hF, hlen⟩ := oxDataFold oxCert6 oxFoldLen6
  obtain ⟨r, rs, hfold⟩ := oxSemFold oxCert6 oxCtx6
    (List.all_eq_true.mp oxNodes_pre) hF hlen
  obtain ⟨outP, hP, hcheck⟩ :=
    pCheck_nliCheck (fun _ => (none : Option (PJet 6))) (stdLit7 (n := 6))
      none_lit7_guard none_lit7_wf oxCert6 (oxWP oxCert6) (oxW_le oxCert6) oxW6_nonneg
      oxNodes_vocab ox6Packed
  have hn93 : oxCert6.nodes.length = 93 := by decide
  have hlenP : outP.length = 93 := by
    have h := S1Trace.Fold_length (pRuleWith (fun _ => (none : Option (PJet 6))) (oxWP oxCert6) oxCert6)
      oxCert6.nodes [] outP hP
    simpa [hn93] using h
  cases outP with
  | nil => simp at hlenP
  | cons root rest =>
    refine ⟨r, root.toJet, ?_⟩
    have hV := nliValidAWith (stdLit7 (n := 6))
      ⟨oxCert6, (root :: rest).map PJet.toJet⟩ oxCtx6 (sStepOx oxCert6 oxCtx6)
      (oxStep_holds oxCert6 oxCtx6) hcheck rfl hfold (by rfl)
    exact hV


/-! ## Certificate 7 -/

theorem oxW7_nonneg : ∀ j, 0 ≤ (oxCert7.wq j).toQ := by
  intro j; fin_cases j <;> norm_num [oxCert7, oxWq7, QR.toQ]

noncomputable def oxCtx7 : NLCtx oxCert7 :=
  mkCtx oxCert7
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert7, oxLo7, oxCq7])
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert7, oxCq7, oxHi7])
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert7, oxCq7, oxLo7, oxWq7])
    (by intro j; fin_cases j <;> norm_num [QR.toQ, oxCert7, oxHi7, oxCq7, oxWq7])

theorem ox7Packed : pCheck (fun _ => (none : Option (PJet 6))) (oxWP oxCert7) oxCert7 = true := by
  decide +kernel

theorem ox7Valid :
    ∃ (r : SJet oxCtx7.D oxCtx7.c oxCtx7.wQ) (root : Jet 6),
      ValidA r.f (nliBox oxCert7) (nliData oxCert7 root) := by
  obtain ⟨acc, hF, hlen⟩ := oxDataFold oxCert7 oxFoldLen7
  obtain ⟨r, rs, hfold⟩ := oxSemFold oxCert7 oxCtx7
    (List.all_eq_true.mp oxNodes_pre) hF hlen
  obtain ⟨outP, hP, hcheck⟩ :=
    pCheck_nliCheck (fun _ => (none : Option (PJet 6))) (stdLit7 (n := 6))
      none_lit7_guard none_lit7_wf oxCert7 (oxWP oxCert7) (oxW_le oxCert7) oxW7_nonneg
      oxNodes_vocab ox7Packed
  have hn93 : oxCert7.nodes.length = 93 := by decide
  have hlenP : outP.length = 93 := by
    have h := S1Trace.Fold_length (pRuleWith (fun _ => (none : Option (PJet 6))) (oxWP oxCert7) oxCert7)
      oxCert7.nodes [] outP hP
    simpa [hn93] using h
  cases outP with
  | nil => simp at hlenP
  | cons root rest =>
    refine ⟨r, root.toJet, ?_⟩
    have hV := nliValidAWith (stdLit7 (n := 6))
      ⟨oxCert7, (root :: rest).map PJet.toJet⟩ oxCtx7 (sStepOx oxCert7 oxCtx7)
      (oxStep_holds oxCert7 oxCtx7) hcheck rfl hfold (by rfl)
    exact hV

end PackedAcceptOx
end Kepler.Text.TaylorCert
