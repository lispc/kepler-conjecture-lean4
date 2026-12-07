/-
Kepler.Text.TaylorCert.PackedToNLI6FoldK — lane `t11-222-perfopt2-w1` (2026-12-07).

**C2 for the `mulS` + constant-dispatch walk.**  Copy of
`PackedToNLI6Fold.evalStep_fold_of_pFuseNodesSym` and the tag-`11` guard lemma
with `pRuleSym` / `pFuseNodesSym` replaced by `pRuleSymK` / `pFuseNodesSymK`
(`PackedFuseSymK`, the `pRuleSymX` rule plus the constant-operand dispatch).  The shared helpers (`coversJet_trans`, `idxGetG_*`,
`evalStep_covers_of_rule`, `coversJet_cons_pre`) are imported from the landed
module and not repeated.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.PackedToNLI6Fold
import Kepler.Text.TaylorCert.PackedFuseSymK

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.TaylorCert.NliKit (nliRuleWithX)

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- The packed rule's tag-`11` branch checks `pAtanValOK` on the child; the
child's exact image then has its value box in `(-1, 1)`. -/
theorem pRuleSymK_atanGuard {n : Nat} (lit7P : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) (preP : List (PJet n)) (nd : NNode n)
    {Rp : PJet n} (hR : pRuleSymK lit7P wp cert preP nd = some Rp)
    (h11 : nd.op = 11) (A : Jet n)
    (hA : idxGetG (preP.map PJet.toJet) nd.a = some A) :
    (-1 : ℚ) < A.v.lo.toQ ∧ A.v.hi.toQ < 1 := by
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  simp only at h11
  subst h11
  rw [show pRuleSymK lit7P wp cert preP ⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩
      = (match idxGetG preP a with
         | some A₀ => if pAtanValOK A₀.v then some (pAtanNativeJetTS wp A₀) else none
         | none => none) from rfl] at hR
  cases hA₀ : idxGetG preP a with
  | none => rw [hA₀] at hR; cases hR
  | some A₀ =>
    simp only [hA₀] at hR
    by_cases hOK : pAtanValOK A₀.v = true
    · rw [if_pos hOK] at hR
      have hmap : (idxGetG preP a).map PJet.toJet = some A := by
        rw [← Kepler.Text.TaylorSecond.NLI6.idxGetG_map (f := PJet.toJet)]; exact hA
      rw [hA₀] at hmap
      injection hmap with hmap
      subst hmap
      exact ⟨by rw [PJet.toJet_v_lo]; exact pAtanValOK_lo hOK,
        by rw [PJet.toJet_v_hi]; exact pAtanValOK_hi hOK⟩
    · rw [if_neg hOK] at hR
      cases hR

/-! ## The fold induction -/

/-- **C2**: a successful packed walk yields the exact data fold, with the
packed accumulator containing the exact one. -/
theorem evalStep_fold_of_pFuseNodesSymK {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (lit7E : NNode n → Option (Jet n))
    (hcovE : ∀ (nd : NNode n) (Re : Jet n), lit7E nd = some Re → coversJet Re nd.lit = true)
    (hlitE : ∀ (nd : NNode n), lit7E nd = some nd.lit ∨ lit7E nd = none)
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLitP : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp) :
    ∀ (nodes : List (NNode n)) (preP : List (PJet n)) (preD : List (Jet n))
      (out : List (PJet n)),
      (∀ nd ∈ nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11) →
      (∀ nd ∈ nodes, nodeOK nd = true) →
      (∀ nd ∈ nodes, nd.op ≠ 10) →
      (∀ nd ∈ nodes, ∀ (Re : Jet n), lit7E nd = some Re → wfJet Re) →
      preD.length = preP.length →
      (∀ (a : Nat) (A : PJet n) (A' : Jet n), idxGetG preP a = some A →
        idxGetG preD a = some A' → coversJet A.toJet A' = true) →
      (∀ A ∈ preP, wfP A) →
      (∀ A' ∈ preD, wfJet A') →
      pFuseNodesSymK lit7P wp cert nodes preP = some out →
      ∃ outD : List (Jet n),
        Fold (evalStep cert) nodes preD = some outD ∧
        outD.length = preD.length + nodes.length ∧
        (∀ (a : Nat) (A : PJet n) (A' : Jet n), idxGetG out a = some A →
          idxGetG outD a = some A' → coversJet A.toJet A' = true) ∧
        (∀ A' ∈ outD, wfJet A') := by
  intro nodes
  induction nodes with
  | nil =>
    intro preP preD out _ _ _ _ hlen hpre _ hwfD hwalk
    simp only [pFuseNodesSymK, Option.some.injEq] at hwalk
    subst hwalk
    exact ⟨preD, by simp only [Fold],
      by simp only [List.length_nil, Nat.add_zero],
      hpre, hwfD⟩
  | cons nd rest ih =>
    intro preP preD out hvocab hOK hno10 hwfE7 hlen hpre hwfP hwfD hwalk
    have hvocabNd : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 := hvocab nd (by simp)
    have hOKNd : nodeOK nd = true := hOK nd (by simp)
    have hno10Nd : nd.op ≠ 10 := hno10 nd (by simp)
    -- the invariant makers for the recursive call
    have mkRest : ∀ (R : PJet n) (Re' : Jet n),
        evalStep cert preD nd = some Re' →
        coversJet R.toJet Re' = true → wfP R → wfJet Re' →
        pFuseNodesSymK lit7P wp cert rest (R :: preP) = some out →
        ∃ outD : List (Jet n),
          Fold (evalStep cert) (nd :: rest) preD = some outD ∧
          outD.length = preD.length + (nd :: rest).length ∧
          (∀ (a : Nat) (A : PJet n) (A' : Jet n), idxGetG out a = some A →
            idxGetG outD a = some A' → coversJet A.toJet A' = true) ∧
          (∀ A' ∈ outD, wfJet A') := by
      intro R Re' hRe' hcovR' hwfR hwfRe' hwalkRest
      have hlen' : (Re' :: preD).length = (R :: preP).length := by
        simp only [List.length_cons]; omega
      have hpre' := coversJet_cons_pre R Re' preP preD hlen hcovR' hpre
      have hwfP' : ∀ A ∈ R :: preP, wfP A := by
        intro A hA
        rcases List.mem_cons.mp hA with rfl | hA
        · exact hwfR
        · exact hwfP A hA
      have hwfD' : ∀ A' ∈ Re' :: preD, wfJet A' := by
        intro A' hA'
        rcases List.mem_cons.mp hA' with rfl | hA'
        · exact hwfRe'
        · exact hwfD A' hA'
      obtain ⟨outD, hfold, hlenOut, hcovOut, hwfOut⟩ :=
        ih (R :: preP) (Re' :: preD) out
          (fun m hm => hvocab m (List.mem_cons_of_mem nd hm))
          (fun m hm => hOK m (List.mem_cons_of_mem nd hm))
          (fun m hm => hno10 m (List.mem_cons_of_mem nd hm))
          (fun m hm Re hE => hwfE7 m (List.mem_cons_of_mem nd hm) Re hE)
          hlen' hpre' hwfP' hwfD' hwalkRest
      exact ⟨outD, by simp only [Fold, hRe']; exact hfold,
        by simp only [List.length_cons] at hlenOut ⊢; omega,
        hcovOut,
        hwfOut⟩
    simp only [pFuseNodesSymK] at hwalk
    split at hwalk
    · rename_i hkids
      split at hwalk
      · rename_i R hR
        have hpreP : ∀ A ∈ preP, wfP A := hwfP
        -- the two branches of `pWfNeed`
        split at hwalk
        · rename_i hneed
          split at hwalk
          · rename_i hwfB
            have hwfCond : pWfNeed nd = true → pjWfB R = true := fun _ => hwfB
            obtain ⟨Re, hRe, hcovR, hwfR⟩ := pRuleSymK_sound lit7P lit7E hLit hwfLitP cert wp
              hW hw preP hpreP nd hR hwfCond hvocabNd
            have hwfEsc : ∀ (Re : Jet n), lit7E nd = some Re → wfJet Re :=
              fun Re hE => hwfE7 nd List.mem_cons_self Re hE
            obtain ⟨Re', hEval, hwfRe', hcovRe⟩ :=
              evalStep_covers_of_rule cert hw lit7E hcovE
                (preP.map PJet.toJet) preD nd hwfEsc (by simpa using hlen)
                (fun a A A' hA hA' => by
                  rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map] at hA
                  cases hB : idxGetG preP a with
                  | none => rw [hB] at hA; simp at hA
                  | some B =>
                    rw [hB] at hA
                    simp only [Option.map, Option.some.injEq] at hA
                    subst hA
                    exact hpre a B A' hB hA')
                (fun A hA => by
                  simp only [List.mem_map] at hA
                  obtain ⟨B, hB, rfl⟩ := hA
                  exact wfJet_toJet B (hwfP B hB))
                hwfD (by simpa using hkids) hOKNd hno10Nd hvocabNd
                (fun h11 A hA => pRuleSymK_atanGuard lit7P wp cert preP nd hR h11 A hA)
                hwfEsc hlitE hRe
            exact mkRest R Re' hEval (coversJet_trans hcovR hcovRe) hwfR hwfRe' hwalk
          · cases hwalk
        · rename_i hneedf
          have hwfCond : pWfNeed nd = true → pjWfB R = true := fun h => absurd h hneedf
          obtain ⟨Re, hRe, hcovR, hwfR⟩ := pRuleSymK_sound lit7P lit7E hLit hwfLitP cert wp
            hW hw preP hpreP nd hR hwfCond hvocabNd
          have hwfEsc : ∀ (Re : Jet n), lit7E nd = some Re → wfJet Re :=
            fun Re hE => hwfE7 nd List.mem_cons_self Re hE
          obtain ⟨Re', hEval, hwfRe', hcovRe⟩ :=
            evalStep_covers_of_rule cert hw lit7E hcovE
              (preP.map PJet.toJet) preD nd hwfEsc (by simpa using hlen)
              (fun a A A' hA hA' => by
                rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map] at hA
                cases hB : idxGetG preP a with
                | none => rw [hB] at hA; simp at hA
                | some B =>
                  rw [hB] at hA
                  simp only [Option.map, Option.some.injEq] at hA
                  subst hA
                  exact hpre a B A' hB hA')
              (fun A hA => by
                simp only [List.mem_map] at hA
                obtain ⟨B, hB, rfl⟩ := hA
                exact wfJet_toJet B (hwfP B hB))
              hwfD (by simpa using hkids) hOKNd hno10Nd hvocabNd
              (fun h11 A hA => pRuleSymK_atanGuard lit7P wp cert preP nd hR h11 A hA)
              hwfEsc hlitE hRe
          exact mkRest R Re' hEval (coversJet_trans hcovR hcovRe) hwfR hwfRe' hwalk
      · cases hwalk
    · cases hwalk

#print axioms pRuleSymK_atanGuard
#print axioms evalStep_fold_of_pFuseNodesSymK

end Packed
end Kepler.Text.TaylorCert
