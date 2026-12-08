/-
Kepler.Text.TaylorCert.PackedToNLI6FoldK2T — lane `t11-prulex-tag10-jet-w1`
(2026-12-08).  **C2 for the K2T walk** (`pFuseNodesSymK2T`): a successful
packed walk with the tight tag-10 branch rebuilds the exact data fold.

This is `PackedToNLI6FoldK2.evalStep_fold_of_pFuseNodesSymK2` with the rule
and walk names substituted (`pRuleSymK2T` / `pFuseNodesSymK2T`); the per-node
transposition `evalStep_covers_of_rule10W12` is reused verbatim (it is phrased
against `nliRuleWithX2` and generic child-covering invariants, so it does not
mention the packed rule), and the class-guard extraction goes through
`PackedFuseSymK2T.pRuleSymK2T_classGuard` / `pRuleSymK2T_bandGuard`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.PackedFuseSymK2T
import Kepler.Text.TaylorCert.PackedToNLI6FoldK2

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI toQ_le toQ_lt toQ_neg toQ_add toQ_sub toQ_mul dZero dOne dTwo dZeroI
   toQ_dOne toQ_dZero dPos dNeg dInvOK dInvOK_sound dSqrtOK dSqrtOK_sound)
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.TaylorCert.NliKit (nliRuleWithX2 s1TagOKX2)

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## The fold induction -/

/-- **C2**: a successful K2T walk yields the exact data fold, with the packed
accumulator containing the exact one. -/
theorem evalStep_fold_of_pFuseNodesSymK2T {n : Nat}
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
      (∀ nd ∈ nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12) →
      (∀ nd ∈ nodes, nodeOK nd = true) →
      (∀ nd ∈ nodes, ∀ (Re : Jet n), lit7E nd = some Re → wfJet Re) →
      preD.length = preP.length →
      (∀ (a : Nat) (A : PJet n) (A' : Jet n), idxGetG preP a = some A →
        idxGetG preD a = some A' → coversJet A.toJet A' = true) →
      (∀ A ∈ preP, wfP A) →
      (∀ A' ∈ preD, wfJet A') →
      pFuseNodesSymK2T lit7P wp cert nodes preP = some out →
      ∃ outD : List (Jet n),
        Fold (evalStep cert) nodes preD = some outD ∧
        outD.length = preD.length + nodes.length ∧
        (∀ (a : Nat) (A : PJet n) (A' : Jet n), idxGetG out a = some A →
          idxGetG outD a = some A' → coversJet A.toJet A' = true) ∧
        (∀ A' ∈ outD, wfJet A') := by
  intro nodes
  induction nodes with
  | nil =>
    intro preP preD out _ _ _ hlen hpre _ hwfD hwalk
    simp only [pFuseNodesSymK2T, Option.some.injEq] at hwalk
    subst hwalk
    exact ⟨preD, by simp only [Fold],
      by simp only [List.length_nil, Nat.add_zero],
      hpre, hwfD⟩
  | cons nd rest ih =>
    intro preP preD out hvocab hOK hwfE7 hlen hpre hwfP hwfD hwalk
    have hvocabNd : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12 := hvocab nd (by simp)
    have hOKNd : nodeOK nd = true := hOK nd (by simp)
    -- the invariant makers for the recursive call
    have mkRest : ∀ (R : PJet n) (Re' : Jet n),
        evalStep cert preD nd = some Re' →
        coversJet R.toJet Re' = true → wfP R → wfJet Re' →
        pFuseNodesSymK2T lit7P wp cert rest (R :: preP) = some out →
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
          (fun m hm Re hE => hwfE7 m (List.mem_cons_of_mem nd hm) Re hE)
          hlen' hpre' hwfP' hwfD' hwalkRest
      exact ⟨outD, by simp only [Fold, hRe']; exact hfold,
        by simp only [List.length_cons] at hlenOut ⊢; omega,
        hcovOut,
        hwfOut⟩
    simp only [pFuseNodesSymK2T] at hwalk
    split at hwalk
    · rename_i hkids
      split at hwalk
      · rename_i R hR
        have hpreP : ∀ A ∈ preP, wfP A := hwfP
        split at hwalk
        · rename_i hneed
          split at hwalk
          · rename_i hwfB
            have hwfCond : pWfNeed nd = true → pjWfB R = true := fun _ => hwfB
            obtain ⟨Re, hRe, hcovR, hwfR⟩ := pRuleSymK2T_sound lit7P lit7E hLit hwfLitP cert wp
              hW hw preP hpreP nd hR hwfCond hvocabNd
            have hwfEsc : ∀ (Re : Jet n), lit7E nd = some Re → wfJet Re :=
              fun Re hE => hwfE7 nd List.mem_cons_self Re hE
            obtain ⟨Re', hEval, hwfRe', hcovRe⟩ :=
              evalStep_covers_of_rule10W12 cert hw lit7E hcovE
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
                hwfD (by simpa using hkids) hOKNd hvocabNd
                (fun h11 A hA => pRuleSymK2T_classGuard lit7P wp cert preP nd hR h11 A hA)
                (fun h12 A hA => pRuleSymK2T_bandGuard lit7P wp cert preP nd hR h12 A hA)
                hwfEsc hlitE hRe
            exact mkRest R Re' hEval (coversJet_trans hcovR hcovRe) hwfR hwfRe' hwalk
          · cases hwalk
        · rename_i hneedf
          have hwfCond : pWfNeed nd = true → pjWfB R = true := fun h => absurd h hneedf
          obtain ⟨Re, hRe, hcovR, hwfR⟩ := pRuleSymK2T_sound lit7P lit7E hLit hwfLitP cert wp
            hW hw preP hpreP nd hR hwfCond hvocabNd
          have hwfEsc : ∀ (Re : Jet n), lit7E nd = some Re → wfJet Re :=
            fun Re hE => hwfE7 nd List.mem_cons_self Re hE
          obtain ⟨Re', hEval, hwfRe', hcovRe⟩ :=
            evalStep_covers_of_rule10W12 cert hw lit7E hcovE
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
              hwfD (by simpa using hkids) hOKNd hvocabNd
              (fun h11 A hA => pRuleSymK2T_classGuard lit7P wp cert preP nd hR h11 A hA)
              (fun h12 A hA => pRuleSymK2T_bandGuard lit7P wp cert preP nd hR h12 A hA)
              hwfEsc hlitE hRe
          exact mkRest R Re' hEval (coversJet_trans hcovR hcovRe) hwfR hwfRe' hwalk
      · cases hwalk
    · cases hwalk

#print axioms evalStep_fold_of_pFuseNodesSymK2T

end Packed
end Kepler.Text.TaylorCert
