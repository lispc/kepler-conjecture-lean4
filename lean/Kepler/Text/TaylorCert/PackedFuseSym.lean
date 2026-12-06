/-
Kepler.Text.TaylorCert.PackedFuseSym — lane `t11-222-packed-muls-w1` (2026-12-06).

**The symmetric-Hessian fused checker.**  `PackedFuseTight.pCheckFuseTP` with the
tag-`4` product replaced by `PackedJetSym.pMulJetS` (sign-dispatched `mulS` and
the symmetric Hessian accessor); every other component is the landed one:

* tag `11`: `PackedAtanTightNative.pAtanNativeJetT` (tight native `atan`);
* tag `4`: `pMulJetS` (`pRuleSym` only overrides this tag);
* every other tag: `PackedRuleXWide.pRuleXWith` verbatim;
* visitor: `PackedRule.pKidsOK` / `PackedRule.pWfNeed` (unchanged — tag `4` has a
  symbolic validity proof, so no `pjWfB` on its outputs);
* terminal: `PackedFusePack.pSlackOk` (packed root slack).

The soundness chain is `PackedFuseTight`'s with the rule and walk names
substituted (`pRuleSym_sound` = the tag-`11` branch of `pRuleXNT_sound` + the
tag-`4` branch with `coversJet_pMulJetS`/`wfP_pMulJetS` + `pRuleX_soundW` for
everything else), ending in the same semantic terminal shape as
`pCheckFuseTP_validA`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no landed statement or
definition is modified (this file only adds definitions and lemmas).
-/
import Kepler.Text.TaylorCert.PackedAtanTightNative
import Kepler.Text.TaylorCert.PackedFusePack
import Kepler.Text.TaylorCert.PackedRuleXWide
import Kepler.Text.TaylorCert.PackedJetSym

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Int
open Kepler.Text.TaylorSecond.Wt0Jet
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorCert.S1Trace (coversJet covers_refl s1TagOK s1KidsOK s1TagOKX s1KidsOKX)
open Kepler.Text.TaylorCert.NliKit

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## The symmetric fused rule -/

/-- **The symmetric product rule**: tag `11` is `pAtanNativeJetT` (guarded by
`pAtanValOK`), tag `4` is `pMulJetS`; every other tag is `pRuleXWith`. -/
noncomputable def pRuleSym {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) (pre : List (PJet n)) (nd : NNode n) :
    Option (PJet n) :=
  if nd.op = 11 then
    match idxGetG pre nd.a with
    | some A => if pAtanValOK A.v then some (pAtanNativeJetT wp A) else none
    | none => none
  else if nd.op = 4 then
    match idxGetG pre nd.a, idxGetG pre nd.b with
    | some A, some B => some (pMulJetS wp A B)
    | _, _ => none
  else pRuleXWith lit7 wp cert pre nd

/-- **Per-node dominance of the symmetric product rule.** -/
theorem pRuleSym_sound {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (preP : List (PJet n))
    (hpre : ∀ A ∈ preP, wfP A)
    (nd : NNode n) {Rp : PJet n}
    (hR : pRuleSym lit7P wp cert preP nd = some Rp)
    (hwfB : pWfNeed nd = true → pjWfB Rp = true)
    (hvocab : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11) :
    ∃ Re : Jet n,
      nliRuleWithX lit7E cert (preP.map PJet.toJet) nd = some Re ∧
        coversJet Rp.toJet Re = true ∧ wfP Rp := by
  by_cases h11 : nd.op = 11
  · -- the native `atan` case (tight channel)
    rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
    simp only at h11
    subst h11
    rw [show pRuleSym lit7P wp cert preP ⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩
        = (match idxGetG preP a with
           | some A => if pAtanValOK A.v then some (pAtanNativeJetT wp A) else none
           | none => none) from rfl] at hR
    cases hA : idxGetG preP a with
    | none => rw [hA] at hR; cases hR
    | some A =>
      simp only [hA] at hR
      by_cases hOK : pAtanValOK A.v = true
      · rw [if_pos hOK] at hR
        injection hR with hRp
        subst hRp
        have hwfA : wfP A := hpre A (mem_of_idxGetG hA)
        have hA' : idxGetG (preP.map PJet.toJet) a = some A.toJet := by
          rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hA]; rfl
        have hval : evalStep cert (preP.map PJet.toJet)
            ⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩
            = some (NLI6.dAtanWide cert.wq A.toJet) := by
          simp only [NLI6.evalStep, hA']
        have h7 : ¬ (⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n).op = 7 := by simp
        have hok : s1TagOKX (⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
          simp [s1TagOKX]
        have hrule : nliRuleWithX lit7E cert (preP.map PJet.toJet)
            ⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩
            = some (NLI6.dAtanWide cert.wq A.toJet) := by
          simp only [nliRuleWithX, if_neg h7, if_pos hok, hval]
        have hneed : pWfNeed (⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := rfl
        have hwfRp : wfP (pAtanNativeJetT wp A) := by
          apply pjWfB_sound
          rw [hneed] at hwfB
          exact hwfB rfl
        exact ⟨NLI6.dAtanWide cert.wq A.toJet, hrule,
          coversJet_pAtanNativeJetT cert.wq wp A hW hw hwfA hOK, hwfRp⟩
      · rw [if_neg hOK] at hR
        cases hR
  · by_cases h4 : nd.op = 4
    · -- the symmetric product case
      rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
      simp only at h4
      subst h4
      rw [show pRuleSym lit7P wp cert preP ⟨4, a, b, p0, p1, p2, p3, n0, n1, lit⟩
          = (match idxGetG preP a, idxGetG preP b with
             | some A, some B => some (pMulJetS wp A B)
             | _, _ => none) from rfl] at hR
      cases hA : idxGetG preP a with
      | none => rw [hA] at hR
                simp only at hR
                cases hR
      | some A =>
        cases hB : idxGetG preP b with
        | none => rw [hA, hB] at hR
                  simp only at hR
                  cases hR
        | some B =>
          simp only [hA, hB] at hR
          injection hR with hRp
          subst hRp
          have hwfA : wfP A := hpre A (mem_of_idxGetG hA)
          have hwfBp : wfP B := hpre B (mem_of_idxGetG hB)
          have hA' : idxGetG (preP.map PJet.toJet) a = some A.toJet := by
            rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hA]; rfl
          have hB' : idxGetG (preP.map PJet.toJet) b = some B.toJet := by
            rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hB]; rfl
          have hval : evalStep cert (preP.map PJet.toJet)
              ⟨4, a, b, p0, p1, p2, p3, n0, n1, lit⟩
              = some (NLI6.dMul cert.wq A.toJet B.toJet) := by
            simp only [NLI6.evalStep, hA', hB']
          have h7 : ¬ (⟨4, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n).op = 7 := by simp
          have hok : s1TagOKX (⟨4, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
            simp [s1TagOKX]
          have hrule : nliRuleWithX lit7E cert (preP.map PJet.toJet)
              ⟨4, a, b, p0, p1, p2, p3, n0, n1, lit⟩
              = some (NLI6.dMul cert.wq A.toJet B.toJet) := by
            simp only [nliRuleWithX, if_neg h7, if_pos hok, hval]
          exact ⟨NLI6.dMul cert.wq A.toJet B.toJet, hrule,
            coversJet_pMulJetS cert.wq wp A B hW hw hwfA hwfBp,
            wfP_pMulJetS cert.wq wp A B hW hw hwfA hwfBp⟩
    · -- every other tag: the landed rule
      have hR' : pRuleXWith lit7P wp cert preP nd = some Rp := by
        rw [pRuleSym, if_neg h11, if_neg h4] at hR
        exact hR
      exact pRuleX_soundW lit7P lit7E hLit hwfLit cert wp hW hw preP hpre nd hR' hwfB hvocab

/-! ## The symmetric fused single-pass walk -/

/-- The fused walk with the symmetric rule. -/
noncomputable def pFuseNodesSym {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) :
    List (NNode n) → List (PJet n) → Option (List (PJet n))
  | [], pre => some pre
  | nd :: rest, pre =>
      if pKidsOK pre.length nd then
        match pRuleSym lit7 wp cert pre nd with
        | some R =>
          if pWfNeed nd then
            (if pjWfB R then pFuseNodesSym lit7 wp cert rest (R :: pre) else none)
          else pFuseNodesSym lit7 wp cert rest (R :: pre)
        | none => none
      else none

/-- **The symmetric fused checker**: one walk, then the packed root decision. -/
noncomputable def pCheckFuseSym {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) : Bool :=
  match pFuseNodesSym lit7 wp cert cert.nodes [] with
  | some (root :: _) => pSlackOk wp root
  | _ => false

/-- **Fold soundness of the symmetric fused walk.** -/
theorem pFuseNodesSym_sound {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ) :
    ∀ (nodes : List (NNode n)) (preP : List (PJet n)) (out : List (PJet n)),
      (∀ nd ∈ nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11) →
      (∀ A ∈ preP, wfP A) →
      pFuseNodesSym lit7P wp cert nodes preP = some out →
      ∃ zs : List (PJet n),
        out = zs.reverse ++ preP ∧
        (∀ A ∈ out, wfP A) ∧
        nliCheckTraceWithX lit7E cert (preP.map PJet.toJet)
          (nodes.zip (zs.map PJet.toJet)) = true
  | [], preP, out, _, hpre, hout => by
      simp only [pFuseNodesSym, Option.some.injEq] at hout
      subst hout
      exact ⟨[], by simp, hpre, by simp [nliCheckTraceWithX]⟩
  | nd :: rest, preP, out, hvocab, hpre, hout => by
      simp only [pFuseNodesSym] at hout
      split at hout
      · rename_i hkids
        split at hout
        · rename_i R hR
          split at hout
          · rename_i hneed
            split at hout
            · rename_i hwfB
              have hvocabNd : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 := hvocab nd (by simp)
              have hwfCond : pWfNeed nd = true → pjWfB R = true := fun _ => hwfB
              obtain ⟨Re, hRe, hcov, hwfRp⟩ := pRuleSym_sound lit7P lit7E hLit hwfLit cert wp
                hW hw preP hpre nd hR hwfCond hvocabNd
              have hnode : nliCheckNodeWithX lit7E cert (preP.map PJet.toJet) R.toJet nd = true := by
                unfold nliCheckNodeWithX
                rw [Bool.and_eq_true]
                refine ⟨?_, ?_⟩
                · have hk := pKidsOK_s1KidsOKX nd preP.length hvocabNd hkids
                  simpa only [List.length_map] using hk
                · rw [hRe]; exact hcov
              obtain ⟨zs, hout', hwf, htrace⟩ :=
                pFuseNodesSym_sound lit7P lit7E hLit hwfLit cert wp hW hw rest (R :: preP) out
                  (fun m hm => hvocab m (List.mem_cons_of_mem nd hm))
                  (fun A hA => by
                    rcases List.mem_cons.mp hA with rfl | hA
                    · exact hwfRp
                    · exact hpre A hA)
                  hout
              refine ⟨R :: zs, ?_, hwf, ?_⟩
              · rw [hout']
                simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
              · simp only [List.map_cons, List.zip_cons_cons, nliCheckTraceWithX, hnode,
                  Bool.true_and]
                exact htrace
            · cases hout
          · rename_i hneedf
            have hwfCond : pWfNeed nd = true → pjWfB R = true := fun h => absurd h hneedf
            have hvocabNd : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 := hvocab nd (by simp)
            obtain ⟨Re, hRe, hcov, hwfRp⟩ := pRuleSym_sound lit7P lit7E hLit hwfLit cert wp
              hW hw preP hpre nd hR hwfCond hvocabNd
            have hnode : nliCheckNodeWithX lit7E cert (preP.map PJet.toJet) R.toJet nd = true := by
              unfold nliCheckNodeWithX
              rw [Bool.and_eq_true]
              refine ⟨?_, ?_⟩
              · have hk := pKidsOK_s1KidsOKX nd preP.length hvocabNd hkids
                simpa only [List.length_map] using hk
              · rw [hRe]; exact hcov
            obtain ⟨zs, hout', hwf, htrace⟩ :=
              pFuseNodesSym_sound lit7P lit7E hLit hwfLit cert wp hW hw rest (R :: preP) out
                (fun m hm => hvocab m (List.mem_cons_of_mem nd hm))
                (fun A hA => by
                  rcases List.mem_cons.mp hA with rfl | hA
                  · exact hwfRp
                  · exact hpre A hA)
                hout
            refine ⟨R :: zs, ?_, hwf, ?_⟩
            · rw [hout']
              simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
            · simp only [List.map_cons, List.zip_cons_cons, nliCheckTraceWithX, hnode,
                Bool.true_and]
              exact htrace
        · cases hout
      · cases hout

/-- The symmetric fused walk preserves the accumulator length law. -/
theorem pFuseNodesSym_length {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) :
    ∀ (nodes : List (NNode n)) (preP : List (PJet n)) (out : List (PJet n)),
      pFuseNodesSym lit7 wp cert nodes preP = some out →
        out.length = nodes.length + preP.length
  | [], preP, out, h => by
      simp only [pFuseNodesSym, Option.some.injEq] at h
      subst h
      simp
  | nd :: rest, preP, out, h => by
      simp only [pFuseNodesSym] at h
      split at h
      · split at h
        · rename_i R hR
          split at h
          · split at h
            · have := pFuseNodesSym_length lit7 wp cert rest (R :: preP) out h
              simp only [List.length_cons] at this ⊢
              omega
            · cases h
          · have := pFuseNodesSym_length lit7 wp cert rest (R :: preP) out h
            simp only [List.length_cons] at this ⊢
            omega
        · cases h
      · cases h

/-- **`pCheckFuseSym` implies the unified declarative checker and the kit root
slack.** -/
theorem pCheckFuseSym_nliCheck {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11)
    (hcheck : pCheckFuseSym lit7P wp cert = true) :
    ∃ (root : PJet n) (rest : List (PJet n)),
      pFuseNodesSym lit7P wp cert cert.nodes [] = some (root :: rest) ∧
        nliCheckWithX lit7E ⟨cert, (root :: rest).map PJet.toJet⟩ = true ∧
        dSlackOk cert.wq root.toJet = true := by
  unfold pCheckFuseSym at hcheck
  generalize hfold : pFuseNodesSym lit7P wp cert cert.nodes [] = acc at hcheck
  cases acc with
  | none => simp at hcheck
  | some l =>
    cases l with
    | nil => simp at hcheck
    | cons root rest =>
      simp only [] at hcheck
      obtain ⟨zs, hout, hwf, htrace⟩ :=
        pFuseNodesSym_sound lit7P lit7E hLit hwfLit cert wp hW hw cert.nodes [] (root :: rest) hvocab
          (fun A hA => by simp at hA) hfold
      have hlen : (root :: rest).length = cert.nodes.length := by
        have h := pFuseNodesSym_length lit7P wp cert cert.nodes [] (root :: rest) hfold
        simpa using h
      refine ⟨root, rest, rfl, ?_, ?_⟩
      · unfold nliCheckWithX
        rw [Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · simp only [decide_eq_true_eq]
          simpa only [List.length_map] using hlen
        · have htr : (NliCert.mk cert ((root :: rest).map PJet.toJet)).trace
              = cert.nodes.zip (zs.map PJet.toJet) := by
            unfold NliCert.trace
            rw [hout]
            simp only [List.reverse_cons, List.map_append, List.map_reverse, List.reverse_reverse,
              List.map_cons, List.append_nil]
          rw [htr]
          exact htrace
      · exact pSlackOk_sound cert.wq wp root hW hw (hwf root (by simp)) hcheck

/-- **The semantic terminal of the symmetric fused checker.** -/
theorem pCheckFuseSym_validA {n : Nat} (L : Lit7 n)
    (lit7P : NNode n → Option (PJet n))
    (cert : NLICert n) (ctx : NLCtx cert) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, L.tab nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11)
    (hcheck : pCheckFuseSym lit7P wp cert = true)
    {r : SJet ctx.D ctx.c ctx.wQ} {rs : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold (sStepX L cert ctx) cert.nodes [] = some (r :: rs))
    (hD : ctx.D = (nliBox cert).toSet) :
    ∃ root : Jet n, ValidA r.f (nliBox cert) (nliData cert root) ∧
      dSlackOk cert.wq root = true := by
  obtain ⟨root, rest, hP, hck, hslack⟩ :=
    pCheckFuseSym_nliCheck lit7P L.tab hLit hwfLit cert wp hW hw hvocab hcheck
  have hck' : nliCheckWithX L.tab ⟨cert, (root :: rest).map PJet.toJet⟩ = true := hck
  refine ⟨root.toJet, ?_, ?_⟩
  · exact nliValidAWithX L ⟨cert, (root :: rest).map PJet.toJet⟩ ctx hck' rfl hfold hD
  · simpa only [PJet.toJet] using hslack

#print axioms pRuleSym
#print axioms pRuleSym_sound
#print axioms pFuseNodesSym_sound
#print axioms pCheckFuseSym_nliCheck
#print axioms pCheckFuseSym_validA

end Packed
end Kepler.Text.TaylorCert
