/-
Kepler.Text.TaylorCert.PackedFuseSymK2T — lane `t11-prulex-tag10-jet-w1`
(2026-12-08).  **K2 with the tight tag-10 branch.**

`PackedFuseSymK2.pRuleSymK2` leaves tag `10` to the landed
`PackedRuleX.pRuleXWith`, whose `pAtanJet` carries constant value/gradient/
Hessian brackets (`[-1,1]`/`[0,1]`/`[-1,1]`), which widens every tag-10 node's
output by O(1) and makes the fused terminal reject tag-10-bearing leaves whose
slack is below that width.  This module is the K2 mirror with tag `10`
dispatched to the tight jet `PackedJetSymT10.pAtanJetT` under the **same**
guard surface (`dAtanVOK` on the child value, `atanR ≤ 1` on the packed
`pVB`); every other tag is `pRuleSymK2` verbatim, so the K2 soundness
(`pRuleSymK2_sound`) covers them unchanged.

Components (all mirrors of `PackedFuseSymK2`):

* `pRuleSymK2T`: tag `10` tight branch, every other tag `pRuleSymK2`;
* `pRuleSymK2T_sound`: tag-10 case proved directly against `nliRuleWithX2`
  (mirror of the landed `PackedRuleX.pRuleX_sound` tag-10 case), the other
  tags delegated to `pRuleSymK2_sound`;
* `pFuseNodesSymK2T` / `pCheckFuseSymK2T` and their soundness chain
  (`pFuseNodesSymK2T_sound`, `pCheckFuseSymK2T_nliCheck`,
  `pCheckFuseSymK2T_validA`): the K2 walk/checker with the rule substituted;
* `pRuleSymK2T_classGuard` / `pRuleSymK2T_bandGuard`: the K2 class-guard
  extractions transported through the non-10 congruence.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no landed statement
or definition is modified (this file only adds definitions and lemmas).
-/
import Kepler.Text.TaylorCert.PackedFuseSymK2
import Kepler.Text.TaylorCert.PackedToNLI6FoldK2
import Kepler.Text.TaylorCert.PackedJetSymT10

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

/-! ## The rule -/

/-- **The K2 rule with the tight tag-10 branch**: tag `10` is `pAtanJetT`
under the landed tag-10 guard (`dAtanVOK` on the child value, `atanR ≤ 1` on
the packed `pVB`); every other tag is `pRuleSymK2`. -/
noncomputable def pRuleSymK2T {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) (pre : List (PJet n)) (nd : NNode n) :
    Option (PJet n) :=
  if nd.op = 10 then
    match idxGetG pre nd.a with
    | some A =>
      if NLI6.dAtanVOK A.toJet && (NLI6.atanR (pVB wp A).toQI).le dOne
      then some (pAtanJetT wp A) else none
    | none => none
  else pRuleSymK2 lit7 wp cert pre nd

/-- On non-tag-`10` nodes `pRuleSymK2T` agrees with `pRuleSymK2`. -/
theorem pRuleSymK2T_eq {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) (pre : List (PJet n)) (nd : NNode n)
    (h10 : ¬ (nd.op = 10)) :
    pRuleSymK2T lit7 wp cert pre nd = pRuleSymK2 lit7 wp cert pre nd := by
  rw [pRuleSymK2T, if_neg h10]

/-! ## Per-node dominance -/

/-- **Per-node dominance of the K2T rule** (tag-10 tight, others K2). -/
theorem pRuleSymK2T_sound {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (preP : List (PJet n))
    (hpre : ∀ A ∈ preP, wfP A)
    (nd : NNode n) {Rp : PJet n}
    (hR : pRuleSymK2T lit7P wp cert preP nd = some Rp)
    (hwfB : pWfNeed nd = true → pjWfB Rp = true)
    (hvocab : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12) :
    ∃ Re : Jet n,
      nliRuleWithX2 lit7E cert (preP.map PJet.toJet) nd = some Re ∧
        coversJet Rp.toJet Re = true ∧ wfP Rp := by
  by_cases h10 : nd.op = 10
  · -- tag 10: the tight jet
    rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
    simp only at h10
    subst h10
    rw [show pRuleSymK2T lit7P wp cert preP ⟨10, a, b, p0, p1, p2, p3, n0, n1, lit⟩
        = (match idxGetG preP a with
           | some A =>
             if NLI6.dAtanVOK A.toJet && (NLI6.atanR (pVB wp A).toQI).le dOne
             then some (pAtanJetT wp A) else none
           | none => none) from rfl] at hR
    cases hA : idxGetG preP a with
    | none => rw [hA] at hR; simp only at hR; cases hR
    | some A =>
      simp only [hA] at hR
      by_cases hOK : (NLI6.dAtanVOK A.toJet && (NLI6.atanR (pVB wp A).toQI).le dOne) = true
      · rw [if_pos hOK] at hR
        injection hR with hRp
        subst hRp
        obtain ⟨hVOK, hRVB⟩ := Bool.and_eq_true_iff.mp hOK
        have hRVBp : (NLI6.atanR (pVB wp A).toQI).toQ ≤ 1 := by
          have h := (toQ_le _ _).mp hRVB
          rwa [toQ_dOne] at h
        have hwfA : wfP A := hpre A (mem_of_idxGetG hA)
        have hVBcov : covers (pVB wp A).toQI (NLI6.dVB cert.wq A.toJet) = true :=
          covers_pVB_dom cert.wq wp A hW hw hwfA
        have hVBval : (NLI6.dVB cert.wq A.toJet).lo.toQ
            ≤ (NLI6.dVB cert.wq A.toJet).hi.toQ :=
          dVB_valid cert.wq A.toJet hw (wfJet_toJet A hwfA)
        have hRVB : (NLI6.atanR (NLI6.dVB cert.wq A.toJet)).toQ ≤ 1 :=
          le_trans (atanR_mono hVBcov hVBval) hRVBp
        have hFOK : NLI6.dAtanFOK (NLI6.dVB cert.wq A.toJet) = true := by
          rw [NLI6.dAtanFOK, Bool.and_eq_true]
          refine ⟨(toQ_le _ _).mpr hVBval, (toQ_le _ _).mpr ?_⟩
          rwa [toQ_dOne]
        have hA' : idxGetG (preP.map PJet.toJet) a = some A.toJet := by
          rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hA]; rfl
        have hOKex : NLI6.dAtanOK cert.wq A.toJet = true := by
          rw [NLI6.dAtanOK, Bool.and_eq_true]
          exact ⟨hVOK, hFOK⟩
        have hval : NLI6.evalStep cert (preP.map PJet.toJet)
            ⟨10, a, b, p0, p1, p2, p3, n0, n1, lit⟩
            = some (NLI6.dAtan cert.wq A.toJet) := by
          simp only [NLI6.evalStep, hA']
          rw [dif_pos hOKex]
        have h7 : ¬ (⟨10, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n).op = 7 := by simp
        have hok : s1TagOKX2 (⟨10, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
          simp [s1TagOKX2, Kepler.Text.TaylorCert.S1Trace.s1TagOKX]
        have hrule : nliRuleWithX2 lit7E cert (preP.map PJet.toJet)
            ⟨10, a, b, p0, p1, p2, p3, n0, n1, lit⟩
            = some (NLI6.dAtan cert.wq A.toJet) := by
          simp only [nliRuleWithX2, if_neg h7, if_pos hok, hval]
        exact ⟨NLI6.dAtan cert.wq A.toJet, hrule,
          coversJet_pAtanJetT cert.wq wp A hW hw hwfA hVOK hRVBp,
          wfP_pAtanJetT cert.wq wp A hW hw hwfA hVOK hRVBp⟩
      · rw [if_neg hOK] at hR
        cases hR
  · -- every other tag: the K2 rule
    rw [pRuleSymK2T_eq lit7P wp cert preP nd h10] at hR
    exact pRuleSymK2_sound lit7P lit7E hLit hwfLit cert wp hW hw preP hpre nd hR hwfB hvocab

/-! ## Class-guard extraction (tags 11/12 unchanged) -/

theorem pRuleSymK2T_classGuard {n : Nat} (lit7P : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) (preP : List (PJet n)) (nd : NNode n)
    {Rp : PJet n} (hR : pRuleSymK2T lit7P wp cert preP nd = some Rp)
    (h11 : nd.op = 11) (A : Jet n)
    (hA : idxGetG (preP.map PJet.toJet) nd.a = some A) :
    ((-1 : ℚ) < A.v.lo.toQ ∧ A.v.hi.toQ < 1) ∨ A.v.hi.toQ < -1 ∨ 1 < A.v.lo.toQ := by
  have h10 : ¬ (nd.op = 10) := by omega
  rw [pRuleSymK2T_eq lit7P wp cert preP nd h10] at hR
  exact pRuleSymK2_classGuard lit7P wp cert preP nd hR h11 A hA

theorem pRuleSymK2T_bandGuard {n : Nat} (lit7P : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) (preP : List (PJet n)) (nd : NNode n)
    {Rp : PJet n} (hR : pRuleSymK2T lit7P wp cert preP nd = some Rp)
    (h12 : nd.op = 12) (A : Jet n)
    (hA : idxGetG (preP.map PJet.toJet) nd.a = some A) :
    ((-1 : ℚ) < A.v.lo.toQ ∧ A.v.hi.toQ < -((4 : ℚ) / 5))
      ∨ (((4 : ℚ) / 5) < A.v.lo.toQ ∧ A.v.hi.toQ < 1) := by
  have h10 : ¬ (nd.op = 10) := by omega
  rw [pRuleSymK2T_eq lit7P wp cert preP nd h10] at hR
  exact pRuleSymK2_bandGuard lit7P wp cert preP nd hR h12 A hA

/-! ## The fused walk and checker -/

/-- The fused walk with the K2T rule. -/
noncomputable def pFuseNodesSymK2T {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) :
    List (NNode n) → List (PJet n) → Option (List (PJet n))
  | [], pre => some pre
  | nd :: rest, pre =>
      if pKidsOK pre.length nd then
        match pRuleSymK2T lit7 wp cert pre nd with
        | some R =>
          if pWfNeed nd then
            (if pjWfB R then pFuseNodesSymK2T lit7 wp cert rest (R :: pre) else none)
          else pFuseNodesSymK2T lit7 wp cert rest (R :: pre)
        | none => none
      else none

/-- The K2T fused checker: one walk, then the packed root decision. -/
noncomputable def pCheckFuseSymK2T {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) : Bool :=
  match pFuseNodesSymK2T lit7 wp cert cert.nodes [] with
  | some (root :: _) => pSlackOk wp root
  | _ => false

/-- Fold soundness of the K2T fused walk. -/
theorem pFuseNodesSymK2T_sound {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ) :
    ∀ (nodes : List (NNode n)) (preP : List (PJet n)) (out : List (PJet n)),
      (∀ nd ∈ nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12) →
      (∀ A ∈ preP, wfP A) →
      pFuseNodesSymK2T lit7P wp cert nodes preP = some out →
      ∃ zs : List (PJet n),
        out = zs.reverse ++ preP ∧
        (∀ A ∈ out, wfP A) ∧
        nliCheckTraceWithX2 lit7E cert (preP.map PJet.toJet)
          (nodes.zip (zs.map PJet.toJet)) = true
  | [], preP, out, _, hpre, hout => by
      simp only [pFuseNodesSymK2T, Option.some.injEq] at hout
      subst hout
      exact ⟨[], by simp, hpre, by simp [nliCheckTraceWithX2]⟩
  | nd :: rest, preP, out, hvocab, hpre, hout => by
      simp only [pFuseNodesSymK2T] at hout
      split at hout
      · rename_i hkids
        split at hout
        · rename_i R hR
          split at hout
          · rename_i hneed
            split at hout
            · rename_i hwfB
              have hvocabNd : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12 :=
                hvocab nd (by simp)
              have hwfCond : pWfNeed nd = true → pjWfB R = true := fun _ => hwfB
              obtain ⟨Re, hRe, hcov, hwfRp⟩ := pRuleSymK2T_sound lit7P lit7E hLit hwfLit
                cert wp hW hw preP hpre nd hR hwfCond hvocabNd
              have hnode : nliCheckNodeWithX2 lit7E cert (preP.map PJet.toJet) R.toJet nd
                  = true := by
                unfold nliCheckNodeWithX2
                rw [Bool.and_eq_true]
                refine ⟨?_, ?_⟩
                · have hk := pKidsOK_s1KidsOKX2 nd preP.length hvocabNd hkids
                  simpa only [List.length_map] using hk
                · rw [hRe]; exact hcov
              obtain ⟨zs, hout', hwf, htrace⟩ :=
                pFuseNodesSymK2T_sound lit7P lit7E hLit hwfLit cert wp hW hw rest
                  (R :: preP) out
                  (fun m hm => hvocab m (List.mem_cons_of_mem nd hm))
                  (fun A hA => by
                    rcases List.mem_cons.mp hA with rfl | hA
                    · exact hwfRp
                    · exact hpre A hA)
                  hout
              refine ⟨R :: zs, ?_, hwf, ?_⟩
              · rw [hout']
                simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
              · simp only [List.map_cons, List.zip_cons_cons, nliCheckTraceWithX2, hnode,
                  Bool.true_and]
                exact htrace
            · cases hout
          · rename_i hneedf
            have hwfCond : pWfNeed nd = true → pjWfB R = true := fun h => absurd h hneedf
            have hvocabNd : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12 :=
              hvocab nd (by simp)
            obtain ⟨Re, hRe, hcov, hwfRp⟩ := pRuleSymK2T_sound lit7P lit7E hLit hwfLit
              cert wp hW hw preP hpre nd hR hwfCond hvocabNd
            have hnode : nliCheckNodeWithX2 lit7E cert (preP.map PJet.toJet) R.toJet nd
                = true := by
              unfold nliCheckNodeWithX2
              rw [Bool.and_eq_true]
              refine ⟨?_, ?_⟩
              · have hk := pKidsOK_s1KidsOKX2 nd preP.length hvocabNd hkids
                simpa only [List.length_map] using hk
              · rw [hRe]; exact hcov
            obtain ⟨zs, hout', hwf, htrace⟩ :=
              pFuseNodesSymK2T_sound lit7P lit7E hLit hwfLit cert wp hW hw rest
                (R :: preP) out
                (fun m hm => hvocab m (List.mem_cons_of_mem nd hm))
                (fun A hA => by
                  rcases List.mem_cons.mp hA with rfl | hA
                  · exact hwfRp
                  · exact hpre A hA)
                hout
            refine ⟨R :: zs, ?_, hwf, ?_⟩
            · rw [hout']
              simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
            · simp only [List.map_cons, List.zip_cons_cons, nliCheckTraceWithX2, hnode,
                Bool.true_and]
              exact htrace
        · cases hout
      · cases hout

/-- The K2T fused walk preserves the accumulator length law. -/
theorem pFuseNodesSymK2T_length {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) :
    ∀ (nodes : List (NNode n)) (preP : List (PJet n)) (out : List (PJet n)),
      pFuseNodesSymK2T lit7 wp cert nodes preP = some out →
        out.length = nodes.length + preP.length
  | [], preP, out, h => by
      simp only [pFuseNodesSymK2T, Option.some.injEq] at h
      subst h
      simp
  | nd :: rest, preP, out, h => by
      simp only [pFuseNodesSymK2T] at h
      split at h
      · split at h
        · rename_i R hR
          split at h
          · split at h
            · have := pFuseNodesSymK2T_length lit7 wp cert rest (R :: preP) out h
              simp only [List.length_cons] at this ⊢
              omega
            · cases h
          · have := pFuseNodesSymK2T_length lit7 wp cert rest (R :: preP) out h
            simp only [List.length_cons] at this ⊢
            omega
        · cases h
      · cases h

/-- **`pCheckFuseSymK2T` implies the unified declarative checker and the kit
root slack.** -/
theorem pCheckFuseSymK2T_nliCheck {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12)
    (hcheck : pCheckFuseSymK2T lit7P wp cert = true) :
    ∃ (root : PJet n) (rest : List (PJet n)),
      pFuseNodesSymK2T lit7P wp cert cert.nodes [] = some (root :: rest) ∧
        nliCheckWithX2 lit7E ⟨cert, (root :: rest).map PJet.toJet⟩ = true ∧
        dSlackOk cert.wq root.toJet = true := by
  unfold pCheckFuseSymK2T at hcheck
  generalize hfold : pFuseNodesSymK2T lit7P wp cert cert.nodes [] = acc at hcheck
  cases acc with
  | none => simp at hcheck
  | some l =>
    cases l with
    | nil => simp at hcheck
    | cons root rest =>
      simp only [] at hcheck
      obtain ⟨zs, hout, hwf, htrace⟩ :=
        pFuseNodesSymK2T_sound lit7P lit7E hLit hwfLit cert wp hW hw cert.nodes []
          (root :: rest) hvocab
          (fun A hA => by simp at hA) hfold
      have hlen : (root :: rest).length = cert.nodes.length := by
        have h := pFuseNodesSymK2T_length lit7P wp cert cert.nodes [] (root :: rest) hfold
        simpa using h
      refine ⟨root, rest, rfl, ?_, ?_⟩
      · unfold nliCheckWithX2
        rw [Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · simp only [decide_eq_true_eq]
          simpa only [List.length_map] using hlen
        · have htr : (NliCert.mk cert ((root :: rest).map PJet.toJet)).trace
              = cert.nodes.zip (zs.map PJet.toJet) := by
            unfold NliCert.trace
            rw [hout]
            simp only [List.reverse_cons, List.map_append, List.map_reverse,
              List.reverse_reverse, List.map_cons, List.append_nil]
          rw [htr]
          exact htrace
      · exact pSlackOk_sound cert.wq wp root hW hw (hwf root (by simp)) hcheck

/-- **The semantic terminal of the K2T fused checker.** -/
theorem pCheckFuseSymK2T_validA {n : Nat} (L : Lit7 n)
    (lit7P : NNode n → Option (PJet n))
    (cert : NLICert n) (ctx : NLCtx cert) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, L.tab nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12)
    (hcheck : pCheckFuseSymK2T lit7P wp cert = true)
    {r : SJet ctx.D ctx.c ctx.wQ} {rs : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold (sStepX L cert ctx) cert.nodes [] = some (r :: rs))
    (hD : ctx.D = (nliBox cert).toSet) :
    ∃ root : Jet n, ValidA r.f (nliBox cert) (nliData cert root) ∧
      dSlackOk cert.wq root = true := by
  obtain ⟨root, rest, hP, hck, hslack⟩ :=
    pCheckFuseSymK2T_nliCheck lit7P L.tab hLit hwfLit cert wp hW hw hvocab hcheck
  have hck' : nliCheckWithX2 L.tab ⟨cert, (root :: rest).map PJet.toJet⟩ = true := hck
  refine ⟨root.toJet, ?_, ?_⟩
  · exact nliValidAWithX2 L ⟨cert, (root :: rest).map PJet.toJet⟩ ctx hck' rfl hfold hD
  · simpa only [PJet.toJet] using hslack

#print axioms pRuleSymK2T_eq
#print axioms pRuleSymK2T_sound
#print axioms pRuleSymK2T_classGuard
#print axioms pRuleSymK2T_bandGuard
#print axioms pFuseNodesSymK2T_sound
#print axioms pCheckFuseSymK2T_nliCheck
#print axioms pCheckFuseSymK2T_validA

end Packed
end Kepler.Text.TaylorCert
