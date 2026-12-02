/-
Kepler.Text.TaylorCert.PackedRuleX — lane `packed-ops-ext-w1` (2026-12-03).

**The packed rule with `inv`/`sqrt`/`atan` evaluated in packed arithmetic.**

`pRuleXWith` is `PackedRule.pRuleWith` with three extra packed cases:

* tag `5`: `pInvJet`, guarded by `dInvOK` on the child value and on the packed
  `pVB` (both cheap sign tests on `Int` endpoints);
* tag `6`: `pSqrtJet`, guarded by the kit's `dSqrtOK` on the child value and on
  the packed `pVB`, plus the grid sign tests `pScaleTwoOK`/`pScaleTwoPOK` on
  the declared brackets and the packed `pVB`;
* tag `10`: `pAtanJet`, guarded by `dAtanVOK` on the child value (identical
  image) and `atanR ≤ 1` on the packed `pVB`.

Every other tag is dispatched to `pRuleWith` verbatim (`rfl`), so the landed
per-node soundness proof (`PackedCheck.pRuleWith_sound`) covers them unchanged;
only the three new tags need the domination lemmas of `PackedJetX`.

`pCheckX` is the same forward-walk checker as `PackedCheck.pCheck`, with
`pRuleXWith` in place of `pRuleWith`, and `pCheckX_nliCheck` is the same fold
reduction (declared hints = the exact images of the packed fold).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxHeartbeats` is
elaboration-only.
-/
import Kepler.Text.TaylorCert.PackedJetX
import Kepler.Text.TaylorCert.PackedCheck

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Int
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI roundQI toQ_le toQ_lt toQ_add toQ_sub toQ_neg toQ_mul
   dZero dOne dTwo dZeroI dInvOK dSqrtOK dSqrtOK_sound dPos dNeg toQ_dOne)
open Kepler.Text.TaylorSecond.NLI6
  (Jet Jet.eL NNode NLICert NLCtx SJet Fold evalStep dRat dCoordK dZeroJet dAdd dSub dMul
   dInv dSqrt dAtan dAtanVOK dAtanFOK dVB dPB idxGetG)
open Kepler.Text.TaylorCert.S1Trace (coversJet covers_refl s1TagOK s1KidsOK)
open Kepler.Text.TaylorCert.NliKit

set_option autoImplicit false

/-! ## The rule -/

/-- **The packed rule** (tags `5`/`6`/`10` in packed arithmetic; every other tag
is the landed `pRuleWith`). -/
noncomputable def pRuleXWith {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) (pre : List (PJet n)) (nd : NNode n) :
    Option (PJet n) :=
  match nd.op with
  | 5 => match idxGetG pre nd.a with
         | some A =>
           if _han : dInvOK A.toJet.v && dInvOK (pVB wp A).toQI
           then some (pInvJet wp A) else none
         | none => none
  | 6 => match idxGetG pre nd.a with
          | some A =>
            if _h1 : dSqrtOK A.toJet.v ⟨nd.p0, nd.p1⟩
                 && dSqrtOK (pVB wp A).toQI ⟨nd.p2, nd.p3⟩
            then
              if _h2 : pScaleTwoOK ⟨nd.p0, nd.p1⟩
                   && pScaleTwoOK ⟨nd.p2, nd.p3⟩
                   && pScaleTwoPOK (pVB wp A)
              then some (pSqrtJet wp ⟨nd.p0, nd.p1⟩ ⟨nd.p2, nd.p3⟩ A) else none
            else none
          | none => none
  | 10 => match idxGetG pre nd.a with
          | some A =>
            if _hOK : dAtanVOK A.toJet && (NLI6.atanR (pVB wp A).toQI).le dOne
            then some (pAtanJet wp A) else none
          | none => none
  | _ => pRuleWith lit7 wp cert pre nd

/-- The packed fold with the extended rule. -/
noncomputable def pFoldXWith {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) (pre : List (PJet n))
    (nodes : List (NNode n)) : Option (List (PJet n)) :=
  Fold (pRuleXWith lit7 wp cert) nodes pre

/-- **The checker** (recompute mode, extended rule). -/
noncomputable def pCheckNodesX {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) : List (NNode n) → List (PJet n) → Bool
  | [], _ => true
  | nd :: rest, pre =>
      pKidsOK pre.length nd &&
        (match pRuleXWith lit7 wp cert pre nd with
         | some R =>
           (if pWfNeed nd then pjWfB R else true) && pCheckNodesX lit7 wp cert rest (R :: pre)
         | none => false)

/-- The checker on a certificate DAG. -/
noncomputable def pCheckX {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) : Bool :=
  pCheckNodesX lit7 wp cert cert.nodes []

/-! ## Per-node soundness -/

/-- **Per-node dominance of the extended packed rule.** -/
theorem pRuleX_sound {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (preP : List (PJet n))
    (hpre : ∀ A ∈ preP, wfP A)
    (nd : NNode n) {Rp : PJet n}
    (hR : pRuleXWith lit7P wp cert preP nd = some Rp)
    (hwfB : pWfNeed nd = true → pjWfB Rp = true)
    (hvocab : s1TagOK nd = true ∨ nd.op = 7) :
    ∃ Re : Jet n,
      nliRuleWith lit7E cert (preP.map PJet.toJet) nd = some Re ∧
        coversJet Rp.toJet Re = true ∧ wfP Rp := by
  have hlt : nd.op ≤ 10 := by
    rcases hvocab with h | h
    · simp only [s1TagOK, Bool.or_eq_true, decide_eq_true_eq] at h; omega
    · omega
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  simp only at hlt hvocab ⊢
  interval_cases op
  · -- tag 0
    exact pRuleWith_sound lit7P lit7E hLit hwfLit cert wp hW hw preP hpre
      ⟨0, a, b, p0, p1, p2, p3, n0, n1, lit⟩ hR hwfB hvocab
  · exact pRuleWith_sound lit7P lit7E hLit hwfLit cert wp hW hw preP hpre
      ⟨1, a, b, p0, p1, p2, p3, n0, n1, lit⟩ hR hwfB hvocab
  · exact pRuleWith_sound lit7P lit7E hLit hwfLit cert wp hW hw preP hpre
      ⟨2, a, b, p0, p1, p2, p3, n0, n1, lit⟩ hR hwfB hvocab
  · exact pRuleWith_sound lit7P lit7E hLit hwfLit cert wp hW hw preP hpre
      ⟨3, a, b, p0, p1, p2, p3, n0, n1, lit⟩ hR hwfB hvocab
  · exact pRuleWith_sound lit7P lit7E hLit hwfLit cert wp hW hw preP hpre
      ⟨4, a, b, p0, p1, p2, p3, n0, n1, lit⟩ hR hwfB hvocab
  · -- tag 5: inv (packed)
    simp only [pRuleXWith] at hR
    cases hA : idxGetG preP a with
    | none => rw [hA] at hR; cases hR
    | some A =>
      simp only [hA] at hR
      by_cases han : dInvOK A.toJet.v && dInvOK (pVB wp A).toQI
      · rw [dif_pos han] at hR
        injection hR with hRp
        subst hRp
        obtain ⟨han1, han2⟩ := Bool.and_eq_true_iff.mp han
        have hwfA : wfP A := hpre A (mem_of_idxGetG hA)
        have hVBcov : covers (pVB wp A).toQI (NLI6.dVB cert.wq A.toJet) = true :=
          covers_pVB_dom cert.wq wp A hW hw hwfA
        have hanVB : dInvOK (NLI6.dVB cert.wq A.toJet) = true := dInvOK_mono hVBcov han2
        have hA' : idxGetG (preP.map PJet.toJet) a = some A.toJet := by
          rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hA]; rfl
        have hEx : evalStep cert (preP.map PJet.toJet)
            ⟨5, a, b, p0, p1, p2, p3, n0, n1, lit⟩ = some (NLI6.dInv cert.wq A.toJet) := by
          simp only [evalStep, hA']
          rw [dif_pos (show dInvOK A.toJet.v && dInvOK (NLI6.dVB cert.wq A.toJet) by
            rw [Bool.and_eq_true]; exact ⟨han1, hanVB⟩)]
        refine ⟨NLI6.dInv cert.wq A.toJet, ?_,
          coversJet_pInvJet cert.wq wp A hW hw hwfA han1 han2, wfP_pInvJet wp A hwfA⟩
        rw [nliRuleWith_eval lit7E cert (preP.map PJet.toJet)
          ⟨5, a, b, p0, p1, p2, p3, n0, n1, lit⟩ (by simp) (by rfl)]
        exact hEx
      · rw [dif_neg han] at hR
        cases hR
  · -- tag 6: sqrt (packed)
    simp only [pRuleXWith] at hR
    cases hA : idxGetG preP a with
    | none => rw [hA] at hR; cases hR
    | some A =>
      simp only [hA] at hR
      by_cases h1 : dSqrtOK A.toJet.v ⟨p0, p1⟩ && dSqrtOK (pVB wp A).toQI ⟨p2, p3⟩
      · by_cases h2 : pScaleTwoOK ⟨p0, p1⟩ && pScaleTwoOK ⟨p2, p3⟩ && pScaleTwoPOK (pVB wp A)
        · rw [dif_pos h1, dif_pos h2] at hR
          injection hR with hRp
          subst hRp
          obtain ⟨han1, han2⟩ := Bool.and_eq_true_iff.mp h1
          obtain ⟨h12, hok3⟩ := Bool.and_eq_true_iff.mp h2
          obtain ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp h12
          have hwfA : wfP A := hpre A (mem_of_idxGetG hA)
          have hVBcov : covers (pVB wp A).toQI (NLI6.dVB cert.wq A.toJet) = true :=
            covers_pVB_dom cert.wq wp A hW hw hwfA
          have hanVB : dSqrtOK (NLI6.dVB cert.wq A.toJet) ⟨p2, p3⟩ = true := by
            have hvf : (NLI6.dVB cert.wq A.toJet).lo.toQ ≤ (NLI6.dVB cert.wq A.toJet).hi.toQ :=
              dVB_valid cert.wq A.toJet hw (wfJet_toJet A hwfA)
            exact dSqrtOK_mono hVBcov hvf han2
          have hA' : idxGetG (preP.map PJet.toJet) a = some A.toJet := by
            rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hA]; rfl
          have hEx : evalStep cert (preP.map PJet.toJet)
              ⟨6, a, b, p0, p1, p2, p3, n0, n1, lit⟩
              = some (NLI6.dSqrt cert.wq ⟨p0, p1⟩ ⟨p2, p3⟩ A.toJet) := by
            simp only [evalStep, hA']
            rw [dif_pos (show dSqrtOK A.toJet.v ⟨p0, p1⟩
                && dSqrtOK (NLI6.dVB cert.wq A.toJet) ⟨p2, p3⟩ by
              rw [Bool.and_eq_true]; exact ⟨han1, hanVB⟩)]
          refine ⟨NLI6.dSqrt cert.wq ⟨p0, p1⟩ ⟨p2, p3⟩ A.toJet, ?_,
            coversJet_pSqrtJet cert.wq wp ⟨p0, p1⟩ ⟨p2, p3⟩ A hW hw hwfA
              (dSqrtOK_sound han1).Vlo_hi (dSqrtOK_sound hanVB).Vlo_hi hok1 hok2 hok3,
            wfP_pSqrtJet wp ⟨p0, p1⟩ ⟨p2, p3⟩ A (dSqrtOK_sound han1).Vlo_hi⟩
          rw [nliRuleWith_eval lit7E cert (preP.map PJet.toJet)
            ⟨6, a, b, p0, p1, p2, p3, n0, n1, lit⟩ (by simp) (by rfl)]
          exact hEx
        · rw [dif_pos h1, dif_neg h2] at hR
          cases hR
      · rw [dif_neg h1] at hR
        cases hR
  · -- tag 7
    exact pRuleWith_sound lit7P lit7E hLit hwfLit cert wp hW hw preP hpre
      ⟨7, a, b, p0, p1, p2, p3, n0, n1, lit⟩ hR hwfB hvocab
  · -- tag 8: outside the S1 vocabulary
    exfalso
    rcases hvocab with hh | hh
    · rw [show s1TagOK (⟨8, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = false from rfl] at hh
      exact Bool.false_ne_true hh
    · exact absurd hh (by decide)
  · -- tag 9
    exfalso
    rcases hvocab with hh | hh
    · rw [show s1TagOK (⟨9, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = false from rfl] at hh
      exact Bool.false_ne_true hh
    · exact absurd hh (by decide)
  · -- tag 10: atan (packed)
    simp only [pRuleXWith] at hR
    cases hA : idxGetG preP a with
    | none => rw [hA] at hR; cases hR
    | some A =>
      simp only [hA] at hR
      by_cases hOK : dAtanVOK A.toJet && (NLI6.atanR (pVB wp A).toQI).le dOne
      · rw [dif_pos hOK] at hR
        injection hR with hRp
        subst hRp
        obtain ⟨hVOK, hRpVB⟩ := Bool.and_eq_true_iff.mp hOK
        have hRVBp : (NLI6.atanR (pVB wp A).toQI).toQ ≤ 1 := by
          have h := (toQ_le _ _).mp hRpVB
          rwa [toQ_dOne] at h
        have hwfA : wfP A := hpre A (mem_of_idxGetG hA)
        have hVBcov : covers (pVB wp A).toQI (NLI6.dVB cert.wq A.toJet) = true :=
          covers_pVB_dom cert.wq wp A hW hw hwfA
        have hVBval : (NLI6.dVB cert.wq A.toJet).lo.toQ ≤ (NLI6.dVB cert.wq A.toJet).hi.toQ :=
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
        have hEx : evalStep cert (preP.map PJet.toJet)
            ⟨10, a, b, p0, p1, p2, p3, n0, n1, lit⟩ = some (NLI6.dAtan cert.wq A.toJet) := by
          simp only [evalStep, hA']
          rw [dif_pos hOKex]
        refine ⟨NLI6.dAtan cert.wq A.toJet, ?_,
          coversJet_pAtanJet cert.wq wp A hW hw hwfA hVOK hRVBp, wfP_pAtanJet wp A⟩
        rw [nliRuleWith_eval lit7E cert (preP.map PJet.toJet)
          ⟨10, a, b, p0, p1, p2, p3, n0, n1, lit⟩ (by simp) (by rfl)]
        exact hEx
      · rw [dif_neg hOK] at hR
        cases hR

/-! ## Fold reduction -/

/-- **The packed forward walk is a valid declarative trace** (extended rule). -/
theorem pCheckNodesX_soundWith {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ) :
    ∀ (nodes : List (NNode n)) (preP : List (PJet n)),
      (∀ nd ∈ nodes, s1TagOK nd = true ∨ nd.op = 7) →
      (∀ A ∈ preP, wfP A) →
      pCheckNodesX lit7P wp cert nodes preP = true →
      ∃ outP zs : List (PJet n),
        Fold (pRuleXWith lit7P wp cert) nodes preP = some outP ∧
        outP = zs.reverse ++ preP ∧
        (∀ A ∈ outP, wfP A) ∧
        nliCheckTraceWith lit7E cert (preP.map PJet.toJet)
          (nodes.zip (zs.map PJet.toJet)) = true
  | [], preP, _, hpre, _ => by
      exact ⟨preP, [], by simp [Fold], by simp, hpre, by simp [nliCheckTraceWith]⟩
  | nd :: rest, preP, hvocab, hpre, hcheck => by
      simp only [pCheckNodesX] at hcheck
      rw [Bool.and_eq_true] at hcheck
      obtain ⟨hkids, hrest⟩ := hcheck
      cases hR : pRuleXWith lit7P wp cert preP nd with
      | none => rw [hR] at hrest; cases hrest
      | some Rp =>
        rw [hR] at hrest
        rw [Bool.and_eq_true] at hrest
        obtain ⟨hwfB, hrest⟩ := hrest
        have hvocabNd : s1TagOK nd = true ∨ nd.op = 7 := hvocab nd (by simp)
        obtain ⟨Re, hRe, hcov, hwfRp⟩ := pRuleX_sound lit7P lit7E hLit hwfLit cert wp hW hw
          preP hpre nd hR (fun h => by rw [if_pos h] at hwfB; exact hwfB) hvocabNd
        have hnode : nliCheckNodeWith lit7E cert (preP.map PJet.toJet) Rp.toJet nd = true := by
          unfold nliCheckNodeWith
          rw [Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · have hk := pKidsOK_s1KidsOK nd preP.length hvocabNd hkids
            simpa only [List.length_map] using hk
          · rw [hRe]; exact hcov
        obtain ⟨outP, zs, hfold, hout, hwf, htrace⟩ :=
          pCheckNodesX_soundWith lit7P lit7E hLit hwfLit cert wp hW hw rest (Rp :: preP)
            (fun m hm => hvocab m (List.mem_cons_of_mem nd hm))
            (fun A hA => by
              rcases List.mem_cons.mp hA with rfl | hA
              · exact hwfRp
              · exact hpre A hA)
            hrest
        refine ⟨outP, Rp :: zs, ?_, ?_, hwf, ?_⟩
        · simp only [Fold, hR]; exact hfold
        · rw [hout]
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        · simp only [List.map_cons, List.zip_cons_cons, nliCheckTraceWith, hnode, Bool.true_and]
          exact htrace

/-- **`pCheckX` implies the exact `nliCheckWith`** on the packed recomputation. -/
theorem pCheckX_nliCheck {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7)
    (hcheck : pCheckX lit7P wp cert = true) :
    ∃ outP : List (PJet n),
      pFoldXWith lit7P wp cert [] cert.nodes = some outP ∧
        nliCheckWith lit7E ⟨cert, outP.map PJet.toJet⟩ = true := by
  unfold pCheckX at hcheck
  obtain ⟨outP, zs, hfold, hout, hwf, htrace⟩ :=
    pCheckNodesX_soundWith lit7P lit7E hLit hwfLit cert wp hW hw cert.nodes [] hvocab
      (fun A hA => by simp at hA) hcheck
  have hlen : (outP.map PJet.toJet).length = cert.nodes.length := by
    rw [List.length_map, hout, List.append_nil, List.length_reverse]
    have h := S1Trace.Fold_length (pRuleXWith lit7P wp cert) cert.nodes [] outP hfold
    rw [hout] at h
    simpa using h
  refine ⟨outP, hfold, ?_⟩
  unfold nliCheckWith
  rw [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · simp only [decide_eq_true_eq]
    exact hlen
  · have htr : (NliCert.mk cert (outP.map PJet.toJet)).trace
        = cert.nodes.zip (zs.map PJet.toJet) := by
      unfold NliCert.trace
      rw [show outP = zs.reverse by rw [hout]; simp]
      simp only [List.map_reverse, List.reverse_reverse]
    rw [htr]
    exact htrace

#print axioms pRuleX_sound
#print axioms pCheckNodesX_soundWith
#print axioms pCheckX_nliCheck

end Packed
end Kepler.Text.TaylorCert
