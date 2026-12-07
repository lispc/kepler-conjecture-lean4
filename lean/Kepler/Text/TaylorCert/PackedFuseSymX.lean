/-
Kepler.Text.TaylorCert.PackedFuseSymX — lane `t11-222-perfopt-w1` (2026-12-07).

**The symmetric fused checker with `mulS` on every expensive tag.**

`PackedFuseSym.pRuleSym` replaces tag `4` by `pMulJetS` (sign-dispatched
products + symmetric Hessian) but leaves tags `5` (inv), `6` (sqrt) and `11`
(atan) on the landed jets, whose Hessian channels use the four-corner
`PQI.mul`.  This module is `PackedFuseSym` with those three tags replaced by
their `mulS` mirrors (`PackedJetSymX.pInvJetS` / `pSqrtJetS` /
`pAtanNativeJetTS`), which produce the *same* intervals on valid inputs.

Every other component is the landed one:

* tag `4`: `pMulJetS` (`PackedJetSym`);
* every other tag: `PackedRuleXWide.pRuleXWith` verbatim;
* visitor: `pKidsOK` / `pWfNeed`;
* terminal: `PackedFusePack.pSlackOk`.

The soundness chain is `PackedFuseSym`'s with the rule and walk names
substituted (`pRuleSymX_sound` = the tag-11 branch + tag-4 branch + the two new
tag-5/6 branches with `coversJet_pInvJetS` / `coversJet_pSqrtJetS` +
`pRuleX_soundW` for everything else), ending in the same semantic terminal
shape as `pCheckFuseSym_validA`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no landed statement or
definition is modified (this file only adds definitions and lemmas).
-/
import Kepler.Text.TaylorCert.PackedJetSymX
import Kepler.Text.TaylorCert.PackedFuseSym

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

/-- **The symmetric product rule with `mulS` everywhere**: tag `11` is
`pAtanNativeJetTS` (guarded by `pAtanValOK`), tag `4` is `pMulJetS`, tags `5`
and `6` are `pInvJetS` / `pSqrtJetS` under the landed guards; every other tag is
`pRuleXWith`. -/
noncomputable def pRuleSymX {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) (pre : List (PJet n)) (nd : NNode n) :
    Option (PJet n) :=
  if nd.op = 11 then
    match idxGetG pre nd.a with
    | some A => if pAtanValOK A.v then some (pAtanNativeJetTS wp A) else none
    | none => none
  else if nd.op = 4 then
    match idxGetG pre nd.a, idxGetG pre nd.b with
    | some A, some B => some (pMulJetS wp A B)
    | _, _ => none
  else if nd.op = 5 then
    match idxGetG pre nd.a with
    | some A =>
      if dInvOK A.toJet.v && dInvOK (pVB wp A).toQI
      then some (pInvJetS wp A) else none
    | none => none
  else if nd.op = 6 then
    match idxGetG pre nd.a with
    | some A =>
      if dSqrtOK A.toJet.v ⟨nd.p0, nd.p1⟩
           && dSqrtOK (pVB wp A).toQI ⟨nd.p2, nd.p3⟩
      then
        (if pScaleTwoOK ⟨nd.p0, nd.p1⟩
             && pScaleTwoOK ⟨nd.p2, nd.p3⟩
             && pScaleTwoPOK (pVB wp A)
         then some (pSqrtJetS wp ⟨nd.p0, nd.p1⟩ ⟨nd.p2, nd.p3⟩ A) else none)
      else none
    | none => none
  else pRuleXWith lit7 wp cert pre nd

/-- **Per-node dominance of the extended symmetric rule.** -/
theorem pRuleSymX_sound {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (preP : List (PJet n))
    (hpre : ∀ A ∈ preP, wfP A)
    (nd : NNode n) {Rp : PJet n}
    (hR : pRuleSymX lit7P wp cert preP nd = some Rp)
    (hwfB : pWfNeed nd = true → pjWfB Rp = true)
    (hvocab : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11) :
    ∃ Re : Jet n,
      nliRuleWithX lit7E cert (preP.map PJet.toJet) nd = some Re ∧
        coversJet Rp.toJet Re = true ∧ wfP Rp := by
  by_cases h11 : nd.op = 11
  · rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
    simp only at h11
    subst h11
    rw [show pRuleSymX lit7P wp cert preP ⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩
        = (match idxGetG preP a with
           | some A => if pAtanValOK A.v then some (pAtanNativeJetTS wp A) else none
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
        exact ⟨NLI6.dAtanWide cert.wq A.toJet, hrule,
          coversJet_pAtanNativeJetTS cert.wq wp A hW hw hwfA hOK,
          wfP_pAtanNativeJetTS cert.wq wp A hW hw hwfA hOK⟩
      · rw [if_neg hOK] at hR
        cases hR
  · by_cases h4 : nd.op = 4
    · rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
      simp only at h4
      subst h4
      rw [show pRuleSymX lit7P wp cert preP ⟨4, a, b, p0, p1, p2, p3, n0, n1, lit⟩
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
    · by_cases h5 : nd.op = 5
      · rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
        simp only at h5
        subst h5
        rw [show pRuleSymX lit7P wp cert preP ⟨5, a, b, p0, p1, p2, p3, n0, n1, lit⟩
            = (match idxGetG preP a with
               | some A =>
                 if dInvOK A.toJet.v && dInvOK (pVB wp A).toQI
                 then some (pInvJetS wp A) else none
               | none => none) from rfl] at hR
        cases hA : idxGetG preP a with
        | none => rw [hA] at hR; simp only at hR; cases hR
        | some A =>
          simp only [hA] at hR
          by_cases hg : (dInvOK A.toJet.v && dInvOK (pVB wp A).toQI) = true
          · rw [if_pos hg] at hR
            injection hR with hRp
            subst hRp
            have h1 : dInvOK A.toJet.v = true := (Bool.and_eq_true_iff.mp hg).1
            have h2 : dInvOK (pVB wp A).toQI = true := (Bool.and_eq_true_iff.mp hg).2
            have hwfA : wfP A := hpre A (mem_of_idxGetG hA)
            have hA' : idxGetG (preP.map PJet.toJet) a = some A.toJet := by
              rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hA]; rfl
            have hcov := covers_pVB_dom cert.wq wp A hW hw hwfA
            have h2' : dInvOK (NLI6.dVB cert.wq A.toJet) = true := dInvOK_mono hcov h2
            have hg' : (dInvOK A.toJet.v && dInvOK (NLI6.dVB cert.wq A.toJet)) = true := by
              rw [h1, h2']; rfl
            have hval : evalStep cert (preP.map PJet.toJet)
                ⟨5, a, b, p0, p1, p2, p3, n0, n1, lit⟩
                = some (NLI6.dInv cert.wq A.toJet) := by
              simp only [NLI6.evalStep, hA']
              rw [dif_pos hg']
            have h7 : ¬ (⟨5, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n).op = 7 := by simp
            have hok : s1TagOKX (⟨5, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
              simp [s1TagOKX]
            have hrule : nliRuleWithX lit7E cert (preP.map PJet.toJet)
                ⟨5, a, b, p0, p1, p2, p3, n0, n1, lit⟩
                = some (NLI6.dInv cert.wq A.toJet) := by
              simp only [nliRuleWithX, if_neg h7, if_pos hok, hval]
            exact ⟨NLI6.dInv cert.wq A.toJet, hrule,
              coversJet_pInvJetS cert.wq wp A hW hw hwfA h1 h2,
              wfP_pInvJetS cert.wq wp A hW hw hwfA⟩
          · rw [if_neg hg] at hR; cases hR
      · by_cases h6 : nd.op = 6
        · rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
          simp only at h6
          subst h6
          rw [show pRuleSymX lit7P wp cert preP ⟨6, a, b, p0, p1, p2, p3, n0, n1, lit⟩
              = (match idxGetG preP a with
                 | some A =>
                   if dSqrtOK A.toJet.v ⟨p0, p1⟩
                        && dSqrtOK (pVB wp A).toQI ⟨p2, p3⟩
                   then
                     (if pScaleTwoOK ⟨p0, p1⟩ && pScaleTwoOK ⟨p2, p3⟩
                          && pScaleTwoPOK (pVB wp A)
                      then some (pSqrtJetS wp ⟨p0, p1⟩ ⟨p2, p3⟩ A) else none)
                   else none
                 | none => none) from rfl] at hR
          cases hA : idxGetG preP a with
          | none => rw [hA] at hR; simp only at hR; cases hR
          | some A =>
            simp only [hA] at hR
            by_cases hg1 : (dSqrtOK A.toJet.v ⟨p0, p1⟩
                && dSqrtOK (pVB wp A).toQI ⟨p2, p3⟩) = true
            · rw [if_pos hg1] at hR
              by_cases hg2 : (pScaleTwoOK ⟨p0, p1⟩ && pScaleTwoOK ⟨p2, p3⟩
                  && pScaleTwoPOK (pVB wp A)) = true
              · rw [if_pos hg2] at hR
                injection hR with hRp
                subst hRp
                have h1 : dSqrtOK A.toJet.v ⟨p0, p1⟩ = true := (Bool.and_eq_true_iff.mp hg1).1
                have h2 : dSqrtOK (pVB wp A).toQI ⟨p2, p3⟩ = true := (Bool.and_eq_true_iff.mp hg1).2
                have h3 : (pScaleTwoOK ⟨p0, p1⟩ && pScaleTwoOK ⟨p2, p3⟩) = true :=
                  (Bool.and_eq_true_iff.mp hg2).1
                have h5 : pScaleTwoPOK (pVB wp A) = true := (Bool.and_eq_true_iff.mp hg2).2
                have h3a : pScaleTwoOK ⟨p0, p1⟩ = true := (Bool.and_eq_true_iff.mp h3).1
                have h3b : pScaleTwoOK ⟨p2, p3⟩ = true := (Bool.and_eq_true_iff.mp h3).2
                have hwfA : wfP A := hpre A (mem_of_idxGetG hA)
                have hA' : idxGetG (preP.map PJet.toJet) a = some A.toJet := by
                  rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hA]; rfl
                have hcov := covers_pVB_dom cert.wq wp A hW hw hwfA
                have h2' : dSqrtOK (NLI6.dVB cert.wq A.toJet) ⟨p2, p3⟩ = true :=
                  dSqrtOK_mono hcov (dVB_valid cert.wq A.toJet hw (wfJet_toJet A hwfA)) h2
                have hg' : (dSqrtOK A.toJet.v ⟨p0, p1⟩
                    && dSqrtOK (NLI6.dVB cert.wq A.toJet) ⟨p2, p3⟩) = true := by
                  rw [h1, h2']; rfl
                have hval : evalStep cert (preP.map PJet.toJet)
                    ⟨6, a, b, p0, p1, p2, p3, n0, n1, lit⟩
                    = some (NLI6.dSqrt cert.wq ⟨p0, p1⟩ ⟨p2, p3⟩ A.toJet) := by
                  simp only [NLI6.evalStep, hA']
                  rw [dif_pos hg']
                have h7 : ¬ (⟨6, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n).op = 7 := by simp
                have hok : s1TagOKX (⟨6, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
                  simp [s1TagOKX]
                have hrule : nliRuleWithX lit7E cert (preP.map PJet.toJet)
                    ⟨6, a, b, p0, p1, p2, p3, n0, n1, lit⟩
                    = some (NLI6.dSqrt cert.wq ⟨p0, p1⟩ ⟨p2, p3⟩ A.toJet) := by
                  simp only [nliRuleWithX, if_neg h7, if_pos hok, hval]
                have hV1 : ((⟨p0, p1⟩ : QI)).lo.toQ ≤ ((⟨p0, p1⟩ : QI)).hi.toQ := (dSqrtOK_sound h1).Vlo_hi
                have hV2 : ((⟨p2, p3⟩ : QI)).lo.toQ ≤ ((⟨p2, p3⟩ : QI)).hi.toQ :=
                  (dSqrtOK_sound h2').Vlo_hi
                exact ⟨NLI6.dSqrt cert.wq ⟨p0, p1⟩ ⟨p2, p3⟩ A.toJet, hrule,
                  coversJet_pSqrtJetS cert.wq wp ⟨p0, p1⟩ ⟨p2, p3⟩ A hW hw hwfA
                    hV1 hV2 h3a h3b h5,
                  wfP_pSqrtJetS cert.wq wp ⟨p0, p1⟩ ⟨p2, p3⟩ A hW hw hwfA hV1⟩
              · rw [if_neg hg2] at hR; cases hR
            · rw [if_neg hg1] at hR; cases hR
        · -- every other tag: the landed rule
          have hR' : pRuleXWith lit7P wp cert preP nd = some Rp := by
            rw [pRuleSymX, if_neg h11, if_neg h4, if_neg h5, if_neg h6] at hR
            exact hR
          exact pRuleX_soundW lit7P lit7E hLit hwfLit cert wp hW hw preP hpre nd hR' hwfB hvocab

/-! ## The symmetric fused single-pass walk (`mulS` everywhere) -/

/-- The fused walk with the symmetric rule. -/
noncomputable def pFuseNodesSymX {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) :
    List (NNode n) → List (PJet n) → Option (List (PJet n))
  | [], pre => some pre
  | nd :: rest, pre =>
      if pKidsOK pre.length nd then
        match pRuleSymX lit7 wp cert pre nd with
        | some R =>
          if pWfNeed nd then
            (if pjWfB R then pFuseNodesSymX lit7 wp cert rest (R :: pre) else none)
          else pFuseNodesSymX lit7 wp cert rest (R :: pre)
        | none => none
      else none

/-- **The symmetric fused checker**: one walk, then the packed root decision. -/
noncomputable def pCheckFuseSymX {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) : Bool :=
  match pFuseNodesSymX lit7 wp cert cert.nodes [] with
  | some (root :: _) => pSlackOk wp root
  | _ => false

/-- **Fold soundness of the symmetric fused walk.** -/
theorem pFuseNodesSymX_sound {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ) :
    ∀ (nodes : List (NNode n)) (preP : List (PJet n)) (out : List (PJet n)),
      (∀ nd ∈ nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11) →
      (∀ A ∈ preP, wfP A) →
      pFuseNodesSymX lit7P wp cert nodes preP = some out →
      ∃ zs : List (PJet n),
        out = zs.reverse ++ preP ∧
        (∀ A ∈ out, wfP A) ∧
        nliCheckTraceWithX lit7E cert (preP.map PJet.toJet)
          (nodes.zip (zs.map PJet.toJet)) = true
  | [], preP, out, _, hpre, hout => by
      simp only [pFuseNodesSymX, Option.some.injEq] at hout
      subst hout
      exact ⟨[], by simp, hpre, by simp [nliCheckTraceWithX]⟩
  | nd :: rest, preP, out, hvocab, hpre, hout => by
      simp only [pFuseNodesSymX] at hout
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
              obtain ⟨Re, hRe, hcov, hwfRp⟩ := pRuleSymX_sound lit7P lit7E hLit hwfLit cert wp
                hW hw preP hpre nd hR hwfCond hvocabNd
              have hnode : nliCheckNodeWithX lit7E cert (preP.map PJet.toJet) R.toJet nd = true := by
                unfold nliCheckNodeWithX
                rw [Bool.and_eq_true]
                refine ⟨?_, ?_⟩
                · have hk := pKidsOK_s1KidsOKX nd preP.length hvocabNd hkids
                  simpa only [List.length_map] using hk
                · rw [hRe]; exact hcov
              obtain ⟨zs, hout', hwf, htrace⟩ :=
                pFuseNodesSymX_sound lit7P lit7E hLit hwfLit cert wp hW hw rest (R :: preP) out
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
            obtain ⟨Re, hRe, hcov, hwfRp⟩ := pRuleSymX_sound lit7P lit7E hLit hwfLit cert wp
              hW hw preP hpre nd hR hwfCond hvocabNd
            have hnode : nliCheckNodeWithX lit7E cert (preP.map PJet.toJet) R.toJet nd = true := by
              unfold nliCheckNodeWithX
              rw [Bool.and_eq_true]
              refine ⟨?_, ?_⟩
              · have hk := pKidsOK_s1KidsOKX nd preP.length hvocabNd hkids
                simpa only [List.length_map] using hk
              · rw [hRe]; exact hcov
            obtain ⟨zs, hout', hwf, htrace⟩ :=
              pFuseNodesSymX_sound lit7P lit7E hLit hwfLit cert wp hW hw rest (R :: preP) out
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
theorem pFuseNodesSymX_length {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) :
    ∀ (nodes : List (NNode n)) (preP : List (PJet n)) (out : List (PJet n)),
      pFuseNodesSymX lit7 wp cert nodes preP = some out →
        out.length = nodes.length + preP.length
  | [], preP, out, h => by
      simp only [pFuseNodesSymX, Option.some.injEq] at h
      subst h
      simp
  | nd :: rest, preP, out, h => by
      simp only [pFuseNodesSymX] at h
      split at h
      · split at h
        · rename_i R hR
          split at h
          · split at h
            · have := pFuseNodesSymX_length lit7 wp cert rest (R :: preP) out h
              simp only [List.length_cons] at this ⊢
              omega
            · cases h
          · have := pFuseNodesSymX_length lit7 wp cert rest (R :: preP) out h
            simp only [List.length_cons] at this ⊢
            omega
        · cases h
      · cases h

/-- **`pCheckFuseSymX` implies the unified declarative checker and the kit root
slack.** -/
theorem pCheckFuseSymX_nliCheck {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11)
    (hcheck : pCheckFuseSymX lit7P wp cert = true) :
    ∃ (root : PJet n) (rest : List (PJet n)),
      pFuseNodesSymX lit7P wp cert cert.nodes [] = some (root :: rest) ∧
        nliCheckWithX lit7E ⟨cert, (root :: rest).map PJet.toJet⟩ = true ∧
        dSlackOk cert.wq root.toJet = true := by
  unfold pCheckFuseSymX at hcheck
  generalize hfold : pFuseNodesSymX lit7P wp cert cert.nodes [] = acc at hcheck
  cases acc with
  | none => simp at hcheck
  | some l =>
    cases l with
    | nil => simp at hcheck
    | cons root rest =>
      simp only [] at hcheck
      obtain ⟨zs, hout, hwf, htrace⟩ :=
        pFuseNodesSymX_sound lit7P lit7E hLit hwfLit cert wp hW hw cert.nodes [] (root :: rest) hvocab
          (fun A hA => by simp at hA) hfold
      have hlen : (root :: rest).length = cert.nodes.length := by
        have h := pFuseNodesSymX_length lit7P wp cert cert.nodes [] (root :: rest) hfold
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
theorem pCheckFuseSymX_validA {n : Nat} (L : Lit7 n)
    (lit7P : NNode n → Option (PJet n))
    (cert : NLICert n) (ctx : NLCtx cert) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, L.tab nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11)
    (hcheck : pCheckFuseSymX lit7P wp cert = true)
    {r : SJet ctx.D ctx.c ctx.wQ} {rs : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold (sStepX L cert ctx) cert.nodes [] = some (r :: rs))
    (hD : ctx.D = (nliBox cert).toSet) :
    ∃ root : Jet n, ValidA r.f (nliBox cert) (nliData cert root) ∧
      dSlackOk cert.wq root = true := by
  obtain ⟨root, rest, hP, hck, hslack⟩ :=
    pCheckFuseSymX_nliCheck lit7P L.tab hLit hwfLit cert wp hW hw hvocab hcheck
  have hck' : nliCheckWithX L.tab ⟨cert, (root :: rest).map PJet.toJet⟩ = true := hck
  refine ⟨root.toJet, ?_, ?_⟩
  · exact nliValidAWithX L ⟨cert, (root :: rest).map PJet.toJet⟩ ctx hck' rfl hfold hD
  · simpa only [PJet.toJet] using hslack

#print axioms pRuleSymX
#print axioms pRuleSymX_sound
#print axioms pFuseNodesSymX_sound
#print axioms pCheckFuseSymX_nliCheck
#print axioms pCheckFuseSymX_validA

end Packed
end Kepler.Text.TaylorCert
