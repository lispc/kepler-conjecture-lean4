/-
Kepler.Text.TaylorCert.PackedFuseSymK2 — lane `t11-prulex-k2-chain-w1` (2026-12-07).

**The symmetric fused checker with `mulS` and the constant-operand dispatch.**

`PackedFuseSymX.pRuleSymX` replaces tags `4`/`5`/`6`/`11` by their
sign-dispatched `mulS` jets.  This module is `PackedFuseSymX` with tag `4`
extended by the constant-operand scalar dispatch of `PackedJetConst`: when one
child is an exact constant (`pjConstB`, all gradient/Hessian channels the
packed zero interval), the node uses `pMulJetK` (the scalar jet), which was
proved to contain the kit's `dMul` on valid children
(`coversJet_pMulJetK_right` / `coversJet_pMulJetK_left`).

Every other component is the landed one:

* tag `4`: `pMulJetK` if `pjConstB` holds on the right, then on the left
  child; otherwise `pMulJetS`;
* tag `5`/`6`/`11`: `pInvJetS` / `pSqrtJetS` / `pAtanNativeJetTS` (as in
  `PackedFuseSymX`);
* every other tag: `PackedRuleXWide.pRuleXWith` verbatim;
* visitor: `pKidsOK` / `pWfNeed`;
* terminal: `PackedFusePack.pSlackOk`.

The soundness chain is `PackedFuseSymX`'s with the rule and walk names
substituted and the tag-4 branch split on the two `pjConstB` tests (const-B /
const-A / generic); the constant cases use
`coversJet_pMulJetK_right` / `coversJet_pMulJetK_left`, ending in the same
semantic terminal shape as `pCheckFuseSymX_validA`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no landed statement or
definition is modified (this file only adds definitions and lemmas).
-/
import Kepler.Text.TaylorCert.PackedJetConst
import Kepler.Text.TaylorCert.PackedFuseSymX
import Kepler.Text.TaylorCert.PackedJetSymX2
import Kepler.Text.TaylorCert.PackedAtanMono2
import Kepler.Text.TaylorCert.NliUnifiedX2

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

/-- **The symmetric product rule with `mulS` everywhere and the constant
dispatch**: tag `11` is `pAtanNativeJetTS` (guarded by `pAtanValOK`), tag `4`
is `pMulJetK` when an operand is an exact constant (`pjConstB`) and `pMulJetS`
otherwise, tags `5` and `6` are `pInvJetS` / `pSqrtJetS` under the landed
guards; every other tag is `pRuleXWith`. -/
noncomputable def pRuleSymK2 {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) (pre : List (PJet n)) (nd : NNode n) :
    Option (PJet n) :=
  if nd.op = 11 then
    match idxGetG pre nd.a with
    | some A => if pAtanClassOK A.v then some (pAtanNativeJetSX wp A) else none
    | none => none
  else if nd.op = 4 then
    match idxGetG pre nd.a, idxGetG pre nd.b with
    | some A, some B =>
      some (if pjConstB B then pMulJetK A B
            else if pjConstB A then pMulJetK B A
            else pMulJetS wp A B)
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
  else if nd.op = 12 then
    match idxGetG pre nd.a with
    | some A => if pAtanBandOK A.v then some (pAtanNativeJetST wp A) else none
    | none => none
  else pRuleXWith lit7 wp cert pre nd

/-- Operand-guard bridge for the `X2` vocabulary (tag `12` consumes only `a`). -/
theorem pKidsOK_s1KidsOKX2 {n : Nat} (nd : NNode n) (bound : Nat)
    (hvocab : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12)
    (hk : pKidsOK bound nd = true) : s1KidsOKX2 bound nd = true := by
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  simp only at hvocab
  by_cases hop : op = 12
  · subst hop
    simp only [pKidsOK, Bool.and_eq_true] at hk
    have hop12 : (⟨12, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n).op = 12 := rfl
    rw [s1KidsOKX2, if_pos hop12]
    exact hk.1
  · rw [s1KidsOKX2, if_neg hop]
    have hvocab' : s1TagOK (⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true
        ∨ (⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n).op = 7
        ∨ (⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n).op = 11 := by
      rcases hvocab with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact absurd h hop
    exact pKidsOK_s1KidsOKX ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩ bound hvocab' hk

/-- On non-tag-`12` nodes the `X2` rule agrees with the landed `X` rule. -/
theorem nliRuleWithX2_eq_X {n : Nat} (lit7E : NNode n → Option (Jet n))
    (cert : NLICert n) (pre : List (Jet n)) (nd : NNode n)
    (hvocab : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11)
    (h12 : nd.op ≠ 12) :
    nliRuleWithX2 lit7E cert pre nd = nliRuleWithX lit7E cert pre nd := by
  by_cases h7 : nd.op = 7
  · rw [nliRuleWithX2, nliRuleWithX, if_pos h7, if_pos h7]
  · have hX1 : s1TagOKX nd = true := by
      rcases hvocab with h | h | h
      · exact s1TagOK_imp_s1TagOKX h
      · exact absurd h h7
      · simp [s1TagOKX, h]
    have hX2 : s1TagOKX2 nd = true := by
      rw [s1TagOKX2, hX1]; rfl
    rw [nliRuleWithX2, nliRuleWithX, if_neg h7, if_neg h7, if_pos hX1, if_pos hX2]

/-- **Per-node dominance of the extended symmetric rule.** -/
theorem pRuleSymK2_sound {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (preP : List (PJet n))
    (hpre : ∀ A ∈ preP, wfP A)
    (nd : NNode n) {Rp : PJet n}
    (hR : pRuleSymK2 lit7P wp cert preP nd = some Rp)
    (hwfB : pWfNeed nd = true → pjWfB Rp = true)
    (hvocab : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12) :
    ∃ Re : Jet n,
      nliRuleWithX2 lit7E cert (preP.map PJet.toJet) nd = some Re ∧
        coversJet Rp.toJet Re = true ∧ wfP Rp := by
  by_cases h11 : nd.op = 11
  · rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
    simp only at h11
    subst h11
    rw [show pRuleSymK2 lit7P wp cert preP ⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩
        = (match idxGetG preP a with
           | some A => if pAtanClassOK A.v then some (pAtanNativeJetSX wp A) else none
           | none => none) from rfl] at hR
    cases hA : idxGetG preP a with
    | none => rw [hA] at hR; cases hR
    | some A =>
      simp only [hA] at hR
      by_cases hOK : pAtanClassOK A.v = true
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
        have hok : s1TagOKX2 (⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
          simp [s1TagOKX2, s1TagOKX]
        have hrule : nliRuleWithX2 lit7E cert (preP.map PJet.toJet)
            ⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩
            = some (NLI6.dAtanWide cert.wq A.toJet) := by
          simp only [nliRuleWithX2, if_neg h7, if_pos hok, hval]
        exact ⟨NLI6.dAtanWide cert.wq A.toJet, hrule,
          coversJet_pAtanNativeJetSX cert.wq wp A hW hw hwfA,
          wfP_pAtanNativeJetSX cert.wq wp A hW hw hwfA⟩
      · rw [if_neg hOK] at hR
        cases hR
  · by_cases h4 : nd.op = 4
    · rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
      simp only at h4
      subst h4
      rw [show pRuleSymK2 lit7P wp cert preP ⟨4, a, b, p0, p1, p2, p3, n0, n1, lit⟩
          = (match idxGetG preP a, idxGetG preP b with
             | some A, some B =>
               some (if pjConstB B then pMulJetK A B
                     else if pjConstB A then pMulJetK B A
                     else pMulJetS wp A B)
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
          have hok : s1TagOKX2 (⟨4, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
            simp [s1TagOKX2, s1TagOKX]
          have hrule : nliRuleWithX2 lit7E cert (preP.map PJet.toJet)
              ⟨4, a, b, p0, p1, p2, p3, n0, n1, lit⟩
              = some (NLI6.dMul cert.wq A.toJet B.toJet) := by
            simp only [nliRuleWithX2, if_neg h7, if_pos hok, hval]
          by_cases hcB : pjConstB B = true
          · rw [if_pos hcB] at hRp
            subst hRp
            exact ⟨NLI6.dMul cert.wq A.toJet B.toJet, hrule,
              coversJet_pMulJetK_right cert.wq A B hw hwfA hwfBp hcB,
              wfP_pMulJetK A B hwfA hwfBp⟩
          · by_cases hcA : pjConstB A = true
            · rw [if_neg hcB, if_pos hcA] at hRp
              subst hRp
              exact ⟨NLI6.dMul cert.wq A.toJet B.toJet, hrule,
                coversJet_pMulJetK_left cert.wq A B hw hwfA hwfBp hcA,
                wfP_pMulJetK B A hwfBp hwfA⟩
            · rw [if_neg hcB, if_neg hcA] at hRp
              subst hRp
              exact ⟨NLI6.dMul cert.wq A.toJet B.toJet, hrule,
                coversJet_pMulJetS cert.wq wp A B hW hw hwfA hwfBp,
                wfP_pMulJetS cert.wq wp A B hW hw hwfA hwfBp⟩
    · by_cases h5 : nd.op = 5
      · rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
        simp only at h5
        subst h5
        rw [show pRuleSymK2 lit7P wp cert preP ⟨5, a, b, p0, p1, p2, p3, n0, n1, lit⟩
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
            have hok : s1TagOKX2 (⟨5, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
              simp [s1TagOKX2, s1TagOKX]
            have hrule : nliRuleWithX2 lit7E cert (preP.map PJet.toJet)
                ⟨5, a, b, p0, p1, p2, p3, n0, n1, lit⟩
                = some (NLI6.dInv cert.wq A.toJet) := by
              simp only [nliRuleWithX2, if_neg h7, if_pos hok, hval]
            exact ⟨NLI6.dInv cert.wq A.toJet, hrule,
              coversJet_pInvJetS cert.wq wp A hW hw hwfA h1 h2,
              wfP_pInvJetS cert.wq wp A hW hw hwfA⟩
          · rw [if_neg hg] at hR; cases hR
      · by_cases h6 : nd.op = 6
        · rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
          simp only at h6
          subst h6
          rw [show pRuleSymK2 lit7P wp cert preP ⟨6, a, b, p0, p1, p2, p3, n0, n1, lit⟩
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
                have hok : s1TagOKX2 (⟨6, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
                  simp [s1TagOKX2, s1TagOKX]
                have hrule : nliRuleWithX2 lit7E cert (preP.map PJet.toJet)
                    ⟨6, a, b, p0, p1, p2, p3, n0, n1, lit⟩
                    = some (NLI6.dSqrt cert.wq ⟨p0, p1⟩ ⟨p2, p3⟩ A.toJet) := by
                  simp only [nliRuleWithX2, if_neg h7, if_pos hok, hval]
                have hV1 : ((⟨p0, p1⟩ : QI)).lo.toQ ≤ ((⟨p0, p1⟩ : QI)).hi.toQ := (dSqrtOK_sound h1).Vlo_hi
                have hV2 : ((⟨p2, p3⟩ : QI)).lo.toQ ≤ ((⟨p2, p3⟩ : QI)).hi.toQ :=
                  (dSqrtOK_sound h2').Vlo_hi
                exact ⟨NLI6.dSqrt cert.wq ⟨p0, p1⟩ ⟨p2, p3⟩ A.toJet, hrule,
                  coversJet_pSqrtJetS cert.wq wp ⟨p0, p1⟩ ⟨p2, p3⟩ A hW hw hwfA
                    hV1 hV2 h3a h3b h5,
                  wfP_pSqrtJetS cert.wq wp ⟨p0, p1⟩ ⟨p2, p3⟩ A hW hw hwfA hV1⟩
              · rw [if_neg hg2] at hR; cases hR
            · rw [if_neg hg1] at hR; cases hR
        · by_cases h12 : nd.op = 12
          · -- tag 12: the tight `atan` branch
            rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
            simp only at h12
            subst h12
            rw [show pRuleSymK2 lit7P wp cert preP ⟨12, a, b, p0, p1, p2, p3, n0, n1, lit⟩
                = (match idxGetG preP a with
                   | some A => if pAtanBandOK A.v then some (pAtanNativeJetST wp A) else none
                   | none => none) from rfl] at hR
            cases hA : idxGetG preP a with
            | none => rw [hA] at hR; cases hR
            | some A =>
              simp only [hA] at hR
              by_cases hOK : pAtanBandOK A.v = true
              · rw [if_pos hOK] at hR
                injection hR with hRp
                subst hRp
                have hwfA : wfP A := hpre A (mem_of_idxGetG hA)
                have hA' : idxGetG (preP.map PJet.toJet) a = some A.toJet := by
                  rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hA]; rfl
                have hval : evalStep cert (preP.map PJet.toJet)
                    ⟨12, a, b, p0, p1, p2, p3, n0, n1, lit⟩
                    = some (NLI6.dAtanT cert.wq A.toJet) := by
                  simp only [NLI6.evalStep, hA']
                have h7 : ¬ (⟨12, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n).op = 7 := by simp
                have hok : s1TagOKX2 (⟨12, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
                  simp [s1TagOKX2]
                have hrule : nliRuleWithX2 lit7E cert (preP.map PJet.toJet)
                    ⟨12, a, b, p0, p1, p2, p3, n0, n1, lit⟩
                    = some (NLI6.dAtanT cert.wq A.toJet) := by
                  simp only [nliRuleWithX2, if_neg h7, if_pos hok, hval]
                exact ⟨NLI6.dAtanT cert.wq A.toJet, hrule,
                  coversJet_pAtanNativeJetST cert.wq wp A hW hw hwfA,
                  wfP_pAtanNativeJetST cert.wq wp A hW hw hwfA⟩
              · rw [if_neg hOK] at hR
                cases hR
          · -- every other tag: the landed rule
            have hR' : pRuleXWith lit7P wp cert preP nd = some Rp := by
              rw [pRuleSymK2, if_neg h11, if_neg h4, if_neg h5, if_neg h6, if_neg h12] at hR
              exact hR
            have hvocabW : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 := by
              rcases hvocab with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
              · exact absurd h h12
            obtain ⟨Re, hRe, hcov, hwf⟩ :=
              pRuleX_soundW lit7P lit7E hLit hwfLit cert wp hW hw preP hpre nd hR' hwfB hvocabW
            refine ⟨Re, ?_, hcov, hwf⟩
            rw [nliRuleWithX2_eq_X lit7E cert (preP.map PJet.toJet) nd hvocabW h12]
            exact hRe

/-! ## The symmetric fused single-pass walk (`mulS` everywhere) -/

/-- The fused walk with the symmetric rule. -/
noncomputable def pFuseNodesSymK2 {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) :
    List (NNode n) → List (PJet n) → Option (List (PJet n))
  | [], pre => some pre
  | nd :: rest, pre =>
      if pKidsOK pre.length nd then
        match pRuleSymK2 lit7 wp cert pre nd with
        | some R =>
          if pWfNeed nd then
            (if pjWfB R then pFuseNodesSymK2 lit7 wp cert rest (R :: pre) else none)
          else pFuseNodesSymK2 lit7 wp cert rest (R :: pre)
        | none => none
      else none

/-- **The symmetric fused checker**: one walk, then the packed root decision. -/
noncomputable def pCheckFuseSymK2 {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) : Bool :=
  match pFuseNodesSymK2 lit7 wp cert cert.nodes [] with
  | some (root :: _) => pSlackOk wp root
  | _ => false

/-- **Fold soundness of the symmetric fused walk.** -/
theorem pFuseNodesSymK2_sound {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ) :
    ∀ (nodes : List (NNode n)) (preP : List (PJet n)) (out : List (PJet n)),
      (∀ nd ∈ nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12) →
      (∀ A ∈ preP, wfP A) →
      pFuseNodesSymK2 lit7P wp cert nodes preP = some out →
      ∃ zs : List (PJet n),
        out = zs.reverse ++ preP ∧
        (∀ A ∈ out, wfP A) ∧
        nliCheckTraceWithX2 lit7E cert (preP.map PJet.toJet)
          (nodes.zip (zs.map PJet.toJet)) = true
  | [], preP, out, _, hpre, hout => by
      simp only [pFuseNodesSymK2, Option.some.injEq] at hout
      subst hout
      exact ⟨[], by simp, hpre, by simp [nliCheckTraceWithX2]⟩
  | nd :: rest, preP, out, hvocab, hpre, hout => by
      simp only [pFuseNodesSymK2] at hout
      split at hout
      · rename_i hkids
        split at hout
        · rename_i R hR
          split at hout
          · rename_i hneed
            split at hout
            · rename_i hwfB
              have hvocabNd : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12 := hvocab nd (by simp)
              have hwfCond : pWfNeed nd = true → pjWfB R = true := fun _ => hwfB
              obtain ⟨Re, hRe, hcov, hwfRp⟩ := pRuleSymK2_sound lit7P lit7E hLit hwfLit cert wp
                hW hw preP hpre nd hR hwfCond hvocabNd
              have hnode : nliCheckNodeWithX2 lit7E cert (preP.map PJet.toJet) R.toJet nd = true := by
                unfold nliCheckNodeWithX2
                rw [Bool.and_eq_true]
                refine ⟨?_, ?_⟩
                · have hk := pKidsOK_s1KidsOKX2 nd preP.length hvocabNd hkids
                  simpa only [List.length_map] using hk
                · rw [hRe]; exact hcov
              obtain ⟨zs, hout', hwf, htrace⟩ :=
                pFuseNodesSymK2_sound lit7P lit7E hLit hwfLit cert wp hW hw rest (R :: preP) out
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
            have hvocabNd : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12 := hvocab nd (by simp)
            obtain ⟨Re, hRe, hcov, hwfRp⟩ := pRuleSymK2_sound lit7P lit7E hLit hwfLit cert wp
              hW hw preP hpre nd hR hwfCond hvocabNd
            have hnode : nliCheckNodeWithX2 lit7E cert (preP.map PJet.toJet) R.toJet nd = true := by
              unfold nliCheckNodeWithX2
              rw [Bool.and_eq_true]
              refine ⟨?_, ?_⟩
              · have hk := pKidsOK_s1KidsOKX2 nd preP.length hvocabNd hkids
                simpa only [List.length_map] using hk
              · rw [hRe]; exact hcov
            obtain ⟨zs, hout', hwf, htrace⟩ :=
              pFuseNodesSymK2_sound lit7P lit7E hLit hwfLit cert wp hW hw rest (R :: preP) out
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

/-- The symmetric fused walk preserves the accumulator length law. -/
theorem pFuseNodesSymK2_length {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) :
    ∀ (nodes : List (NNode n)) (preP : List (PJet n)) (out : List (PJet n)),
      pFuseNodesSymK2 lit7 wp cert nodes preP = some out →
        out.length = nodes.length + preP.length
  | [], preP, out, h => by
      simp only [pFuseNodesSymK2, Option.some.injEq] at h
      subst h
      simp
  | nd :: rest, preP, out, h => by
      simp only [pFuseNodesSymK2] at h
      split at h
      · split at h
        · rename_i R hR
          split at h
          · split at h
            · have := pFuseNodesSymK2_length lit7 wp cert rest (R :: preP) out h
              simp only [List.length_cons] at this ⊢
              omega
            · cases h
          · have := pFuseNodesSymK2_length lit7 wp cert rest (R :: preP) out h
            simp only [List.length_cons] at this ⊢
            omega
        · cases h
      · cases h

/-- **`pCheckFuseSymK2` implies the unified declarative checker and the kit root
slack.** -/
theorem pCheckFuseSymK2_nliCheck {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12)
    (hcheck : pCheckFuseSymK2 lit7P wp cert = true) :
    ∃ (root : PJet n) (rest : List (PJet n)),
      pFuseNodesSymK2 lit7P wp cert cert.nodes [] = some (root :: rest) ∧
        nliCheckWithX2 lit7E ⟨cert, (root :: rest).map PJet.toJet⟩ = true ∧
        dSlackOk cert.wq root.toJet = true := by
  unfold pCheckFuseSymK2 at hcheck
  generalize hfold : pFuseNodesSymK2 lit7P wp cert cert.nodes [] = acc at hcheck
  cases acc with
  | none => simp at hcheck
  | some l =>
    cases l with
    | nil => simp at hcheck
    | cons root rest =>
      simp only [] at hcheck
      obtain ⟨zs, hout, hwf, htrace⟩ :=
        pFuseNodesSymK2_sound lit7P lit7E hLit hwfLit cert wp hW hw cert.nodes [] (root :: rest) hvocab
          (fun A hA => by simp at hA) hfold
      have hlen : (root :: rest).length = cert.nodes.length := by
        have h := pFuseNodesSymK2_length lit7P wp cert cert.nodes [] (root :: rest) hfold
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
            simp only [List.reverse_cons, List.map_append, List.map_reverse, List.reverse_reverse,
              List.map_cons, List.append_nil]
          rw [htr]
          exact htrace
      · exact pSlackOk_sound cert.wq wp root hW hw (hwf root (by simp)) hcheck

/-- **The semantic terminal of the symmetric fused checker.** -/
theorem pCheckFuseSymK2_validA {n : Nat} (L : Lit7 n)
    (lit7P : NNode n → Option (PJet n))
    (cert : NLICert n) (ctx : NLCtx cert) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, L.tab nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12)
    (hcheck : pCheckFuseSymK2 lit7P wp cert = true)
    {r : SJet ctx.D ctx.c ctx.wQ} {rs : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold (sStepX L cert ctx) cert.nodes [] = some (r :: rs))
    (hD : ctx.D = (nliBox cert).toSet) :
    ∃ root : Jet n, ValidA r.f (nliBox cert) (nliData cert root) ∧
      dSlackOk cert.wq root = true := by
  obtain ⟨root, rest, hP, hck, hslack⟩ :=
    pCheckFuseSymK2_nliCheck lit7P L.tab hLit hwfLit cert wp hW hw hvocab hcheck
  have hck' : nliCheckWithX2 L.tab ⟨cert, (root :: rest).map PJet.toJet⟩ = true := hck
  refine ⟨root.toJet, ?_, ?_⟩
  · exact nliValidAWithX2 L ⟨cert, (root :: rest).map PJet.toJet⟩ ctx hck' rfl hfold hD
  · simpa only [PJet.toJet] using hslack

#print axioms pRuleSymK2
#print axioms pRuleSymK2_sound
#print axioms pFuseNodesSymK2_sound
#print axioms pCheckFuseSymK2_nliCheck
#print axioms pCheckFuseSymK2_validA

end Packed
end Kepler.Text.TaylorCert
