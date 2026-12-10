/-
Kepler.Text.TaylorCert.PackedRuleXTight — lane `tag11-halfatn-packed-w1` (2026-12-03).

**The tag-11 checker with the tight packed `atan` value channel.**

`pRuleXT` is `PackedRuleX.pRuleXWith` everywhere except tag `11`, where it uses
the packed tight jet `PackedAtanTight.pAtanTightJet` when the value guard
`pAtanTightOK` holds (`|child value| ≤ 1/2`, sign-definite) and falls back to
the landed delegated exact `evalStep`/`packJet` branch otherwise.  On the g4
leaf arguments (`≈ −0.23 … −0.40`) the tight branch fires on every tag-11 node,
so the terminal no longer evaluates `dAtanWide` in the kernel.

The soundness chain parallels `PackedRuleXWide` (whose vocabulary, tag-11
delegation and fold reduction are reused for the fallback branch):

* `pRuleXT_sound` — per-node dominance against `NliKit.nliRuleWithX`;
* `pCheckNodesXT_soundWith` — the noisy-or fold decomposition;
* `pCheckXT_nliCheck` — `pCheckXT` implies the exact `nliCheckWithX` on the
  packed recomputation;
* `pCheckXT_validA` — the semantic terminal.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no landed statement or
definition is modified.
-/
import Kepler.Text.TaylorCert.PackedAtanTight
import Kepler.Text.TaylorCert.PackedRuleXWide

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Int
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI roundQI toQ_le toQ_lt toQ_add toQ_sub toQ_neg toQ_mul
   dZero dOne dTwo dZeroI dInvOK dSqrtOK dSqrtOK_sound dPos dNeg toQ_dOne)
open Kepler.Text.TaylorSecond.NLI6
  (Jet Jet.eL NNode NLICert NLCtx SJet Fold evalStep dRat dCoordK dZeroJet dAdd dSub dMul
   dInv dSqrt dAtan dAtanWide dAtanVOK dAtanFOK dVB dPB idxGetG)
open Kepler.Text.TaylorCert.S1Trace
  (coversJet covers_refl s1TagOK s1KidsOK s1TagOKX s1KidsOKX)
open Kepler.Text.TaylorCert.NliKit

set_option autoImplicit false

/-! ## The rule -/

/-- **The tight packed rule**: `pRuleXWith` everywhere, tag `11` tight when the
value guard passes and delegated otherwise. -/
noncomputable def pRuleXT {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) (pre : List (PJet n)) (nd : NNode n) :
    Option (PJet n) :=
  match nd.op with
  | 11 => match idxGetG pre nd.a with
          | some A => if _h : pAtanTightOK A then some (pAtanTightJet wp A)
                      else (evalStep cert (pre.map PJet.toJet) nd).map packJet
          | none => none
  | _ => pRuleXWith lit7 wp cert pre nd

theorem pRuleXT_of_ne {n : Nat} {lit7 : NNode n → Option (PJet n)} {wp : Fin n → PInt}
    {cert : NLICert n} {pre : List (PJet n)} {nd : NNode n} (h11 : nd.op ≠ 11) :
    pRuleXT lit7 wp cert pre nd = pRuleXWith lit7 wp cert pre nd := by
  unfold pRuleXT
  split
  · rename_i h; exact absurd h h11
  · rfl

/-! ## Per-node dominance -/

/-- **Per-node dominance of the tight rule** (tag `11` tight or delegated). -/
theorem pRuleXT_sound {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (preP : List (PJet n))
    (hpre : ∀ A ∈ preP, wfP A)
    (nd : NNode n) {Rp : PJet n}
    (hR : pRuleXT lit7P wp cert preP nd = some Rp)
    (hwfB : pWfNeed nd = true → pjWfB Rp = true)
    (hvocab : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11) :
    ∃ Re : Jet n,
      nliRuleWithX lit7E cert (preP.map PJet.toJet) nd = some Re ∧
        coversJet Rp.toJet Re = true ∧ wfP Rp := by
  by_cases h11 : nd.op = 11
  · -- tag 11: tight or delegated
    rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
    simp only at h11
    subst h11
    simp only [pRuleXT] at hR
    cases hA : idxGetG preP a with
    | none =>
      simp only [hA] at hR
      cases hR
    | some A =>
      simp only [hA] at hR
      have hA' : idxGetG (preP.map PJet.toJet) a = some A.toJet := by
        rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hA]; rfl
      have hwfA : wfP A := hpre A (mem_of_idxGetG hA)
      have h7 : ¬ (⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n).op = 7 := by
        simp
      have hok : s1TagOKX (⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
        simp [s1TagOKX]
      by_cases hOK : pAtanTightOK A
      · -- tight packed branch
        rw [dif_pos hOK] at hR
        injection hR with hRp
        subst hRp
        have hsign := pAtanTightOK_sign hOK
        have hsmall := pAtanTightOK_half hOK
        have hval : evalStep cert (preP.map PJet.toJet)
            ⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩
            = some (NLI6.dAtanWide cert.wq A.toJet) := by
          simp only [evalStep, hA']
        have hrule : nliRuleWithX lit7E cert (preP.map PJet.toJet)
            ⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩
            = some (NLI6.dAtanWide cert.wq A.toJet) := by
          simp only [nliRuleWithX, if_neg h7, if_pos hok, evalStep, hA']
        exact ⟨NLI6.dAtanWide cert.wq A.toJet, hrule,
          coversJet_pAtanTightJet cert.wq wp A hW hw hwfA hsign hsmall,
          wfP_pAtanTightJet wp A hwfA hsign hsmall⟩
      · -- delegated fallback (the landed wide branch)
        rw [dif_neg hOK] at hR
        cases hE : evalStep cert (preP.map PJet.toJet)
            ⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩ with
        | none => rw [hE] at hR; cases hR
        | some X =>
          rw [hE] at hR
          injection hR with hRp
          subst hRp
          have hval := hE
          have hX : X = NLI6.dAtanWide cert.wq A.toJet := by
            simp only [evalStep, hA'] at hval
            exact Option.some.inj hval.symm
          subst hX
          have hrule : nliRuleWithX lit7E cert (preP.map PJet.toJet)
              ⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩
              = some (NLI6.dAtanWide cert.wq A.toJet) := by
            simp only [nliRuleWithX, if_neg h7, if_pos hok, evalStep, hA']
          exact ⟨NLI6.dAtanWide cert.wq A.toJet, hrule, coversJet_packJet _,
            wfP_packJet_dAtanWide cert.wq A.toJet (wfJet_toJet A hwfA)⟩
  · -- other tags: the landed wide rule
    have hR' : pRuleXWith lit7P wp cert preP nd = some Rp := by
      rw [← pRuleXT_of_ne h11]
      exact hR
    exact pRuleX_soundW lit7P lit7E hLit hwfLit cert wp hW hw preP hpre nd hR' hwfB hvocab

/-! ## Fold reduction -/

/-- The forward-walk checker with the tight rule (recompute mode). -/
noncomputable def pCheckNodesXT {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) : List (NNode n) → List (PJet n) → Bool
  | [], _ => true
  | nd :: rest, pre =>
      pKidsOK pre.length nd &&
        (match pRuleXT lit7 wp cert pre nd with
         | some R =>
           (if pWfNeed nd then pjWfB R else true) && pCheckNodesXT lit7 wp cert rest (R :: pre)
         | none => false)

/-- The checker on a certificate DAG. -/
noncomputable def pCheckXT {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) : Bool :=
  pCheckNodesXT lit7 wp cert cert.nodes []

/-- **The tight packed forward walk is a valid unified declarative trace.** -/
theorem pCheckNodesXT_soundWith {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ) :
    ∀ (nodes : List (NNode n)) (preP : List (PJet n)),
      (∀ nd ∈ nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11) →
      (∀ A ∈ preP, wfP A) →
      pCheckNodesXT lit7P wp cert nodes preP = true →
      ∃ outP zs : List (PJet n),
        Fold (pRuleXT lit7P wp cert) nodes preP = some outP ∧
        outP = zs.reverse ++ preP ∧
        (∀ A ∈ outP, wfP A) ∧
        nliCheckTraceWithX lit7E cert (preP.map PJet.toJet)
          (nodes.zip (zs.map PJet.toJet)) = true
  | [], preP, _, hpre, _ => by
      exact ⟨preP, [], by simp [Fold], by simp, hpre, by simp [nliCheckTraceWithX]⟩
  | nd :: rest, preP, hvocab, hpre, hcheck => by
      simp only [pCheckNodesXT] at hcheck
      rw [Bool.and_eq_true] at hcheck
      obtain ⟨hkids, hrest⟩ := hcheck
      cases hR : pRuleXT lit7P wp cert preP nd with
      | none => rw [hR] at hrest; cases hrest
      | some Rp =>
        rw [hR] at hrest
        rw [Bool.and_eq_true] at hrest
        obtain ⟨hwfB, hrest⟩ := hrest
        have hvocabNd : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 := hvocab nd (by simp)
        obtain ⟨Re, hRe, hcov, hwfRp⟩ := pRuleXT_sound lit7P lit7E hLit hwfLit cert wp hW hw
          preP hpre nd hR (fun h => by rw [if_pos h] at hwfB; exact hwfB) hvocabNd
        have hnode : nliCheckNodeWithX lit7E cert (preP.map PJet.toJet) Rp.toJet nd = true := by
          unfold nliCheckNodeWithX
          rw [Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · have hk := pKidsOK_s1KidsOKX nd preP.length hvocabNd hkids
            simpa only [List.length_map] using hk
          · rw [hRe]; exact hcov
        obtain ⟨outP, zs, hfold, hout, hwf, htrace⟩ :=
          pCheckNodesXT_soundWith lit7P lit7E hLit hwfLit cert wp hW hw rest (Rp :: preP)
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
        · simp only [List.map_cons, List.zip_cons_cons, nliCheckTraceWithX, hnode,
            Bool.true_and]
          exact htrace

/-- **`pCheckXT` implies the unified exact checker** on the packed
recomputation (declared hints = the exact images of the packed fold). -/
theorem pCheckXT_nliCheck {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11)
    (hcheck : pCheckXT lit7P wp cert = true) :
    ∃ outP : List (PJet n),
      Fold (pRuleXT lit7P wp cert) cert.nodes [] = some outP ∧
        nliCheckWithX lit7E ⟨cert, outP.map PJet.toJet⟩ = true := by
  unfold pCheckXT at hcheck
  obtain ⟨outP, zs, hfold, hout, hwf, htrace⟩ :=
    pCheckNodesXT_soundWith lit7P lit7E hLit hwfLit cert wp hW hw cert.nodes [] hvocab
      (fun A hA => by simp at hA) hcheck
  have hlen : (outP.map PJet.toJet).length = cert.nodes.length := by
    rw [List.length_map, hout, List.append_nil, List.length_reverse]
    have h := S1Trace.Fold_length (pRuleXT lit7P wp cert) cert.nodes [] outP hfold
    rw [hout] at h
    simpa using h
  refine ⟨outP, hfold, ?_⟩
  unfold nliCheckWithX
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

/-- **`pCheckXT` implies `ValidA`** for the packed root. -/
theorem pCheckXT_validA {n : Nat} (L : Lit7 n)
    (lit7P : NNode n → Option (PJet n))
    (cert : NLICert n) (ctx : NLCtx cert) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, L.tab nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11)
    (hcheck : pCheckXT lit7P wp cert = true)
    {r : SJet ctx.D ctx.c ctx.wQ} {rs : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold (sStepX L cert ctx) cert.nodes [] = some (r :: rs))
    (hD : ctx.D = (nliBox cert).toSet) :
    ∃ root : Jet n, ValidA r.f (nliBox cert) (nliData cert root) := by
  obtain ⟨outP, hP, hck⟩ :=
    pCheckXT_nliCheck lit7P L.tab hLit hwfLit cert wp hW hw hvocab hcheck
  have hne : cert.nodes ≠ [] := by
    intro hnil
    rw [hnil] at hfold
    simp only [Fold, Option.some.injEq] at hfold
    cases hfold
  have hlen : outP.length = cert.nodes.length := by
    have h := S1Trace.Fold_length (pRuleXT lit7P wp cert) cert.nodes [] outP hP
    simpa using h
  cases houtP : outP with
  | nil =>
    rw [houtP] at hlen
    simp only [List.length_nil] at hlen
    have hpos : 0 < cert.nodes.length := by
      cases hnodes : cert.nodes with
      | nil => exact absurd hnodes hne
      | cons _ _ => simp
    omega
  | cons root rest =>
    refine ⟨root.toJet, ?_⟩
    have hck' : nliCheckWithX L.tab ⟨cert, (root :: rest).map PJet.toJet⟩ = true := by
      simpa only [houtP] using hck
    exact nliValidAWithX L ⟨cert, (root :: rest).map PJet.toJet⟩ ctx hck' rfl hfold hD

/-! ## Diagnostic: the tight-only rule (fallback removed)

`pRuleXTNo` / `pCheckXTNo` are the same rule/checker with the delegated
fallback removed: a `true` decision certifies that *every* tag-11 node took the
fully packed tight branch.  Used by the leaf and toy controls. -/

/-- The tight-only rule (no delegated fallback). -/
noncomputable def pRuleXTNo {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) (pre : List (PJet n)) (nd : NNode n) :
    Option (PJet n) :=
  match nd.op with
  | 11 => match idxGetG pre nd.a with
          | some A => if pAtanTightOK A then some (pAtanTightJet wp A) else none
          | none => none
  | _ => pRuleXWith lit7 wp cert pre nd

/-- The tight-only checker. -/
noncomputable def pCheckNodesXTNo {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) : List (NNode n) → List (PJet n) → Bool
  | [], _ => true
  | nd :: rest, pre =>
      pKidsOK pre.length nd &&
        (match pRuleXTNo lit7 wp cert pre nd with
         | some R =>
           (if pWfNeed nd then pjWfB R else true) && pCheckNodesXTNo lit7 wp cert rest (R :: pre)
         | none => false)

/-- The tight-only checker on a certificate. -/
noncomputable def pCheckXTNo {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) : Bool :=
  pCheckNodesXTNo lit7 wp cert cert.nodes []

#print axioms pRuleXT_sound
#print axioms pCheckNodesXT_soundWith
#print axioms pCheckXT_nliCheck
#print axioms pCheckXT_validA

end Packed
end Kepler.Text.TaylorCert
