/-
Kepler.Text.TaylorCert.PackedRuleXWide — lane `tag11-packed-soundness-w1` (2026-12-03).

**Packed-checker soundness for tag `11` (wide `atan`).**

`PackedRuleX.pRuleX_sound` covers the landed S1 vocabulary (`s1TagOK` =
tags `0`–`6`/`10`, plus the tag-`7` literal table).  `pRuleXWith` already
*runs* tag `11`: it falls through to `pRuleWith`'s delegated
`packJet <$> evalStep` branch, and `evalStep` tag `11` is the unconditional
`NLI6.dAtanWide`.  What is missing is the *certificate*: the landed theorem's
vocabulary excludes tag `11`, and its conclusion targets
`NliKit.nliCheckWith`, whose rule rejects tag `11` by construction.

This module adds the parallel wide chain and leaves every landed statement
untouched:

* `pRuleX_soundW` — per-node dominance with the vocabulary
  `s1TagOK nd ∨ nd.op = 7 ∨ nd.op = 11`, concluding `NliKit.nliRuleWithX`
  (the unified rule of `NliUnifiedX`, whose tag-`11` semantics is the landed
  `S1Step.s1step_std11` / `S1Ox.s1encl_atanWide`);
* `pKidsOK_s1KidsOKX` — the operand-guard bridge `pKidsOK → s1KidsOKX`
  (tag `11` consumes only `a`; the packed rule reads `b` too, which is
  stronger, not weaker);
* `pCheckNodesXW_soundWith` / `pCheckX_nliCheckW` — the fold reduction onto
  `NliKit.nliCheckTraceWithX` / `nliCheckWithX`;
* `pCheckXW_validA` — the semantic terminal: a passing packed check plus a
  succeeding `sStepX` fold gives `ValidA` for the packed root.

The tag-`11` branch needs **no side condition** (`dAtanWide` is total, unlike
the tag-`10` `dAtanOK` gate), and its output validity is proved symbolically
(`wfP_packJet_dAtanWide`, the wide analog of `PackedDom.wfP_packJet_dAtan`).
The runtime `pjWfB` obligation on tag-`11` outputs (`pWfNeed 11 = true`) is
kept intact; the symbolic proof is stronger, not a replacement.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no landed statement or
definition is modified.
-/
import Kepler.Text.TaylorCert.PackedRuleX
import Kepler.Text.TaylorCert.NliUnifiedX

namespace Kepler.Text.TaylorCert
namespace Packed

open Kepler.Text.TaylorSecond
open Int
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI roundQI toQ_le toQ_lt toQ_add toQ_sub toQ_neg toQ_mul
   dZero dOne dInvOK dSqrtOK dSqrtOK_sound dPos dNeg toQ_dOne)
open Kepler.Text.TaylorSecond.NLI6
  (Jet Jet.eL NNode NLICert NLCtx SJet Fold evalStep dRat dCoordK dZeroJet dAdd dSub dMul
   dInv dSqrt dAtan dAtanWide dAtanVOK dAtanFOK dVB dPB idxGetG)
open Kepler.Text.TaylorCert.S1Trace
  (coversJet covers_refl s1TagOK s1KidsOK s1TagOKX s1KidsOKX)
open Kepler.Text.TaylorCert.NliKit

set_option autoImplicit false

/-! ## Vocabulary bridges -/

/-- The landed vocabulary is inside the unified one. -/
theorem s1TagOK_imp_s1TagOKX {n : Nat} {nd : NNode n} (h : s1TagOK nd = true) :
    s1TagOKX nd = true := by
  simp only [s1TagOK, s1TagOKX, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  omega

/-- On the landed vocabulary the unified rule is the landed rule. -/
theorem nliRuleWithX_eq_nliRule {n : Nat} (lit7 : NNode n → Option (Jet n))
    (cert : NLICert n) (pre : List (Jet n)) (nd : NNode n)
    (hvocab : s1TagOK nd = true ∨ nd.op = 7) :
    nliRuleWithX lit7 cert pre nd = nliRuleWith lit7 cert pre nd := by
  unfold nliRuleWithX nliRuleWith
  by_cases h7 : nd.op = 7
  · rw [if_pos h7, if_pos h7]
  · rw [if_neg h7, if_neg h7]
    have hs : s1TagOK nd = true := hvocab.resolve_right h7
    rw [if_pos (s1TagOK_imp_s1TagOKX hs), if_pos hs]

/-! ## Validity of the wide `atan` output -/

/-- `atanValueWide` is valid on every nonempty interval (no sign or `|t| ≤ 1`
hypothesis — the wide branch's whole point). -/
theorem validQI_atanValueWide (I : QI)
    (hI : I.lo.toQ ≤ I.hi.toQ) :
    (NLI6.atanValueWide I).lo.toQ ≤ (NLI6.atanValueWide I).hi.toQ := by
  have hmem : I.toQI.mem ((I.lo.toQ : ℚ) : ℝ) := by
    refine ⟨le_refl _, ?_⟩
    exact_mod_cast hI
  have h := NLI6.atanValueWide_mem hmem
  have hle : (((NLI6.atanValueWide I).lo.toQ : ℚ) : ℝ)
      ≤ (((NLI6.atanValueWide I).hi.toQ : ℚ) : ℝ) :=
    le_trans h.1 h.2
  exact_mod_cast hle

/-- **`dAtanWide` output validity** (wide analog of `wfP_packJet_dAtan`): the
value channel is a `roundQI` of `atanValueWide` (valid on any nonempty child
value bracket), and the gradient/Hessian channels are `mul`/`add` of min/max
intervals. -/
theorem wfP_packJet_dAtanWide {n : Nat} (w : Fin n → QR) (A : Jet n) (hA : wfJet A) :
    wfP (packJet (NLI6.dAtanWide w A)) :=
  wfP_packJet (validQI_roundQI (validQI_atanValueWide A.v hA.v))
    (fun _ => validQI_roundQI (validQI_mul _ _))
    (fun _ _ => validQI_roundQI (validQI_add (validQI_mul _ _) (validQI_mul _ _)))

/-! ## Per-node dominance (wide vocabulary) -/

/-- **Per-node dominance of the extended packed rule, tag `11` included.** -/
theorem pRuleX_soundW {n : Nat}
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
    (hvocab : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11) :
    ∃ Re : Jet n,
      nliRuleWithX lit7E cert (preP.map PJet.toJet) nd = some Re ∧
        coversJet Rp.toJet Re = true ∧ wfP Rp := by
  by_cases h11 : nd.op = 11
  · -- tag 11: delegated `packJet <$> evalStep`, unconditional `dAtanWide`
    rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
    simp only at h11
    subst h11
    rw [show pRuleXWith lit7P wp cert preP ⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩
        = (evalStep cert (preP.map PJet.toJet)
            ⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩).map packJet from rfl] at hR
    cases hE : evalStep cert (preP.map PJet.toJet)
        ⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩ with
    | none =>
      rw [hE] at hR
      cases hR
    | some X =>
      rw [hE] at hR
      injection hR with hRp
      subst hRp
      cases hA : idxGetG preP a with
      | none =>
        have hA' : idxGetG (preP.map PJet.toJet) a = none := by
          rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hA]; rfl
        simp only [evalStep, hA'] at hE
        cases hE
      | some A =>
        have hA' : idxGetG (preP.map PJet.toJet) a = some A.toJet := by
          rw [Kepler.Text.TaylorSecond.NLI6.idxGetG_map, hA]; rfl
        have hval : evalStep cert (preP.map PJet.toJet)
            ⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩
            = some (NLI6.dAtanWide cert.wq A.toJet) := by
          simp only [evalStep, hA']
        rw [hval] at hE
        injection hE with hX
        subst hX
        have hwfA : wfP A := hpre A (mem_of_idxGetG hA)
        have h7 : ¬ (⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n).op = 7 := by
          simp
        have hok : s1TagOKX (⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n)
            = true := by simp [s1TagOKX]
        have hrule : nliRuleWithX lit7E cert (preP.map PJet.toJet)
            ⟨11, a, b, p0, p1, p2, p3, n0, n1, lit⟩
            = some (NLI6.dAtanWide cert.wq A.toJet) := by
          simp only [nliRuleWithX, if_neg h7, if_pos hok, evalStep, hA']
        exact ⟨NLI6.dAtanWide cert.wq A.toJet, hrule, coversJet_packJet _,
          wfP_packJet_dAtanWide cert.wq A.toJet (wfJet_toJet A hwfA)⟩
  · -- landed vocabulary: delegate to `pRuleX_sound` and bridge the rule
    have hvocab' : s1TagOK nd = true ∨ nd.op = 7 := by
      rcases hvocab with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h h11
    obtain ⟨Re, hRe, hcov, hwf⟩ :=
      pRuleX_sound lit7P lit7E hLit hwfLit cert wp hW hw preP hpre nd hR hwfB hvocab'
    refine ⟨Re, ?_, hcov, hwf⟩
    rw [nliRuleWithX_eq_nliRule lit7E cert (preP.map PJet.toJet) nd hvocab']
    exact hRe

/-! ## Shape test (wide vocabulary) -/

/-- Under the wide vocabulary, the packed shape test implies the unified one.
Tag `11`: `pKidsOK` is `a < bound ∧ b < bound` while `s1KidsOKX` is `a < bound`
(the second conjunct is redundant, not missing). -/
theorem pKidsOK_s1KidsOKX {n : Nat} (nd : NNode n) (bound : Nat)
    (hvocab : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11)
    (h : pKidsOK bound nd = true) : s1KidsOKX bound nd = true := by
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  have hle : op ≤ 11 := by
    rcases hvocab with hh | hh | hh
    · simp only [s1TagOK, Bool.or_eq_true, decide_eq_true_eq] at hh; omega
    · simp only at hh; omega
    · simp only at hh; omega
  have h8 : op ≠ 8 := by
    rintro rfl
    rcases hvocab with hh | hh | hh
    · simp only [s1TagOK, Bool.or_eq_true, decide_eq_true_eq] at hh; omega
    · simp only at hh; omega
    · simp only at hh; omega
  have h9 : op ≠ 9 := by
    rintro rfl
    rcases hvocab with hh | hh | hh
    · simp only [s1TagOK, Bool.or_eq_true, decide_eq_true_eq] at hh; omega
    · simp only at hh; omega
    · simp only at hh; omega
  interval_cases op
  · simp [pKidsOK, s1KidsOKX]
  · simp [pKidsOK, s1KidsOKX]
  · simpa [pKidsOK, s1KidsOKX] using h
  · simpa [pKidsOK, s1KidsOKX] using h
  · simpa [pKidsOK, s1KidsOKX] using h
  · simpa [pKidsOK, s1KidsOKX] using h
  · simpa [pKidsOK, s1KidsOKX] using h
  · simp [pKidsOK, s1KidsOKX]
  · exact absurd rfl h8
  · exact absurd rfl h9
  · simpa [pKidsOK, s1KidsOKX] using h
  · simp only [pKidsOK, s1KidsOKX] at h ⊢
    exact (Bool.and_eq_true_iff.mp h).1

/-! ## Fold reduction (wide vocabulary) -/

/-- **The packed forward walk is a valid unified declarative trace** (tag `11`
included). -/
theorem pCheckNodesXW_soundWith {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ) :
    ∀ (nodes : List (NNode n)) (preP : List (PJet n)),
      (∀ nd ∈ nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11) →
      (∀ A ∈ preP, wfP A) →
      pCheckNodesX lit7P wp cert nodes preP = true →
      ∃ outP zs : List (PJet n),
        Fold (pRuleXWith lit7P wp cert) nodes preP = some outP ∧
        outP = zs.reverse ++ preP ∧
        (∀ A ∈ outP, wfP A) ∧
        nliCheckTraceWithX lit7E cert (preP.map PJet.toJet)
          (nodes.zip (zs.map PJet.toJet)) = true
  | [], preP, _, hpre, _ => by
      exact ⟨preP, [], by simp [Fold], by simp, hpre, by simp [nliCheckTraceWithX]⟩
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
        have hvocabNd : s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 := hvocab nd (by simp)
        obtain ⟨Re, hRe, hcov, hwfRp⟩ := pRuleX_soundW lit7P lit7E hLit hwfLit cert wp hW hw
          preP hpre nd hR (fun h => by rw [if_pos h] at hwfB; exact hwfB) hvocabNd
        have hnode : nliCheckNodeWithX lit7E cert (preP.map PJet.toJet) Rp.toJet nd = true := by
          unfold nliCheckNodeWithX
          rw [Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · have hk := pKidsOK_s1KidsOKX nd preP.length hvocabNd hkids
            simpa only [List.length_map] using hk
          · rw [hRe]; exact hcov
        obtain ⟨outP, zs, hfold, hout, hwf, htrace⟩ :=
          pCheckNodesXW_soundWith lit7P lit7E hLit hwfLit cert wp hW hw rest (Rp :: preP)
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

/-- **`pCheckX` implies the unified exact checker** on the packed
recomputation (declared hints = the exact images of the packed fold). -/
theorem pCheckX_nliCheckW {n : Nat}
    (lit7P : NNode n → Option (PJet n)) (lit7E : NNode n → Option (Jet n))
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (cert : NLICert n) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11)
    (hcheck : pCheckX lit7P wp cert = true) :
    ∃ outP : List (PJet n),
      pFoldXWith lit7P wp cert [] cert.nodes = some outP ∧
        nliCheckWithX lit7E ⟨cert, outP.map PJet.toJet⟩ = true := by
  unfold pCheckX at hcheck
  obtain ⟨outP, zs, hfold, hout, hwf, htrace⟩ :=
    pCheckNodesXW_soundWith lit7P lit7E hLit hwfLit cert wp hW hw cert.nodes [] hvocab
      (fun A hA => by simp at hA) hcheck
  have hlen : (outP.map PJet.toJet).length = cert.nodes.length := by
    rw [List.length_map, hout, List.append_nil, List.length_reverse]
    have h := S1Trace.Fold_length (pRuleXWith lit7P wp cert) cert.nodes [] outP hfold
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

/-! ## Semantic terminal -/

/-- **`pCheckX` (wide vocabulary) implies `ValidA`** for the packed root: a
passing packed check plus a succeeding `sStepX` fold yields the root envelope
`ValidA` on the certificate box. -/
theorem pCheckXW_validA {n : Nat} (L : Lit7 n)
    (lit7P : NNode n → Option (PJet n))
    (cert : NLICert n) (ctx : NLCtx cert) (wp : Fin n → PInt)
    (hW : ∀ i, (cert.wq i).toQ ≤ (wp i).toQ) (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp →
      ∃ Re : Jet n, L.tab nd = some Re ∧ coversJet Rp.toJet Re = true)
    (hwfLit : ∀ (nd : NNode n) (Rp : PJet n), lit7P nd = some Rp → wfP Rp)
    (hvocab : ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11)
    (hcheck : pCheckX lit7P wp cert = true)
    {r : SJet ctx.D ctx.c ctx.wQ} {rs : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold (sStepX L cert ctx) cert.nodes [] = some (r :: rs))
    (hD : ctx.D = (nliBox cert).toSet) :
    ∃ root : Jet n, ValidA r.f (nliBox cert) (nliData cert root) := by
  obtain ⟨outP, hP, hck⟩ :=
    pCheckX_nliCheckW lit7P L.tab hLit hwfLit cert wp hW hw hvocab hcheck
  have hne : cert.nodes ≠ [] := by
    intro hnil
    rw [hnil] at hfold
    simp only [Fold, Option.some.injEq] at hfold
    cases hfold
  have hlen : outP.length = cert.nodes.length := by
    have h := S1Trace.Fold_length (pRuleXWith lit7P wp cert) cert.nodes [] outP hP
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


end Packed
end Kepler.Text.TaylorCert
