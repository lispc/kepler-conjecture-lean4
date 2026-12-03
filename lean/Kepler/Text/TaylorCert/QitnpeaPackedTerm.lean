/-
Kepler.Text.TaylorCert.QitnpeaPackedTerm — lane `qitnpea-packed-terminal-w1` (2026-12-03).

**Packed terminal soundness for the QITNPEA g4 leaves.**

The landed `PackedRuleX.pCheckX` is a *rule-layer* checker: it proves that the
packed recomputation is a self-consistent hint table (`nliCheckWith`), but it
carries no root slack/term condition, so it does not by itself certify leaf
positivity.  This module adds the missing half:

* `nodeOK_of_evalStep` / `sStepOf_exists_of_evalStep` — the semantic step
  `sStepOf` succeeds whenever the exact rule succeeds (the guards are the same
  predicates on the same data);
* `sStepOf_lit` — the tag-`7` literal step is enclosed by any hint covering the
  literal table's bracket;
* `SJet.s1encl` — every semantic jet is S1-enclosed by its own data;
* `semTrace` — **the semantic chain exists**: walking the certificate's own
  declared hints (the packed recomputation), the trace check
  `nliCheckTraceWith` produces a list of semantic jets whose `X` field *is* the
  declared hint and which are S1-enclosed by it, together with the shape-fold
  `FoldPS fStepPS` output (so the root function is the aligned `f412`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxRecDepth` /
`maxHeartbeats` are elaboration-only.
-/
import Kepler.Text.TaylorCert.QitnpeaTermKit
import Kepler.Text.TaylorCert.QitnpeaAlignKit

namespace Kepler.Text.TaylorCert
namespace QitnpeaTerm

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dZeroI dHalf QR.toQ QR.mul QR.add)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.NliKit
open Kepler.Text.TaylorCert.S1Trace

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-! ## 1. The semantic step exists whenever the exact rule succeeds -/

theorem nodeOK_of_evalStep {n : Nat} {cert : NLICert n} {pre : List (Jet n)}
    {nd : NNode n} {X : Jet n} (h9 : nd.op ≠ 9)
    (h : evalStep cert pre nd = some X) : nodeOK nd = true := by
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  simp only at h9
  by_cases h1 : op = 1
  · subst h1
    simp only [evalStep] at h
    by_cases hlt : a < n
    · simp only [nodeOK, if_pos rfl]
      exact decide_eq_true hlt
    · rw [dif_neg hlt] at h
      cases h
  · by_cases h9' : op = 9
    · exact absurd h9' h9
    · simp only [nodeOK, if_neg h1, if_neg h9']

/-- The semantic step succeeds whenever the exact rule succeeds (tags
`0`–`6`/`10`/`11`). -/
theorem sStepOf_exists_of_evalStep (cert : NLICert 6) (ctx : NLCtx cert)
    {preS : List (SJet ctx.D ctx.c ctx.wQ)} {nd : NNode 6} {X : Jet 6}
    (hok : s1TagOK nd = true) (h7 : nd.op ≠ 7)
    (h : evalStep cert (preS.map (·.X)) nd = some X) :
    ∃ S, sStepOf ctx preS nd = some S ∧ S.X = X := by
  have hop : nd.op ≤ 6 ∨ nd.op = 10 ∨ nd.op = 11 := by
    simp only [s1TagOK, Bool.or_eq_true, decide_eq_true_eq] at hok
    omega
  have h9 : nd.op ≠ 9 := by omega
  have hnode : nodeOK nd = true := nodeOK_of_evalStep h9 h
  obtain ⟨S, hS, hSX⟩ := stdStep_sound_atanW cert ctx preS nd X hnode hop h
  exact ⟨S, by simpa only [sStepOf, if_neg h7] using hS, hSX⟩

/-- **The tag-`7` literal step**: the semantic literal is enclosed by any hint
that covers the exact literal table's bracket. -/
theorem sStepOf_lit {cert : NLICert 6} (ctx : NLCtx cert)
    {preS : List (SJet ctx.D ctx.c ctx.wQ)} {nd : NNode 6} {R Z : Jet 6}
    (h7 : nd.op = 7) (h : lit7E nd = some R) (hcov : coversJet Z R = true) :
    ∃ S0, sStepOf ctx preS nd = some S0 ∧ S1Encl ctx.D ctx.c ctx.wQ S0.f Z := by
  unfold lit7E at h
  by_cases h0 : nd.a = 0
  · rw [if_pos h0] at h
    injection h with h
    subst h
    have hS : sStepOf ctx preS nd = some (piSJet ctx) := by
      simp only [sStepOf, if_pos h7, if_pos h0]
    refine ⟨piSJet ctx, hS, ?_⟩
    exact S1Encl.mono (s1encl_constReal (n := 6) Real.pi piV piMem) hcov
  · rw [if_neg h0] at h
    by_cases h1 : nd.a = 1
    · rw [if_pos h1] at h
      injection h with h
      subst h
      have h2 : ¬(nd.a = 2) := by omega
      have hS : sStepOf ctx preS nd = some (const1SJet ctx) := by
        simp only [sStepOf, if_pos h7, if_neg h0, if_neg h2]
      refine ⟨const1SJet ctx, hS, ?_⟩
      exact S1Encl.mono (s1encl_constReal (n := 6) const1 const1V const1Mem) hcov
    · rw [if_neg h1] at h
      by_cases h2 : nd.a = 2
      · rw [if_pos h2] at h
        injection h with h
        subst h
        have hS : sStepOf ctx preS nd = some (sol0SJet ctx) := by
          simp only [sStepOf, if_pos h7, if_neg h0, if_pos h2]
        refine ⟨sol0SJet ctx, hS, ?_⟩
        exact S1Encl.mono (s1encl_constReal (n := 6) sol0 sol0V sol0Mem) hcov
      · rw [if_neg h2] at h
        cases h

/-! ## 2. Every semantic jet is enclosed by its own data -/

theorem SJet.s1encl {cert : NLICert 6} {ctx : NLCtx cert}
    (S : SJet ctx.D ctx.c ctx.wQ) : S1Encl ctx.D ctx.c ctx.wQ S.f S.X where
  diff2 := S.J.diff2c
  v_mem := by rw [← S.ok.v]; exact S.J.v_mem
  g_mem := fun i => by rw [← S.ok.g i]; exact S.J.g_mem i
  e_mem := fun x hx i j hij => by
    have hok := S.ok.e i j
    simp only [eLN, Jet.eL, dif_pos hij] at hok
    rw [← hok]
    exact S.J.e_mem x hx i j hij

/-! ## 3. The semantic chain over the declared hints -/

/-- **The semantic chain exists.**  Over any declared-hint list `hints` whose
trace check passes, the semantic step produces a list of jets (newest first)
whose `X` field is exactly the declared hint, together with the shape-fold
output of `fStepPS`. -/
theorem semTrace (cert : NLICert 6) (ctx : NLCtx cert) :
    ∀ (nodes : List (NNode 6)) (hints : List (Jet 6)) (pshapes : List PShape6)
      (preS : List (SJet ctx.D ctx.c ctx.wQ))
      (prevF : List ((Fin 6 → ℝ) → ℝ)) (k : Nat),
      hints.length = nodes.length →
      nodes.map nodeShape = pshapes.map PShape6.src →
      preS.map (·.f) = prevF → preS.length = k → posOkS k pshapes →
      nliCheckTraceWith lit7E cert (preS.map (·.X)) (nodes.zip hints) = true →
      ∃ (out : List (SJet ctx.D ctx.c ctx.wQ)) (outF : List ((Fin 6 → ℝ) → ℝ)),
        out.length = preS.length + nodes.length ∧
        out.map (·.X) = hints.reverse ++ preS.map (·.X) ∧
        out.map (·.f) = outF ∧
        FoldPS fStepPS pshapes prevF = some outF
  | [], [], [], preS, prevF, k, _, _, hprev, _, _, _ => by
    exact ⟨preS, prevF, by simp, by simp, hprev, rfl⟩
  | [], [], _ :: _, _, _, _, _, hsh, _, _, _, _ => by simp at hsh
  | [], _ :: _, _, _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, _ :: _, [], _, _, _, _, hsh, _, _, _, _ => by simp at hsh
  | nd :: ns, Z :: zs, ps :: pss, preS, prevF, k, hlen, hsh, hprev, hlenk, hpos, htr => by
    -- trace check
    simp only [List.zip_cons_cons, nliCheckTraceWith, Bool.and_eq_true] at htr
    obtain ⟨hnode, htail⟩ := htr
    simp only [nliCheckNodeWith, Bool.and_eq_true] at hnode
    obtain ⟨_hkids, hnode⟩ := hnode
    cases hR : nliRuleWith lit7E cert (preS.map (·.X)) nd with
    | none => rw [hR] at hnode; cases hnode
    | some R =>
      rw [hR] at hnode
      -- the semantic step for this node (its data is the declared-hint rule result)
      obtain ⟨S', hS', hS1Z⟩ : ∃ S' : SJet ctx.D ctx.c ctx.wQ,
          sStepOf ctx preS nd = some S' ∧ S1Encl ctx.D ctx.c ctx.wQ S'.f Z := by
        by_cases h7 : nd.op = 7
        · have hlit : lit7E nd = some R := by
            simpa only [nliRuleWith, if_pos h7] using hR
          exact sStepOf_lit ctx h7 hlit hnode
        · have hok : s1TagOK nd = true := by
            by_cases h : s1TagOK nd = true
            · exact h
            · rw [nliRuleWith, if_neg h7, if_neg h] at hR
              cases hR
          have hE : evalStep cert (preS.map (·.X)) nd = some R := by
            simpa only [nliRuleWith, if_neg h7, if_pos hok] using hR
          obtain ⟨S', hS', hS'X⟩ := sStepOf_exists_of_evalStep cert ctx hok h7 hE
          refine ⟨S', hS', ?_⟩
          have h1 : S1Encl ctx.D ctx.c ctx.wQ S'.f R := hS'X ▸ SJet.s1encl S'
          exact S1Encl.mono h1 hnode
      -- the shape/function step
      simp only [List.map_cons, List.cons.injEq] at hsh
      obtain ⟨hps, hns⟩ := hsh
      obtain ⟨hpa, hpb, hpos'⟩ := hpos
      obtain ⟨sf, hsf, hS'f⟩ := sStepOf_f cert ctx preS prevF nd hprev S' hS'
      have hlenF : prevF.length = k := by rw [← hprev, List.length_map, hlenk]
      have hfps : fStepPS prevF ps = some sf := by
        rw [fStepPS_eq_fStepS prevF ps (by rw [hlenF]; exact hpa) (by rw [hlenF]; exact hpb)]
        rw [← hps]
        exact hsf
      -- the next semantic jet: the declared hint becomes the data
      let S : SJet ctx.D ctx.c ctx.wQ := ⟨S'.f, hS1Z.toJetN ctx.hc, Z, hS1Z.jetEqN ctx.hc⟩
      have hSf : S.f = S'.f := rfl
      have hSX : S.X = Z := rfl
      -- induction hypothesis
      obtain ⟨out, outF, hlenOut, hmapX, hmapF, hfoldPS⟩ :=
        semTrace cert ctx ns zs pss (S :: preS) (sf :: prevF) (k + 1)
          (by simp only [List.length_cons] at hlen ⊢; omega)
          hns
          (by simp only [List.map_cons, hSf, hS'f, hprev])
          (by simp only [List.length_cons, hlenk])
          hpos'
          (by
            have hXeq : (S :: preS).map (·.X) = Z :: preS.map (·.X) := by
              simp only [List.map_cons, hSX]
            rw [hXeq]
            exact htail)
      have hlen' : out.length = preS.length + (nd :: ns).length := by
        rw [hlenOut]
        simp only [List.length_cons, hlenk]
        omega
      have hmapX' : out.map (·.X) = (Z :: zs).reverse ++ preS.map (·.X) := by
        rw [hmapX, List.map_cons, hSX, List.reverse_cons]
        simp only [List.append_assoc, List.singleton_append]
      have hfold' : FoldPS fStepPS (ps :: pss) prevF = some outF := by
        simp only [FoldPS, hfps]
        exact hfoldPS
      exact ⟨out, outF, hlen', hmapX', hmapF, hfold'⟩

#print axioms nodeOK_of_evalStep
#print axioms sStepOf_exists_of_evalStep
#print axioms sStepOf_lit
#print axioms SJet.s1encl
#print axioms semTrace

end QitnpeaTerm
end Kepler.Text.TaylorCert
