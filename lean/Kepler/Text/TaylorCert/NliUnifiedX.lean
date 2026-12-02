/-
Kepler.Text.TaylorCert.NliUnifiedX — lane `taylor-cert-nli-unified-w1` (2026-12-02).

**The minimal unified NLI checker: per-cert tag-`7` literal table plus the
extended S1 vocabulary (`0`–`6`, `8`/`9`, `10`, `11`).**

The landed generic API (`NliKit`) has

* `nliRuleWith lit7`: tag `7` is a supplied literal table, tags `0`–`6`/`10`
  are the kit's `evalStep` — no tag `11` (wide `atan`);
* `S1Ox`/`S1OxStep`: `s1ruleX` covers `0`–`6`/`8`/`9`/`10`/`11` but tag `7` is
  the fixed `π` bracket.

This module is the union needed by the 42 Ox `atan2`/`dih` debts (see
`docs/archive/scouts/nli-ox-atan2-encoding-w1/`): tag `7` is a **per-certificate**
literal table (any constant with a rational bracket and a membership witness),
and tags `0`–`6`/`8`/`9`/`10`/`11` are the kit's `evalStep` (so tag `11` is the
side-condition-free wide `atan`).  There is no new tag, no 2-argument `atan2`,
and arms `2`–`12` are untouched.

* `Lit7 n` — the literal table `tab` plus the semantic witnesses `q` (bracket),
  `val` (real value), `eq` (`tab` returns exactly `dCst q`) and `mem`
  (`q`'s rounded interval contains `val`);
* `nliRuleWithX` / `nliCheckNodeWithX` / `nliCheckTraceWithX` / `nliCheckWithX`
  — the checker (the `NliKit` walk with `nliRuleWithX`; the operand guard is
  `s1KidsOKX`, which only differs from `s1KidsOK` on `8`/`9`/`11`);
* `nliCheckTraceWithX_sound` / `nliCheckWithX_soundWith` — the fold induction
  (verbatim `NliKit` shape);
* `litSJet` / `sStepX` / `sStepX_sound` — the total semantic step and its
  per-node soundness: tag `7` uses `s1encl_constReal`, tag `11` uses
  `s1encl_atanWide`, tags `8`/`9` use `s1step_matan8`/`s1step_matan9`, the rest
  use `s1step_std`;
* `nliCheckWithX_sound` — the discharged end-to-end theorem (no adapter proof
  obligation beyond `Lit7`);
* `nliRootEnclWithX` / `nliValidAWithX` — root envelope and the Variant A
  `ValidA` bridge on the unified checker.

Tags `8`/`9` are accepted because the landed `s1step_matan8`/`s1step_matan9`
already prove them and rejecting them would make the checker strictly weaker
than `s1ruleX` for no reason; the Ox target only needs tag `11` plus tag `7`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `autoImplicit` is
off (elaboration-only).
-/
import Kepler.Text.TaylorCert.NliBridge
import Kepler.Text.TaylorCert.S1OxStep

namespace Kepler.Text.TaylorCert
namespace NliKit

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dZeroI)
open Kepler.Text.TaylorCert.S1Trace

set_option autoImplicit false

/-! ## The per-cert tag-`7` literal table -/

/-- **A per-certificate tag-`7` literal table with semantic witnesses.**
`tab` is the checker-visible table; `q`/`val`/`eq`/`mem` make every tag-`7`
entry a genuine constant: the table returns the rounded bracket `dCst (q nd)`
and that bracket contains the real value `val nd`. -/
structure Lit7 (n : Nat) where
  tab : NNode n → Option (Jet n)
  q : NNode n → QI
  val : NNode n → ℝ
  eq : ∀ nd, nd.op = 7 → tab nd = some (dCst (q nd))
  mem : ∀ nd, nd.op = 7 → (q nd).toQI.mem (val nd)

/-! ## The unified rule and checker -/

/-- **The unified local rule.**  Tag `7` is dispatched to the per-cert literal
table; tags accepted by `s1TagOKX` (`0`–`6`, `8`/`9`, `10`, `11`) are the kit's
`evalStep`; everything else is rejected. -/
noncomputable def nliRuleWithX {n : Nat} (lit7 : NNode n → Option (Jet n))
    (cert : NLICert n) (pre : List (Jet n)) (nd : NNode n) : Option (Jet n) :=
  if nd.op = 7 then lit7 nd
  else if s1TagOKX nd then evalStep cert pre nd
  else none

/-- Off tag `7`, the unified rule is exactly the extended S1 rule. -/
theorem nliRuleWithX_s1ruleX {n : Nat} (lit7 : NNode n → Option (Jet n))
    (cert : NLICert n) (pre : List (Jet n)) (nd : NNode n) (h7 : nd.op ≠ 7) :
    nliRuleWithX lit7 cert pre nd = s1ruleX cert pre nd := by
  simp only [nliRuleWithX, s1ruleX, if_neg h7]

/-- One node: the declared hint `Z` must contain the unified local
recalculation from the declared prefix.  The operand guard is `s1KidsOKX`
(identical to `s1KidsOK` on tags `0`–`6`/`7`/`10`, and correct for `8`/`9`/`11`
where `b` is an arm id / unused). -/
noncomputable def nliCheckNodeWithX {n : Nat} (lit7 : NNode n → Option (Jet n))
    (cert : NLICert n) (pre : List (Jet n)) (Z : Jet n) (nd : NNode n) : Bool :=
  s1KidsOKX pre.length nd &&
    (match nliRuleWithX lit7 cert pre nd with
     | some R => coversJet Z R
     | none => false)

/-- The forward walk over an explicit (node, hint) trace (unified variant). -/
noncomputable def nliCheckTraceWithX {n : Nat} (lit7 : NNode n → Option (Jet n))
    (cert : NLICert n) (pre : List (Jet n)) :
    List (NNode n × Jet n) → Bool
  | [] => true
  | (nd, Z) :: rest =>
      nliCheckNodeWithX lit7 cert pre Z nd && nliCheckTraceWithX lit7 cert (Z :: pre) rest

/-- **The unified checker**: the hint list must have exactly one entry per node,
and the forward walk over `nodes.zip hints.reverse` must accept. -/
noncomputable def nliCheckWithX {n : Nat} (lit7 : NNode n → Option (Jet n))
    (c : NliCert n) : Bool :=
  decide (c.hints.length = c.kit.nodes.length) &&
    nliCheckTraceWithX lit7 c.kit [] c.trace

/-! ## Fold soundness (same induction as `NliKit`) -/

/-- **Fold soundness of the unified checker.**  A passing trace plus a
succeeding semantic fold yields the S1 envelope for every produced
(semantic jet, declared hint) pair. -/
theorem nliCheckTraceWithX_sound {n : Nat} (lit7 : NNode n → Option (Jet n))
    (cert : NLICert n) (ctx : NLCtx cert)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ))
    (hstep : ∀ (preS : List (SJet ctx.D ctx.c ctx.wQ)) (preD : List (Jet n))
        (nd : NNode n) (R Z : Jet n) (S : SJet ctx.D ctx.c ctx.wQ),
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      nliRuleWithX lit7 cert preD nd = some R → sStep preS nd = some S →
      coversJet Z R = true → S1Encl ctx.D ctx.c ctx.wQ S.f Z) :
    ∀ (trace : List (NNode n × Jet n)) (preS : List (SJet ctx.D ctx.c ctx.wQ))
      (preD : List (Jet n)),
      preD.length = preS.length →
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      nliCheckTraceWithX lit7 cert preD trace = true →
      ∀ preS', Fold sStep (trace.map (·.1)) preS = some preS' →
        ∃ preD' : List (Jet n),
          preD' = (trace.map (·.2)).reverse ++ preD ∧
          preD'.length = preS'.length ∧
          (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
            idxGetG preS' a = some A' → idxGetG preD' a = some A →
            S1Encl ctx.D ctx.c ctx.wQ A'.f A)
  | [], preS, preD, hlen, hen, _, preS', hfold => by
      simp only [List.map_nil] at hfold
      simp only [Fold, Option.some.injEq] at hfold
      subst hfold
      refine ⟨preD, ?_, hlen, hen⟩
      rw [List.map_nil, List.reverse_nil, List.nil_append]
  | (nd, Z) :: rest, preS, preD, hlen, hen, hck, preS', hfold => by
      simp only [nliCheckTraceWithX] at hck
      rw [Bool.and_eq_true] at hck
      obtain ⟨hhead, htail⟩ := hck
      simp only [nliCheckNodeWithX] at hhead
      rw [Bool.and_eq_true] at hhead
      obtain ⟨_hkids, hhead⟩ := hhead
      cases hrule : nliRuleWithX lit7 cert preD nd with
      | none => rw [hrule] at hhead; cases hhead
      | some R =>
        rw [hrule] at hhead
        simp only [List.map_cons, Fold] at hfold
        split at hfold
        · rename_i S hS
          have hnode : S1Encl ctx.D ctx.c ctx.wQ S.f Z :=
            hstep preS preD nd R Z S hen hrule hS hhead
          have hen' : ∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
              idxGetG (S :: preS) a = some A' → idxGetG (Z :: preD) a = some A →
              S1Encl ctx.D ctx.c ctx.wQ A'.f A := by
            intro a A' A hA' hA
            rw [idxGetG_cons] at hA'
            rw [idxGetG_cons] at hA
            by_cases ha : a < preS.length
            · have haD : a < preD.length := by omega
              rw [if_pos ha] at hA'
              rw [if_pos haD] at hA
              exact hen a A' A hA' hA
            · rw [if_neg ha] at hA'
              have haD : ¬ a < preD.length := by omega
              rw [if_neg haD] at hA
              injection hA' with hA'eq
              injection hA with hAeq
              subst hA'eq
              subst hAeq
              exact hnode
          have hlen' : (Z :: preD).length = (S :: preS).length := by
            simp only [List.length_cons]; omega
          obtain ⟨preD'', hpreD'', hlen'', hen''⟩ :=
            nliCheckTraceWithX_sound lit7 cert ctx sStep hstep rest (S :: preS) (Z :: preD)
              hlen' hen' htail preS' hfold
          refine ⟨preD'', ?_, hlen'', hen''⟩
          rw [hpreD'']
          simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        · cases hfold

/-- **Soundness of `nliCheckWithX`** (generic `hstep`): a passing certificate
plus a succeeding semantic fold gives the S1 envelope for every produced
(semantic jet, declared hint) pair, with the declared-hint list exactly
`c.hints` (fold order). -/
theorem nliCheckWithX_soundWith {n : Nat} (lit7 : NNode n → Option (Jet n))
    (c : NliCert n) (ctx : NLCtx c.kit)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ))
    (hstep : ∀ (preS : List (SJet ctx.D ctx.c ctx.wQ)) (preD : List (Jet n))
        (nd : NNode n) (R Z : Jet n) (S : SJet ctx.D ctx.c ctx.wQ),
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      nliRuleWithX lit7 c.kit preD nd = some R → sStep preS nd = some S →
      coversJet Z R = true → S1Encl ctx.D ctx.c ctx.wQ S.f Z)
    (hcheck : nliCheckWithX lit7 c = true)
    {preS : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold sStep c.kit.nodes [] = some preS) :
    ∃ preD' : List (Jet n),
      preD' = c.hints ∧ preD'.length = preS.length ∧
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD' a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) := by
  unfold nliCheckWithX at hcheck
  rw [Bool.and_eq_true] at hcheck
  obtain ⟨hlen, htrace⟩ := hcheck
  have hlen' : c.kit.nodes.length = c.hints.length := (of_decide_eq_true hlen).symm
  have hnlen : c.kit.nodes.length = c.hintsEval.length := by
    simp only [NliCert.hintsEval, List.length_reverse]
    exact hlen'
  have hmap1 : c.trace.map (·.1) = c.kit.nodes := by
    simp only [NliCert.trace]
    exact map_fst_zip_of_length_eq _ _ hnlen
  have hmap2 : c.trace.map (·.2) = c.hintsEval := by
    simp only [NliCert.trace, NliCert.hintsEval]
    exact map_snd_zip_of_length_eq _ _ hnlen
  have hen0 : ∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
      idxGetG ([] : List (SJet ctx.D ctx.c ctx.wQ)) a = some A' →
      idxGetG ([] : List (Jet n)) a = some A →
      S1Encl ctx.D ctx.c ctx.wQ A'.f A := by
    intro a A' A h1 _
    simp only [idxGetG, nthOptG] at h1
    cases h1
  have hfold' : Fold sStep (c.trace.map (·.1)) [] = some preS := by
    rw [hmap1]; exact hfold
  obtain ⟨preD', hpreD', hlenD, hen'⟩ :=
    nliCheckTraceWithX_sound lit7 c.kit ctx sStep hstep c.trace [] [] (by rfl) hen0 htrace
      preS hfold'
  refine ⟨preD', ?_, ?_, hen'⟩
  · rw [hpreD', hmap2, NliCert.hintsEval, List.reverse_reverse, List.append_nil]
  · exact hlenD

/-! ## The semantic step for the unified vocabulary -/

/-- The literal semantic jet: a constant with the per-cert bracket.  This is
the general form of `nliPiSJet` (`π` is the special case
`val := Real.pi`, `q := jpiV`). -/
noncomputable def litSJet {n : Nat} {cert : NLICert n} (ctx : NLCtx cert)
    (v : ℝ) (I : QI) (hm : I.toQI.mem v) : SJet ctx.D ctx.c ctx.wQ :=
  ⟨fun _ => v,
    gridJetN (hCstN v I.toQI hm ctx.D ctx.c ctx.wQ ctx.hc),
    dCst (n := n) I,
    stepCstN v I hm ctx.hc⟩

/-- **The semantic step of the unified checker**: tag `7` is the per-cert
literal (`Lit7`), tags `8`/`9` are the kit's `matan` step, everything else is
the kit's `stdStep` (which covers `0`–`6`, `10`, `11`). -/
noncomputable def sStepX {n : Nat} (L : Lit7 n) (cert : NLICert n) (ctx : NLCtx cert) :
    List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ) :=
  fun prev nd =>
    if h7 : nd.op = 7 then some (litSJet ctx (L.val nd) (L.q nd) (L.mem nd h7))
    else if nd.op = 8 ∨ nd.op = 9 then sStepMN cert ctx prev nd
    else stdStep cert ctx prev nd

/-- **Per-node soundness of the unified semantic step** (no extra hypotheses):
the checker's hstep, with `s1encl_constReal` on tag `7`, `s1encl_atanWide` (via
`s1step_std11`) on tag `11`, the landed `matan` steps on `8`/`9`, and
`s1step_std` elsewhere. -/
theorem sStepX_sound {n : Nat} (L : Lit7 n) (cert : NLICert n) (ctx : NLCtx cert) :
    ∀ (preS : List (SJet ctx.D ctx.c ctx.wQ)) (preD : List (Jet n))
      (nd : NNode n) (R Z : Jet n) (S : SJet ctx.D ctx.c ctx.wQ),
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      nliRuleWithX L.tab cert preD nd = some R → sStepX L cert ctx preS nd = some S →
      coversJet Z R = true → S1Encl ctx.D ctx.c ctx.wQ S.f Z := by
  intro preS preD nd R Z S hen hrule hS hcov
  by_cases h7 : nd.op = 7
  · have hlit : L.tab nd = some (dCst (L.q nd)) := L.eq nd h7
    have hR : R = dCst (L.q nd) := by
      have h := hrule
      rw [nliRuleWithX, if_pos h7] at h
      rw [hlit, Option.some.injEq] at h
      exact h.symm
    have hS' : S = litSJet ctx (L.val nd) (L.q nd) (L.mem nd h7) := by
      have h := hS
      simp only [sStepX] at h
      rw [dif_pos h7] at h
      injection h with h'
      exact h'.symm
    subst hS'
    rw [hR] at hcov
    exact S1Encl.mono (s1encl_constReal (n := n) (L.val nd) (L.q nd) (L.mem nd h7)) hcov
  · have hs1 : s1ruleX cert preD nd = some R := by
      rw [← nliRuleWithX_s1ruleX L.tab cert preD nd h7]
      exact hrule
    by_cases h8 : nd.op = 8
    · have hS' : sStepMN cert ctx preS nd = some S := by
        simpa only [sStepX, dif_neg h7, if_pos (Or.inl h8)] using hS
      exact s1step_matan8 cert ctx hen h8 hs1 hS' hcov
    · by_cases h9 : nd.op = 9
      · have hS' : sStepMN cert ctx preS nd = some S := by
          simpa only [sStepX, dif_neg h7, if_pos (Or.inr h9)] using hS
        exact s1step_matan9 cert ctx hen h9 hs1 hS' hcov
      · have h89 : ¬ (nd.op = 8 ∨ nd.op = 9) := by
          rintro (h | h)
          · exact h8 h
          · exact h9 h
        by_cases h11 : nd.op = 11
        · have hS' : stdStep cert ctx preS nd = some S := by
            simp only [sStepX, dif_neg h7, if_neg h89] at hS
            exact hS
          exact s1step_std11 cert ctx hen h11 hs1 hS' hcov
        · have hS' : stdStep cert ctx preS nd = some S := by
            simp only [sStepX, dif_neg h7, if_neg h89] at hS
            exact hS
          have hs1' : s1rule cert preD nd = some R := by
            rw [← s1ruleX_eq_s1rule cert preD nd h8 h9 h11]
            exact hs1
          exact s1step_std cert ctx hen hs1' hS' hcov

/-- **Soundness of the unified checker** (discharged): a passing
`nliCheckWithX` plus a succeeding `sStepX` fold gives the S1 envelope for every
produced (semantic jet, declared hint) pair, with the declared-hint list
exactly `c.hints`.  The only inputs beyond the certificate are the `Lit7`
witnesses. -/
theorem nliCheckWithX_sound {n : Nat} (L : Lit7 n) (c : NliCert n) (ctx : NLCtx c.kit)
    (hcheck : nliCheckWithX L.tab c = true)
    {preS : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold (sStepX L c.kit ctx) c.kit.nodes [] = some preS) :
    ∃ preD' : List (Jet n),
      preD' = c.hints ∧ preD'.length = preS.length ∧
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD' a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) :=
  nliCheckWithX_soundWith L.tab c ctx (sStepX L c.kit ctx) (sStepX_sound L c.kit ctx)
    hcheck hfold

/-! ## Root envelope and the Variant A bridge -/

/-- **Root envelope (unified)**: when the hints are `root :: rest` (fold order),
the root semantic jet is S1-enclosed by `root`. -/
theorem nliRootEnclWithX {n : Nat} (L : Lit7 n) (c : NliCert n) (ctx : NLCtx c.kit)
    (hcheck : nliCheckWithX L.tab c = true)
    {root : Jet n} {rest : List (Jet n)} (hhints : c.hints = root :: rest)
    {r : SJet ctx.D ctx.c ctx.wQ} {rs : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold (sStepX L c.kit ctx) c.kit.nodes [] = some (r :: rs)) :
    S1Encl ctx.D ctx.c ctx.wQ r.f root := by
  obtain ⟨preD', hpreD', hlen, hen⟩ :=
    nliCheckWithX_sound L c ctx hcheck (preS := r :: rs) hfold
  have hpreD'' : preD' = root :: rest := by rw [hpreD', hhints]
  rw [hpreD''] at hlen hen
  have hlen' : rest.length = rs.length := by
    simp only [List.length_cons] at hlen
    omega
  have hi : idxGetG (r :: rs) rs.length = some r := idxGetG_self r rs
  have hd : idxGetG (root :: rest) rest.length = some root := idxGetG_self root rest
  rw [← hlen'] at hi
  exact hen rest.length r root hi hd

/-- **Variant A bridge (unified)**: the root envelope yields `ValidA` for the
root function on the certificate box, with the data `nliData`. -/
theorem nliValidAWithX {n : Nat} (L : Lit7 n) (c : NliCert n) (ctx : NLCtx c.kit)
    (hcheck : nliCheckWithX L.tab c = true)
    {root : Jet n} {rest : List (Jet n)} (hhints : c.hints = root :: rest)
    {r : SJet ctx.D ctx.c ctx.wQ} {rs : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold (sStepX L c.kit ctx) c.kit.nodes [] = some (r :: rs))
    (hD : ctx.D = (nliBox c.kit).toSet) :
    ValidA r.f (nliBox c.kit) (nliData c.kit root) where
  f_mem := by
    have h := nliRootEnclWithX L c ctx hcheck hhints hfold
    have hC : ctx.c = (nliData c.kit root).cR := by
      rw [NLCtx.hcdef]; rfl
    simpa only [nliData, hC] using h.v_mem
  g_mem := by
    intro i
    have h := nliRootEnclWithX L c ctx hcheck hhints hfold
    have hC : ctx.c = (nliData c.kit root).cR := by
      rw [NLCtx.hcdef]; rfl
    simpa only [nliData, hC] using h.g_mem i
  h_mem := by
    intro x hx i j hij
    exact (nliRootEnclWithX L c ctx hcheck hhints hfold).e_mem x (by rwa [hD]) i j hij
  diff2c := by
    intro x hx
    exact (nliRootEnclWithX L c ctx hcheck hhints hfold).diff2 x (by rwa [hD])

#print axioms nliRuleWithX_s1ruleX
#print axioms nliCheckTraceWithX_sound
#print axioms nliCheckWithX_soundWith
#print axioms sStepX_sound
#print axioms nliCheckWithX_sound
#print axioms nliRootEnclWithX
#print axioms nliValidAWithX

end NliKit
end Kepler.Text.TaylorCert
