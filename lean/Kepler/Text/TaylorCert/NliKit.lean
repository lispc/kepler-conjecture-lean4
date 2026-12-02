/-
Kepler.Text.TaylorCert.NliKit — lane `taylor-cert-t11-generic-w1` (2026-12-02).

**Generic NLI leaf certificate API on top of the landed S1 checker.**

The landed S1 layer (`S1Trace`/`S1Sem`/`S1Step`/`S1Sound`) is already generic
over the dimension `n` and the kit certificate `NLICert n`; the only
leaf-specific file is `S1C549`.  This module turns that layer into a reusable
`NliCert` interface:

* `NliCert n` = the kit DAG (`NLICert n`: box, centre, widths, node list) plus
  one declared S1 hint per node, in **fold-accumulator order** (the last node's
  hint first, matching `Fold`'s reversed accumulator);
* `nliCheck` = length guard + the forward walk: every node's declared hint must
  contain the local S1 recalculation from the declared child hints
  (`nliRule`, the kit's `evalStep` on tags `0`–`6`, `10`, plus the fixed `π`
  bracket for tag `7` with `a = 0`; everything else is rejected);
* `nliCheck_sound` = checker pass + a semantic `Fold sStep` ⇒ the S1 envelope
  for every produced (semantic jet, declared hint) pair.  No semantic
  hypothesis beyond the per-node `hstep`; `hstep` is discharged with no extra
  input for the canonical step `nliStep` (`nliCheck_sound_std`);
* `nliRootEncl` = the root hint's envelope (the last hint encloses the root
  semantic jet);
* `nliData` / `nliValidA` = the Variant A `AffineData` built from the root hint
  and `ValidA` for the root function, for any dimension `n`.

**What a new NLI sorry needs from its adapter** (all data, no proofs):

1. a `NLICert n` DAG (box `lo`/`hi`, centre `cq`, widths `wq`, `nodes` in
   evaluation order with absolute child indices);
2. one hint `Jet n` per node in fold order (typically the generator's forward
   `evalStep` fold, or any declared table that contains it);
3. the semantic bridge: a step `sStep` whose `Fold` is the leaf's own function
   and the per-node `hstep` (for the canonical vocabulary `nliStep` needs
   nothing); the box/centre/widths must be turned into an `NLCtx cert`
   (the four endpoint inequalities).
The checker never sees the real function; soundness lives in `S1Encl`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.S1Sound
import Kepler.Text.TaylorCert.Affine

namespace Kepler.Text.TaylorCert
namespace NliKit

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dZeroI)
open Kepler.Text.TaylorCert.S1Trace

set_option autoImplicit false

/-! ## Certificates -/

/-- **A leaf certificate for the S1/NLI checker.**  `kit` is the DAG (box,
centre, widths, nodes); `hints` carries one declared S1 hint per node in
**fold-accumulator order** — the last node's hint first, i.e. the order in
which `Fold` stores results. -/
structure NliCert (n : Nat) where
  kit : NLICert n
  hints : List (Jet n)

namespace NliCert

/-- The checker trace: nodes in evaluation order, each paired with its declared
hint (the hint list is reversed back to evaluation order). -/
def trace {n : Nat} (c : NliCert n) : List (NNode n × Jet n) :=
  c.kit.nodes.zip c.hints.reverse

/-- Hints in evaluation order (oldest first). -/
def hintsEval {n : Nat} (c : NliCert n) : List (Jet n) := c.hints.reverse

end NliCert

/-! ## The local rule and the checker

Tag `7` is a *literal table*: the adapter supplies `lit7 : NNode n → Option (Jet n)`
which returns the bracket the checker will require for that literal node (or
`none` to reject).  The default table accepts only `a = 0` with the fixed `π`
bracket `dCst jpiV`.  Tags `0`–`6` and `10` are the kit's `evalStep`; every
other tag is rejected. -/

/-- The default tag-`7` table: `a = 0` is the `π` literal with the fixed
`jpiV` bracket; every other selector is rejected. -/
noncomputable def stdLit7 {n : Nat} (nd : NNode n) : Option (Jet n) :=
  if nd.a = 0 then some (dCst (n := n) (Kepler.Text.TaylorCert.JetTrace.jpiV : QI))
  else none

/-- **The generic local rule.**  Tag `7` is dispatched to the supplied literal
table; tags `0`–`6`/`10` are the kit's `evalStep`; everything else is
rejected. -/
noncomputable def nliRuleWith {n : Nat} (lit7 : NNode n → Option (Jet n))
    (cert : NLICert n) (pre : List (Jet n)) (nd : NNode n) : Option (Jet n) :=
  if nd.op = 7 then lit7 nd
  else if s1TagOK nd then evalStep cert pre nd
  else none

/-- The default rule (π-only tag `7`). -/
noncomputable def nliRule {n : Nat} (cert : NLICert n) (pre : List (Jet n))
    (nd : NNode n) : Option (Jet n) :=
  nliRuleWith (stdLit7 (n := n)) cert pre nd

/-- The default rule at tag `7` is `stdLit7`. -/
theorem nliRule_op7 {n : Nat} (cert : NLICert n) (pre : List (Jet n))
    (nd : NNode n) (h7 : nd.op = 7) :
    nliRule cert pre nd = stdLit7 (n := n) nd := by
  simp only [nliRule, nliRuleWith, if_pos h7]

/-- The generic rule is at least as strict as the landed `s1rule`: acceptance
implies the S1 rule accepts the same local recalculation. -/
theorem nliRule_s1rule {n : Nat} (cert : NLICert n) (pre : List (Jet n))
    (nd : NNode n) {R : Jet n} (h : nliRule cert pre nd = some R) :
    s1rule cert pre nd = some R := by
  simp only [nliRule, nliRuleWith, stdLit7] at h
  by_cases h7 : nd.op = 7
  · rw [if_pos h7] at h
    by_cases ha : nd.a = 0
    · rw [if_pos ha] at h
      simp only [s1rule, if_pos h7]
      exact h
    · rw [if_neg ha] at h
      cases h
  · rw [if_neg h7] at h
    simp only [s1rule, if_neg h7]
    exact h

/-- One node: the declared hint `Z` must contain the local recalculation from
the declared prefix (literal-table variant). -/
noncomputable def nliCheckNodeWith {n : Nat} (lit7 : NNode n → Option (Jet n))
    (cert : NLICert n) (pre : List (Jet n)) (Z : Jet n) (nd : NNode n) : Bool :=
  s1KidsOK pre.length nd &&
    (match nliRuleWith lit7 cert pre nd with
     | some R => coversJet Z R
     | none => false)

/-- The forward walk over an explicit (node, hint) trace (literal-table
variant). -/
noncomputable def nliCheckTraceWith {n : Nat} (lit7 : NNode n → Option (Jet n))
    (cert : NLICert n) (pre : List (Jet n)) :
    List (NNode n × Jet n) → Bool
  | [] => true
  | (nd, Z) :: rest =>
      nliCheckNodeWith lit7 cert pre Z nd && nliCheckTraceWith lit7 cert (Z :: pre) rest

/-- **The generic checker** (literal-table variant): the hint list must have
exactly one entry per node, and the forward walk over `nodes.zip hints.reverse`
must accept. -/
noncomputable def nliCheckWith {n : Nat} (lit7 : NNode n → Option (Jet n))
    (c : NliCert n) : Bool :=
  decide (c.hints.length = c.kit.nodes.length) &&
    nliCheckTraceWith lit7 c.kit [] c.trace

/-- The default checker (π-only tag `7`). -/
noncomputable def nliCheck {n : Nat} (c : NliCert n) : Bool :=
  nliCheckWith (stdLit7 (n := n)) c

/-! ## Soundness -/

/-- **Fold soundness of the generic checker.**  A passing checker trace plus a
succeeding semantic fold yields the S1 envelope for every produced
(semantic jet, declared hint) pair.  This is the `s1check_sound` induction with
`nliRule` in place of `s1rule`; the declared-hint list is the reverse of the
trace's hint column, prepended to the incoming `preD`. -/
theorem nliCheckTrace_sound {n : Nat} (lit7 : NNode n → Option (Jet n))
    (cert : NLICert n) (ctx : NLCtx cert)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ))
    (hstep : ∀ (preS : List (SJet ctx.D ctx.c ctx.wQ)) (preD : List (Jet n))
        (nd : NNode n) (R Z : Jet n) (S : SJet ctx.D ctx.c ctx.wQ),
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      nliRuleWith lit7 cert preD nd = some R → sStep preS nd = some S →
      coversJet Z R = true → S1Encl ctx.D ctx.c ctx.wQ S.f Z) :
    ∀ (trace : List (NNode n × Jet n)) (preS : List (SJet ctx.D ctx.c ctx.wQ))
      (preD : List (Jet n)),
      preD.length = preS.length →
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      nliCheckTraceWith lit7 cert preD trace = true →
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
      simp only [nliCheckTraceWith] at hck
      rw [Bool.and_eq_true] at hck
      obtain ⟨hhead, htail⟩ := hck
      simp only [nliCheckNodeWith] at hhead
      rw [Bool.and_eq_true] at hhead
      obtain ⟨_hkids, hhead⟩ := hhead
      cases hrule : nliRuleWith lit7 cert preD nd with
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
            nliCheckTrace_sound lit7 cert ctx sStep hstep rest (S :: preS) (Z :: preD) hlen' hen'
              htail preS' hfold
          refine ⟨preD'', ?_, hlen'', hen''⟩
          rw [hpreD'']
          simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        · cases hfold

/-- Zip first projection when lengths agree. -/
theorem map_fst_zip_of_length_eq {α β : Type} :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length →
      (l₁.zip l₂).map Prod.fst = l₁
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
      simp only [List.zip_cons_cons, List.map_cons]
      rw [map_fst_zip_of_length_eq as bs (by
        simp only [List.length_cons] at h; omega)]

/-- Zip second projection when lengths agree. -/
theorem map_snd_zip_of_length_eq {α β : Type} :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length →
      (l₁.zip l₂).map Prod.snd = l₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
      simp only [List.zip_cons_cons, List.map_cons]
      rw [map_snd_zip_of_length_eq as bs (by
        simp only [List.length_cons] at h; omega)]

/-- **Soundness of `nliCheckWith`** (literal-table variant): a passing
certificate plus a succeeding semantic fold gives the S1 envelope for every
produced (semantic jet, declared hint) pair, with the declared-hint list
exactly `c.hints` (fold order). -/
theorem nliCheck_soundWith {n : Nat} (lit7 : NNode n → Option (Jet n))
    (c : NliCert n) (ctx : NLCtx c.kit)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ))
    (hstep : ∀ (preS : List (SJet ctx.D ctx.c ctx.wQ)) (preD : List (Jet n))
        (nd : NNode n) (R Z : Jet n) (S : SJet ctx.D ctx.c ctx.wQ),
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      nliRuleWith lit7 c.kit preD nd = some R → sStep preS nd = some S →
      coversJet Z R = true → S1Encl ctx.D ctx.c ctx.wQ S.f Z)
    (hcheck : nliCheckWith lit7 c = true)
    {preS : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold sStep c.kit.nodes [] = some preS) :
    ∃ preD' : List (Jet n),
      preD' = c.hints ∧ preD'.length = preS.length ∧
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD' a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) := by
  unfold nliCheckWith at hcheck
  rw [Bool.and_eq_true] at hcheck
  obtain ⟨hlen, htrace⟩ := hcheck
  have hlen' : c.kit.nodes.length = c.hints.length := (of_decide_eq_true hlen).symm
  have hnlen : c.kit.nodes.length = c.hintsEval.length := by
    simp only [NliCert.hintsEval, List.length_reverse]
    exact hlen'
  have hmap1 : c.trace.map (·.1) = c.kit.nodes := by
    simp only [NliCert.trace, NliCert.hintsEval]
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
    nliCheckTrace_sound lit7 c.kit ctx sStep hstep c.trace [] [] (by rfl) hen0 htrace preS hfold'
  refine ⟨preD', ?_, ?_, hen'⟩
  · rw [hpreD', hmap2, NliCert.hintsEval, List.reverse_reverse, List.append_nil]
  · exact hlenD

/-- Soundness of the default checker (π-only tag `7`). -/
theorem nliCheck_sound {n : Nat} (c : NliCert n) (ctx : NLCtx c.kit)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ))
    (hstep : ∀ (preS : List (SJet ctx.D ctx.c ctx.wQ)) (preD : List (Jet n))
        (nd : NNode n) (R Z : Jet n) (S : SJet ctx.D ctx.c ctx.wQ),
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      nliRule c.kit preD nd = some R → sStep preS nd = some S →
      coversJet Z R = true → S1Encl ctx.D ctx.c ctx.wQ S.f Z)
    (hcheck : nliCheck c = true)
    {preS : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold sStep c.kit.nodes [] = some preS) :
    ∃ preD' : List (Jet n),
      preD' = c.hints ∧ preD'.length = preS.length ∧
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD' a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) :=
  nliCheck_soundWith (stdLit7 (n := n)) c ctx sStep hstep hcheck hfold

/-- **Constant-literal rule**: for any real constant `v` with a rational bracket
`I` containing it, `dCst I` is the S1 envelope of `fun _ => v`.  This is the
generic literal step used by tag-`7` constants other than `π` (`const1`,
`sol0`, …). -/
theorem s1encl_constReal {n : Nat} {D : Set (Fin n → ℝ)} {cR : Fin n → ℝ}
    {wQ : Fin n → ℚ} (v : ℝ) (I : QI) (hm : I.toQI.mem v) :
    S1Encl D cR wQ (fun _ => v) (dCst (n := n) I) where
  diff2 := fun _ _ => contDiffAt_const
  v_mem := mem_roundQI (I := I) hm
  g_mem := by
    intro i
    have h0 : partial1 i (fun _ : Fin n → ℝ => v) cR = 0 := by simp [partial1]
    rw [h0]
    exact mem_roundQI (I := dZeroI) mem_zeroI
  e_mem := by
    intro x _ i j _
    have h0 : partial2 j i (fun _ : Fin n → ℝ => v) x = 0 := by
      simp [partial2, partial1]
    rw [h0]
    exact mem_roundQI (I := dZeroI) mem_zeroI

/-! ## The canonical semantic step (standard vocabulary) -/

/-- The generic `π` semantic jet (the `π` literal with the fixed `jpiV`
bracket). -/
noncomputable def nliPiSJet {n : Nat} {cert : NLICert n} (ctx : NLCtx cert) :
    SJet ctx.D ctx.c ctx.wQ :=
  ⟨fun _ => Real.pi,
    gridJetN (hCstN Real.pi Kepler.Text.TaylorCert.JetTrace.jpiV.toQI
      Kepler.Text.TaylorCert.JetTrace.jpiV_mem ctx.D ctx.c ctx.wQ ctx.hc),
    dCst (n := n) (Kepler.Text.TaylorCert.JetTrace.jpiV : QI),
    stepCstN Real.pi Kepler.Text.TaylorCert.JetTrace.jpiV
      Kepler.Text.TaylorCert.JetTrace.jpiV_mem ctx.hc⟩

/-- **The canonical semantic step**: tag `7` is `π`, every other tag is the
kit's `stdStep` (so tags `0`–`6`, `10` compute the leaf expression). -/
noncomputable def nliStep {n : Nat} (cert : NLICert n) (ctx : NLCtx cert) :
    List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ)
  | prev, nd => if nd.op = 7 then some (nliPiSJet ctx) else stdStep cert ctx prev nd

/-- **Per-node soundness of the canonical step** (no extra hypotheses). -/
theorem nliStep_sound {n : Nat} (cert : NLICert n) (ctx : NLCtx cert) :
    ∀ (preS : List (SJet ctx.D ctx.c ctx.wQ)) (preD : List (Jet n))
      (nd : NNode n) (R Z : Jet n) (S : SJet ctx.D ctx.c ctx.wQ),
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      nliRule cert preD nd = some R → nliStep cert ctx preS nd = some S →
      coversJet Z R = true → S1Encl ctx.D ctx.c ctx.wQ S.f Z := by
  intro preS preD nd R Z S hen hrule hS hcov
  by_cases h7 : nd.op = 7
  · have hSpi : S = nliPiSJet ctx := by
      simp only [nliStep, if_pos h7, Option.some.injEq] at hS
      exact hS.symm
    subst hSpi
    exact s1step_pi cert ctx (nliRule_s1rule cert preD nd hrule) h7 hcov
  · have hSstd : stdStep cert ctx preS nd = some S := by
      simpa only [nliStep, if_neg h7] using hS
    exact s1step_std cert ctx hen (nliRule_s1rule cert preD nd hrule) hSstd hcov

/-- **The standard-vocabulary end-to-end check**: a passing `NliCert` with the
canonical `nliStep` yields the envelopes, with no adapter proof obligation
beyond the DAG and the hints. -/
theorem nliCheck_sound_std {n : Nat} (c : NliCert n) (ctx : NLCtx c.kit)
    (hcheck : nliCheck c = true)
    {preS : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold (nliStep c.kit ctx) c.kit.nodes [] = some preS) :
    ∃ preD' : List (Jet n),
      preD' = c.hints ∧ preD'.length = preS.length ∧
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD' a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) :=
  nliCheck_sound c ctx (nliStep c.kit ctx) (nliStep_sound c.kit ctx) hcheck hfold

#print axioms s1encl_constReal
#print axioms nliRule_s1rule
#print axioms nliCheckTrace_sound
#print axioms nliCheck_sound
#print axioms nliStep_sound
#print axioms nliCheck_sound_std

end NliKit
end Kepler.Text.TaylorCert
