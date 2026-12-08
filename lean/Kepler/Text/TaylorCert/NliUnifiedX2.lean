/-
Kepler.Text.TaylorCert.NliUnifiedX2 — lane `t11-prulex-k2-chain-w1` (2026-12-07).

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
* `nliRuleWithX2` / `nliCheckNodeWithX2` / `nliCheckTraceWithX2` / `nliCheckWithX2`
  — the checker (the `NliKit` walk with `nliRuleWithX2`; the operand guard is
  `s1KidsOKX2`, which only differs from `s1KidsOK` on `8`/`9`/`11`);
* `nliCheckTraceWithX2_sound` / `nliCheckWithX2_soundWith` — the fold induction
  (verbatim `NliKit` shape);
* `litSJet` / `sStepX2` / `sStepX2_sound` — the total semantic step and its
  per-node soundness: tag `7` uses `s1encl_constReal`, tag `11` uses
  `s1encl_atanWide`, tags `8`/`9` use `s1step_matan8`/`s1step_matan9`, the rest
  use `s1step_std`;
* `nliCheckWithX2_sound` — the discharged end-to-end theorem (no adapter proof
  obligation beyond `Lit7`);
* `nliRootEnclWithX2` / `nliValidAWithX2` — root envelope and the Variant A
  `ValidA` bridge on the unified checker.

Tags `8`/`9` are accepted because the landed `s1step_matan8`/`s1step_matan9`
already prove them and rejecting them would make the checker strictly weaker
than `s1ruleX` for no reason; the Ox target only needs tag `11` plus tag `7`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `autoImplicit` is
off (elaboration-only).
-/
import Kepler.Text.TaylorCert.NliBridge
import Kepler.Text.TaylorCert.S1OxStep
import Kepler.Text.TaylorCert.NliUnifiedX

namespace Kepler.Text.TaylorCert
namespace NliKit

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI dZero dOne dZeroI roundQI toQI_roundQI outer_roundOutK
   toQI_add toQI_mul)
open Kepler.Text.TaylorCert.S1Trace


set_option autoImplicit false

/-! ## The extended `X2` vocabulary (tags `0`–`6`, `8`/`9`, `10`, `11`, `12`) -/

/-- Tags accepted by the `X2` checker: `s1TagOKX` plus tag `12` (tight `atan`). -/
def s1TagOKX2 {n : Nat} (nd : NNode n) : Bool :=
  s1TagOKX nd || decide (nd.op = 12)

theorem s1TagOKX2_spec {n : Nat} (nd : NNode n) :
    s1TagOKX2 nd = true ↔
      nd.op ≤ 6 ∨ nd.op = 8 ∨ nd.op = 9 ∨ nd.op = 10 ∨ nd.op = 11 ∨ nd.op = 12 := by
  simp only [s1TagOKX2, s1TagOKX, Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- Operand guard for `X2`: tag `12` consumes only `a` (like `8`/`9`/`11`). -/
def s1KidsOKX2 {n : Nat} (bound : Nat) (nd : NNode n) : Bool :=
  if nd.op = 12 then decide (nd.a < bound) else s1KidsOKX bound nd

/-- The `X2` local rule: `π` on tag `7`, `evalStep` on the `X2` vocabulary. -/
noncomputable def s1ruleX2 {n : Nat} (cert : NLICert n) (pre : List (Jet n))
    (nd : NNode n) : Option (Jet n) :=
  if nd.op = 7 then some (dCst (Kepler.Text.TaylorCert.JetTrace.jpiV : QI))
  else if s1TagOKX2 nd then evalStep cert pre nd
  else none

theorem s1ruleX2_eq_s1ruleX {n : Nat} (cert : NLICert n) (pre : List (Jet n))
    (nd : NNode n) (h12 : nd.op ≠ 12) :
    s1ruleX2 cert pre nd = s1ruleX cert pre nd := by
  unfold s1ruleX2 s1ruleX
  by_cases h7 : nd.op = 7
  · rw [if_pos h7, if_pos h7]
  · have hok : s1TagOKX2 nd = s1TagOKX nd := by
      simp [s1TagOKX2, h12]
    rw [if_neg h7, if_neg h7, hok]

theorem s1ruleX2_eq_s1rule {n : Nat} (cert : NLICert n) (pre : List (Jet n))
    (nd : NNode n) (h8 : nd.op ≠ 8) (h9 : nd.op ≠ 9) (h11 : nd.op ≠ 11)
    (h12 : nd.op ≠ 12) :
    s1ruleX2 cert pre nd = s1rule cert pre nd := by
  rw [s1ruleX2_eq_s1ruleX cert pre nd h12]
  exact s1ruleX_eq_s1rule cert pre nd h8 h9 h11


/-! ## The unified rule and checker -/

/-- **The unified local rule.**  Tag `7` is dispatched to the per-cert literal
table; tags accepted by `s1TagOKX2` (`0`–`6`, `8`/`9`, `10`, `11`) are the kit's
`evalStep`; everything else is rejected. -/
noncomputable def nliRuleWithX2 {n : Nat} (lit7 : NNode n → Option (Jet n))
    (cert : NLICert n) (pre : List (Jet n)) (nd : NNode n) : Option (Jet n) :=
  if nd.op = 7 then lit7 nd
  else if s1TagOKX2 nd then evalStep cert pre nd
  else none

/-- Off tag `7`, the unified rule is exactly the extended S1 rule. -/
theorem nliRuleWithX2_s1ruleX2 {n : Nat} (lit7 : NNode n → Option (Jet n))
    (cert : NLICert n) (pre : List (Jet n)) (nd : NNode n) (h7 : nd.op ≠ 7) :
    nliRuleWithX2 lit7 cert pre nd = s1ruleX2 cert pre nd := by
  simp only [nliRuleWithX2, s1ruleX2, if_neg h7]

/-- One node: the declared hint `Z` must contain the unified local
recalculation from the declared prefix.  The operand guard is `s1KidsOKX2`
(identical to `s1KidsOK` on tags `0`–`6`/`7`/`10`, and correct for `8`/`9`/`11`
where `b` is an arm id / unused). -/
noncomputable def nliCheckNodeWithX2 {n : Nat} (lit7 : NNode n → Option (Jet n))
    (cert : NLICert n) (pre : List (Jet n)) (Z : Jet n) (nd : NNode n) : Bool :=
  s1KidsOKX2 pre.length nd &&
    (match nliRuleWithX2 lit7 cert pre nd with
     | some R => coversJet Z R
     | none => false)

/-- The forward walk over an explicit (node, hint) trace (unified variant). -/
noncomputable def nliCheckTraceWithX2 {n : Nat} (lit7 : NNode n → Option (Jet n))
    (cert : NLICert n) (pre : List (Jet n)) :
    List (NNode n × Jet n) → Bool
  | [] => true
  | (nd, Z) :: rest =>
      nliCheckNodeWithX2 lit7 cert pre Z nd && nliCheckTraceWithX2 lit7 cert (Z :: pre) rest

/-- **The unified checker**: the hint list must have exactly one entry per node,
and the forward walk over `nodes.zip hints.reverse` must accept. -/
noncomputable def nliCheckWithX2 {n : Nat} (lit7 : NNode n → Option (Jet n))
    (c : NliCert n) : Bool :=
  decide (c.hints.length = c.kit.nodes.length) &&
    nliCheckTraceWithX2 lit7 c.kit [] c.trace

/-! ## Fold soundness (same induction as `NliKit`) -/

/-- **Fold soundness of the unified checker.**  A passing trace plus a
succeeding semantic fold yields the S1 envelope for every produced
(semantic jet, declared hint) pair. -/
theorem nliCheckTraceWithX2_sound {n : Nat} (lit7 : NNode n → Option (Jet n))
    (cert : NLICert n) (ctx : NLCtx cert)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ))
    (hstep : ∀ (preS : List (SJet ctx.D ctx.c ctx.wQ)) (preD : List (Jet n))
        (nd : NNode n) (R Z : Jet n) (S : SJet ctx.D ctx.c ctx.wQ),
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      nliRuleWithX2 lit7 cert preD nd = some R → sStep preS nd = some S →
      coversJet Z R = true → S1Encl ctx.D ctx.c ctx.wQ S.f Z) :
    ∀ (trace : List (NNode n × Jet n)) (preS : List (SJet ctx.D ctx.c ctx.wQ))
      (preD : List (Jet n)),
      preD.length = preS.length →
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      nliCheckTraceWithX2 lit7 cert preD trace = true →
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
      simp only [nliCheckTraceWithX2] at hck
      rw [Bool.and_eq_true] at hck
      obtain ⟨hhead, htail⟩ := hck
      simp only [nliCheckNodeWithX2] at hhead
      rw [Bool.and_eq_true] at hhead
      obtain ⟨_hkids, hhead⟩ := hhead
      cases hrule : nliRuleWithX2 lit7 cert preD nd with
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
            nliCheckTraceWithX2_sound lit7 cert ctx sStep hstep rest (S :: preS) (Z :: preD)
              hlen' hen' htail preS' hfold
          refine ⟨preD'', ?_, hlen'', hen''⟩
          rw [hpreD'']
          simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        · cases hfold

/-- **Soundness of `nliCheckWithX2`** (generic `hstep`): a passing certificate
plus a succeeding semantic fold gives the S1 envelope for every produced
(semantic jet, declared hint) pair, with the declared-hint list exactly
`c.hints` (fold order). -/
theorem nliCheckWithX2_soundWith {n : Nat} (lit7 : NNode n → Option (Jet n))
    (c : NliCert n) (ctx : NLCtx c.kit)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ))
    (hstep : ∀ (preS : List (SJet ctx.D ctx.c ctx.wQ)) (preD : List (Jet n))
        (nd : NNode n) (R Z : Jet n) (S : SJet ctx.D ctx.c ctx.wQ),
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      nliRuleWithX2 lit7 c.kit preD nd = some R → sStep preS nd = some S →
      coversJet Z R = true → S1Encl ctx.D ctx.c ctx.wQ S.f Z)
    (hcheck : nliCheckWithX2 lit7 c = true)
    {preS : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold sStep c.kit.nodes [] = some preS) :
    ∃ preD' : List (Jet n),
      preD' = c.hints ∧ preD'.length = preS.length ∧
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD' a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) := by
  unfold nliCheckWithX2 at hcheck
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
    nliCheckTraceWithX2_sound lit7 c.kit ctx sStep hstep c.trace [] [] (by rfl) hen0 htrace
      preS hfold'
  refine ⟨preD', ?_, ?_, hen'⟩
  · rw [hpreD', hmap2, NliCert.hintsEval, List.reverse_reverse, List.append_nil]
  · exact hlenD


/-! ## Tag-12 S1 soundness (tight `atan`) -/

/-- **`dAtanT` is the S1 envelope of `atan ∘ f`** (the 5546-patch tight value
box with the wide derivative channels; side-condition free). -/
theorem s1encl_atanT {n : Nat} {D : Set (Fin n → ℝ)} {cR : Fin n → ℝ}
    {w : Fin n → QR} {wQ : Fin n → ℚ}
    {f : (Fin n → ℝ) → ℝ} {X : Jet n}
    (hX : S1Encl D cR wQ f X) (hc : cR ∈ D)
    (hW : ∀ i, (w i).toQ = wQ i)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (fun i => cR i + t * (x i - cR i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - cR i| ≤ (wQ i : ℝ)) :
    S1Encl D cR wQ (fun x => Real.arctan (f x)) (dAtanT w X) := by
  let U : UnaryBox Real.arctan X.v.toQI := atanBoxTOfC (hX.jetEqN hc)
  let UB : UnaryBox Real.arctan (VBqN (hX.toJetN hc)) :=
    atanBoxTOfB (V := NLI6.dVB w X) (VBq_eqN (hX.jetEqN hc) hW)
  have hfx : ∀ x ∈ D, ((NLI6.dVB w X).toQI).mem (f x) :=
    fun x hx => hX.vb_mem hc hW hconv hw hx
  have hfxV : ∀ x ∈ D, (VBqN (hX.toJetN hc)).mem (f x) := by
    intro x hx
    rw [VBq_eqN (hX.jetEqN hc) hW]
    exact hfx x hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (UB.smooth (f x) (hfxV x hx)).comp x (hX.diff2 x hx)
  · change ((roundQI (atanValueT X.v)).toQI).mem (Real.arctan (f cR))
    rw [toQI_roundQI]
    exact QInterval.mem_of_outer (outer_roundOutK _) (U.value_mem (f cR) hX.v_mem)
  · intro i
    change ((roundQI ((atanFirst X.v).mul (X.g i))).toQI).mem
      (partial1 i (fun x => Real.arctan (f x)) cR)
    have hu1 : ContDiffAt ℝ 1 Real.arctan (f cR) :=
      (U.smooth (f cR) hX.v_mem).of_le (by norm_num)
    have hf1 : ContDiffAt ℝ 1 f cR := (hX.diff2 cR hc).of_le (by norm_num)
    have hpc : partial1 i (fun x => Real.arctan (f x)) cR =
        U.firstFun (f cR) * partial1 i f cR := by
      have h := partial1_comp (u := Real.arctan) hu1 hf1 i
      rw [show (Real.arctan ∘ f) = fun x => Real.arctan (f x) from rfl] at h
      rw [h, U.first_eq (f cR) hX.v_mem]
    rw [hpc, toQI_roundQI]
    simp only [toQI_mul]
    exact QInterval.mem_of_outer (outer_roundOutK _)
      (QInterval.mem_mul (U.first_mem (f cR) hX.v_mem) (hX.g_mem i))
  · intro x hx i j hij
    change ((roundQI ((((atanSecondWide (NLI6.dVB w X)).mul
          (NLI6.dPB w X j)).mul (NLI6.dPB w X i)).add
        ((atanFirst (NLI6.dVB w X)).mul (X.e i j)))).toQI).mem
      (partial2 j i (fun x => Real.arctan (f x)) x)
    have hfx' := hfxV x hx
    have hu2 : ContDiffAt ℝ 2 Real.arctan (f x) := UB.smooth (f x) hfx'
    have hpc : partial2 j i (fun x => Real.arctan (f x)) x =
        (UB.secondFun (f x) * partial1 j f x) * partial1 i f x +
          UB.firstFun (f x) * partial2 j i f x := by
      have h := partial2_comp (u := Real.arctan) hu2 (hX.diff2 x hx) j i
      rw [show (Real.arctan ∘ f) = fun x => Real.arctan (f x) from rfl] at h
      rw [h, UB.second_eq (f x) hfx', UB.first_eq (f x) hfx']
    rw [hpc, toQI_roundQI]
    simp only [toQI_add, toQI_mul]
    exact QInterval.mem_of_outer (outer_roundOutK _)
      (QInterval.mem_add
        (QInterval.mem_mul
          (QInterval.mem_mul (UB.second_mem (f x) hfx')
            (hX.pb_mem hc hW hconv hw hx j))
          (hX.pb_mem hc hW hconv hw hx i))
        (QInterval.mem_mul (UB.first_mem (f x) hfx') (hX.e_mem x hx i j hij)))

/-- **Tag `12` step** (tight `atan`; the semantic mirror is the kit's `stdStep`). -/
theorem s1step_std12 {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    {preS : List (SJet ctx.D ctx.c ctx.wQ)} {preD : List (Jet n)}
    (hen : ∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
      idxGetG preS a = some A' → idxGetG preD a = some A →
      S1Encl ctx.D ctx.c ctx.wQ A'.f A)
    {nd : NNode n} {R Z : Jet n} {S : SJet ctx.D ctx.c ctx.wQ}
    (h12 : nd.op = 12) (hrule : s1ruleX2 cert preD nd = some R)
    (hS : stdStep cert ctx preS nd = some S) (hcov : coversJet Z R = true) :
    S1Encl ctx.D ctx.c ctx.wQ S.f Z := by
  cases nd with
  | mk op a b p0 p1 p2 p3 n0 n1 lit =>
    simp only at h12
    subst h12
    have h7 : (⟨12, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n).op ≠ 7 := by simp
    have hok : s1TagOKX2 (⟨12, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = true := by
      simp [s1TagOKX2]
    rw [s1ruleX2, if_neg h7, if_pos hok] at hrule
    cases hA : idxGetG preS a with
    | none =>
      simp only [stdStep, hA] at hS
      cases hS
    | some A' =>
      simp only [stdStep, hA] at hS
      injection hS with hSeq
      subst hSeq
      cases hD : idxGetG preD a with
      | none =>
        have hev : evalStep cert preD
            (⟨12, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n) = none := by
          simp only [evalStep, hD]
        rw [hev] at hrule
        cases hrule
      | some A =>
        have hev : evalStep cert preD
            (⟨12, a, b, p0, p1, p2, p3, n0, n1, lit⟩ : NNode n)
            = some (dAtanT cert.wq A) := by
          simp only [evalStep, hD]
        rw [hev] at hrule
        injection hrule with hR
        subst hR
        have hbase := s1encl_atanT (hen a A' A hA hD) ctx.hc ctx.hW ctx.hconv ctx.hw
        exact S1Encl.mono (by simpa only [stdStep] using hbase) hcov

/-! ## The semantic step for the unified vocabulary -/

/-- **The semantic step of the unified checker**: tag `7` is the per-cert
literal (`Lit7`), tags `8`/`9` are the kit's `matan` step, everything else is
the kit's `stdStep` (which covers `0`–`6`, `10`, `11`). -/
noncomputable def sStepX2 {n : Nat} (L : Lit7 n) (cert : NLICert n) (ctx : NLCtx cert) :
    List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ) :=
  fun prev nd =>
    if h7 : nd.op = 7 then some (litSJet ctx (L.val nd) (L.q nd) (L.mem nd h7))
    else if nd.op = 8 ∨ nd.op = 9 then sStepMN cert ctx prev nd
    else stdStep cert ctx prev nd

/-- **Per-node soundness of the unified semantic step** (no extra hypotheses):
the checker's hstep, with `s1encl_constReal` on tag `7`, `s1encl_atanWide` (via
`s1step_std11`) on tag `11`, the landed `matan` steps on `8`/`9`, and
`s1step_std` elsewhere. -/
theorem sStepX2_sound {n : Nat} (L : Lit7 n) (cert : NLICert n) (ctx : NLCtx cert) :
    ∀ (preS : List (SJet ctx.D ctx.c ctx.wQ)) (preD : List (Jet n))
      (nd : NNode n) (R Z : Jet n) (S : SJet ctx.D ctx.c ctx.wQ),
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      nliRuleWithX2 L.tab cert preD nd = some R → sStepX2 L cert ctx preS nd = some S →
      coversJet Z R = true → S1Encl ctx.D ctx.c ctx.wQ S.f Z := by
  intro preS preD nd R Z S hen hrule hS hcov
  by_cases h7 : nd.op = 7
  · have hlit : L.tab nd = some (dCst (L.q nd)) := L.eq nd h7
    have hR : R = dCst (L.q nd) := by
      have h := hrule
      rw [nliRuleWithX2, if_pos h7] at h
      rw [hlit, Option.some.injEq] at h
      exact h.symm
    have hS' : S = litSJet ctx (L.val nd) (L.q nd) (L.mem nd h7) := by
      have h := hS
      simp only [sStepX2] at h
      rw [dif_pos h7] at h
      injection h with h'
      exact h'.symm
    subst hS'
    rw [hR] at hcov
    exact S1Encl.mono (s1encl_constReal (n := n) (L.val nd) (L.q nd) (L.mem nd h7)) hcov
  · have hs1 : s1ruleX2 cert preD nd = some R := by
      rw [← nliRuleWithX2_s1ruleX2 L.tab cert preD nd h7]
      exact hrule
    by_cases h8 : nd.op = 8
    · have hS' : sStepMN cert ctx preS nd = some S := by
        simpa only [sStepX2, dif_neg h7, if_pos (Or.inl h8)] using hS
      have hs1' : s1ruleX cert preD nd = some R := by
        rw [← s1ruleX2_eq_s1ruleX cert preD nd (by omega)]
        exact hs1
      exact s1step_matan8 cert ctx hen h8 hs1' hS' hcov
    · by_cases h9 : nd.op = 9
      · have hS' : sStepMN cert ctx preS nd = some S := by
          simpa only [sStepX2, dif_neg h7, if_pos (Or.inr h9)] using hS
        have hs1' : s1ruleX cert preD nd = some R := by
          rw [← s1ruleX2_eq_s1ruleX cert preD nd (by omega)]
          exact hs1
        exact s1step_matan9 cert ctx hen h9 hs1' hS' hcov
      · have h89 : ¬ (nd.op = 8 ∨ nd.op = 9) := by
          rintro (h | h)
          · exact h8 h
          · exact h9 h
        by_cases h11 : nd.op = 11
        · have hS' : stdStep cert ctx preS nd = some S := by
            simp only [sStepX2, dif_neg h7, if_neg h89] at hS
            exact hS
          have hs1' : s1ruleX cert preD nd = some R := by
            rw [← s1ruleX2_eq_s1ruleX cert preD nd (by omega)]
            exact hs1
          exact s1step_std11 cert ctx hen h11 hs1' hS' hcov
        · by_cases h12 : nd.op = 12
          · have hS' : stdStep cert ctx preS nd = some S := by
              simp only [sStepX2, dif_neg h7, if_neg h89] at hS
              exact hS
            exact s1step_std12 cert ctx hen h12 hs1 hS' hcov
          · have hS' : stdStep cert ctx preS nd = some S := by
              simp only [sStepX2, dif_neg h7, if_neg h89] at hS
              exact hS
            have hs1' : s1rule cert preD nd = some R := by
              rw [← s1ruleX2_eq_s1rule cert preD nd h8 h9 h11 h12]
              exact hs1
            exact s1step_std cert ctx hen hs1' hS' hcov

/-- **Soundness of the unified checker** (discharged): a passing
`nliCheckWithX2` plus a succeeding `sStepX2` fold gives the S1 envelope for every
produced (semantic jet, declared hint) pair, with the declared-hint list
exactly `c.hints`.  The only inputs beyond the certificate are the `Lit7`
witnesses. -/
theorem nliCheckWithX2_sound {n : Nat} (L : Lit7 n) (c : NliCert n) (ctx : NLCtx c.kit)
    (hcheck : nliCheckWithX2 L.tab c = true)
    {preS : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold (sStepX2 L c.kit ctx) c.kit.nodes [] = some preS) :
    ∃ preD' : List (Jet n),
      preD' = c.hints ∧ preD'.length = preS.length ∧
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD' a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) :=
  nliCheckWithX2_soundWith L.tab c ctx (sStepX2 L c.kit ctx) (sStepX2_sound L c.kit ctx)
    hcheck hfold

/-! ## Root envelope and the Variant A bridge -/

/-- **Root envelope (unified)**: when the hints are `root :: rest` (fold order),
the root semantic jet is S1-enclosed by `root`. -/
theorem nliRootEnclWithX2 {n : Nat} (L : Lit7 n) (c : NliCert n) (ctx : NLCtx c.kit)
    (hcheck : nliCheckWithX2 L.tab c = true)
    {root : Jet n} {rest : List (Jet n)} (hhints : c.hints = root :: rest)
    {r : SJet ctx.D ctx.c ctx.wQ} {rs : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold (sStepX2 L c.kit ctx) c.kit.nodes [] = some (r :: rs)) :
    S1Encl ctx.D ctx.c ctx.wQ r.f root := by
  obtain ⟨preD', hpreD', hlen, hen⟩ :=
    nliCheckWithX2_sound L c ctx hcheck (preS := r :: rs) hfold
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
theorem nliValidAWithX2 {n : Nat} (L : Lit7 n) (c : NliCert n) (ctx : NLCtx c.kit)
    (hcheck : nliCheckWithX2 L.tab c = true)
    {root : Jet n} {rest : List (Jet n)} (hhints : c.hints = root :: rest)
    {r : SJet ctx.D ctx.c ctx.wQ} {rs : List (SJet ctx.D ctx.c ctx.wQ)}
    (hfold : Fold (sStepX2 L c.kit ctx) c.kit.nodes [] = some (r :: rs))
    (hD : ctx.D = (nliBox c.kit).toSet) :
    ValidA r.f (nliBox c.kit) (nliData c.kit root) where
  f_mem := by
    have h := nliRootEnclWithX2 L c ctx hcheck hhints hfold
    have hC : ctx.c = (nliData c.kit root).cR := by
      rw [NLCtx.hcdef]; rfl
    simpa only [nliData, hC] using h.v_mem
  g_mem := by
    intro i
    have h := nliRootEnclWithX2 L c ctx hcheck hhints hfold
    have hC : ctx.c = (nliData c.kit root).cR := by
      rw [NLCtx.hcdef]; rfl
    simpa only [nliData, hC] using h.g_mem i
  h_mem := by
    intro x hx i j hij
    exact (nliRootEnclWithX2 L c ctx hcheck hhints hfold).e_mem x (by rwa [hD]) i j hij
  diff2c := by
    intro x hx
    exact (nliRootEnclWithX2 L c ctx hcheck hhints hfold).diff2 x (by rwa [hD])

#print axioms nliRuleWithX2_s1ruleX2
#print axioms nliCheckTraceWithX2_sound
#print axioms nliCheckWithX2_soundWith
#print axioms sStepX2_sound
#print axioms nliCheckWithX2_sound
#print axioms nliRootEnclWithX2
#print axioms nliValidAWithX2

end NliKit
end Kepler.Text.TaylorCert
