/-
Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgKit — lane `tsk-wkguesb-2d-close-w2`
(2026-12-09).

Dimension-generic per-leaf K2 terminal kit for the WKGUESB certificates (the
`G3Lit7` §3–5 pattern, generalised from `n = 3` to any `n`).  The guarded
literal tables return the node's own literal jet (G3 convention; the emitted
op-7 nodes carry `lit = litW nd.a`, whose packed data is bit-identical to the
`wLitQI` bracket, as re-verified leaf-by-leaf through the packed K2 mirror):

* `jetEqW` / `litOKW` / `preW` — selector-checked node preconditions;
* guarded literal tables `lit7PW`/`lit7EW`, width `wpW`, and the five global
  facts (`_hLit` / `_hwf` / `_cov` / `_wf` / `_alt`);
* `evalFunW` — the pure real-function fold mirror (tags `0`–`6`, `7`, `11`);
* `sStepW` — the semantic step (tag `7` via `litSJet`, everything else `stdStep`);
* `sStepW_sound`, `fold_sStepW_f`, and the one-shot terminal
  `checkW_pos : pCheckFuseSymK2 lit7PW (wpW cert) cert → ∀ x ∈ box, 0 < fold-root f x`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgLit7
import Kepler.Text.TaylorCert.PackedToNLI6TermK2
import Kepler.Text.TaylorCert.PackedT11
import Kepler.Text.TaylorCert.PackedToNLI6LeafKit
import Mathlib.Data.Fin.VecNotation

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace Wkg2D

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dZeroI QR.toQ)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace (coversJet coversJet_refl s1TagOK)
open Kepler.Text.TaylorCert.NliKit (litSJet)

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## 1. `jetEqW` and the preconditions -/

def jetEqW {n : Nat} (A B : Jet n) : Bool :=
  decide (A.v = B.v) &&
  (List.finRange n).all (fun i => decide (A.g i = B.g i)) &&
  (List.finRange n).all (fun i => (List.finRange n).all (fun j => decide (A.e i j = B.e i j)))

theorem jetEqW_sound {n : Nat} {A B : Jet n} (h : jetEqW A B = true) : A = B := by
  simp only [jetEqW, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    decide_eq_true_eq] at h
  obtain ⟨⟨hv, hg⟩, he⟩ := h
  cases A; cases B; simp only at hv hg he
  congr
  · funext i; exact hg i trivial
  · funext i j; exact he i trivial j trivial

/-- The literal jet of selector `a` (constant jet with the exact bracket). -/
def litW (a : Nat) {n : Nat} : Jet n := dCst (wLitQI a)

/-- Selector check: op-`7` node's literal jet equals the selector's table jet. -/
def litOKW {n : Nat} (nd : NNode n) : Bool :=
  match nd.a with
  | 0 => jetEqW nd.lit (litW 0)
  | 1 => jetEqW nd.lit (litW 1)
  | 2 => jetEqW nd.lit (litW 2)
  | 3 => jetEqW nd.lit (litW 3)
  | 4 => jetEqW nd.lit (litW 4)
  | 5 => jetEqW nd.lit (litW 5)
  | _ => false

/-- Node precondition: well-shaped operand, and op in `{0,…,6,7,11}` with the
op-`7` selector check. -/
def preW {n : Nat} (nd : NNode n) : Bool :=
  nodeOK nd &&
    (decide (nd.op ≤ 6) || decide (nd.op = 11) || (decide (nd.op = 7) && litOKW nd))

theorem preW_nodeOK {n : Nat} {nd : NNode n} (h : preW nd = true) : nodeOK nd = true :=
  (Bool.and_eq_true_iff.mp h).1

theorem preW_litOK {n : Nat} {nd : NNode n} (h : preW nd = true) (h7 : nd.op = 7) :
    litOKW nd = true := by
  have h2 := (Bool.and_eq_true_iff.mp h).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
  rcases h2 with (h6 | h11) | ⟨h7', hl⟩
  · omega
  · omega
  · exact hl

theorem preW_vocab {n : Nat} {nd : NNode n} (h : preW nd = true) :
    s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12 := by
  have h2 := (Bool.and_eq_true_iff.mp h).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
  rcases h2 with (h6 | h11) | ⟨h7, _⟩
  · exact Or.inl (by simp [s1TagOK, h6])
  · exact Or.inr (Or.inr (Or.inl h11))
  · exact Or.inr (Or.inl h7)

theorem preW_coord {n : Nat} {nd : NNode n} (h : preW nd = true) (h1 : nd.op = 1) :
    nd.a < n := nodeOK_coord (preW_nodeOK h) h1

/-! ## 2. The guarded literal tables (G3 convention) and their global facts -/

def lit7PW {n : Nat} (nd : NNode n) : Option (PJet n) :=
  if nd.op = 7 then (if wfJetB nd.lit then some (packJet nd.lit) else none) else none

def lit7EW {n : Nat} (nd : NNode n) : Option (Jet n) :=
  if nd.op = 7 then (if wfJetB nd.lit then some nd.lit else none) else none

/-- The packed width vector (up-rounded `cert.wq`). -/
def wpW {n : Nat} (cert : NLICert n) : Fin n → PInt := fun i =>
  Kepler.Text.TaylorCert.PackedT11.packQRup (cert.wq i)

private theorem lit7PW_guard {n : Nat} {nd : NNode n} {Rp : PJet n} (h : lit7PW nd = some Rp) :
    nd.op = 7 ∧ wfJetB nd.lit = true ∧ Rp = packJet nd.lit := by
  by_cases h7 : nd.op = 7
  · rw [lit7PW, if_pos h7] at h
    by_cases hw : wfJetB nd.lit = true
    · rw [if_pos hw] at h; injection h with h; exact ⟨h7, hw, h.symm⟩
    · rw [if_neg hw] at h; cases h
  · rw [lit7PW, if_neg h7] at h; cases h

theorem lit7PW_hLit {n : Nat} (nd : NNode n) (Rp : PJet n) (h : lit7PW nd = some Rp) :
    ∃ Re : Jet n, lit7EW nd = some Re ∧ coversJet Rp.toJet Re = true := by
  obtain ⟨h7, hw, rfl⟩ := lit7PW_guard h
  exact ⟨nd.lit, by rw [lit7EW, if_pos h7, if_pos hw], coversJet_packJet nd.lit⟩

theorem lit7PW_hwf {n : Nat} (nd : NNode n) (Rp : PJet n) (h : lit7PW nd = some Rp) :
    wfP Rp := by
  obtain ⟨_, hw, rfl⟩ := lit7PW_guard h
  obtain ⟨hv, hg, he⟩ := wfJetB_sound hw
  exact wfP_packJet hv hg he

theorem lit7EW_cov {n : Nat} (nd : NNode n) (Re : Jet n) (h : lit7EW nd = some Re) :
    coversJet Re nd.lit = true := by
  by_cases h7 : nd.op = 7
  · rw [lit7EW, if_pos h7] at h
    by_cases hw : wfJetB nd.lit = true
    · rw [if_pos hw] at h; injection h with h; subst h; exact coversJet_refl _
    · rw [if_neg hw] at h; cases h
  · rw [lit7EW, if_neg h7] at h; cases h

theorem lit7EW_wf {n : Nat} (nd : NNode n) (Re : Jet n) (h : lit7EW nd = some Re) :
    wfJet Re := by
  by_cases h7 : nd.op = 7
  · rw [lit7EW, if_pos h7] at h
    by_cases hw : wfJetB nd.lit = true
    · rw [if_pos hw] at h; injection h with h; subst h
      obtain ⟨hv, hg, he⟩ := wfJetB_sound hw; exact ⟨hv, hg, fun i j _ => he i j⟩
    · rw [if_neg hw] at h; cases h
  · rw [lit7EW, if_neg h7] at h; cases h

theorem lit7EW_alt {n : Nat} (nd : NNode n) :
    lit7EW nd = some nd.lit ∨ lit7EW nd = none := by
  unfold lit7EW; split_ifs <;> simp

/-! ## 3. The semantic step and the pure function fold mirror -/

/-- The real value of selector `a` (re-exported view of `wLitVal`). -/
noncomputable def wVal (a : Nat) : ℝ := wLitVal a

/-- Semantic step: tag `7` (selector `< 6`) is the literal `litSJet`; everything
else is `stdStep` (covers `0`–`6`, `11`; `10`/`12` never occur under `preW`). -/
noncomputable def sStepW {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) :
    Option (SJet ctx.D ctx.c ctx.wQ) :=
  if nd.op = 7 then
    match nd.a with
    | 0 => some (litSJet ctx (wVal 0) (wLitQI 0) (mem_wLitVal 0 (by omega)))
    | 1 => some (litSJet ctx (wVal 1) (wLitQI 1) (mem_wLitVal 1 (by omega)))
    | 2 => some (litSJet ctx (wVal 2) (wLitQI 2) (mem_wLitVal 2 (by omega)))
    | 3 => some (litSJet ctx (wVal 3) (wLitQI 3) (mem_wLitVal 3 (by omega)))
    | 4 => some (litSJet ctx (wVal 4) (wLitQI 4) (mem_wLitVal 4 (by omega)))
    | 5 => some (litSJet ctx (wVal 5) (wLitQI 5) (mem_wLitVal 5 (by omega)))
    | _ => none
  else stdStep cert ctx prev nd

theorem sStepW_sound {n : Nat} (cert : NLICert n) (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) (X : Jet n),
      preW nd = true → evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, sStepW cert ctx prev nd = some S ∧ S.X = X := by
  intro prev nd X hpre hev
  have hok := preW_nodeOK hpre
  have htag := (Bool.and_eq_true_iff.mp hpre).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htag
  by_cases h7 : nd.op = 7
  · have hlit : litOKW nd = true := by
      rcases htag with (h6 | h11) | ⟨_, hl⟩ <;> first | exact hl | omega
    have hX : nd.lit = X := by
      cases nd; simp only at h7; subst h7; simpa only [evalStep, Option.some.injEq] using hev
    rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
    simp only at h7 hlit hX; subst h7
    match a, hlit with
    | 0, hl => exact ⟨litSJet ctx (wVal 0) (wLitQI 0) (mem_wLitVal 0 (by omega)), rfl,
        by simpa [litSJet, litW, wVal] using (jetEqW_sound hl).symm.trans hX⟩
    | 1, hl => exact ⟨litSJet ctx (wVal 1) (wLitQI 1) (mem_wLitVal 1 (by omega)), rfl,
        by simpa [litSJet, litW, wVal] using (jetEqW_sound hl).symm.trans hX⟩
    | 2, hl => exact ⟨litSJet ctx (wVal 2) (wLitQI 2) (mem_wLitVal 2 (by omega)), rfl,
        by simpa [litSJet, litW, wVal] using (jetEqW_sound hl).symm.trans hX⟩
    | 3, hl => exact ⟨litSJet ctx (wVal 3) (wLitQI 3) (mem_wLitVal 3 (by omega)), rfl,
        by simpa [litSJet, litW, wVal] using (jetEqW_sound hl).symm.trans hX⟩
    | 4, hl => exact ⟨litSJet ctx (wVal 4) (wLitQI 4) (mem_wLitVal 4 (by omega)), rfl,
        by simpa [litSJet, litW, wVal] using (jetEqW_sound hl).symm.trans hX⟩
    | 5, hl => exact ⟨litSJet ctx (wVal 5) (wLitQI 5) (mem_wLitVal 5 (by omega)), rfl,
        by simpa [litSJet, litW, wVal] using (jetEqW_sound hl).symm.trans hX⟩
    | _ + 6, hl => cases hl
  · have hop : nd.op ≤ 6 ∨ nd.op = 10 ∨ nd.op = 11 := by
      rcases htag with (h6 | h11) | ⟨h7', _⟩
      · exact Or.inl h6
      · exact Or.inr (Or.inr h11)
      · exact absurd h7' h7
    obtain ⟨S, hS, hSX⟩ := stdStep_sound_atanW cert ctx prev nd X hok hop hev
    exact ⟨S, by simp only [sStepW, if_neg h7]; exact hS, hSX⟩

/-- Pure real-function step mirroring `sStepW` (ignores jets/guards/sqrt params). -/
noncomputable def evalFunW {n : Nat} (prev : List ((Fin n → ℝ) → ℝ)) (nd : NNode n) :
    Option ((Fin n → ℝ) → ℝ) :=
  match nd.op with
  | 0 => some (fun _ => (((nd.p0.n : ℚ) / (((nd.p0.d + 1 : Nat)) : ℚ)) : ℝ))
  | 1 => if h : nd.a < n then some (fun x => x ⟨nd.a, h⟩) else none
  | 2 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (fun x => A x + B x) | _, _ => none
  | 3 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (fun x => A x - B x) | _, _ => none
  | 4 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (fun x => A x * B x) | _, _ => none
  | 5 => match idxGetG prev nd.a with | some A => some (fun x => (A x)⁻¹) | none => none
  | 6 => match idxGetG prev nd.a with
         | some A => some (fun x => Real.sqrt (A x)) | none => none
  | 7 => if nd.a < 6 then some (fun _ => wVal nd.a) else none
  | 11 => match idxGetG prev nd.a with
          | some A => some (fun x => Real.arctan (A x)) | none => none
  | _ => none

private theorem sStepW_f_match {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) (S : SJet ctx.D ctx.c ctx.wQ)
    (hpre : preW nd = true) (hS : sStepW cert ctx prev nd = some S) :
    evalFunW (prev.map (·.f)) nd = some S.f := by
  have htag := (Bool.and_eq_true_iff.mp hpre).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htag
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  simp only at htag
  by_cases h7 : op = 7
  · subst h7; simp only [sStepW, if_true] at hS
    match a, hS with
    | 0, hS | 1, hS | 2, hS | 3, hS | 4, hS | 5, hS =>
      injection hS with hS; subst hS; rfl
    | _ + 6, hS => cases hS
  · simp only [sStepW, if_neg h7] at hS
    have hop : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 11 := by
      rcases htag with (h6 | h11) | ⟨h7', _⟩ <;> omega
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [stdStep, Option.some.injEq] at hS; subst hS; simp [evalFunW]
    · simp only [stdStep] at hS; split_ifs at hS with ha
      injection hS with hS; subst hS; simp [evalFunW, ha]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a <;> cases hB : idxGetG prev b <;> simp [hA, hB] at hS
      subst hS; simp [evalFunW, idxGetG_map, hA, hB]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a <;> cases hB : idxGetG prev b <;> simp [hA, hB] at hS
      subst hS; simp [evalFunW, idxGetG_map, hA, hB]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a <;> cases hB : idxGetG prev b <;> simp [hA, hB] at hS
      subst hS; simp [evalFunW, idxGetG_map, hA, hB]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a with
      | none => simp [hA] at hS
      | some A => simp only [hA] at hS; split_ifs at hS; injection hS with hS; subst hS
                  simp [evalFunW, idxGetG_map, hA]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a with
      | none => simp [hA] at hS
      | some A => simp only [hA] at hS; split_ifs at hS; injection hS with hS; subst hS
                  simp [evalFunW, idxGetG_map, hA]
    · simp only [stdStep] at hS
      cases hA : idxGetG prev a with
      | none => simp [hA] at hS
      | some A => simp only [hA, Option.some.injEq] at hS; subst hS
                  simp [evalFunW, idxGetG_map, hA]

private theorem fold_sStepW_f {n : Nat} (cert : NLICert n) (ctx : NLCtx cert) :
    ∀ (nodes : List (NNode n)) (prev : List (SJet ctx.D ctx.c ctx.wQ))
      (out : List (SJet ctx.D ctx.c ctx.wQ)),
      (∀ nd ∈ nodes, preW nd = true) →
      Fold (sStepW cert ctx) nodes prev = some out →
      Fold evalFunW nodes (prev.map (·.f)) = some (out.map (·.f))
  | [], _, _, _, h => by simp only [Fold, Option.some.injEq] at h; subst h; rfl
  | nd :: rest, prev, out, hpre, h => by
    simp only [Fold] at h
    cases hS : sStepW cert ctx prev nd with
    | none => simp [hS] at h
    | some S =>
      simp only [hS] at h
      have hf := sStepW_f_match cert ctx prev nd S (hpre nd (by simp)) hS
      simp only [Fold, hf]
      exact fold_sStepW_f cert ctx rest (S :: prev) out (fun m hm => hpre m (by simp [hm])) h

/-! ## 4. The one-shot terminal -/

/-- **One-shot generic packed K2 leaf terminal**: the box facts plus the packed
decision give the fold-root positivity on the whole box. -/
theorem checkW_pos {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hpreAll : cert.nodes.all preW = true)
    (hbox : dBoxOK cert = true)
    (hpack : pCheckFuseSymK2 lit7PW (wpW cert) cert = true)
    {f : (Fin n → ℝ) → ℝ} {fs : List ((Fin n → ℝ) → ℝ)}
    (hfun : Fold evalFunW cert.nodes [] = some (f :: fs)) :
    ∀ x ∈ ctx.D, 0 < f x := by
  have hpre : ∀ nd ∈ cert.nodes, preW nd = true := List.all_eq_true.mp hpreAll
  have hchk : checkNLI preW cert = true :=
    checkNLI_of_packedCheckK2 lit7PW lit7EW preW cert (wpW cert)
      (fun i => Kepler.Text.TaylorCert.PackedT11.packQRup_le _) hw
      lit7EW_cov (fun nd _ => lit7EW_wf nd) lit7EW_alt
      lit7PW_hLit lit7PW_hwf
      (fun nd hm => preW_vocab (hpre nd hm)) (fun nd hm => preW_nodeOK (hpre nd hm))
      hpre hbox hpack
  have hpos := checkNLI_sound preW cert ctx (sStepW cert ctx) (sStepW_sound cert ctx) hchk
  have hchk' := hchk; unfold checkNLI at hchk'
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff] at hchk'
  generalize hfoldD : Fold (evalStep cert) cert.nodes [] = resD at hchk'
  cases resD with
  | none => simp at hchk'
  | some accD =>
    cases accD with
    | nil => simp at hchk'
    | cons rootD restD =>
      obtain ⟨prevS, hprevS, hmapS⟩ :=
        fold_sound (evalStep cert) (sStepW cert ctx) preW (sStepW_sound cert ctx)
          cert.nodes [] [] hpre rfl (rootD :: restD) hfoldD
      cases prevS with
      | nil => simp at hmapS
      | cons r rs =>
        have hff := fold_sStepW_f cert ctx cert.nodes [] (r :: rs) hpre hprevS
        simp only [List.map_nil, List.map_cons] at hff
        rw [hfun, Option.some.injEq, List.cons.injEq] at hff
        intro x hx
        have hx' := hpos x hx
        simp only [sRoot, hprevS, ← hff.1] at hx'
        exact hx'

#print axioms checkW_pos

end Wkg2D
end NLI6
end Kepler.Text.TaylorSecond
