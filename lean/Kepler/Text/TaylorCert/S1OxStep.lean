/-
Kepler.Text.TaylorCert.S1OxStep — lane `taylor-cert-oxfamily-ext-w1` (2026-12-02).

**Per-node steps and the total semantic step for the extended S1 checker.**
Depends on `S1Ox` (the extended checker and the `matan`/wide-`atan` local
soundness lemmas).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.S1Ox

namespace Kepler.Text.TaylorCert
namespace S1Trace

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI dZero dOne dZeroI roundQI toQI_roundQI outer_roundOutK
   toQ_le toQ_lt toQ_dZero dP9 dGM dGMD dGMDD dDP
   toQI_add toQI_sub toQI_mul
   toQI_dP9 toQI_dGM toQI_dGMD toQI_dGMDD toQI_dDP)

set_option autoImplicit false

/-! ## Per-node steps for the extended checker -/

/-- **Tag `8` step** (`matan`, arm 1). -/
theorem s1step_matan8 {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    {preS : List (SJet ctx.D ctx.c ctx.wQ)} {preD : List (Jet n)}
    (hen : ∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
      idxGetG preS a = some A' → idxGetG preD a = some A →
      S1Encl ctx.D ctx.c ctx.wQ A'.f A)
    {nd : NNode n} {R Z : Jet n} {S : SJet ctx.D ctx.c ctx.wQ}
    (h8 : nd.op = 8) (hrule : s1ruleX cert preD nd = some R)
    (hS : sStepMN cert ctx preS nd = some S) (hcov : coversJet Z R = true) :
    S1Encl ctx.D ctx.c ctx.wQ S.f Z := by
  have h7 : nd.op ≠ 7 := by omega
  have hok : s1TagOKX nd = true := by simp [s1TagOKX, h8]
  rw [s1ruleX, if_neg h7, if_pos hok] at hrule
  cases hA : idxGetG preS nd.a with
  | none =>
    simp only [sStepMN_def, hA] at hS
    cases hS
  | some A' =>
    simp only [sStepMN_def, hA] at hS
    by_cases hOK' : NLI6.dMatanOK cert.wq A'.X = true
    · rw [dif_pos hOK'] at hS
      injection hS with hSeq
      subst hSeq
      cases hD : idxGetG preD nd.a with
      | none =>
        have hev : evalStep cert preD nd = none := by
          simp only [evalStep, h8, hD]
        rw [hev] at hrule
        cases hrule
      | some A =>
        have hev : evalStep cert preD nd =
            (if hOK : NLI6.dMatanOK cert.wq A = true
             then some (NLI6.dMatan cert.wq A) else none) := by
          simp only [evalStep, h8, hD]
        rw [hev] at hrule
        by_cases hOK : NLI6.dMatanOK cert.wq A = true
        · rw [dif_pos hOK] at hrule
          injection hrule with hR
          subst hR
          have hbase := s1encl_matan (hen nd.a A' A hA hD) ctx.hc ctx.hW
            ctx.hconv ctx.hw hOK
          exact S1Encl.mono (by simpa only [matanSJetN] using hbase) hcov
        · rw [dif_neg hOK] at hrule
          cases hrule
    · rw [dif_neg hOK'] at hS
      cases hS

/-- **Tag `9` step** (`matan` arm, `nd.b = 1`). -/
theorem s1step_matan9 {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    {preS : List (SJet ctx.D ctx.c ctx.wQ)} {preD : List (Jet n)}
    (hen : ∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
      idxGetG preS a = some A' → idxGetG preD a = some A →
      S1Encl ctx.D ctx.c ctx.wQ A'.f A)
    {nd : NNode n} {R Z : Jet n} {S : SJet ctx.D ctx.c ctx.wQ}
    (h9 : nd.op = 9) (hrule : s1ruleX cert preD nd = some R)
    (hS : sStepMN cert ctx preS nd = some S) (hcov : coversJet Z R = true) :
    S1Encl ctx.D ctx.c ctx.wQ S.f Z := by
  have h7 : nd.op ≠ 7 := by omega
  have hok : s1TagOKX nd = true := by simp [s1TagOKX, h9]
  rw [s1ruleX, if_neg h7, if_pos hok] at hrule
  cases hA : idxGetG preS nd.a with
  | none =>
    simp only [sStepMN_def, hA] at hS
    cases hS
  | some A' =>
    simp only [sStepMN_def, hA] at hS
    by_cases hOK' : NLI6.dMatanOK cert.wq A'.X = true
    · rw [dif_pos hOK'] at hS
      injection hS with hSeq
      subst hSeq
      cases hD : idxGetG preD nd.a with
      | none =>
        have hev : evalStep cert preD nd = none := by
          simp only [evalStep, h9, hD]
        rw [hev] at hrule
        cases hrule
      | some A =>
        have hev : evalStep cert preD nd =
            (if nd.b = 1 then
              (if hOK : NLI6.dMatanOK cert.wq A = true
               then some (NLI6.dMatan cert.wq A) else none) else none) := by
          simp only [evalStep, h9, hD]
        rw [hev] at hrule
        by_cases hb : nd.b = 1
        · rw [if_pos hb] at hrule
          by_cases hOK : NLI6.dMatanOK cert.wq A = true
          · rw [dif_pos hOK] at hrule
            injection hrule with hR
            subst hR
            have hbase := s1encl_matan (hen nd.a A' A hA hD) ctx.hc ctx.hW
              ctx.hconv ctx.hw hOK
            exact S1Encl.mono (by simpa only [matanSJetN] using hbase) hcov
          · rw [dif_neg hOK] at hrule
            cases hrule
        · rw [if_neg hb] at hrule
          cases hrule
    · rw [dif_neg hOK'] at hS
      cases hS

/-- **Tag `11` step** (wide `atan`; the semantic mirror is the kit's `stdStep`). -/
theorem s1step_std11 {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    {preS : List (SJet ctx.D ctx.c ctx.wQ)} {preD : List (Jet n)}
    (hen : ∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
      idxGetG preS a = some A' → idxGetG preD a = some A →
      S1Encl ctx.D ctx.c ctx.wQ A'.f A)
    {nd : NNode n} {R Z : Jet n} {S : SJet ctx.D ctx.c ctx.wQ}
    (h11 : nd.op = 11) (hrule : s1ruleX cert preD nd = some R)
    (hS : stdStep cert ctx preS nd = some S) (hcov : coversJet Z R = true) :
    S1Encl ctx.D ctx.c ctx.wQ S.f Z := by
  have h7 : nd.op ≠ 7 := by omega
  have hok : s1TagOKX nd = true := by simp [s1TagOKX, h11]
  rw [s1ruleX, if_neg h7, if_pos hok] at hrule
  cases hA : idxGetG preS nd.a with
  | none =>
    simp only [stdStep, h11, hA] at hS
    cases hS
  | some A' =>
    simp only [stdStep, h11, hA] at hS
    injection hS with hSeq
    subst hSeq
    cases hD : idxGetG preD nd.a with
    | none =>
      have hev : evalStep cert preD nd = none := by
        simp only [evalStep, h11, hD]
      rw [hev] at hrule
      cases hrule
    | some A =>
      have hev : evalStep cert preD nd = (some (dAtanWide cert.wq A)) := by
        simp only [evalStep, h11, hD]
      rw [hev] at hrule
      injection hrule with hR
      subst hR
      have hbase := s1encl_atanWide (hen nd.a A' A hA hD) ctx.hc ctx.hW
        ctx.hconv ctx.hw
      exact S1Encl.mono (by simpa only [stdStep] using hbase) hcov

/-! ## The total Ox semantic step and its agreement -/

/-- The `π` literal as a generic `SJet` (tag `7`). -/
noncomputable def piSJetG {n : Nat} (cert : NLICert n) (ctx : NLCtx cert) :
    SJet ctx.D ctx.c ctx.wQ :=
  ⟨fun _ => Real.pi,
    gridJetN (hCstN Real.pi (Kepler.Text.TaylorCert.JetTrace.jpiV : QI).toQI
      (Kepler.Text.TaylorCert.JetTrace.jpiV_mem) ctx.D ctx.c ctx.wQ ctx.hc),
    dCst (Kepler.Text.TaylorCert.JetTrace.jpiV : QI),
    stepCstN Real.pi (Kepler.Text.TaylorCert.JetTrace.jpiV : QI)
      (Kepler.Text.TaylorCert.JetTrace.jpiV_mem) ctx.hc⟩

/-- The total semantic step for Ox-style certificates: `π` on `7`, the kit
`matan` step on `8`/`9`, the kit `stdStep` elsewhere. -/
noncomputable def sStepOx {n : Nat} (cert : NLICert n) (ctx : NLCtx cert) :
    List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ) :=
  fun prev nd =>
    if nd.op = 7 then some (piSJetG cert ctx)
    else if nd.op = 8 ∨ nd.op = 9 then sStepMN cert ctx prev nd
    else stdStep cert ctx prev nd

/-- Tag `9` agreement: `evalStep`'s arm branch produces the `sStepMN` data. -/
theorem stepMatan9_soundN {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) (X : Jet n)
    (h9 : nd.op = 9) (h : evalStep cert (prev.map (·.X)) nd = some X) :
    ∃ S, sStepMN cert ctx prev nd = some S ∧ S.X = X := by
  have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.X) prev nd.a
  cases hA : idxGetG prev nd.a with
  | none =>
    have hA'' : idxGetG (prev.map (fun S => S.X)) nd.a = none := by rw [hA', hA]; rfl
    simp only [evalStep, h9, hA''] at h
    exact absurd h (by simp)
  | some A =>
    have hA'' : idxGetG (prev.map (fun S => S.X)) nd.a = some A.X := by
      rw [hA', hA]; rfl
    by_cases hb : nd.b = 1
    · simp only [evalStep, h9, hA''] at h
      rw [if_pos hb] at h
      by_cases hOK : NLI6.dMatanOK cert.wq A.X = true
      · rw [dif_pos hOK] at h
        simp only [Option.some.injEq] at h
        refine ⟨matanSJetN cert ctx A hOK, ?_, ?_⟩
        · rw [sStepMN_def]; simp only [hA]; exact dif_pos hOK
        · exact h
      · rw [dif_neg hOK] at h
        exact absurd h (by simp)
    · simp only [evalStep, h9, hA''] at h
      rw [if_neg hb] at h
      exact absurd h (by simp)

/-- The shape predicate for Ox-style certificates: `nodeOK` plus the extended
tag predicate (tag `7` is allowed separately for the `π` literal). -/
def s1PreX {n : Nat} (nd : NNode n) : Bool :=
  nodeOK nd && (s1TagOKX nd || decide (nd.op = 7))

/-- **Agreement of `sStepOx` with the kit data step.** -/
theorem sStepOx_sound {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    (hlit7 : ∀ nd : NNode n, nd.op = 7 →
      nd.lit = dCst (Kepler.Text.TaylorCert.JetTrace.jpiV : QI)) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode n) (X : Jet n),
      s1PreX nd = true → evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, sStepOx cert ctx prev nd = some S ∧ S.X = X := by
  intro prev nd X hpre h
  have hok : nodeOK nd = true := (Bool.and_eq_true_iff.mp hpre).1
  have hOKX : (s1TagOKX nd || decide (nd.op = 7)) = true :=
    (Bool.and_eq_true_iff.mp hpre).2
  by_cases h7 : nd.op = 7
  · have hX : X = dCst (Kepler.Text.TaylorCert.JetTrace.jpiV : QI) := by
      simp only [evalStep, h7, Option.some.injEq] at h
      rw [← h]
      exact hlit7 nd h7
    subst hX
    refine ⟨piSJetG cert ctx, ?_, ?_⟩
    · simp only [sStepOx, if_pos h7]
    · rfl
  · have htag : s1TagOKX nd = true := by
      rcases Bool.or_eq_true_iff.mp hOKX with hh | hh
      · exact hh
      · rw [decide_eq_true_eq] at hh; exact absurd hh h7
    by_cases h8 : nd.op = 8
    · have hS : sStepOx cert ctx prev nd = sStepMN cert ctx prev nd := by
        simp only [sStepOx, if_neg h7, if_pos (Or.inl h8)]
      obtain ⟨S, hS', hX⟩ := stepMatan_soundN cert ctx prev nd X h8 h
      exact ⟨S, by rw [hS]; exact hS', hX⟩
    · by_cases h9 : nd.op = 9
      · have hS : sStepOx cert ctx prev nd = sStepMN cert ctx prev nd := by
          simp only [sStepOx, if_neg h7, if_pos (Or.inr h9)]
        obtain ⟨S, hS', hX⟩ := stepMatan9_soundN cert ctx prev nd X h9 h
        exact ⟨S, by rw [hS]; exact hS', hX⟩
      · have hop : nd.op ≤ 6 ∨ nd.op = 10 ∨ nd.op = 11 := by
          rcases (s1TagOKX_spec nd).mp htag with h | h | h | h | h
          · exact Or.inl h
          · exact absurd h h8
          · exact absurd h h9
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        have hS : sStepOx cert ctx prev nd = stdStep cert ctx prev nd := by
          unfold sStepOx
          rw [if_neg h7, if_neg (by rintro (h | h); exact h8 h; exact h9 h)]
        obtain ⟨S, hS', hX⟩ := stdStep_sound_atanW cert ctx prev nd X hok hop h
        exact ⟨S, by rw [hS]; exact hS', hX⟩
/-- **The checker step for Ox-style certificates.** -/
theorem s1stepOx_holds {n : Nat} (cert : NLICert n) (ctx : NLCtx cert) :
    ∀ (preS : List (SJet ctx.D ctx.c ctx.wQ)) (preD : List (Jet n))
      (nd : NNode n) (R Z : Jet n) (S : SJet ctx.D ctx.c ctx.wQ),
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      s1ruleX cert preD nd = some R → sStepOx cert ctx preS nd = some S →
      coversJet Z R = true → S1Encl ctx.D ctx.c ctx.wQ S.f Z := by
  intro preS preD nd R Z S hen hrule hS hcov
  by_cases h7 : nd.op = 7
  · have hrule' : s1rule cert preD nd = some R := by
      rw [← s1ruleX_eq_s1rule cert preD nd (by omega) (by omega) (by omega)]
      exact hrule
    have hSp : S = piSJetG cert ctx := by
      unfold sStepOx at hS
      rw [if_pos h7] at hS
      injection hS with hS
      exact hS.symm
    subst hSp
    simpa only [piSJetG] using (s1step_pi cert ctx hrule' h7 hcov)
  · by_cases h8 : nd.op = 8
    · have hS' : sStepMN cert ctx preS nd = some S := by
        simpa only [sStepOx, if_neg h7, if_pos (Or.inl h8)] using hS
      exact s1step_matan8 cert ctx hen h8 hrule hS' hcov
    · by_cases h9 : nd.op = 9
      · have hS' : sStepMN cert ctx preS nd = some S := by
          unfold sStepOx at hS
          rw [if_neg h7, if_pos (Or.inr h9)] at hS
          exact hS
        exact s1step_matan9 cert ctx hen h9 hrule hS' hcov
      · by_cases h11 : nd.op = 11
        · have hS' : stdStep cert ctx preS nd = some S := by
            unfold sStepOx at hS
            rw [if_neg h7, if_neg (by rintro (h | h); exact h8 h; exact h9 h)] at hS
            exact hS
          exact s1step_std11 cert ctx hen h11 hrule hS' hcov
        · have hS' : stdStep cert ctx preS nd = some S := by
            unfold sStepOx at hS
            rw [if_neg h7, if_neg (by rintro (h | h); exact h8 h; exact h9 h)] at hS
            exact hS
          have hrule' : s1rule cert preD nd = some R := by
            rw [← s1ruleX_eq_s1rule cert preD nd h8 h9 h11]
            exact hrule
          exact s1step_std cert ctx hen hrule' hS' hcov

#print axioms s1checkX_sound
#print axioms s1checkX_s1Eval
#print axioms s1encl_matan
#print axioms s1encl_atanWide
#print axioms s1step_matan8
#print axioms s1step_matan9
#print axioms s1step_std11
#print axioms stepMatan9_soundN
#print axioms sStepOx_sound
#print axioms s1stepOx_holds

end S1Trace
end Kepler.Text.TaylorCert
