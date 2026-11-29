/-
Function-level alignment kit for the generic NLI checker, lane
`wt0-generic-literal-w1`.

`checkNLI2_sound` concludes `0 < (sRoot ...).f x` about the *semantic fold's*
function.  To restate that about the emitter's `f263` we need
`(sRoot ...).f = f263`.

The semantic fold's accumulator holds `SJet`s (function + jet + data); this
file adds a *function-level mirror* of the fold:

* `fStepStd` mirrors `stdStep`'s `.f` output for tags `0`–`6` (with the same
  operand lookups and the `coord` guard, but without the data-only side
  conditions, which only decide `none`-ness);
* `stdStep_f` proves the mirror agrees with `stdStep` on every success;
* `fold_map_f` lifts it through the fold (linear induction);
* `sRoot_f_eq` reads the fold's head function off a function-level fold.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Wt0W.GenericSound

namespace Kepler.Text.TaylorSecond
namespace NLI2

open Kepler.Text
open HOL2
open Wt0Jet

set_option autoImplicit false

/-- The function-level mirror of `stdStep` (tags `0`–`6`).  The data-only
side conditions of `inv`/`sqrt` are dropped: they only decide `none`-ness. -/
noncomputable def fStepStd (cert : NLICert2) (prev : List ((Fin 3 → ℝ) → ℝ))
    (n : NNode2) : Option ((Fin 3 → ℝ) → ℝ) :=
  match n.op with
  | 0 =>
    let q : ℚ := ((n.p0.n : ℚ) / (((n.p0.d + 1 : Nat)) : ℚ))
    some (fun _ => (q : ℝ))
  | 1 => if h : n.a < 3 then some (fun x => x ⟨n.a, h⟩) else none
  | 2 => match idxGetG prev n.a, idxGetG prev n.b with
         | some A, some B => some (fun x => A x + B x)
         | _, _ => none
  | 3 => match idxGetG prev n.a, idxGetG prev n.b with
         | some A, some B => some (fun x => A x - B x)
         | _, _ => none
  | 4 => match idxGetG prev n.a, idxGetG prev n.b with
         | some A, some B => some (fun x => A x * B x)
         | _, _ => none
  | 5 => match idxGetG prev n.a with
         | some A => some (fun x => (A x)⁻¹)
         | none => none
  | 6 => match idxGetG prev n.a with
         | some A => some (fun x => Real.sqrt (A x))
         | none => none
  | _ => none

/-- `fStepStd` produces exactly the `.f` of every `stdStep` success. -/
theorem stdStep_f (cert : NLICert2) (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (prevF : List ((Fin 3 → ℝ) → ℝ)) (n : NNode2),
      prev.map (·.f) = prevF → ∀ S, stdStep cert ctx prev n = some S →
      ∃ sf, fStepStd cert prevF n = some sf ∧ S.f = sf
  | _, _, ⟨0, a, b, p0, p1, p2, p3, lit⟩, _, S, h => by
    simp only [stdStep] at h
    cases h
    refine ⟨_, ?_, rfl⟩
    simp only [fStepStd, Option.some.injEq]
  | prev, prevF, ⟨1, a, b, p0, p1, p2, p3, lit⟩, hprev, S, h => by
    subst hprev
    by_cases ha : a < 3
    · simp only [stdStep, dif_pos ha] at h
      cases h
      refine ⟨_, ?_, rfl⟩
      simp only [fStepStd, dif_pos ha, Option.some.injEq]
    · simp only [stdStep, dif_neg ha] at h
      exact absurd h (by simp)
  | prev, prevF, ⟨2, a, b, p0, p1, p2, p3, lit⟩, hprev, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    have hB' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev b
    cases hA : idxGetG prev a with
    | none =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = none := by rw [hA', hA]; rfl
      simp only [stdStep, hA] at h; exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      cases hB : idxGetG prev b with
      | none =>
        have hB'' : idxGetG (prev.map (fun S => S.f)) b = none := by rw [hB', hB]; rfl
        simp only [stdStep, hA, hB] at h; exact absurd h (by simp)
      | some B =>
        have hB'' : idxGetG (prev.map (fun S => S.f)) b = some B.f := by rw [hB', hB]; rfl
        simp only [stdStep, hA, hB] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStepStd, hA'', hB'', Option.some.injEq]
  | prev, prevF, ⟨3, a, b, p0, p1, p2, p3, lit⟩, hprev, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    have hB' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev b
    cases hA : idxGetG prev a with
    | none =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = none := by rw [hA', hA]; rfl
      simp only [stdStep, hA] at h; exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      cases hB : idxGetG prev b with
      | none =>
        have hB'' : idxGetG (prev.map (fun S => S.f)) b = none := by rw [hB', hB]; rfl
        simp only [stdStep, hA, hB] at h; exact absurd h (by simp)
      | some B =>
        have hB'' : idxGetG (prev.map (fun S => S.f)) b = some B.f := by rw [hB', hB]; rfl
        simp only [stdStep, hA, hB] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStepStd, hA'', hB'', Option.some.injEq]
  | prev, prevF, ⟨4, a, b, p0, p1, p2, p3, lit⟩, hprev, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    have hB' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev b
    cases hA : idxGetG prev a with
    | none =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = none := by rw [hA', hA]; rfl
      simp only [stdStep, hA] at h; exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      cases hB : idxGetG prev b with
      | none =>
        have hB'' : idxGetG (prev.map (fun S => S.f)) b = none := by rw [hB', hB]; rfl
        simp only [stdStep, hA, hB] at h; exact absurd h (by simp)
      | some B =>
        have hB'' : idxGetG (prev.map (fun S => S.f)) b = some B.f := by rw [hB', hB]; rfl
        simp only [stdStep, hA, hB] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStepStd, hA'', hB'', Option.some.injEq]
  | prev, prevF, ⟨5, a, b, p0, p1, p2, p3, lit⟩, hprev, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    cases hA : idxGetG prev a with
    | none =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = none := by rw [hA', hA]; rfl
      simp only [stdStep, hA] at h; exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      by_cases han : dInvOK A.X.v && dInvOK (dVB (cert.wq 0) (cert.wq 1) (cert.wq 2) A.X)
      · simp only [stdStep, hA, dif_pos han] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStepStd, hA'', Option.some.injEq]
      · simp only [stdStep, hA] at h
        rw [dif_neg han] at h
        exact absurd h (by simp)
  | prev, prevF, ⟨6, a, b, p0, p1, p2, p3, lit⟩, hprev, S, h => by
    subst hprev
    have hA' := idxGetG_map (fun S : SJet ctx.D ctx.c ctx.wQ => S.f) prev a
    cases hA : idxGetG prev a with
    | none =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = none := by rw [hA', hA]; rfl
      simp only [stdStep, hA] at h; exact absurd h (by simp)
    | some A =>
      have hA'' : idxGetG (prev.map (fun S => S.f)) a = some A.f := by rw [hA', hA]; rfl
      by_cases han : dSqrtOK A.X.v ⟨p0, p1⟩
          && dSqrtOK (dVB (cert.wq 0) (cert.wq 1) (cert.wq 2) A.X) ⟨p2, p3⟩
      · simp only [stdStep, hA, dif_pos han] at h
        cases h
        refine ⟨_, ?_, rfl⟩
        simp only [fStepStd, hA'', Option.some.injEq]
      · simp only [stdStep, hA] at h
        rw [dif_neg han] at h
        exact absurd h (by simp)
  | _, _, ⟨k + 7, a, b, p0, p1, p2, p3, lit⟩, _, S, h => by
    simp only [stdStep] at h
    exact absurd h (by simp)

/-- **Fold alignment**: if a function-level mirror agrees with the semantic
step whenever both succeed, the whole fold's `.f`-map is the function fold. -/
theorem fold_map_f {D : Set (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {wQ : Fin 3 → ℚ}
    (step : List (SJet D c wQ) → NNode2 → Option (SJet D c wQ))
    (fstep : List ((Fin 3 → ℝ) → ℝ) → NNode2 → Option ((Fin 3 → ℝ) → ℝ))
    (hf : ∀ (prev : List (SJet D c wQ)) (prevF : List ((Fin 3 → ℝ) → ℝ)) (n : NNode2),
      prev.map (·.f) = prevF → ∀ S, step prev n = some S →
      ∃ sf, fstep prevF n = some sf ∧ S.f = sf) :
    ∀ (nodes : List NNode2) (prev : List (SJet D c wQ)) (prevF : List ((Fin 3 → ℝ) → ℝ)),
      prev.map (·.f) = prevF → ∀ out, Fold step nodes prev = some out →
      ∃ outF, Fold fstep nodes prevF = some outF ∧ out.map (·.f) = outF
  | [], prev, prevF, hprev, out, h => by
    simp only [Fold, Option.some.injEq] at h
    exact ⟨prevF, rfl, by rw [← h, hprev]⟩
  | n :: ns, prev, prevF, hprev, out, h => by
    simp only [Fold] at h
    split at h
    · rename_i S hS
      obtain ⟨sf, hsf, hSf⟩ := hf prev prevF n hprev S hS
      obtain ⟨outF, houtF, hmap⟩ :=
        fold_map_f step fstep hf ns (S :: prev) (sf :: prevF)
          (by simp only [List.map_cons, hSf, hprev]) out h
      refine ⟨outF, ?_, hmap⟩
      simp only [Fold, hsf]
      exact houtF
    · exact absurd h (by simp)

/-- **Head alignment**: a passing certificate plus a function-level fold whose
head is `ff` pin the semantic root's function to `ff`. -/
theorem sRoot_f_eq (pre : NNode2 → Bool) (cert : NLICert2) (ctx : NLCtx cert)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode2 → Option (SJet ctx.D ctx.c ctx.wQ))
    (fstep : List ((Fin 3 → ℝ) → ℝ) → NNode2 → Option ((Fin 3 → ℝ) → ℝ))
    (hstep : ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (n : NNode2) (X : JetD),
      pre n = true → evalStep2 cert (prev.map (·.X)) n = some X →
      ∃ S, sStep prev n = some S ∧ S.X = X)
    (hf : ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (prevF : List ((Fin 3 → ℝ) → ℝ))
      (n : NNode2), prev.map (·.f) = prevF → ∀ S, sStep prev n = some S →
      ∃ sf, fstep prevF n = some sf ∧ S.f = sf)
    (hcheck : checkNLI2 pre cert = true)
    (ff : (Fin 3 → ℝ) → ℝ) (fs : List ((Fin 3 → ℝ) → ℝ))
    (hfoldF : Fold fstep cert.nodes [] = some (ff :: fs)) :
    (sRoot cert ctx sStep).f = ff := by
  unfold checkNLI2 at hcheck
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff] at hcheck
  obtain ⟨⟨hshape, _hbox⟩, hterm⟩ := hcheck
  have hshape' : ∀ n ∈ cert.nodes, pre n = true := List.all_eq_true.mp hshape
  generalize hroot : Fold (evalStep2 cert) cert.nodes [] = r at hterm
  cases r with
  | none => simp at hterm
  | some acc =>
    cases acc with
    | nil => simp at hterm
    | cons root rest =>
      simp only [] at hterm
      obtain ⟨prev', hprev', hmap⟩ :=
        fold_sound (evalStep2 cert) sStep pre hstep cert.nodes [] [] hshape' rfl
          (root :: rest) hroot
      cases prev' with
      | nil => simp at hmap
      | cons r rs =>
        obtain ⟨outF, houtF, hmapF⟩ :=
          fold_map_f sStep fstep hf cert.nodes [] [] rfl (r :: rs) hprev'
        have hout : outF = ff :: fs := by
          rw [hfoldF] at houtF
          exact (Option.some.inj houtF).symm
        have hconj : r.f = ff ∧ List.map (fun x => x.f) rs = fs := by
          rw [hout] at hmapF
          simpa only [List.map_cons, List.cons.injEq] using hmapF
        have hr : r.f = ff := hconj.1
        simpa only [sRoot, hprev'] using hr

end NLI2
end Kepler.Text.TaylorSecond
