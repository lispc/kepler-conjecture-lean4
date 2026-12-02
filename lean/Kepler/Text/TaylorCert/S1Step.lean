/-
Kepler.Text.TaylorCert.S1Step — lane `taylor-cert-s1-checker-w1` (2026-12-02).

**Per-node soundness of the S1 checker**, as a local step lemma.

`stdStep` is the kit's semantic mirror of `evalStep`.  Given S1 envelopes for
every previously evaluated child (declared hints on the data side), the lemma
below shows that the node's semantic jet `S.f` is S1-enclosed by the checker's
declared hint `Z`, whenever the kit's `evalStep` and `stdStep` both succeed and
`coversJet Z R` holds.

The proof pivots on `idxGetG`: both folds read children by the same absolute
index, so the envelope hypothesis is index-free.  Each tag then uses exactly
one local lemma from `S1Sem.lean`.  Tag `7` (`π`) has no `stdStep` branch; its
step is `s1step_pi` at the end of this file.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.S1Sem

namespace Kepler.Text.TaylorCert
namespace S1Trace

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet
  (QR QI dZero dOne dZeroI QI.const roundQI dInvOK dSqrtOK)

set_option autoImplicit false

/-! ## Index helpers -/

/-- `idxGetG` on a cons: old indices pass through, everything at or beyond the
old length aliases the new head. -/
theorem idxGetG_cons {α : Type} (x : α) (l : List α) (a : Nat) :
    idxGetG (x :: l) a = if a < l.length then idxGetG l a else some x := by
  unfold idxGetG
  by_cases h : a < l.length
  · rw [if_pos h]
    have hlen : (x :: l).length - 1 - a = (l.length - 1 - a) + 1 := by
      simp only [List.length_cons]; omega
    rw [hlen]; rfl
  · rw [if_neg h]
    have hlen : (x :: l).length - 1 - a = 0 := by
      simp only [List.length_cons]; omega
    rw [hlen]; rfl

/-! ## The local step (kit `stdStep`) -/

/-- **Per-node S1 soundness** for the kit's `stdStep` (tags `0`–`6`, `10`;
tag `7` has no `stdStep` branch and is vacuous here). -/
theorem s1step_std {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    {preS : List (SJet ctx.D ctx.c ctx.wQ)} {preD : List (Jet n)}
    (hen : ∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
      idxGetG preS a = some A' → idxGetG preD a = some A →
      S1Encl ctx.D ctx.c ctx.wQ A'.f A)
    {nd : NNode n} {R Z : Jet n} {S : SJet ctx.D ctx.c ctx.wQ}
    (hrule : s1rule cert preD nd = some R)
    (hS : stdStep cert ctx preS nd = some S)
    (hcov : coversJet Z R = true) :
    S1Encl ctx.D ctx.c ctx.wQ S.f Z := by
  have h7 : nd.op ≠ 7 := by
    intro h
    simp only [stdStep, h] at hS
    cases hS
  have hok : s1TagOK nd = true := by
    by_contra hk
    unfold s1rule at hrule
    rw [if_neg h7, if_neg hk] at hrule
    cases hrule
  have hE : evalStep cert preD nd = some R := by
    unfold s1rule at hrule
    rwa [if_neg h7, if_pos hok] at hrule
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  have hop : op ≤ 10 := by
    have h := hok
    simp only [s1TagOK, Bool.or_eq_true, decide_eq_true_eq] at h
    omega
  interval_cases op
  · -- tag 0: rational constant
    simp only [evalStep, stdStep] at hE hS
    injection hS with hSeq
    injection hE with hR
    subst hSeq
    subst hR
    have hq : ((p0.n : ℚ) / ((p0.d + 1 : Nat) : ℚ)) = p0.toQ := (qrCast p0).symm
    simpa only [hq] using
      (S1Encl.mono (D := ctx.D) (cR := ctx.c) (wQ := ctx.wQ) (f := fun _ => (p0.toQ : ℝ))
        (X := dRat (n := n) p0) (Z := Z) (s1encl_const (n := n) (D := ctx.D)
          (cR := ctx.c) (wQ := ctx.wQ) p0) hcov)
  · -- tag 1: coordinate
    by_cases ha : a < n
    · simp only [evalStep, stdStep, dif_pos ha] at hE hS
      injection hS with hSeq
      injection hE with hR
      subst hSeq
      subst hR
      refine S1Encl.mono (s1encl_coord (D := ctx.D) (cR := ctx.c) (wQ := ctx.wQ)
        (i := ⟨a, ha⟩) (cq := cert.cq)
        (gi := fun m => if m.val = a then QI.const dOne else dZeroI) ?_ ?_) hcov
      · exact ctx.hcdef
      · intro m
        by_cases hm : m = ⟨a, ha⟩
        · have hva : m.val = a := by rw [hm]
          rw [if_pos hva, if_pos hm]
          exact mem_oneI
        · have hva : ¬ m.val = a := by
            intro hv
            exact hm (Fin.ext hv)
          rw [if_neg hva, if_neg hm]
          exact mem_zeroI
    · simp only [evalStep, stdStep, dif_neg ha] at hE
      cases hE
  · -- tag 2: addition
    simp only [evalStep, stdStep] at hE hS
    split at hE
    · rename_i A B hA hB
      split at hS
      · rename_i A' B' hA' hB'
        injection hE with hR
        injection hS with hSeq
        subst hR
        subst hSeq
        exact S1Encl.mono (s1encl_add (hen a A' A hA' hA) (hen b B' B hB' hB) ctx.hc) hcov
      · cases hS
    · cases hE
  · -- tag 3: subtraction
    simp only [evalStep, stdStep] at hE hS
    split at hE
    · rename_i A B hA hB
      split at hS
      · rename_i A' B' hA' hB'
        injection hE with hR
        injection hS with hSeq
        subst hR
        subst hSeq
        exact S1Encl.mono (s1encl_sub (hen a A' A hA' hA) (hen b B' B hB' hB) ctx.hc) hcov
      · cases hS
    · cases hE
  · -- tag 4: multiplication
    simp only [evalStep, stdStep] at hE hS
    split at hE
    · rename_i A B hA hB
      split at hS
      · rename_i A' B' hA' hB'
        injection hE with hR
        injection hS with hSeq
        subst hR
        subst hSeq
        exact S1Encl.mono (s1encl_mul (hen a A' A hA' hA) (hen b B' B hB' hB)
          ctx.hc ctx.hW ctx.hconv ctx.hw) hcov
      · cases hS
    · cases hE
  · -- tag 5: reciprocal
    simp only [evalStep, stdStep] at hE hS
    split at hE
    · rename_i A hA
      split at hE
      · rename_i han
        split at hS
        · rename_i A' hA'
          split at hS
          · rename_i han'
            injection hE with hR
            injection hS with hSeq
            subst hR
            subst hSeq
            exact S1Encl.mono (s1encl_inv (hen a A' A hA' hA) ctx.hc ctx.hW ctx.hconv ctx.hw
              (Bool.and_eq_true_iff.mp han).1 (Bool.and_eq_true_iff.mp han).2) hcov
          · cases hS
        · cases hS
      · cases hE
    · cases hE
  · -- tag 6: square root
    simp only [evalStep, stdStep] at hE hS
    split at hE
    · rename_i A hA
      split at hE
      · rename_i han
        split at hS
        · rename_i A' hA'
          split at hS
          · rename_i han'
            injection hE with hR
            injection hS with hSeq
            subst hR
            subst hSeq
            exact S1Encl.mono (s1encl_sqrt (V1 := ⟨p0, p1⟩) (V2 := ⟨p2, p3⟩)
              (hen a A' A hA' hA) ctx.hc ctx.hW ctx.hconv ctx.hw
              (Bool.and_eq_true_iff.mp han).1 (Bool.and_eq_true_iff.mp han).2) hcov
          · cases hS
        · cases hS
      · cases hE
    · cases hE
  · -- tag 7: no `stdStep` branch
    simp only [stdStep] at hS
    cases hS
  · -- tag 8: `matan` (not in the S1 rule vocabulary)
    simp only [stdStep] at hS
    cases hS
  · -- tag 9: `matan` arm (not in the S1 rule vocabulary)
    simp only [stdStep] at hS
    cases hS
  · -- tag 10: arctangent
    simp only [evalStep, stdStep] at hE hS
    split at hE
    · rename_i A hA
      split at hE
      · rename_i han
        split at hS
        · rename_i A' hA'
          split at hS
          · rename_i han'
            injection hE with hR
            injection hS with hSeq
            subst hR
            subst hSeq
            exact S1Encl.mono (s1encl_atan (hen a A' A hA' hA) ctx.hc ctx.hW ctx.hconv ctx.hw
              han) hcov
          · cases hS
        · cases hS
      · cases hE
    · cases hE

/-- **Tag `7` (the `π` literal)**: the rule's fixed bracket and the constant
function `fun _ => Real.pi`.  This is the `piSJet` step of the C549 leaf,
stated generically. -/
theorem s1step_pi {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    {preD : List (Jet n)} {nd : NNode n} {R Z : Jet n}
    (hrule : s1rule cert preD nd = some R) (h7 : nd.op = 7)
    (hcov : coversJet Z R = true) :
    S1Encl ctx.D ctx.c ctx.wQ (fun _ => Real.pi) Z := by
  unfold s1rule at hrule
  rw [if_pos h7] at hrule
  injection hrule with hR
  subst hR
  exact S1Encl.mono (s1encl_pi (D := ctx.D) (cR := ctx.c) (wQ := ctx.wQ)) hcov

#print axioms idxGetG_cons
#print axioms s1step_std
#print axioms s1step_pi

end S1Trace
end Kepler.Text.TaylorCert
