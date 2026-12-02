/-
Kepler.Text.TaylorCert.S1Sound — lane `taylor-cert-s1-checker-w1` (2026-12-02).

**Fold soundness of the S1 checker.**

`S1Sound` walks the certificate trace in lockstep with the kit's semantic
`Fold`: whenever the checker accepts a node's declared hint `Z` (the local
recalculation is contained in `Z`), and the semantic fold produces the node's
semantic jet `S`, the pair `(S, Z)` satisfies the S1 envelope.  The invariant
is index-free (`idxGetG` on the two reversed accumulators), so the induction
never touches list indices.

The step hypothesis `hstep` is instantiated by `s1step_std` (+ `s1step_pi` for
the `π` literal) in the C549 instance.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorCert.S1Step

namespace Kepler.Text.TaylorCert
namespace S1Trace

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6

set_option autoImplicit false

/-- The accumulator length after a fold: `nodes.length + acc.length`. -/
theorem Fold_length {α : Type} {n : Nat} (step : List α → NNode n → Option α) :
    ∀ (nodes : List (NNode n)) (acc out : List α), Fold step nodes acc = some out →
      out.length = nodes.length + acc.length
  | [], acc, out, h => by
      simp only [Fold, Option.some.injEq] at h
      subst h
      simp
  | nd :: ns, acc, out, h => by
      simp only [Fold] at h
      split at h
      · rename_i x hx
        rw [Fold_length step ns (x :: acc) out h]
        simp only [List.length_cons]
        omega
      · cases h

/-- **Fold soundness**: a passing checker trace plus a succeeding semantic
fold yields the S1 envelope for every produced pair (semantic jet, declared
hint).  The declared-hint list is the reverse of the trace's hint column,
prepended to the incoming `preD`. -/
theorem s1check_sound {n : Nat} (cert : NLICert n) (ctx : NLCtx cert)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode n → Option (SJet ctx.D ctx.c ctx.wQ))
    (hstep : ∀ (preS : List (SJet ctx.D ctx.c ctx.wQ)) (preD : List (Jet n))
        (nd : NNode n) (R Z : Jet n) (S : SJet ctx.D ctx.c ctx.wQ),
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      s1rule cert preD nd = some R → sStep preS nd = some S →
      coversJet Z R = true → S1Encl ctx.D ctx.c ctx.wQ S.f Z) :
    ∀ (trace : List (NNode n × Jet n)) (preS : List (SJet ctx.D ctx.c ctx.wQ))
      (preD : List (Jet n)),
      preD.length = preS.length →
      (∀ (a : Nat) (A' : SJet ctx.D ctx.c ctx.wQ) (A : Jet n),
        idxGetG preS a = some A' → idxGetG preD a = some A →
        S1Encl ctx.D ctx.c ctx.wQ A'.f A) →
      s1check cert preD trace = true →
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
      simp only [s1check] at hck
      rw [Bool.and_eq_true] at hck
      obtain ⟨hhead, htail⟩ := hck
      simp only [s1checkNode] at hhead
      rw [Bool.and_eq_true] at hhead
      obtain ⟨_hkids, hhead⟩ := hhead
      cases hrule : s1rule cert preD nd with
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
            s1check_sound cert ctx sStep hstep rest (S :: preS) (Z :: preD) hlen' hen' htail
              preS' hfold
          refine ⟨preD'', ?_, hlen'', hen''⟩
          rw [hpreD'']
          simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        · cases hfold

#print axioms Fold_length
#print axioms s1check_sound

end S1Trace
end Kepler.Text.TaylorCert
