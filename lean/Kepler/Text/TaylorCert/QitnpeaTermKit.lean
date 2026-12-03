/-
Kepler.Text.TaylorCert.QitnpeaTermKit — lane `qitnpea-packed-terminal-w1` (2026-12-03).

**Shared prelude of the packed terminal route** for the QITNPEA g4 cover
leaves: the upward width packing, the packed tag-`7` table (π / sol0) and its
exact counterpart (π / const1 / sol0), with the refinement guard and validity
that `PackedRuleX` consumes, and the *decoder* pairing a packed jet with its
exact image.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxRecDepth` /
`maxHeartbeats` are elaboration-only.
-/
import Kepler.Text.TaylorCert.PackedRuleX
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.AlignKit

namespace Kepler.Text.TaylorCert
namespace QitnpeaTerm

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dZeroI QR.toQ)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-! ## 1. Width packing -/

/-- Upward packing of a width `QR` to the packed grid. -/
def packQRup (q : QR) : PInt := (PQI.pack (QI.const q)).hi

theorem packQRup_le (q : QR) : q.toQ ≤ (packQRup q).toQ := by
  unfold packQRup
  simp only [PInt.toQ]
  rw [show (((PQI.pack (Kepler.Text.TaylorSecond.Wt0Jet.QI.const q)).hi).n : ℚ)
      = ⌈q.toQ * (pS : ℚ)⌉ from pack_hi_cast _]
  rw [le_div_iff₀ pS_pos]
  have h := Int.le_ceil (q.toQ * (pS : ℚ))
  linarith

/-! ## 2. The tag-`7` literal tables -/

/-- The packed tag-`7` table: `a = 0` is `π`, `a = 2` is `sol0`. -/
noncomputable def lit7P (nd : NNode 6) : Option (PJet 6) :=
  if nd.a = 0 then some (packJet (dCst (n := 6) (piV : QI)))
  else if nd.a = 2 then some (packJet (dCst (n := 6) (sol0V : QI)))
  else none

/-- The exact tag-`7` table matching `sStepOf`: `a = 0` is `π`, `a = 1` is
`const1`, `a = 2` is `sol0`. -/
noncomputable def lit7E (nd : NNode 6) : Option (Jet 6) :=
  if nd.a = 0 then some (dCst (n := 6) (piV : QI))
  else if nd.a = 1 then some (dCst (n := 6) (const1V : QI))
  else if nd.a = 2 then some (dCst (n := 6) (sol0V : QI))
  else none

/-- **Refinement**: the packed table dominates the exact one. -/
theorem lit7_guard (nd : NNode 6) (Rp : PJet 6) (h : lit7P nd = some Rp) :
    ∃ Re : Jet 6, lit7E nd = some Re ∧ coversJet Rp.toJet Re = true := by
  unfold lit7P at h
  by_cases h0 : nd.a = 0
  · rw [if_pos h0] at h
    injection h with h
    subst h
    exact ⟨dCst (n := 6) (piV : QI), by simp only [lit7E, if_pos h0], coversJet_packJet _⟩
  · rw [if_neg h0] at h
    by_cases h2 : nd.a = 2
    · rw [if_pos h2] at h
      injection h with h
      subst h
      have h1 : ¬(nd.a = 1) := by omega
      exact ⟨dCst (n := 6) (sol0V : QI),
        by simp only [lit7E, if_neg h0, if_neg h1, if_pos h2], coversJet_packJet _⟩
    · rw [if_neg h2] at h
      cases h

/-- Validity of the packed literals. -/
theorem lit7_wf (nd : NNode 6) (Rp : PJet 6) (h : lit7P nd = some Rp) : wfP Rp := by
  unfold lit7P at h
  by_cases h0 : nd.a = 0
  · rw [if_pos h0] at h
    injection h with h
    subst h
    refine wfP_packJet (validQI_roundQI ?_) (fun _ => validQI_roundQI (le_refl _))
      (fun _ _ => validQI_roundQI (le_refl _))
    have hm := piMem
    have hle : (piV.lo.toQ : ℝ) ≤ (piV.hi.toQ : ℝ) := le_trans hm.1 hm.2
    exact_mod_cast hle
  · rw [if_neg h0] at h
    by_cases h2 : nd.a = 2
    · rw [if_pos h2] at h
      injection h with h
      subst h
      refine wfP_packJet (validQI_roundQI ?_) (fun _ => validQI_roundQI (le_refl _))
        (fun _ _ => validQI_roundQI (le_refl _))
      have hm := sol0Mem
      have hle : (sol0V.lo.toQ : ℝ) ≤ (sol0V.hi.toQ : ℝ) := le_trans hm.1 hm.2
      exact_mod_cast hle
    · rw [if_neg h2] at h
      cases h

/-! ## 3. Vocabulary -/

/-- Every node of a certificate is in the S1 vocabulary or the tag-`7` table
(as a decidable test; the leaves prove it by one kernel `decide`). -/
def vocabB (cert : NLICert 6) : Bool :=
  cert.nodes.all (fun nd => s1TagOK nd || decide (nd.op = 7))

theorem vocab_of_vocabB {cert : NLICert 6} (h : vocabB cert = true) :
    ∀ nd ∈ cert.nodes, s1TagOK nd = true ∨ nd.op = 7 := by
  intro nd hnd
  have h' := List.all_eq_true.mp h nd hnd
  rw [Bool.or_eq_true] at h'
  rcases h' with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (of_decide_eq_true h2)

end QitnpeaTerm
end Kepler.Text.TaylorCert
