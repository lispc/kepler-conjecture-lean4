
/-
Kepler.Text.TaylorCert.PackedToNLI6LeafKit — lane `t11-222-land-w1` (2026-12-06).

**Per-leaf instantiation kit for the packed → NLI6 bridge.**

The literal tables are *guarded by the literal's own validity* (`wfJetB`), which
makes the global literal facts (`hLit`, `hwfLitP`, `hcovE`, `hwfE`) provable
without inspecting the certificate: tag-`7` nodes whose literal is not a valid
jet are rejected by both tables, and the rest are handled by
`coversJet_packJet`/`wfJetB_sound`.

`checkNLI6_of_packed755` is the one-line terminal a batch module uses: the
branch-level `preC`/`nodeOK`/tag-`10` facts (all decided once per batch by
`decide +kernel` on the node list) plus the per-certificate packed decision
(`hpacked`) give `checkNLI6 preC cert = true`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.PackedToNLI6Term
import Kepler.Text.TaylorCert.PackedT11
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.Common

namespace Kepler.Text.TaylorCert
namespace Packed
namespace T755

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot (preC)
open Kepler.Text.TaylorCert.S1Trace (coversJet coversJet_refl s1TagOK)

set_option autoImplicit false

/-! ## The guarded literal tables -/

/-- Packed literal table: `op = 7` nodes whose exact literal is a valid jet,
as `packJet` of that literal. -/
def lit7P755 (nd : NNode 6) : Option (PJet 6) :=
  if nd.op = 7 then (if wfJetB nd.lit then some (packJet nd.lit) else none) else none

/-- Exact literal table mirroring `lit7P755`. -/
def lit7E755 (nd : NNode 6) : Option (Jet 6) :=
  if nd.op = 7 then (if wfJetB nd.lit then some nd.lit else none) else none

/-- The packed width vector (up-rounded `cert.wq`). -/
def wp755 (cert : NLICert 6) : Fin 6 → PInt := fun i =>
  Kepler.Text.TaylorCert.PackedT11.packQRup (cert.wq i)

/-! ## The global literal facts -/

theorem lit7P755_guard {nd : NNode 6} {Rp : PJet 6} (h : lit7P755 nd = some Rp) :
    nd.op = 7 ∧ wfJetB nd.lit = true ∧ Rp = packJet nd.lit := by
  by_cases h7 : nd.op = 7
  · rw [lit7P755, if_pos h7] at h
    by_cases hw : wfJetB nd.lit = true
    · rw [if_pos hw] at h
      injection h with h
      exact ⟨h7, hw, h.symm⟩
    · rw [if_neg hw] at h; cases h
  · rw [lit7P755, if_neg h7] at h; cases h

theorem lit7P755_hLit (nd : NNode 6) (Rp : PJet 6) (h : lit7P755 nd = some Rp) :
    ∃ Re : Jet 6, lit7E755 nd = some Re ∧ coversJet Rp.toJet Re = true := by
  obtain ⟨h7, hw, rfl⟩ := lit7P755_guard h
  exact ⟨nd.lit, by rw [lit7E755, if_pos h7, if_pos hw], coversJet_packJet nd.lit⟩

theorem lit7P755_hwf (nd : NNode 6) (Rp : PJet 6) (h : lit7P755 nd = some Rp) :
    wfP Rp := by
  obtain ⟨h7, hw, rfl⟩ := lit7P755_guard h
  obtain ⟨hv, hg, he⟩ := wfJetB_sound hw
  exact wfP_packJet hv hg he

theorem lit7E755_cov (nd : NNode 6) (Re : Jet 6) (h : lit7E755 nd = some Re) :
    coversJet Re nd.lit = true := by
  by_cases h7 : nd.op = 7
  · rw [lit7E755, if_pos h7] at h
    by_cases hw : wfJetB nd.lit = true
    · rw [if_pos hw] at h
      injection h with h
      subst h
      exact coversJet_refl _
    · rw [if_neg hw] at h; cases h
  · rw [lit7E755, if_neg h7] at h; cases h

theorem lit7E755_wf (nd : NNode 6) (Re : Jet 6) (h : lit7E755 nd = some Re) :
    wfJet Re := by
  by_cases h7 : nd.op = 7
  · rw [lit7E755, if_pos h7] at h
    by_cases hw : wfJetB nd.lit = true
    · rw [if_pos hw] at h
      injection h with h
      subst h
      exact wfJet_of_wfJetB hw
    · rw [if_neg hw] at h; cases h
  · rw [lit7E755, if_neg h7] at h; cases h

theorem lit7E755_alt (nd : NNode 6) :
    lit7E755 nd = some nd.lit ∨ lit7E755 nd = none := by
  by_cases h7 : nd.op = 7
  · rw [lit7E755, if_pos h7]
    by_cases hw : wfJetB nd.lit = true
    · rw [if_pos hw]; exact Or.inl rfl
    · rw [if_neg hw]; exact Or.inr rfl
  · rw [lit7E755, if_neg h7]; exact Or.inr rfl

/-! ## Branch facts from `preC` and the node list -/

theorem preC_nodeOK {nd : NNode 6} (h : preC nd = true) : nodeOK nd = true :=
  (Bool.and_eq_true_iff.mp h).1

theorem s1TagOK_of_le {nd : NNode 6} (h : nd.op ≤ 6) : s1TagOK nd = true := by
  rw [s1TagOK, Bool.or_eq_true]
  exact Or.inl (decide_eq_true h)

theorem s1TagOK_of_ten {nd : NNode 6} (h : nd.op = 10) : s1TagOK nd = true := by
  rw [s1TagOK, Bool.or_eq_true]
  exact Or.inr (decide_eq_true h)

theorem preC_vocab {nd : NNode 6} (h : preC nd = true) :
    s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 := by
  obtain ⟨_, hop⟩ := Bool.and_eq_true_iff.mp h
  rcases Bool.or_eq_true_iff.mp hop with h6 | h7c
  · rcases Bool.or_eq_true_iff.mp h6 with h610 | h11
    · rcases Bool.or_eq_true_iff.mp h610 with h6' | h10
      · exact Or.inl (s1TagOK_of_le (of_decide_eq_true h6'))
      · exact Or.inl (s1TagOK_of_ten (of_decide_eq_true h10))
    · exact Or.inr (Or.inr (of_decide_eq_true h11))
  · exact Or.inr (Or.inl (of_decide_eq_true (Bool.and_eq_true_iff.mp h7c).1))

theorem all_ne_ten {nodes : List (NNode 6)}
    (h : nodes.all (fun nd => nd.op != 10) = true) :
    ∀ nd ∈ nodes, nd.op ≠ 10 := by
  intro nd hmem h10
  have h1 := List.all_eq_true.mp h nd hmem
  rw [h10] at h1
  simp at h1

/-! ## The per-certificate terminal -/

/-- **The 755 terminal**: the branch-level facts plus the packed decision give
`checkNLI6 preC cert = true`. -/
theorem checkNLI6_of_packed755 (cert : NLICert 6)
    (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hpreAll : cert.nodes.all preC = true)
    (hno10 : cert.nodes.all (fun nd => nd.op != 10) = true)
    (hbox : NLI6.dBoxOK cert = true)
    (hpacked : pCheckFuseSym lit7P755 (wp755 cert) cert = true) :
    NLI6.checkNLI6 preC cert = true :=
  checkNLI_of_packedCheck lit7P755 lit7E755 preC cert (wp755 cert)
    (fun i => Kepler.Text.TaylorCert.PackedT11.packQRup_le _) hw
    lit7E755_cov
    (fun nd _hm => lit7E755_wf nd)
    lit7E755_alt
    lit7P755_hLit lit7P755_hwf
    (fun nd hmem => preC_vocab (List.all_eq_true.mp hpreAll nd hmem))
    (fun nd hmem => preC_nodeOK (List.all_eq_true.mp hpreAll nd hmem))
    (all_ne_ten hno10)
    (fun nd hmem => List.all_eq_true.mp hpreAll nd hmem)
    hbox hpacked

end T755
end Packed
end Kepler.Text.TaylorCert
