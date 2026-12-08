/-
Kepler.Text.TaylorCert.PackedToNLI6LeafKitK2 — lane `t11-prulex-k2-chain-w1`
(2026-12-07).  **Per-leaf terminal for the K2 checker.**  `PackedToNLI6LeafKitK`
with `pCheckFuseSymK` replaced by `PackedFuseSymK2.pCheckFuseSymK2` (tag-11
class-guarded general wide jet, tag-12 band-guarded tight jet, tag-10 fold
transplant) and the `hno10` hypothesis dropped.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorCert.PackedToNLI6TermK2

namespace Kepler.Text.TaylorCert
namespace Packed
namespace T755

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot (preC)
open Kepler.Text.TaylorCert.S1Trace (s1TagOK coversJet)

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- The 5546-patched `preC` vocabulary, tag `12` included. -/
theorem preC_vocab2 {nd : NNode 6} (h : preC nd = true) :
    s1TagOK nd = true ∨ nd.op = 7 ∨ nd.op = 11 ∨ nd.op = 12 := by
  obtain ⟨_, hop⟩ := Bool.and_eq_true_iff.mp h
  rcases Bool.or_eq_true_iff.mp hop with h6 | h7c
  · rcases Bool.or_eq_true_iff.mp h6 with h61021 | h12
    · rcases Bool.or_eq_true_iff.mp h61021 with h610 | h11
      · rcases Bool.or_eq_true_iff.mp h610 with h6' | h10
        · exact Or.inl (s1TagOK_of_le (of_decide_eq_true h6'))
        · exact Or.inl (s1TagOK_of_ten (of_decide_eq_true h10))
      · exact Or.inr (Or.inr (Or.inl (of_decide_eq_true h11)))
    · exact Or.inr (Or.inr (Or.inr (of_decide_eq_true h12)))
  · exact Or.inr (Or.inl (of_decide_eq_true (Bool.and_eq_true_iff.mp h7c).1))

/-- **The K2 terminal**: the branch-level facts plus the packed decision give
`checkNLI6 preC cert = true` (no tag-10 exclusion). -/
theorem checkNLI6_of_packedK2 (cert : NLICert 6)
    (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hpreAll : cert.nodes.all preC = true)
    (hbox : NLI6.dBoxOK cert = true)
    (hpacked : pCheckFuseSymK2 lit7P755 (wp755 cert) cert = true) :
    NLI6.checkNLI6 preC cert = true :=
  checkNLI_of_packedCheckK2 lit7P755 lit7E755 preC cert (wp755 cert)
    (fun i => Kepler.Text.TaylorCert.PackedT11.packQRup_le _) hw
    lit7E755_cov
    (fun nd _hm => lit7E755_wf nd)
    lit7E755_alt
    lit7P755_hLit lit7P755_hwf
    (fun nd hmem => preC_vocab2 (List.all_eq_true.mp hpreAll nd hmem))
    (fun nd hmem => preC_nodeOK (List.all_eq_true.mp hpreAll nd hmem))
    (fun nd hmem => List.all_eq_true.mp hpreAll nd hmem)
    hbox hpacked

#print axioms checkNLI6_of_packedK2

end T755
end Packed
end Kepler.Text.TaylorCert
