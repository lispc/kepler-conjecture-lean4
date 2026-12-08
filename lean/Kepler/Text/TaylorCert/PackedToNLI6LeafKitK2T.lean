/-
Kepler.Text.TaylorCert.PackedToNLI6LeafKitK2T — lane `t11-prulex-tag10-jet-w1`
(2026-12-08).  **Per-leaf terminal for the K2T checker.**
`PackedToNLI6LeafKitK2.checkNLI6_of_packedK2` with `pCheckFuseSymK2` replaced
by `PackedFuseSymK2T.pCheckFuseSymK2T` (tag-10 tight jet; the vocabulary is
unchanged: `preC_vocab2`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK2
import Kepler.Text.TaylorCert.PackedToNLI6TermK2T

namespace Kepler.Text.TaylorCert
namespace Packed
namespace T755

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot (preC)
open Kepler.Text.TaylorCert.S1Trace (s1TagOK coversJet)

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- **The K2T terminal**: the branch-level facts plus the packed decision give
`checkNLI6 preC cert = true` (tag-10 leaves included, via the tight jet). -/
theorem checkNLI6_of_packedK2T (cert : NLICert 6)
    (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hpreAll : cert.nodes.all preC = true)
    (hbox : NLI6.dBoxOK cert = true)
    (hpacked : pCheckFuseSymK2T lit7P755 (wp755 cert) cert = true) :
    NLI6.checkNLI6 preC cert = true :=
  checkNLI_of_packedCheckK2T lit7P755 lit7E755 preC cert (wp755 cert)
    (fun i => Kepler.Text.TaylorCert.PackedT11.packQRup_le _) hw
    lit7E755_cov
    (fun nd _hm => lit7E755_wf nd)
    lit7E755_alt
    lit7P755_hLit lit7P755_hwf
    (fun nd hmem => preC_vocab2 (List.all_eq_true.mp hpreAll nd hmem))
    (fun nd hmem => preC_nodeOK (List.all_eq_true.mp hpreAll nd hmem))
    (fun nd hmem => List.all_eq_true.mp hpreAll nd hmem)
    hbox hpacked

#print axioms checkNLI6_of_packedK2T

end T755
end Packed
end Kepler.Text.TaylorCert
