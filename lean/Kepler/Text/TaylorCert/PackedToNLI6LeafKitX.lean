/-
Kepler.Text.TaylorCert.PackedToNLI6LeafKitX — lane `t11-222-perfopt-w1` (2026-12-07).

**Per-leaf terminal for the `mulS`-everywhere checker.**  `PackedToNLI6LeafKit`
with `pCheckFuseSym` replaced by `PackedFuseSymX.pCheckFuseSymX` (tags `4`/`5`/
`6`/`11` all on sign-dispatched `mulS` jets).  The branch-level facts, the
guarded literal tables and the vacabulary lemmas are the landed ones.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.PackedToNLI6LeafKit
import Kepler.Text.TaylorCert.PackedToNLI6TermX

namespace Kepler.Text.TaylorCert
namespace Packed
namespace T755

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot (preC)
open Kepler.Text.TaylorCert.S1Trace (s1TagOK coversJet)

set_option autoImplicit false

/-- **The 755 terminal, `mulS`-everywhere checker**: the branch-level facts
plus the packed decision give `checkNLI6 preC cert = true`. -/
theorem checkNLI6_of_packed755S (cert : NLICert 6)
    (hw : ∀ i, 0 ≤ (cert.wq i).toQ)
    (hpreAll : cert.nodes.all preC = true)
    (hno10 : cert.nodes.all (fun nd => nd.op != 10) = true)
    (hbox : NLI6.dBoxOK cert = true)
    (hpacked : pCheckFuseSymX lit7P755 (wp755 cert) cert = true) :
    NLI6.checkNLI6 preC cert = true :=
  checkNLI_of_packedCheckX lit7P755 lit7E755 preC cert (wp755 cert)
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

#print axioms checkNLI6_of_packed755S

end T755
end Packed
end Kepler.Text.TaylorCert
