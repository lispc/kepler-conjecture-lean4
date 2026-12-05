/-
Negative control: turning ONE tag-11 node of leaf 1261 into a tag-10 (narrow
`atan`) node must make the packed checker reject the certificate.  This pins
that the pass of `L1261_pcheck` depends on the 13 tag-11 nodes being wide
`atan` (the S-1 object), not on the checker ignoring them.
-/
import Kepler.Text.OxN1I30X.Leaf1261

namespace Kepler.Text.OxN1I30X.NegControl1261

open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR.toQ)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.QitnpeaTerm (lit7P)
open Kepler.Text.OxN1I30X.Leaf1261

/-- Node `80` (the first of the 13 tag-`11` nodes) demoted to tag `10`. -/
def nodesBad : List (NNode 6) := L1261_nodes.set 80 (mk2 10 79 0)

def certBad : NLICert 6 := ⟨L1261_lo, L1261_hi, L1261_cq, L1261_wq, nodesBad⟩

/-- **The tampered certificate is rejected.** -/
theorem pcheck_bad : pCheckFuseTPS lit7P L1261_wp certBad = false := by
  decide +kernel

#print axioms pcheck_bad

end Kepler.Text.OxN1I30X.NegControl1261
