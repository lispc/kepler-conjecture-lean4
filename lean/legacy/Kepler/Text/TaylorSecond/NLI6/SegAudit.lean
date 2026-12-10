/-
Axiom audit for the segmented-fold kit (lane `6d-segmented-fold-w1`).
Orchestrator re-run: `lean Nli6d/SegAudit.lean`.
-/
import Kepler.Text.TaylorSecond.NLI6.SegKit

namespace Kepler.Text.TaylorSecond
namespace NLI6

#print axioms Fold_append
#print axioms qrEqB_eq
#print axioms qiEqB_eq
#print axioms jetEqB_eq
#print axioms jetListEqB_eq
#print axioms nodeEqB_eq
#print axioms nodesEqB_eq
#print axioms foldIsB_sound
#print axioms foldHeadIsB_sound
#print axioms foldSegsB_sound
#print axioms all_all_flatten
#print axioms checkNLI6Seg_sound

end NLI6
end Kepler.Text.TaylorSecond
