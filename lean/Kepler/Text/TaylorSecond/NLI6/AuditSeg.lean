/-
Single-entry axiom audit for the segmented-fold lane (`6d-segmented-fold-w1`).
Orchestrator re-run: `lean Nli6d/Audit.lean`.
-/
import Kepler.Text.TaylorSecond.NLI6.SegKit
import Kepler.Text.TaylorSecond.NLI6.SegChain
import Kepler.Text.TaylorSecond.NLI6.ChainLeaf264

namespace Kepler.Text.TaylorSecond
namespace NLI6

#print axioms Fold_append
#print axioms jetEqB_eq
#print axioms jetListEqB_eq
#print axioms nodesEqB_eq
#print axioms foldIsB_sound
#print axioms foldHeadIsB_sound
#print axioms foldSegsB_sound
#print axioms checkNLI6Seg_sound
#print axioms foldFullB_sound
#print axioms foldFullIsB_sound
#print axioms foldLinksB_sound
#print axioms checkNLI6Chain_sound
#print axioms hstep264c
#print axioms chainRootEq264
#print axioms leaf264ChainAux
#print axioms preCheck264_1
#print axioms preCheck264_2
#print axioms firstLink264
#print axioms link264_3
#print axioms link264_4
#print axioms link264_5

end NLI6
end Kepler.Text.TaylorSecond
