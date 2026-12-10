-- Marginal: prefix segment 1 (nodes [0,77), full compare).
import Kepler.Text.TaylorSecond.NLI6.ChainData264

namespace Kepler.Text.TaylorSecond
namespace NLI6

theorem mChainPre1 :
    foldIsB (evalStep big264Cert) preSeg264_1 [] pre1 = true := by
  decide +kernel

#print axioms mChainPre1

end NLI6
end Kepler.Text.TaylorSecond
