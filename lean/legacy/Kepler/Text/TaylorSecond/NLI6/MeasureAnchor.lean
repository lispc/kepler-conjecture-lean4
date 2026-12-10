import Kepler.Text.TaylorSecond.NLI6.MeasureBase

/-! **The measured 6D anchor**: 229 nodes, fully forced, six `dMatan`
computations, ten `dSqrt`, thirteen `dInv`, seventy `dMul` — the largest 6D
certificate that decides in one `decide +kernel` under default limits. -/

namespace Kepler.Text.TaylorSecond
namespace NLI6

theorem anchorCheck : checkNLI6 pre6 anchorCert = true := by decide +kernel

#print axioms anchorCheck

end NLI6
end Kepler.Text.TaylorSecond
