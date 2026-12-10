import Kepler.Text.TaylorSecond.NLI6.MeasureBase

/-! Literal control: the 229-node anchor with the six `matan` outputs as
tag-`7` literals (bit-identical root; no `dMatan` computation). -/

namespace Kepler.Text.TaylorSecond
namespace NLI6

theorem ctrlCheck : checkNLI6 pre7 ctrlCert = true := by decide +kernel

#print axioms ctrlCheck

end NLI6
end Kepler.Text.TaylorSecond
