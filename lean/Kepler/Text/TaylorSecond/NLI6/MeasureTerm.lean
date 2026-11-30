import Kepler.Text.TaylorSecond.NLI6.MeasureBase

/-! Terminal-only: two nodes (`cst 10`, tag-`7` root literal). -/

namespace Kepler.Text.TaylorSecond
namespace NLI6

theorem termCheck : checkNLI6 pre7 termCert = true := by decide +kernel

#print axioms termCheck

end NLI6
end Kepler.Text.TaylorSecond
