import Kepler.Text.TaylorSecond.NLI6.MeasureBase

/-! Floor: one `cst 10` node (import + box check + zero terminal). -/

namespace Kepler.Text.TaylorSecond
namespace NLI6

theorem trivCheck : checkNLI6 pre6 trivCert = true := by decide +kernel

#print axioms trivCheck

end NLI6
end Kepler.Text.TaylorSecond
