/-
  TSKAJXY-XLLIPLS: closes `bank_TSKAJXYXLLIPLS` via `SlimXLL` (52 K2T leaves:
  0-leaf pure-algebraic deltaY/deltaX4_2 + V4 symmetry + 7-leaf atan-free
  6D derivative + 45-leaf rationalized halfatn 2D slice; replaced legacy
  6,512-leaf `Kepler.Interval.Cases.TskXLLIPLS` tree).

  `tsk_atan1_eval` is re-exported via `PackIneqTskXLLIPLSAtan1Eval`.
-/
import Kepler.Nli.Banks.Tsk.PackIneqTskXLLIPLSAtan1Eval
import Kepler.Nli.Banks.Tsk.SlimXLL.Bridge

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Kepler.Text

/-- **TSKAJXY-XLLIPLS closed** (HOL ineq entry `TSKAJXY-XLLIPLS`, ineq.hl:304). -/
theorem packIneqTskXLLIPLS : bank_TSKAJXYXLLIPLS :=
  packIneqTskXLLIPLS_slim

#print axioms packIneqTskXLLIPLS

end Kepler.Text
