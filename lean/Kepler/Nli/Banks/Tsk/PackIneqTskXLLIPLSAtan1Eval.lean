/-
  `tsk_atan1_eval`: standalone definitional equality showing that the `atan1_box`
  variant of the legacy `TskXLLIPLS` expression denotes the exact same real
  function as `TskXLLIPLSExpr`.

  Split out from `PackIneqTskXLLIPLSClose` so `IysSlotsCond` / `Hl23Root` /
  `RcysFaceSlot` do not transitively import `SlimXLL` (`T11Pilot`).
-/
import Kepler.Nli.Banks.Tsk.PackIneqTskXLLIPLS
import Kepler.Interval.Cases.TskXLLIPLSAtan1Base

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Kepler.Text

open Kepler.Interval

/-- The `atan1_box` variant of the certificate expression denotes the same real function. -/
theorem tsk_atan1_eval (ρ : Fin 6 → ℝ) :
    Kepler.Interval.Cases.TskXLLIPLSAtan1Expr.evalReal ρ =
      Kepler.Interval.Cases.TskXLLIPLSExpr.evalReal ρ := by
  exact rfl

end Kepler.Text
