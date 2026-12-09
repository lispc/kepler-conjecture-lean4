/- NEGATIVE CONTROL (must FAIL to compile): leaf with WIDENED wq (+1) on the box;
  the packed K2 check must reject the widened guard. -/
import Kepler.Text.TaylorSecond.NLI6.LP829Res.AlignGate

namespace Kepler.Text.TaylorSecond.NLI6.LP829Res._neg.NegGateFullboxM

open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6.LP829Family
open Kepler.Text.TaylorSecond.NLI6.LP829Res

theorem neg : ∀ x, (BoxN.mk ![⟨(437 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(126 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5).mem x → 0 < resGateTargetM x :=
  leafGateM ![⟨(437 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(126 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(941 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(267 : Int), 199⟩, ⟨(63 : Int), 49⟩, ⟨(63 : Int), 49⟩, ⟨(63 : Int), 49⟩, ⟨(63 : Int), 49⟩] (by decide +kernel) (by decide +kernel)

end Kepler.Text.TaylorSecond.NLI6.LP829Res._neg.NegGateFullboxM
