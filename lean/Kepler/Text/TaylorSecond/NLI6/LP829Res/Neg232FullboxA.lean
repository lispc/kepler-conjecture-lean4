/- NEGATIVE CONTROL (must FAIL to compile): full-box single leaf; the packed check
  is FALSE on the full box (mirror slack<=0), so `decide +kernel` must reject. -/
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Align232

namespace Kepler.Text.TaylorSecond.NLI6.LP829Res._neg.Neg232FullboxA

open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6.LP829Family
open Kepler.Text.TaylorSecond.NLI6.LP829Res

theorem neg : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 6).mem x → res232Pred x :=
  leaf232lA ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(84 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(637 : Int), 199⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(7 : Int), 39⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)

end Kepler.Text.TaylorSecond.NLI6.LP829Res._neg.Neg232FullboxA
