/- NEGATIVE CONTROL (must FAIL to compile): full-box single C5 leaf; the phi(B)-98
  packed check is FALSE on the full box (mirror slack < 0), so `decide +kernel` must reject. -/
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Align989

namespace Kepler.Text.TaylorSecond.NLI6.LP829Res._neg.Neg989FullboxB

open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6.LP829Family
open Kepler.Text.TaylorSecond.NLI6.LP829Res

theorem neg : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] : BoxN 5).mem x → res989Pred x :=
  leaf989l5 ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Kepler.Text.TaylorSecond.NLI6.LP829Res._neg.Neg989FullboxB
