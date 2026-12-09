/- NEGATIVE CONTROL (must FAIL to compile): full-box single leaf; the packed check
  is FALSE on the full box (mirror slack<=0), so `decide +kernel` must reject. -/
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Align325

namespace Kepler.Text.TaylorSecond.NLI6.LP829Res._neg.Neg325FullboxS

open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.Text.TaylorSecond.NLI6.LP829Family
open Kepler.Text.TaylorSecond.NLI6.LP829Res

theorem neg : ∀ x, (BoxN.mk ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] : BoxN 5).mem x → 0 < res325TargetS x :=
  leaf325S ![⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(301 : Int), 99⟩, ⟨(2 : Int), 0⟩] ![⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(63 : Int), 24⟩, ⟨(39 : Int), 9⟩, ⟨(63 : Int), 24⟩] ![⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(113 : Int), 49⟩, ⟨(691 : Int), 199⟩, ⟨(113 : Int), 49⟩] ![⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(13 : Int), 49⟩, ⟨(89 : Int), 199⟩, ⟨(13 : Int), 49⟩] (by decide +kernel) (by decide +kernel)

end Kepler.Text.TaylorSecond.NLI6.LP829Res._neg.Neg325FullboxS
