/-
  Kepler.Text.LP.M25.PinNegCtl — negative control for the reduced-pin kernel
  check (lane `hlp-m25-faceonly-w1`, 2026-12-10).

  The positive probe is `P229367313231.dual_check` (13 pins, kernel `decide`).
  This module proves the check is *live*: shaving one unit off the bound
  numerator `G` (i.e. claiming a strictly smaller bound than the certificate
  actually yields) makes `checkDualCMTF` reject the same data.

  No axiom / sorry / admit / native_decide.
-/
import Kepler.Text.LP.M25.Pins.P229367313231

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Kepler.Text.LP.M25.NegCtl

open Kepler.Text.LP.M25.Pins.P229367313231

open Kepler.LP

/-- Wrong certificate (G-1) is rejected: the base conjunct `bᵀY ≤ G-1` is
false because the emitted `G` equals `bᵀY` exactly. -/
theorem negctl_G_sub_one :
    checkDualCMTF T0000.lp T0000.depth
      (ITree.ofList T0000.Y T0000.depth)
      T0000.Y T0000.D
      (T0000.G - 1) = false := by
  decide

/-- The zero multiplier vector is rejected too (bound numerator becomes -1). -/
theorem negctl_zero_Y :
    checkDualCMTF T0000.lp T0000.depth
      (ITree.ofList (List.replicate (List.length T0000.Y) 0) T0000.depth)
      (List.replicate (List.length T0000.Y) 0) T0000.D (-1) = false := by
  decide

#print axioms negctl_G_sub_one
#print axioms negctl_zero_Y

end Kepler.Text.LP.M25.NegCtl
