/-
Kepler.Text.TaylorSecond.NLI6.AccCheck264 — lane `nli6d-repr-w1` (2026-11-30).

**Step 6, Phase 2: `big264Cert` fully decided at the DEFAULT limits** (no
`set_option` anywhere; no `maxRecDepth`/`maxHeartbeats` raising).

The Step-5 record ("per-op wall: dSqrt/dInv/linear-sum dAdd each hang") was
re-examined in Phase 0 of this lane: the compressed `h :: base` chain of
`SegChain` cannot serve the tail (cell reads >= base.length + 1 are
`Nat.sub`-truncated to the head, so those links folded over the wrong
operands), and the Step-4 simulator's `invFirst`/`invSecond` emitted wrong
inverse-derivative channels (probe D6, ERRATA in `gen/cert6.py`).  With the
accumulator-chain layout (`AccKit`: every cell compared exactly once, full
literal accumulators) every link decides standalone and the composed checker
decides in one go:

* `link264acc_i` — the 17 top-cell links (Phase-0 probe-proven sizes);
* `check264Acc` — the composed `checkNLI6Acc` Bool (one decide, 17 links);
* `check264AccRoot` — the root-anchored variant (one decide).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.AccKit
import Kepler.Text.TaylorSecond.NLI6.AccData264

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI)

set_option autoImplicit false

/-- Link 0: nodes [0, 45) fold from []. -/
theorem link264acc_0 :
    foldTopIsB (evalStep big264Cert) seg264_0 ([]) outs264_0 = true := by
  decide +kernel

/-- Link 1: nodes [45, 90) fold from outs264_0. -/
theorem link264acc_1 :
    foldTopIsB (evalStep big264Cert) seg264_1 (outs264_0) outs264_1 = true := by
  decide +kernel

/-- Link 2: nodes [90, 130) fold from outs264_1. -/
theorem link264acc_2 :
    foldTopIsB (evalStep big264Cert) seg264_2 (outs264_1 ++ outs264_0) outs264_2 = true := by
  decide +kernel

/-- Link 3: nodes [130, 135) fold from outs264_2. -/
theorem link264acc_3 :
    foldTopIsB (evalStep big264Cert) seg264_3 (outs264_2 ++ outs264_1 ++ outs264_0) outs264_3 = true := by
  decide +kernel

/-- Link 4: nodes [135, 141) fold from outs264_3. -/
theorem link264acc_4 :
    foldTopIsB (evalStep big264Cert) seg264_4 (outs264_3 ++ outs264_2 ++ outs264_1 ++ outs264_0) outs264_4 = true := by
  decide +kernel

/-- Link 5: nodes [141, 151) fold from outs264_4. -/
theorem link264acc_5 :
    foldTopIsB (evalStep big264Cert) seg264_5 (outs264_4 ++ outs264_3 ++ outs264_2 ++ outs264_1 ++ outs264_0) outs264_5 = true := by
  decide +kernel

/-- Link 6: nodes [151, 164) fold from outs264_5. -/
theorem link264acc_6 :
    foldTopIsB (evalStep big264Cert) seg264_6 (outs264_5 ++ outs264_4 ++ outs264_3 ++ outs264_2 ++ outs264_1 ++ outs264_0) outs264_6 = true := by
  decide +kernel

/-- Link 7: nodes [164, 174) fold from outs264_6. -/
theorem link264acc_7 :
    foldTopIsB (evalStep big264Cert) seg264_7 (outs264_6 ++ outs264_5 ++ outs264_4 ++ outs264_3 ++ outs264_2 ++ outs264_1 ++ outs264_0) outs264_7 = true := by
  decide +kernel

/-- Link 8: nodes [174, 184) fold from outs264_7. -/
theorem link264acc_8 :
    foldTopIsB (evalStep big264Cert) seg264_8 (outs264_7 ++ outs264_6 ++ outs264_5 ++ outs264_4 ++ outs264_3 ++ outs264_2 ++ outs264_1 ++ outs264_0) outs264_8 = true := by
  decide +kernel

/-- Link 9: nodes [184, 194) fold from outs264_8. -/
theorem link264acc_9 :
    foldTopIsB (evalStep big264Cert) seg264_9 (outs264_8 ++ outs264_7 ++ outs264_6 ++ outs264_5 ++ outs264_4 ++ outs264_3 ++ outs264_2 ++ outs264_1 ++ outs264_0) outs264_9 = true := by
  decide +kernel

/-- Link 10: nodes [194, 199) fold from outs264_9. -/
theorem link264acc_10 :
    foldTopIsB (evalStep big264Cert) seg264_10 (outs264_9 ++ outs264_8 ++ outs264_7 ++ outs264_6 ++ outs264_5 ++ outs264_4 ++ outs264_3 ++ outs264_2 ++ outs264_1 ++ outs264_0) outs264_10 = true := by
  decide +kernel

/-- Link 11: nodes [199, 210) fold from outs264_10. -/
theorem link264acc_11 :
    foldTopIsB (evalStep big264Cert) seg264_11 (outs264_10 ++ outs264_9 ++ outs264_8 ++ outs264_7 ++ outs264_6 ++ outs264_5 ++ outs264_4 ++ outs264_3 ++ outs264_2 ++ outs264_1 ++ outs264_0) outs264_11 = true := by
  decide +kernel

/-- Link 12: nodes [210, 221) fold from outs264_11. -/
theorem link264acc_12 :
    foldTopIsB (evalStep big264Cert) seg264_12 (outs264_11 ++ outs264_10 ++ outs264_9 ++ outs264_8 ++ outs264_7 ++ outs264_6 ++ outs264_5 ++ outs264_4 ++ outs264_3 ++ outs264_2 ++ outs264_1 ++ outs264_0) outs264_12 = true := by
  decide +kernel

/-- Link 13: nodes [221, 232) fold from outs264_12. -/
theorem link264acc_13 :
    foldTopIsB (evalStep big264Cert) seg264_13 (outs264_12 ++ outs264_11 ++ outs264_10 ++ outs264_9 ++ outs264_8 ++ outs264_7 ++ outs264_6 ++ outs264_5 ++ outs264_4 ++ outs264_3 ++ outs264_2 ++ outs264_1 ++ outs264_0) outs264_13 = true := by
  decide +kernel

/-- Link 14: nodes [232, 243) fold from outs264_13. -/
theorem link264acc_14 :
    foldTopIsB (evalStep big264Cert) seg264_14 (outs264_13 ++ outs264_12 ++ outs264_11 ++ outs264_10 ++ outs264_9 ++ outs264_8 ++ outs264_7 ++ outs264_6 ++ outs264_5 ++ outs264_4 ++ outs264_3 ++ outs264_2 ++ outs264_1 ++ outs264_0) outs264_14 = true := by
  decide +kernel

/-- Link 15: nodes [243, 254) fold from outs264_14. -/
theorem link264acc_15 :
    foldTopIsB (evalStep big264Cert) seg264_15 (outs264_14 ++ outs264_13 ++ outs264_12 ++ outs264_11 ++ outs264_10 ++ outs264_9 ++ outs264_8 ++ outs264_7 ++ outs264_6 ++ outs264_5 ++ outs264_4 ++ outs264_3 ++ outs264_2 ++ outs264_1 ++ outs264_0) outs264_15 = true := by
  decide +kernel

/-- Link 16: nodes [254, 264) fold from outs264_15. -/
theorem link264acc_16 :
    foldTopIsB (evalStep big264Cert) seg264_16 (outs264_15 ++ outs264_14 ++ outs264_13 ++ outs264_12 ++ outs264_11 ++ outs264_10 ++ outs264_9 ++ outs264_8 ++ outs264_7 ++ outs264_6 ++ outs264_5 ++ outs264_4 ++ outs264_3 ++ outs264_2 ++ outs264_1 ++ outs264_0) outs264_16 = true := by
  decide +kernel

/-- **The composed accumulator-chain check of `big264Cert`** — one decide over
all 17 links plus shape/box/slack. -/
theorem check264Acc :
    checkNLI6Acc pre6 big264Cert segs264 outs264 = true := by
  decide +kernel

/-- **The root-anchored check**: the chain's head is exactly the emitted
root literal. -/
theorem check264AccRoot :
    checkNLI6AccRoot pre6 big264Cert segs264 outs264 root264 = true := by
  decide +kernel

#print axioms check264Acc
#print axioms check264AccRoot
#print axioms link264acc_0
#print axioms link264acc_1
#print axioms link264acc_2
#print axioms link264acc_3
#print axioms link264acc_4
#print axioms link264acc_5
#print axioms link264acc_6
#print axioms link264acc_7
#print axioms link264acc_8
#print axioms link264acc_9
#print axioms link264acc_10
#print axioms link264acc_11
#print axioms link264acc_12
#print axioms link264acc_13
#print axioms link264acc_14
#print axioms link264acc_15
#print axioms link264acc_16

end NLI6
end Kepler.Text.TaylorSecond
