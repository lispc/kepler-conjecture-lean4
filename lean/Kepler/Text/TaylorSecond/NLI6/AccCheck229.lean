/-
Kepler.Text.TaylorSecond.NLI6.AccCheck229 — lane `nli6d-repr-w1` (2026-11-30).

**Step 6, Phase 3: the 229-node anchor through the accumulator-chain checker.**
The Step-4 anchor already decides in ONE `decide +kernel`
(`MeasureAnchor.anchorCheck`, 15.81 s / 134.0 G / 8.27 GB); this module gives
the same certificate the segmented route (17 -> 16 links here), so the two
costs are directly comparable on the same object.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
import Kepler.Text.TaylorSecond.NLI6.AccKit
import Kepler.Text.TaylorSecond.NLI6.AccData229

namespace Kepler.Text.TaylorSecond
namespace NLI6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI)

set_option autoImplicit false

/-- Link 0: nodes [0, 45). -/
theorem link229acc_0 :
    foldTopIsB (evalStep anchorCert) seg229_0 ([]) outs229_0 = true := by
  decide +kernel

/-- Link 1: nodes [45, 95). -/
theorem link229acc_1 :
    foldTopIsB (evalStep anchorCert) seg229_1 (outs229_0) outs229_1 = true := by
  decide +kernel

/-- Link 2: nodes [95, 100). -/
theorem link229acc_2 :
    foldTopIsB (evalStep anchorCert) seg229_2 (outs229_1 ++ outs229_0) outs229_2 = true := by
  decide +kernel

/-- Link 3: nodes [100, 106). -/
theorem link229acc_3 :
    foldTopIsB (evalStep anchorCert) seg229_3 (outs229_2 ++ outs229_1 ++ outs229_0) outs229_3 = true := by
  decide +kernel

/-- Link 4: nodes [106, 116). -/
theorem link229acc_4 :
    foldTopIsB (evalStep anchorCert) seg229_4 (outs229_3 ++ outs229_2 ++ outs229_1 ++ outs229_0) outs229_4 = true := by
  decide +kernel

/-- Link 5: nodes [116, 129). -/
theorem link229acc_5 :
    foldTopIsB (evalStep anchorCert) seg229_5 (outs229_4 ++ outs229_3 ++ outs229_2 ++ outs229_1 ++ outs229_0) outs229_5 = true := by
  decide +kernel

/-- Link 6: nodes [129, 139). -/
theorem link229acc_6 :
    foldTopIsB (evalStep anchorCert) seg229_6 (outs229_5 ++ outs229_4 ++ outs229_3 ++ outs229_2 ++ outs229_1 ++ outs229_0) outs229_6 = true := by
  decide +kernel

/-- Link 7: nodes [139, 149). -/
theorem link229acc_7 :
    foldTopIsB (evalStep anchorCert) seg229_7 (outs229_6 ++ outs229_5 ++ outs229_4 ++ outs229_3 ++ outs229_2 ++ outs229_1 ++ outs229_0) outs229_7 = true := by
  decide +kernel

/-- Link 8: nodes [149, 159). -/
theorem link229acc_8 :
    foldTopIsB (evalStep anchorCert) seg229_8 (outs229_7 ++ outs229_6 ++ outs229_5 ++ outs229_4 ++ outs229_3 ++ outs229_2 ++ outs229_1 ++ outs229_0) outs229_8 = true := by
  decide +kernel

/-- Link 9: nodes [159, 164). -/
theorem link229acc_9 :
    foldTopIsB (evalStep anchorCert) seg229_9 (outs229_8 ++ outs229_7 ++ outs229_6 ++ outs229_5 ++ outs229_4 ++ outs229_3 ++ outs229_2 ++ outs229_1 ++ outs229_0) outs229_9 = true := by
  decide +kernel

/-- Link 10: nodes [164, 175). -/
theorem link229acc_10 :
    foldTopIsB (evalStep anchorCert) seg229_10 (outs229_9 ++ outs229_8 ++ outs229_7 ++ outs229_6 ++ outs229_5 ++ outs229_4 ++ outs229_3 ++ outs229_2 ++ outs229_1 ++ outs229_0) outs229_10 = true := by
  decide +kernel

/-- Link 11: nodes [175, 186). -/
theorem link229acc_11 :
    foldTopIsB (evalStep anchorCert) seg229_11 (outs229_10 ++ outs229_9 ++ outs229_8 ++ outs229_7 ++ outs229_6 ++ outs229_5 ++ outs229_4 ++ outs229_3 ++ outs229_2 ++ outs229_1 ++ outs229_0) outs229_11 = true := by
  decide +kernel

/-- Link 12: nodes [186, 197). -/
theorem link229acc_12 :
    foldTopIsB (evalStep anchorCert) seg229_12 (outs229_11 ++ outs229_10 ++ outs229_9 ++ outs229_8 ++ outs229_7 ++ outs229_6 ++ outs229_5 ++ outs229_4 ++ outs229_3 ++ outs229_2 ++ outs229_1 ++ outs229_0) outs229_12 = true := by
  decide +kernel

/-- Link 13: nodes [197, 208). -/
theorem link229acc_13 :
    foldTopIsB (evalStep anchorCert) seg229_13 (outs229_12 ++ outs229_11 ++ outs229_10 ++ outs229_9 ++ outs229_8 ++ outs229_7 ++ outs229_6 ++ outs229_5 ++ outs229_4 ++ outs229_3 ++ outs229_2 ++ outs229_1 ++ outs229_0) outs229_13 = true := by
  decide +kernel

/-- Link 14: nodes [208, 219). -/
theorem link229acc_14 :
    foldTopIsB (evalStep anchorCert) seg229_14 (outs229_13 ++ outs229_12 ++ outs229_11 ++ outs229_10 ++ outs229_9 ++ outs229_8 ++ outs229_7 ++ outs229_6 ++ outs229_5 ++ outs229_4 ++ outs229_3 ++ outs229_2 ++ outs229_1 ++ outs229_0) outs229_14 = true := by
  decide +kernel

/-- Link 15: nodes [219, 229). -/
theorem link229acc_15 :
    foldTopIsB (evalStep anchorCert) seg229_15 (outs229_14 ++ outs229_13 ++ outs229_12 ++ outs229_11 ++ outs229_10 ++ outs229_9 ++ outs229_8 ++ outs229_7 ++ outs229_6 ++ outs229_5 ++ outs229_4 ++ outs229_3 ++ outs229_2 ++ outs229_1 ++ outs229_0) outs229_15 = true := by
  decide +kernel

/-- **The composed accumulator-chain check of `anchorCert`** — one decide. -/
theorem check229Acc :
    checkNLI6Acc pre6 anchorCert segs229 outs229 = true := by
  decide +kernel

/-- **The root-anchored check** (head = `root229`). -/
theorem check229AccRoot :
    checkNLI6AccRoot pre6 anchorCert segs229 outs229 root229 = true := by
  decide +kernel

#print axioms check229Acc
#print axioms check229AccRoot
#print axioms link229acc_0
#print axioms link229acc_1
#print axioms link229acc_2
#print axioms link229acc_3
#print axioms link229acc_4
#print axioms link229acc_5
#print axioms link229acc_6
#print axioms link229acc_7
#print axioms link229acc_8
#print axioms link229acc_9
#print axioms link229acc_10
#print axioms link229acc_11
#print axioms link229acc_12
#print axioms link229acc_13
#print axioms link229acc_14
#print axioms link229acc_15

end NLI6
end Kepler.Text.TaylorSecond
