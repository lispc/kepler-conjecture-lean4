/-
Kepler.Text.TaylorCert.NliUnifiedRegress — lane `taylor-cert-nli-unified-w1` (2026-12-02).

**Regression for the unified checker on the two landed `NliKit` certificates.**

The old `nliCheck` / `nliCheckWith` behavior is unchanged by construction (this
lane only *adds* `NliUnifiedX`; `NliKit.lean`, `S1Ox.lean` and the C549/T11
leaves are untouched).  This module records the acceptance side of the
regression:

* `c549Old` / `t11Old` — the landed old-checker theorems, restated (`#check`
  and `#print axioms` below show the same standard-three trust base);
* `c549X` — `nliCheckWithX stdLit7` accepts the C549 leaf (tags `0`–`6`/`10`/`7`);
* `t11X` — `nliCheckWithX t11Lit7` accepts the T11 leaf (`149` nodes, tag `7`
  with `a = 0` = `π` and `a = 1` = `const1`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; `maxRecDepth` /
`maxHeartbeats` are elaboration-only.
-/
import Kepler.Text.TaylorCert.NliUnifiedX
import Kepler.Text.TaylorCert.NliC549
import Kepler.Text.TaylorCert.NliT11

namespace Kepler.Text.TaylorCert
namespace NliUnifiedRegress

open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorCert.NliKit

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 0

/-- C549 old checker (landed proof, restated). -/
theorem c549Old : nliCheck NliC549.cert = true := NliC549.nliCheckC549

/-- C549 through the unified checker with the default literal table. -/
theorem c549X : nliCheckWithX (stdLit7 (n := 6)) NliC549.cert = true := by
  decide +kernel

/-- T11 old checker (landed proof, restated; `t11Lit7` has `π` and `const1`). -/
theorem t11Old : nliCheckWith NliT11.t11Lit7 NliT11.nliCert = true := NliT11.t11Check

/-- T11 through the unified checker with its per-cert literal table. -/
theorem t11X : nliCheckWithX NliT11.t11Lit7 NliT11.nliCert = true := by
  decide +kernel

#check NliC549.nliCheckC549
#check NliT11.t11Check
#check c549Old
#check c549X
#check t11Old
#check t11X

#print axioms NliC549.nliCheckC549
#print axioms NliT11.t11Check
#print axioms c549Old
#print axioms c549X
#print axioms t11Old
#print axioms t11X

end NliUnifiedRegress
end Kepler.Text.TaylorCert
