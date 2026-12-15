/-
Kepler.Nli.Core.Sqrt2 — canonical copies of the A4/A5 duplicate clusters
(NLI reorg P1, lane `nli-p1-core-w1`; scout inventory `NLI-DUP.md` §1).

Each declaration below is a verbatim copy of one source-module copy (signature
and proof body unchanged, whitespace-normalised identical to all copies of the
cluster).  The full names are kept in the original namespaces, so every
existing reference — inside the source module and in downstream consumers —
resolves unchanged:

* `Kepler.NliBanks22.wt2a_sqrt2`  (A4, from `Kepler/NliBanks22.lean`)
* `Kepler.NliBanks19.nb19_dlt_eq` (A5, from `Kepler/NliBanks19.lean`)

The source modules keep a plain `import Kepler.Nli.Core.Sqrt2` and drop the
copy; the other copies of each cluster (`nb18_sqrt2`, `nb20_sqrt2`,
`nb18_s8_dlt_eq`, `s8_dlt_ups_eq`) stay untouched because their own proof
bodies reference them locally (P1 forbids proof-body edits).

`deltaX`/`upsX` are the `Kepler.Text` definitions from `Kepler.Text.SphereKit`
(A5's statement unfolds exactly those two).

No `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.Trig.SphereKit
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Kepler.NliBanks22

theorem wt2a_sqrt2 : (1.41421356 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 1.4142136 := by
  refine ⟨Real.le_sqrt_of_sq_le ?_, ?_⟩
  · norm_num
  · rw [Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 1.4142136)]
    norm_num

end Kepler.NliBanks22

namespace Kepler.NliBanks19

open Kepler.Text

/-- The three-coordinate Delta of the wt2A family at three squares. -/
theorem nb19_dlt_eq (a b c : ℝ) :
    deltaX (a * a) 2 (b * b) 2 (c * c) 2
      = 2 * upsX (a * a) (b * b) (c * c) - a * a * (b * b) * (c * c) := by
  rw [deltaX, upsX]
  ring

end Kepler.NliBanks19

/-! ## Audit -/

#print axioms Kepler.NliBanks22.wt2a_sqrt2
#print axioms Kepler.NliBanks19.nb19_dlt_eq
