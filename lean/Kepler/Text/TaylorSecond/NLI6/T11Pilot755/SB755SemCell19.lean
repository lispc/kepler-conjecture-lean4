/-
SB755SemCell19 — lane `t11-222-land-w1` (2026-12-06).

P1 evidence: the cell-19 semantic statement (combines the semantic bridge
`SB755Sem.disj_ok_main` with the P1 cell cover `RT755Cell19.cell19_cover`).
Kept separate from `SB755Sem` so that the P2 chain (`P2Disj`) does not pull
the P1 `CT755Cell19` namespace (clash with `P2CT19`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.SB755Sem
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.RT755Cell19

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755

open Kepler.Text

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

/-- **Cell 19 in the frozen statement's notation.** -/
theorem cell19_P (x : Fin 6 → ℝ) (hx : (SB755.cellBox 19).mem x)
    (hpos : ∀ i : Fin 6, 0 < x i)
    (hd : 0 < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    r755Body_t11 2 2 2 (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2))
      (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) :=
  disj_ok_main hpos hd (cell19_cover x hx)

end

#print axioms cell19_P

end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
