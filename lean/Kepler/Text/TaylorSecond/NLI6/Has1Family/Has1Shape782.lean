/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Shape782 — lane
`t11-has1-wave0-mono-and-111-w1` (2026-12-09).  782 DAG atom subtrees vs closed deltaX / eulerAX forms.
Generated whole-file by `emit_782.py`; every leaf re-verified through the
bit-exact packed K2 mirror (2^-96, allow_tag12=False) before emission.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

import Kepler.Text.TaylorSecond.NLI6.LP829Family.Align829

namespace Kepler.Text.TaylorSecond.NLI6.Has1Family

open Kepler.Text

set_option autoImplicit false
set_option maxRecDepth 20000

theorem shape782_D {y1 y2 y3 y4 y5 y6 : ℝ} :
    (((((((y1 * y1) * (y4 * y4)) * (((((y1 * y1) + (y2 * y2)) + (y3 * y3)) + (((y4 * y4) + (y5 * y5)) + (y6 * y6))) - (((2 : ℝ) / ((1 : ℕ))) * ((y1 * y1) + (y4 * y4))))) + (((y2 * y2) * (y5 * y5)) * (((((y1 * y1) + (y2 * y2)) + (y3 * y3)) + (((y4 * y4) + (y5 * y5)) + (y6 * y6))) - (((2 : ℝ) / ((1 : ℕ))) * ((y2 * y2) + (y5 * y5)))))) + (((y3 * y3) * (y6 * y6)) * (((((y1 * y1) + (y2 * y2)) + (y3 * y3)) + (((y4 * y4) + (y5 * y5)) + (y6 * y6))) - (((2 : ℝ) / ((1 : ℕ))) * ((y3 * y3) + (y6 * y6)))))) - (((((y2 * y2) * (y3 * y3)) * (y4 * y4)) + (((y1 * y1) * (y3 * y3)) * (y5 * y5))) + ((((y1 * y1) * (y2 * y2)) * (y6 * y6)) + (((y4 * y4) * (y5 * y5)) * (y6 * y6)))))) = deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
  unfold deltaX
  ring

theorem shape782_E {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 0 ≤ y1) (h2 : 0 ≤ y2) (h3 : 0 ≤ y3) (h4 : 0 ≤ y4) (h5 : 0 ≤ y5) (h6 : 0 ≤ y6) :
    ((((0 : ℝ) / ((1 : ℕ))) - ((((y1 * y2) * y3) + (((1 : ℝ) / ((2 : ℕ))) * (y1 * (((y2 * y2) + (y3 * y3)) - (y4 * y4))))) + ((((1 : ℝ) / ((2 : ℕ))) * (y2 * (((y1 * y1) + (y3 * y3)) - (y5 * y5)))) + (((1 : ℝ) / ((2 : ℕ))) * (y3 * (((y1 * y1) + (y2 * y2)) - (y6 * y6)))))))) = -eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
  unfold eulerAX_t11
  rw [Real.sqrt_mul_self h1, Real.sqrt_mul_self h2, Real.sqrt_mul_self h3]
  ring

end Kepler.Text.TaylorSecond.NLI6.Has1Family
