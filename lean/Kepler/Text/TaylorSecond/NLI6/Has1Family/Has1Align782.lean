/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Align782 — lane
`t11-has1-wave0-mono-and-111-w1` (2026-12-09).

Alignment of the two generated 782 DAG targets with the closed forms:
`targetDX = deltaX (y^2)` and `targetEA = -eulerAX_t11 (y^2)`.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Dag782dx
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Dag782ea
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Shape782

namespace Kepler.Text.TaylorSecond.NLI6.Has1Family

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero QR.toQ)
open Kepler.Text.TaylorSecond.NLI6.LP829Family
open Kepler.Text.TaylorCert.Packed

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "fin6" : tactic =>
  `(tactic|
    (simp only [show (⟨0, by omega⟩ : Fin 6) = 0 from rfl,
      show (⟨1, by omega⟩ : Fin 6) = 1 from rfl,
      show (⟨2, by omega⟩ : Fin 6) = 2 from rfl,
      show (⟨3, by omega⟩ : Fin 6) = 3 from rfl,
      show (⟨4, by omega⟩ : Fin 6) = 4 from rfl,
      show (⟨5, by omega⟩ : Fin 6) = 5 from rfl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
      Matrix.cons_val_fin_one]))

theorem targetDX_eq {y1 y2 y3 y4 y5 y6 : ℝ} :
    targetDX ![y1, y2, y3, y4, y5, y6] =
      deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
  unfold targetDX
  fin6
  rw [shape782_D]

theorem targetEA_eq {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 0 ≤ y1) (h2 : 0 ≤ y2) (h3 : 0 ≤ y3) (h4 : 0 ≤ y4) (h5 : 0 ≤ y5) (h6 : 0 ≤ y6) :
    targetEA ![y1, y2, y3, y4, y5, y6] =
      -eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
  unfold targetEA
  fin6
  rw [shape782_E h1 h2 h3 h4 h5 h6]

#print axioms targetDX_eq
#print axioms targetEA_eq

end Kepler.Text.TaylorSecond.NLI6.Has1Family
