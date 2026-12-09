/-
Kepler.Text.TaylorSecond.NLI6.Taum260.Base — lane `taum-kit-b-goref-w1` (2026-12-09).

The reorganized taum combo target (halfatn DAG root bridge target).
Trust: standard three only; zero new axioms.
-/
import Kepler.Text.SphereKit
import Kepler.Nli.Kc.TaumMonoBridge
import Kepler.Text.TaylorSecond.NLI6.AtanHalf

namespace Kepler.Text.TaylorSecond.NLI6.Taum260

open Kepler.Text
set_option autoImplicit false

/-- The certificate target (halfatn DAG root semantics). -/
noncomputable def targetFun (x : Fin 6 → ℝ) : ℝ :=
  Kepler.Nli.Kc.taumComboTarget (7573 / 10000 : ℝ) (-13341 / 10000 : ℝ) (0 / 1 : ℝ) x + (23 / 200 : ℝ) * (Real.sqrt (x 2) - 2) + (27 / 200 : ℝ) * (Real.sqrt (x 1) - 2)

end Kepler.Text.TaylorSecond.NLI6.Taum260
