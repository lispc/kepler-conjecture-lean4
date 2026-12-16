module

public import Kepler.Statement
public import Kepler.DensityBridge

@[expose] public section

namespace Kepler.Spec

open MeasureTheory Metric Set Filter

theorem the_kepler_conjecture_e2e :
    ∀ V : Set (EuclideanSpace ℝ (Fin 3)),
      (∀ u ∈ V, ∀ v ∈ V, dist u v < 2 → u = v) →
      ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
        ((V ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r).ncard : ℝ) ≤
          Real.pi * r ^ 3 / Real.sqrt 18 + c * r ^ 2 := by
  sorry

theorem the_kepler_conjecture : Kepler.TheKeplerConjectureStmt := by
  sorry

theorem spherePackingConstant_three_eq :
    SpherePackingBridge.SpherePackingConstant 3 =
      ENNReal.ofReal (Real.pi / Real.sqrt 18) := by
  sorry

theorem leanEval_delta_three_eq :
    LeanEvalBridge.Δ 3 = Real.pi / Real.sqrt 18 := by
  sorry

end Kepler.Spec

end
