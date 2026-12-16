module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

namespace Kepler.Spec

theorem the_kepler_conjecture_e2e :
    ∀ V : Set (EuclideanSpace ℝ (Fin 3)),
      (∀ u ∈ V, ∀ v ∈ V, dist u v < 2 → u = v) →
      ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
        ((V ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r).ncard : ℝ) ≤
          Real.pi * r ^ 3 / Real.sqrt 18 + c * r ^ 2 := by
  sorry

end Kepler.Spec

end
