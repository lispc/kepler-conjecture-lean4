/-
Kepler.Text.TaylorSecond.NLI6.Taum350B.Py — lane `lp350-routeB-w1` (2026-12-10).
Pure-polynomial 59-node y-space DAG for `98 - deltaPinY y`.
Trust: standard three only; zero new axioms.
-/
import Kepler.Text.SphereKit
import Kepler.Text.TaylorSecond.NLI6.Taum350B.Base

namespace Kepler.Text.TaylorSecond.NLI6.Taum350B.Py

open Kepler.Text
open Kepler.Text.TaylorSecond.NLI6.Taum350B (deltaPinY)
set_option autoImplicit false

noncomputable def f0 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f1 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f2 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f3 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f4 : (Fin 6 → ℝ) → ℝ := fun x => x 3
noncomputable def f5 : (Fin 6 → ℝ) → ℝ := fun x => x 4
noncomputable def f6 : (Fin 6 → ℝ) → ℝ := fun x => x 5
noncomputable def f7 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f2 x
noncomputable def f8 : (Fin 6 → ℝ) → ℝ := fun x => f3 x * f3 x
noncomputable def f9 : (Fin 6 → ℝ) → ℝ := fun x => f4 x * f4 x
noncomputable def f10 : (Fin 6 → ℝ) → ℝ := fun _ => (((3969 : ℚ) / 625 : ℚ) : ℝ)
noncomputable def f11 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f12 : (Fin 6 → ℝ) → ℝ := fun x => f10 x * f9 x
noncomputable def f13 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f10 x
noncomputable def f14 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f9 x
noncomputable def f15 : (Fin 6 → ℝ) → ℝ := fun x => f13 x + f7 x
noncomputable def f16 : (Fin 6 → ℝ) → ℝ := fun x => f15 x + f8 x
noncomputable def f17 : (Fin 6 → ℝ) → ℝ := fun x => f16 x + f14 x
noncomputable def f18 : (Fin 6 → ℝ) → ℝ := fun x => f17 x + f11 x
noncomputable def f19 : (Fin 6 → ℝ) → ℝ := fun x => f18 x + f11 x
noncomputable def f20 : (Fin 6 → ℝ) → ℝ := fun x => f12 x * f19 x
noncomputable def f21 : (Fin 6 → ℝ) → ℝ := fun x => f7 x * f11 x
noncomputable def f22 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f7 x
noncomputable def f23 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f11 x
noncomputable def f24 : (Fin 6 → ℝ) → ℝ := fun x => f10 x + f22 x
noncomputable def f25 : (Fin 6 → ℝ) → ℝ := fun x => f24 x + f8 x
noncomputable def f26 : (Fin 6 → ℝ) → ℝ := fun x => f25 x + f9 x
noncomputable def f27 : (Fin 6 → ℝ) → ℝ := fun x => f26 x + f23 x
noncomputable def f28 : (Fin 6 → ℝ) → ℝ := fun x => f27 x + f11 x
noncomputable def f29 : (Fin 6 → ℝ) → ℝ := fun x => f21 x * f28 x
noncomputable def f30 : (Fin 6 → ℝ) → ℝ := fun x => f8 x * f11 x
noncomputable def f31 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f8 x
noncomputable def f32 : (Fin 6 → ℝ) → ℝ := fun x => f10 x + f7 x
noncomputable def f33 : (Fin 6 → ℝ) → ℝ := fun x => f32 x + f31 x
noncomputable def f34 : (Fin 6 → ℝ) → ℝ := fun x => f33 x + f9 x
noncomputable def f35 : (Fin 6 → ℝ) → ℝ := fun x => f34 x + f11 x
noncomputable def f36 : (Fin 6 → ℝ) → ℝ := fun x => f35 x + f23 x
noncomputable def f37 : (Fin 6 → ℝ) → ℝ := fun x => f30 x * f36 x
noncomputable def f38 : (Fin 6 → ℝ) → ℝ := fun x => f7 x * f8 x
noncomputable def f39 : (Fin 6 → ℝ) → ℝ := fun x => f38 x * f9 x
noncomputable def f40 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f39 x
noncomputable def f41 : (Fin 6 → ℝ) → ℝ := fun x => f10 x * f8 x
noncomputable def f42 : (Fin 6 → ℝ) → ℝ := fun x => f41 x * f11 x
noncomputable def f43 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f42 x
noncomputable def f44 : (Fin 6 → ℝ) → ℝ := fun x => f10 x * f7 x
noncomputable def f45 : (Fin 6 → ℝ) → ℝ := fun x => f44 x * f11 x
noncomputable def f46 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f45 x
noncomputable def f47 : (Fin 6 → ℝ) → ℝ := fun x => f9 x * f11 x
noncomputable def f48 : (Fin 6 → ℝ) → ℝ := fun x => f47 x * f11 x
noncomputable def f49 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f48 x
noncomputable def f50 : (Fin 6 → ℝ) → ℝ := fun x => f40 x + f43 x
noncomputable def f51 : (Fin 6 → ℝ) → ℝ := fun x => f50 x + f46 x
noncomputable def f52 : (Fin 6 → ℝ) → ℝ := fun x => f51 x + f49 x
noncomputable def f53 : (Fin 6 → ℝ) → ℝ := fun x => f20 x + f29 x
noncomputable def f54 : (Fin 6 → ℝ) → ℝ := fun x => f53 x + f37 x
noncomputable def f55 : (Fin 6 → ℝ) → ℝ := fun x => f54 x + f52 x
noncomputable def f56 : (Fin 6 → ℝ) → ℝ := fun _ => (((98 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f57 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f55 x
noncomputable def f58 : (Fin 6 → ℝ) → ℝ := fun x => f56 x + f57 x

noncomputable def PyTarget (y : Fin 6 → ℝ) : ℝ := 98 - deltaPinY y
noncomputable def PyCert : (Fin 6 → ℝ) → ℝ := f58

set_option maxHeartbeats 2400000 in
theorem PyCert_eq_target : PyCert = PyTarget := by
  funext y
  unfold PyCert PyTarget deltaPinY
  simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, f54, f55, f56, f57, f58]
  unfold deltaX
  ring

#print axioms PyCert_eq_target
end Kepler.Text.TaylorSecond.NLI6.Taum350B.Py
