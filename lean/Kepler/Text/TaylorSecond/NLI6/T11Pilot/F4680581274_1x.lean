/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.F4680581274_1x — lane `t11-cayley-geom-land-w1` (2026-12-01).

F-chain(s) and algebraic bridges for T11 B-farm entry `4680581274_1x` (2 disjunct target(s)).
Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option` beyond `autoImplicit false`.
-/

import Kepler.Text.LocalAuto1
import Kepler.Text.SphereKit

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace F4680581274_1x

open Kepler.Text

set_option autoImplicit false

/-- Target function for disjunct 0: `target - -0.028`. -/
noncomputable def targetFun0 (x : Fin 6 → ℝ) : ℝ :=
  taudX_t11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) - ((-7 : ℝ) / 250)

/-- Target function for disjunct 1: `10.0 - target`. -/
noncomputable def targetFun1 (x : Fin 6 → ℝ) : ℝ :=
  (10 : ℝ) - deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

/-! ## Disjunct 0 f-chain (84 nodes; patterns [''] share topology) -/

namespace D0

noncomputable def f0 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f1 : (Fin 6 → ℝ) → ℝ := fun _ => (((-7 : ℚ) / 250 : ℚ) : ℝ)
noncomputable def f2 : (Fin 6 → ℝ) → ℝ := fun _ => sol0
noncomputable def f3 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f4 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f3 x)
noncomputable def f5 : (Fin 6 → ℝ) → ℝ := fun _ => (((63 : ℚ) / 25 : ℚ) : ℝ)
noncomputable def f6 : (Fin 6 → ℝ) → ℝ := fun x => f4 x - f5 x
noncomputable def f7 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f6 x
noncomputable def f8 : (Fin 6 → ℝ) → ℝ := fun _ => (((25 : ℚ) / 13 : ℚ) : ℝ)
noncomputable def f9 : (Fin 6 → ℝ) → ℝ := fun x => f7 x * f8 x
noncomputable def f10 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f11 : (Fin 6 → ℝ) → ℝ := fun x => x 3
noncomputable def f12 : (Fin 6 → ℝ) → ℝ := fun x => f10 x * f11 x
noncomputable def f13 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f10 x
noncomputable def f14 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f15 : (Fin 6 → ℝ) → ℝ := fun x => f13 x + f14 x
noncomputable def f16 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f17 : (Fin 6 → ℝ) → ℝ := fun x => f15 x + f16 x
noncomputable def f18 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f11 x
noncomputable def f19 : (Fin 6 → ℝ) → ℝ := fun x => f17 x + f18 x
noncomputable def f20 : (Fin 6 → ℝ) → ℝ := fun x => x 4
noncomputable def f21 : (Fin 6 → ℝ) → ℝ := fun x => f19 x + f20 x
noncomputable def f22 : (Fin 6 → ℝ) → ℝ := fun x => x 5
noncomputable def f23 : (Fin 6 → ℝ) → ℝ := fun x => f21 x + f22 x
noncomputable def f24 : (Fin 6 → ℝ) → ℝ := fun x => f12 x * f23 x
noncomputable def f25 : (Fin 6 → ℝ) → ℝ := fun x => f14 x * f20 x
noncomputable def f26 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f14 x
noncomputable def f27 : (Fin 6 → ℝ) → ℝ := fun x => f10 x + f26 x
noncomputable def f28 : (Fin 6 → ℝ) → ℝ := fun x => f27 x + f16 x
noncomputable def f29 : (Fin 6 → ℝ) → ℝ := fun x => f28 x + f11 x
noncomputable def f30 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f20 x
noncomputable def f31 : (Fin 6 → ℝ) → ℝ := fun x => f29 x + f30 x
noncomputable def f32 : (Fin 6 → ℝ) → ℝ := fun x => f31 x + f22 x
noncomputable def f33 : (Fin 6 → ℝ) → ℝ := fun x => f25 x * f32 x
noncomputable def f34 : (Fin 6 → ℝ) → ℝ := fun x => f24 x + f33 x
noncomputable def f35 : (Fin 6 → ℝ) → ℝ := fun x => f16 x * f22 x
noncomputable def f36 : (Fin 6 → ℝ) → ℝ := fun x => f10 x + f14 x
noncomputable def f37 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f16 x
noncomputable def f38 : (Fin 6 → ℝ) → ℝ := fun x => f36 x + f37 x
noncomputable def f39 : (Fin 6 → ℝ) → ℝ := fun x => f38 x + f11 x
noncomputable def f40 : (Fin 6 → ℝ) → ℝ := fun x => f39 x + f20 x
noncomputable def f41 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f22 x
noncomputable def f42 : (Fin 6 → ℝ) → ℝ := fun x => f40 x + f41 x
noncomputable def f43 : (Fin 6 → ℝ) → ℝ := fun x => f35 x * f42 x
noncomputable def f44 : (Fin 6 → ℝ) → ℝ := fun x => f34 x + f43 x
noncomputable def f45 : (Fin 6 → ℝ) → ℝ := fun x => f14 x * f16 x
noncomputable def f46 : (Fin 6 → ℝ) → ℝ := fun x => f45 x * f11 x
noncomputable def f47 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f46 x
noncomputable def f48 : (Fin 6 → ℝ) → ℝ := fun x => f44 x + f47 x
noncomputable def f49 : (Fin 6 → ℝ) → ℝ := fun x => f10 x * f16 x
noncomputable def f50 : (Fin 6 → ℝ) → ℝ := fun x => f49 x * f20 x
noncomputable def f51 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f50 x
noncomputable def f52 : (Fin 6 → ℝ) → ℝ := fun x => f48 x + f51 x
noncomputable def f53 : (Fin 6 → ℝ) → ℝ := fun x => f10 x * f14 x
noncomputable def f54 : (Fin 6 → ℝ) → ℝ := fun x => f53 x * f22 x
noncomputable def f55 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f54 x
noncomputable def f56 : (Fin 6 → ℝ) → ℝ := fun x => f52 x + f55 x
noncomputable def f57 : (Fin 6 → ℝ) → ℝ := fun x => f11 x * f20 x
noncomputable def f58 : (Fin 6 → ℝ) → ℝ := fun x => f57 x * f22 x
noncomputable def f59 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f58 x
noncomputable def f60 : (Fin 6 → ℝ) → ℝ := fun x => f56 x + f59 x
noncomputable def f61 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f60 x)
noncomputable def f62 : (Fin 6 → ℝ) → ℝ := fun _ => (((3 : ℚ) / 250 : ℚ) : ℝ)
noncomputable def f63 : (Fin 6 → ℝ) → ℝ := fun _ => (((7 : ℚ) / 100 : ℚ) : ℝ)
noncomputable def f64 : (Fin 6 → ℝ) → ℝ := fun _ => (((63 : ℚ) / 25 : ℚ) : ℝ)
noncomputable def f65 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f66 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f65 x)
noncomputable def f67 : (Fin 6 → ℝ) → ℝ := fun x => f64 x - f66 x
noncomputable def f68 : (Fin 6 → ℝ) → ℝ := fun x => f63 x * f67 x
noncomputable def f69 : (Fin 6 → ℝ) → ℝ := fun x => f62 x + f68 x
noncomputable def f70 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / 100 : ℚ) : ℝ)
noncomputable def f71 : (Fin 6 → ℝ) → ℝ := fun _ => (((126 : ℚ) / 25 : ℚ) : ℝ)
noncomputable def f72 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f73 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f72 x)
noncomputable def f74 : (Fin 6 → ℝ) → ℝ := fun x => f71 x - f73 x
noncomputable def f75 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f76 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f75 x)
noncomputable def f77 : (Fin 6 → ℝ) → ℝ := fun x => f74 x - f76 x
noncomputable def f78 : (Fin 6 → ℝ) → ℝ := fun x => f70 x * f77 x
noncomputable def f79 : (Fin 6 → ℝ) → ℝ := fun x => f69 x + f78 x
noncomputable def f80 : (Fin 6 → ℝ) → ℝ := fun x => f61 x * f79 x
noncomputable def f81 : (Fin 6 → ℝ) → ℝ := fun x => f9 x + f80 x
noncomputable def f82 : (Fin 6 → ℝ) → ℝ := fun x => f1 x - f81 x
noncomputable def f83 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f82 x
noncomputable def Fcert0 : (Fin 6 → ℝ) → ℝ := f83

set_option maxHeartbeats 8000000 in
theorem Fcert_eq_target_0 : Fcert0 = targetFun0 := by
  funext x
  show f83 x = targetFun0 x
  have h0 : f0 x = (0 : ℝ) := by norm_num [f0]
  have h1 : f1 x = ((-7 : ℝ) / 250) := by norm_num [f1]
  have h2 : f2 x = sol0 := rfl
  have h3 : f3 x = x 0 := rfl
  have h4 : f4 x = Real.sqrt (x 0) := by
    rw [show f4 x = Real.sqrt (f3 x) from rfl, h3]
  have h5 : f5 x = ((63 : ℝ) / 25) := by norm_num [f5]
  have h8 : f8 x = ((25 : ℝ) / 13) := by norm_num [f8]
  have h60 : f60 x = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    simp only [f0, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, f54, f55, f56, f57, f58, f59, f60, h0]
    unfold deltaX
    ring
  have h62 : f62 x = ((3 : ℝ) / 250) := by norm_num [f62]
  have h63 : f63 x = ((7 : ℝ) / 100) := by norm_num [f63]
  have h64 : f64 x = ((63 : ℝ) / 25) := by norm_num [f64]
  have h65 : f65 x = x 0 := rfl
  have h66 : f66 x = Real.sqrt (x 0) := by
    rw [show f66 x = Real.sqrt (f65 x) from rfl, h65]
  have h70 : f70 x = ((1 : ℝ) / 100) := by norm_num [f70]
  have h71 : f71 x = ((126 : ℝ) / 25) := by norm_num [f71]
  have h72 : f72 x = x 1 := rfl
  have h73 : f73 x = Real.sqrt (x 1) := by
    rw [show f73 x = Real.sqrt (f72 x) from rfl, h72]
  have h75 : f75 x = x 2 := rfl
  have h76 : f76 x = Real.sqrt (x 2) := by
    rw [show f76 x = Real.sqrt (f75 x) from rfl, h75]
  rw [show f83 x = f0 x - f82 x from rfl,
    show f82 x = f1 x - f81 x from rfl,
    show f81 x = f9 x + f80 x from rfl,
    show f9 x = f7 x * f8 x from rfl,
    show f80 x = f61 x * f79 x from rfl,
    show f61 x = Real.sqrt (f60 x) from rfl,
    show f79 x = f69 x + f78 x from rfl,
    show f7 x = f2 x * f6 x from rfl,
    show f69 x = f62 x + f68 x from rfl,
    show f78 x = f70 x * f77 x from rfl,
    show f6 x = f4 x - f5 x from rfl,
    show f77 x = f74 x - f76 x from rfl,
    show f68 x = f63 x * f67 x from rfl,
    show f74 x = f71 x - f73 x from rfl,
    show f67 x = f64 x - f66 x from rfl,
    h0,
    h1,
    h2,
    h4,
    h5,
    h8,
    h60,
    h62,
    h63,
    h64,
    h66,
    h70,
    h71,
    h73,
    h76]
  have h2h0 : (2 : ℝ) * Kepler.Text.h0 = ((63 : ℝ) / 25) := by norm_num [Kepler.Text.h0]
  have h2h0m2 : (2 : ℝ) * Kepler.Text.h0 - 2 = ((13 : ℝ) / 25) := by norm_num [Kepler.Text.h0]
  simp only [targetFun0, taudX_t11, muY_t11, flatTermX_t11, flatTerm_t11, deltaX, h2h0m2, h2h0]
  ring

#print axioms Fcert_eq_target_0

end D0

/-! ## Disjunct 1 f-chain (55 nodes; patterns [''] share topology) -/

namespace D1

noncomputable def f0 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f1 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f2 : (Fin 6 → ℝ) → ℝ := fun x => x 3
noncomputable def f3 : (Fin 6 → ℝ) → ℝ := fun x => f1 x * f2 x
noncomputable def f4 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f1 x
noncomputable def f5 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f6 : (Fin 6 → ℝ) → ℝ := fun x => f4 x + f5 x
noncomputable def f7 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f8 : (Fin 6 → ℝ) → ℝ := fun x => f6 x + f7 x
noncomputable def f9 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f2 x
noncomputable def f10 : (Fin 6 → ℝ) → ℝ := fun x => f8 x + f9 x
noncomputable def f11 : (Fin 6 → ℝ) → ℝ := fun x => x 4
noncomputable def f12 : (Fin 6 → ℝ) → ℝ := fun x => f10 x + f11 x
noncomputable def f13 : (Fin 6 → ℝ) → ℝ := fun x => x 5
noncomputable def f14 : (Fin 6 → ℝ) → ℝ := fun x => f12 x + f13 x
noncomputable def f15 : (Fin 6 → ℝ) → ℝ := fun x => f3 x * f14 x
noncomputable def f16 : (Fin 6 → ℝ) → ℝ := fun x => f5 x * f11 x
noncomputable def f17 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f5 x
noncomputable def f18 : (Fin 6 → ℝ) → ℝ := fun x => f1 x + f17 x
noncomputable def f19 : (Fin 6 → ℝ) → ℝ := fun x => f18 x + f7 x
noncomputable def f20 : (Fin 6 → ℝ) → ℝ := fun x => f19 x + f2 x
noncomputable def f21 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f11 x
noncomputable def f22 : (Fin 6 → ℝ) → ℝ := fun x => f20 x + f21 x
noncomputable def f23 : (Fin 6 → ℝ) → ℝ := fun x => f22 x + f13 x
noncomputable def f24 : (Fin 6 → ℝ) → ℝ := fun x => f16 x * f23 x
noncomputable def f25 : (Fin 6 → ℝ) → ℝ := fun x => f15 x + f24 x
noncomputable def f26 : (Fin 6 → ℝ) → ℝ := fun x => f7 x * f13 x
noncomputable def f27 : (Fin 6 → ℝ) → ℝ := fun x => f1 x + f5 x
noncomputable def f28 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f7 x
noncomputable def f29 : (Fin 6 → ℝ) → ℝ := fun x => f27 x + f28 x
noncomputable def f30 : (Fin 6 → ℝ) → ℝ := fun x => f29 x + f2 x
noncomputable def f31 : (Fin 6 → ℝ) → ℝ := fun x => f30 x + f11 x
noncomputable def f32 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f13 x
noncomputable def f33 : (Fin 6 → ℝ) → ℝ := fun x => f31 x + f32 x
noncomputable def f34 : (Fin 6 → ℝ) → ℝ := fun x => f26 x * f33 x
noncomputable def f35 : (Fin 6 → ℝ) → ℝ := fun x => f25 x + f34 x
noncomputable def f36 : (Fin 6 → ℝ) → ℝ := fun x => f5 x * f7 x
noncomputable def f37 : (Fin 6 → ℝ) → ℝ := fun x => f36 x * f2 x
noncomputable def f38 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f37 x
noncomputable def f39 : (Fin 6 → ℝ) → ℝ := fun x => f35 x + f38 x
noncomputable def f40 : (Fin 6 → ℝ) → ℝ := fun x => f1 x * f7 x
noncomputable def f41 : (Fin 6 → ℝ) → ℝ := fun x => f40 x * f11 x
noncomputable def f42 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f41 x
noncomputable def f43 : (Fin 6 → ℝ) → ℝ := fun x => f39 x + f42 x
noncomputable def f44 : (Fin 6 → ℝ) → ℝ := fun x => f1 x * f5 x
noncomputable def f45 : (Fin 6 → ℝ) → ℝ := fun x => f44 x * f13 x
noncomputable def f46 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f45 x
noncomputable def f47 : (Fin 6 → ℝ) → ℝ := fun x => f43 x + f46 x
noncomputable def f48 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f11 x
noncomputable def f49 : (Fin 6 → ℝ) → ℝ := fun x => f48 x * f13 x
noncomputable def f50 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f49 x
noncomputable def f51 : (Fin 6 → ℝ) → ℝ := fun x => f47 x + f50 x
noncomputable def f52 : (Fin 6 → ℝ) → ℝ := fun _ => (((10 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f53 : (Fin 6 → ℝ) → ℝ := fun x => f51 x - f52 x
noncomputable def f54 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f53 x
noncomputable def Fcert1 : (Fin 6 → ℝ) → ℝ := f54

set_option maxHeartbeats 8000000 in
theorem Fcert_eq_target_1 : Fcert1 = targetFun1 := by
  funext x
  show f54 x = targetFun1 x
  have h0 : f0 x = (0 : ℝ) := by norm_num [f0]
  have h51 : f51 x = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, h0]
    unfold deltaX
    ring
  have h52 : f52 x = (10 : ℝ) := by norm_num [f52]
  rw [show f54 x = f0 x - f53 x from rfl,
    show f53 x = f51 x - f52 x from rfl,
    h0,
    h51,
    h52]
  simp only [targetFun1, deltaX]
  ring

#print axioms Fcert_eq_target_1

end D1

end F4680581274_1x
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
