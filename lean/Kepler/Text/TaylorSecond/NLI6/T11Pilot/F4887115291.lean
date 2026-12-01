/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.F4887115291 — lane `t11-fastwin-fleet-w1` (2026-12-01).

F-chain(s) and algebraic bridges for T11 B-farm entry `4887115291` (1 disjunct target(s)).
Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option` beyond `autoImplicit false`.
-/

import Kepler.Text.LocalAuto22
import Kepler.Text.SphereKit

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace F4887115291

open Kepler.Text

set_option autoImplicit false

/-- `dih_x` in x-space via `Real.arctan` (right-half-plane branch). -/
noncomputable def dihAtn1 (x : Fin 6 → ℝ) : ℝ :=
  Real.pi / 2 + Real.arctan ((-(deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))) /
    Real.sqrt (4 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))

noncomputable def dihAtn2 (x : Fin 6 → ℝ) : ℝ :=
  Real.pi / 2 + Real.arctan ((-(deltaX4 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3))) /
    Real.sqrt (4 * x 1 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))

noncomputable def dihAtn3 (x : Fin 6 → ℝ) : ℝ :=
  Real.pi / 2 + Real.arctan ((-(deltaX4 (x 2) (x 0) (x 1) (x 5) (x 3) (x 4))) /
    Real.sqrt (4 * x 2 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))

noncomputable def solAtn (x : Fin 6 → ℝ) : ℝ :=
  dihAtn1 x + dihAtn2 x + dihAtn3 x - Real.pi

noncomputable def lyAtn (t : ℝ) : ℝ :=
  ((63 : ℝ) / 25 - Real.sqrt t) * ((25 : ℝ) / 13)

/-- Target function for disjunct 0: `target - 1.75`. -/
noncomputable def targetFun0 (x : Fin 6 → ℝ) : ℝ :=
  dihAtn1 x - (1.75 : ℝ)

/-! ## Disjunct 0 f-chain (90 nodes; patterns ['10', '11'] share topology) -/

noncomputable def f0 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f1 : (Fin 6 → ℝ) → ℝ := fun _ => (((7 : ℚ) / 4 : ℚ) : ℝ)
noncomputable def f2 : (Fin 6 → ℝ) → ℝ := fun _ => Real.pi
noncomputable def f3 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f4 : (Fin 6 → ℝ) → ℝ := fun x => (f3 x)⁻¹
noncomputable def f5 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f4 x
noncomputable def f6 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f7 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f8 : (Fin 6 → ℝ) → ℝ := fun x => f6 x * f7 x
noncomputable def f9 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f8 x
noncomputable def f10 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f11 : (Fin 6 → ℝ) → ℝ := fun x => x 3
noncomputable def f12 : (Fin 6 → ℝ) → ℝ := fun x => f10 x * f11 x
noncomputable def f13 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f12 x
noncomputable def f14 : (Fin 6 → ℝ) → ℝ := fun x => f9 x + f13 x
noncomputable def f15 : (Fin 6 → ℝ) → ℝ := fun x => x 4
noncomputable def f16 : (Fin 6 → ℝ) → ℝ := fun x => f6 x * f15 x
noncomputable def f17 : (Fin 6 → ℝ) → ℝ := fun x => f14 x + f16 x
noncomputable def f18 : (Fin 6 → ℝ) → ℝ := fun x => x 5
noncomputable def f19 : (Fin 6 → ℝ) → ℝ := fun x => f7 x * f18 x
noncomputable def f20 : (Fin 6 → ℝ) → ℝ := fun x => f17 x + f19 x
noncomputable def f21 : (Fin 6 → ℝ) → ℝ := fun x => f15 x * f18 x
noncomputable def f22 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f21 x
noncomputable def f23 : (Fin 6 → ℝ) → ℝ := fun x => f20 x + f22 x
noncomputable def f24 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f10 x
noncomputable def f25 : (Fin 6 → ℝ) → ℝ := fun x => f24 x + f6 x
noncomputable def f26 : (Fin 6 → ℝ) → ℝ := fun x => f25 x + f7 x
noncomputable def f27 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f11 x
noncomputable def f28 : (Fin 6 → ℝ) → ℝ := fun x => f26 x + f27 x
noncomputable def f29 : (Fin 6 → ℝ) → ℝ := fun x => f28 x + f15 x
noncomputable def f30 : (Fin 6 → ℝ) → ℝ := fun x => f29 x + f18 x
noncomputable def f31 : (Fin 6 → ℝ) → ℝ := fun x => f10 x * f30 x
noncomputable def f32 : (Fin 6 → ℝ) → ℝ := fun x => f23 x + f31 x
noncomputable def f33 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f32 x
noncomputable def f34 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f35 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f36 : (Fin 6 → ℝ) → ℝ := fun x => f34 x * f35 x
noncomputable def f37 : (Fin 6 → ℝ) → ℝ := fun x => f10 x * f11 x
noncomputable def f38 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f10 x
noncomputable def f39 : (Fin 6 → ℝ) → ℝ := fun x => f38 x + f6 x
noncomputable def f40 : (Fin 6 → ℝ) → ℝ := fun x => f39 x + f7 x
noncomputable def f41 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f11 x
noncomputable def f42 : (Fin 6 → ℝ) → ℝ := fun x => f40 x + f41 x
noncomputable def f43 : (Fin 6 → ℝ) → ℝ := fun x => f42 x + f15 x
noncomputable def f44 : (Fin 6 → ℝ) → ℝ := fun x => f43 x + f18 x
noncomputable def f45 : (Fin 6 → ℝ) → ℝ := fun x => f37 x * f44 x
noncomputable def f46 : (Fin 6 → ℝ) → ℝ := fun x => f6 x * f15 x
noncomputable def f47 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f6 x
noncomputable def f48 : (Fin 6 → ℝ) → ℝ := fun x => f10 x + f47 x
noncomputable def f49 : (Fin 6 → ℝ) → ℝ := fun x => f48 x + f7 x
noncomputable def f50 : (Fin 6 → ℝ) → ℝ := fun x => f49 x + f11 x
noncomputable def f51 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f15 x
noncomputable def f52 : (Fin 6 → ℝ) → ℝ := fun x => f50 x + f51 x
noncomputable def f53 : (Fin 6 → ℝ) → ℝ := fun x => f52 x + f18 x
noncomputable def f54 : (Fin 6 → ℝ) → ℝ := fun x => f46 x * f53 x
noncomputable def f55 : (Fin 6 → ℝ) → ℝ := fun x => f45 x + f54 x
noncomputable def f56 : (Fin 6 → ℝ) → ℝ := fun x => f7 x * f18 x
noncomputable def f57 : (Fin 6 → ℝ) → ℝ := fun x => f10 x + f6 x
noncomputable def f58 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f7 x
noncomputable def f59 : (Fin 6 → ℝ) → ℝ := fun x => f57 x + f58 x
noncomputable def f60 : (Fin 6 → ℝ) → ℝ := fun x => f59 x + f11 x
noncomputable def f61 : (Fin 6 → ℝ) → ℝ := fun x => f60 x + f15 x
noncomputable def f62 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f18 x
noncomputable def f63 : (Fin 6 → ℝ) → ℝ := fun x => f61 x + f62 x
noncomputable def f64 : (Fin 6 → ℝ) → ℝ := fun x => f56 x * f63 x
noncomputable def f65 : (Fin 6 → ℝ) → ℝ := fun x => f55 x + f64 x
noncomputable def f66 : (Fin 6 → ℝ) → ℝ := fun x => f6 x * f7 x
noncomputable def f67 : (Fin 6 → ℝ) → ℝ := fun x => f66 x * f11 x
noncomputable def f68 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f67 x
noncomputable def f69 : (Fin 6 → ℝ) → ℝ := fun x => f65 x + f68 x
noncomputable def f70 : (Fin 6 → ℝ) → ℝ := fun x => f10 x * f7 x
noncomputable def f71 : (Fin 6 → ℝ) → ℝ := fun x => f70 x * f15 x
noncomputable def f72 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f71 x
noncomputable def f73 : (Fin 6 → ℝ) → ℝ := fun x => f69 x + f72 x
noncomputable def f74 : (Fin 6 → ℝ) → ℝ := fun x => f10 x * f6 x
noncomputable def f75 : (Fin 6 → ℝ) → ℝ := fun x => f74 x * f18 x
noncomputable def f76 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f75 x
noncomputable def f77 : (Fin 6 → ℝ) → ℝ := fun x => f73 x + f76 x
noncomputable def f78 : (Fin 6 → ℝ) → ℝ := fun x => f11 x * f15 x
noncomputable def f79 : (Fin 6 → ℝ) → ℝ := fun x => f78 x * f18 x
noncomputable def f80 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f79 x
noncomputable def f81 : (Fin 6 → ℝ) → ℝ := fun x => f77 x + f80 x
noncomputable def f82 : (Fin 6 → ℝ) → ℝ := fun x => f36 x * f81 x
noncomputable def f83 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f82 x)
noncomputable def f84 : (Fin 6 → ℝ) → ℝ := fun x => (f83 x)⁻¹
noncomputable def f85 : (Fin 6 → ℝ) → ℝ := fun x => f33 x * f84 x
noncomputable def f86 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (f85 x)
noncomputable def f87 : (Fin 6 → ℝ) → ℝ := fun x => f5 x + f86 x
noncomputable def f88 : (Fin 6 → ℝ) → ℝ := fun x => f1 x - f87 x
noncomputable def f89 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f88 x
noncomputable def Fcert0 : (Fin 6 → ℝ) → ℝ := f89

theorem Fcert_eq_target_0 : Fcert0 = targetFun0 := by
  funext x
  show f89 x = targetFun0 x
  have h0 : f0 x = (0 : ℝ) := by norm_num [f0]
  have h1 : f1 x = ((7 : ℝ) / 4) := by norm_num [f1]
  have h2 : f2 x = Real.pi := rfl
  have h3 : f3 x = (2 : ℝ) := by norm_num [f3]
  have h6 : f6 x = x 1 := rfl
  have h7 : f7 x = x 2 := rfl
  have h10 : f10 x = x 0 := rfl
  have h11 : f11 x = x 3 := rfl
  have h15 : f15 x = x 4 := rfl
  have h18 : f18 x = x 5 := rfl
  have h32 : f32 x = deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    simp only [f0, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, h0]
    unfold deltaX4
    ring
  have h34 : f34 x = (4 : ℝ) := by norm_num [f34]
  have h35 : f35 x = x 0 := rfl
  have h81 : f81 x = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    simp only [f0, f6, f7, f10, f11, f15, f18, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, f54, f55, f56, f57, f58, f59, f60, f61, f62, f63, f64, f65, f66, f67, f68, f69, f70, f71, f72, f73, f74, f75, f76, f77, f78, f79, f80, f81, h0]
    unfold deltaX
    ring
  have h87 : f87 x = dihAtn1 x := by
    rw [show f87 x = f5 x + f86 x from rfl,
      show f5 x = f2 x * f4 x from rfl,
      h2,
      show f4 x = (f3 x)⁻¹ from rfl,
      h3,
      show f86 x = Real.arctan (f85 x) from rfl,
      show f85 x = f33 x * f84 x from rfl,
      show f33 x = f0 x - f32 x from rfl,
      h0,
      h32,
      show f84 x = (f83 x)⁻¹ from rfl,
      show f83 x = Real.sqrt (f82 x) from rfl,
      show f82 x = f36 x * f81 x from rfl,
      show f36 x = f34 x * f35 x from rfl,
      h34,
      h35,
      h81]
    congr 2
    rw [div_eq_mul_inv]
    ring
  rw [show f89 x = f0 x - f88 x from rfl,
    h0,
    show f88 x = f1 x - f87 x from rfl,
    h1,
    h87]
  unfold targetFun0 dihAtn1 deltaX4 deltaX
  ring

#print axioms Fcert_eq_target_0

end F4887115291
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
