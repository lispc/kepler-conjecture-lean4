/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.F4821120729 — lane `t11-fastwin-fleet-w1` (2026-12-01).

F-chain(s) and algebraic bridges for T11 B-farm entry `4821120729` (1 disjunct target(s)).
Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option` beyond `autoImplicit false`.
-/

import Kepler.Text.LocalAuto22
import Kepler.Text.SphereKit

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace F4821120729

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

/-- Target function for disjunct 0: `target - 0.0`. -/
noncomputable def targetFun0 (x : Fin 6 → ℝ) : ℝ :=
  eulerAX_t11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) - (0 : ℝ)

/-! ## Disjunct 0 f-chain (pattern , 45 nodes) -/

noncomputable def f0 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f1 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f2 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f3 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f2 x)
noncomputable def f4 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f5 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f4 x)
noncomputable def f6 : (Fin 6 → ℝ) → ℝ := fun x => f3 x * f5 x
noncomputable def f7 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f8 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f7 x)
noncomputable def f9 : (Fin 6 → ℝ) → ℝ := fun x => f6 x * f8 x
noncomputable def f10 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f11 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f12 : (Fin 6 → ℝ) → ℝ := fun x => f10 x + f11 x
noncomputable def f13 : (Fin 6 → ℝ) → ℝ := fun x => x 3
noncomputable def f14 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f13 x
noncomputable def f15 : (Fin 6 → ℝ) → ℝ := fun x => f12 x + f14 x
noncomputable def f16 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f17 : (Fin 6 → ℝ) → ℝ := fun x => (f16 x)⁻¹
noncomputable def f18 : (Fin 6 → ℝ) → ℝ := fun x => f15 x * f17 x
noncomputable def f19 : (Fin 6 → ℝ) → ℝ := fun x => f3 x * f18 x
noncomputable def f20 : (Fin 6 → ℝ) → ℝ := fun x => f9 x + f19 x
noncomputable def f21 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f22 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f23 : (Fin 6 → ℝ) → ℝ := fun x => f21 x + f22 x
noncomputable def f24 : (Fin 6 → ℝ) → ℝ := fun x => x 4
noncomputable def f25 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f24 x
noncomputable def f26 : (Fin 6 → ℝ) → ℝ := fun x => f23 x + f25 x
noncomputable def f27 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f28 : (Fin 6 → ℝ) → ℝ := fun x => (f27 x)⁻¹
noncomputable def f29 : (Fin 6 → ℝ) → ℝ := fun x => f26 x * f28 x
noncomputable def f30 : (Fin 6 → ℝ) → ℝ := fun x => f5 x * f29 x
noncomputable def f31 : (Fin 6 → ℝ) → ℝ := fun x => f20 x + f30 x
noncomputable def f32 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f33 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f34 : (Fin 6 → ℝ) → ℝ := fun x => f32 x + f33 x
noncomputable def f35 : (Fin 6 → ℝ) → ℝ := fun x => x 5
noncomputable def f36 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f35 x
noncomputable def f37 : (Fin 6 → ℝ) → ℝ := fun x => f34 x + f36 x
noncomputable def f38 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f39 : (Fin 6 → ℝ) → ℝ := fun x => (f38 x)⁻¹
noncomputable def f40 : (Fin 6 → ℝ) → ℝ := fun x => f37 x * f39 x
noncomputable def f41 : (Fin 6 → ℝ) → ℝ := fun x => f8 x * f40 x
noncomputable def f42 : (Fin 6 → ℝ) → ℝ := fun x => f31 x + f41 x
noncomputable def f43 : (Fin 6 → ℝ) → ℝ := fun x => f1 x - f42 x
noncomputable def f44 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f43 x
noncomputable def Fcert0_ : (Fin 6 → ℝ) → ℝ := f44

theorem Fcert_eq_target_0 : Fcert0_ = targetFun0 := by
  funext x
  show f44 x = targetFun0 x
  have h0 : f0 x = (0 : ℝ) := by norm_num [f0]
  have h1 : f1 x = (0 : ℝ) := by norm_num [f1]
  have h2 : f2 x = x 0 := rfl
  have h4 : f4 x = x 1 := rfl
  have h7 : f7 x = x 2 := rfl
  have h10 : f10 x = x 1 := rfl
  have h11 : f11 x = x 2 := rfl
  have h13 : f13 x = x 3 := rfl
  have h16 : f16 x = (2 : ℝ) := by norm_num [f16]
  have h21 : f21 x = x 0 := rfl
  have h22 : f22 x = x 2 := rfl
  have h24 : f24 x = x 4 := rfl
  have h27 : f27 x = (2 : ℝ) := by norm_num [f27]
  have h32 : f32 x = x 0 := rfl
  have h33 : f33 x = x 1 := rfl
  have h35 : f35 x = x 5 := rfl
  have h38 : f38 x = (2 : ℝ) := by norm_num [f38]
  rw [show f44 x = f0 x - f43 x from rfl,
    h0,
    show f43 x = f1 x - f42 x from rfl,
    h1,
    show f42 x = f31 x + f41 x from rfl,
    show f31 x = f20 x + f30 x from rfl,
    show f20 x = f9 x + f19 x from rfl,
    show f9 x = f6 x * f8 x from rfl,
    show f6 x = f3 x * f5 x from rfl,
    show f3 x = Real.sqrt (f2 x) from rfl,
    h2,
    show f5 x = Real.sqrt (f4 x) from rfl,
    h4,
    show f8 x = Real.sqrt (f7 x) from rfl,
    h7,
    show f19 x = f3 x * f18 x from rfl,
    show f3 x = Real.sqrt (f2 x) from rfl,
    h2,
    show f18 x = f15 x * f17 x from rfl,
    show f15 x = f12 x + f14 x from rfl,
    show f12 x = f10 x + f11 x from rfl,
    h10,
    h11,
    show f14 x = f0 x - f13 x from rfl,
    h0,
    h13,
    show f17 x = (f16 x)⁻¹ from rfl,
    h16,
    show f30 x = f5 x * f29 x from rfl,
    show f5 x = Real.sqrt (f4 x) from rfl,
    h4,
    show f29 x = f26 x * f28 x from rfl,
    show f26 x = f23 x + f25 x from rfl,
    show f23 x = f21 x + f22 x from rfl,
    h21,
    h22,
    show f25 x = f0 x - f24 x from rfl,
    h0,
    h24,
    show f28 x = (f27 x)⁻¹ from rfl,
    h27,
    show f41 x = f8 x * f40 x from rfl,
    show f8 x = Real.sqrt (f7 x) from rfl,
    h7,
    show f40 x = f37 x * f39 x from rfl,
    show f37 x = f34 x + f36 x from rfl,
    show f34 x = f32 x + f33 x from rfl,
    h32,
    h33,
    show f36 x = f0 x - f35 x from rfl,
    h0,
    h35,
    show f39 x = (f38 x)⁻¹ from rfl,
    h38]
  unfold targetFun0 eulerAX_t11
  ring

#print axioms Fcert_eq_target_0

end F4821120729
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
