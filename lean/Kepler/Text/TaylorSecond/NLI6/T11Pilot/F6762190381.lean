/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.F6762190381 — lane `t11-cayley-geom-land-w1` (2026-12-01).

F-chain(s) and algebraic bridges for T11 B-farm entry `6762190381` (2 disjunct target(s)).
Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option` beyond `autoImplicit false`.
-/

import Kepler.Text.LocalAuto1
import Kepler.Text.SphereKit

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace F6762190381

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

noncomputable def taumAtn (x : Fin 6 → ℝ) : ℝ :=
  solAtn x * (1 + const1) -
    const1 * (lyAtn (x 0) * dihAtn1 x + lyAtn (x 1) * dihAtn2 x + lyAtn (x 2) * dihAtn3 x)

/-- Target function for disjunct 0: `200.0 - target`. -/
noncomputable def targetFun0 (x : Fin 6 → ℝ) : ℝ :=
  (200 : ℝ) - deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

/-- Target function for disjunct 1: `target - 0.0`. -/
noncomputable def targetFun1 (x : Fin 6 → ℝ) : ℝ :=
  taumAtn x

/-- Guard certificate target: `deltaX (x 0) … (x 5)`; its positivity supplies the `taumAtn_sq_eq_sqrt` side condition. -/
noncomputable def targetFunG (x : Fin 6 → ℝ) : ℝ :=
  deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

/-! ## Disjunct 0 f-chain (55 nodes; patterns [''] share topology) -/

namespace D0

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
noncomputable def f52 : (Fin 6 → ℝ) → ℝ := fun _ => (((200 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f53 : (Fin 6 → ℝ) → ℝ := fun x => f51 x - f52 x
noncomputable def f54 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f53 x
noncomputable def Fcert0 : (Fin 6 → ℝ) → ℝ := f54

set_option maxHeartbeats 8000000 in
theorem Fcert_eq_target_0 : Fcert0 = targetFun0 := by
  funext x
  show f54 x = targetFun0 x
  have h0 : f0 x = (0 : ℝ) := by norm_num [f0]
  have h51 : f51 x = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, h0]
    unfold deltaX
    ring
  have h52 : f52 x = (200 : ℝ) := by norm_num [f52]
  rw [show f54 x = f0 x - f53 x from rfl,
    show f53 x = f51 x - f52 x from rfl,
    h0,
    h51,
    h52]
  simp only [targetFun0, deltaX]
  ring

#print axioms Fcert_eq_target_0

end D0

/-! ## Disjunct 1 f-chain (190 nodes; patterns ['10_10_10', '10_10_11', '10_11_10', '10_11_11', '11_11_11'] share topology) -/

namespace D1

noncomputable def f0 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f1 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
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
noncomputable def f88 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f89 : (Fin 6 → ℝ) → ℝ := fun x => (f88 x)⁻¹
noncomputable def f90 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f89 x
noncomputable def f91 : (Fin 6 → ℝ) → ℝ := fun x => f7 x * f10 x
noncomputable def f92 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f91 x
noncomputable def f93 : (Fin 6 → ℝ) → ℝ := fun x => f6 x * f15 x
noncomputable def f94 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f93 x
noncomputable def f95 : (Fin 6 → ℝ) → ℝ := fun x => f92 x + f94 x
noncomputable def f96 : (Fin 6 → ℝ) → ℝ := fun x => f7 x * f18 x
noncomputable def f97 : (Fin 6 → ℝ) → ℝ := fun x => f95 x + f96 x
noncomputable def f98 : (Fin 6 → ℝ) → ℝ := fun x => f10 x * f11 x
noncomputable def f99 : (Fin 6 → ℝ) → ℝ := fun x => f97 x + f98 x
noncomputable def f100 : (Fin 6 → ℝ) → ℝ := fun x => f18 x * f11 x
noncomputable def f101 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f100 x
noncomputable def f102 : (Fin 6 → ℝ) → ℝ := fun x => f99 x + f101 x
noncomputable def f103 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f6 x
noncomputable def f104 : (Fin 6 → ℝ) → ℝ := fun x => f103 x + f7 x
noncomputable def f105 : (Fin 6 → ℝ) → ℝ := fun x => f104 x + f10 x
noncomputable def f106 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f15 x
noncomputable def f107 : (Fin 6 → ℝ) → ℝ := fun x => f105 x + f106 x
noncomputable def f108 : (Fin 6 → ℝ) → ℝ := fun x => f107 x + f18 x
noncomputable def f109 : (Fin 6 → ℝ) → ℝ := fun x => f108 x + f11 x
noncomputable def f110 : (Fin 6 → ℝ) → ℝ := fun x => f6 x * f109 x
noncomputable def f111 : (Fin 6 → ℝ) → ℝ := fun x => f102 x + f110 x
noncomputable def f112 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f111 x
noncomputable def f113 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f114 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f115 : (Fin 6 → ℝ) → ℝ := fun x => f113 x * f114 x
noncomputable def f116 : (Fin 6 → ℝ) → ℝ := fun x => f115 x * f81 x
noncomputable def f117 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f116 x)
noncomputable def f118 : (Fin 6 → ℝ) → ℝ := fun x => (f117 x)⁻¹
noncomputable def f119 : (Fin 6 → ℝ) → ℝ := fun x => f112 x * f118 x
noncomputable def f120 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (f119 x)
noncomputable def f121 : (Fin 6 → ℝ) → ℝ := fun x => f90 x + f120 x
noncomputable def f122 : (Fin 6 → ℝ) → ℝ := fun x => f87 x + f121 x
noncomputable def f123 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f124 : (Fin 6 → ℝ) → ℝ := fun x => (f123 x)⁻¹
noncomputable def f125 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f124 x
noncomputable def f126 : (Fin 6 → ℝ) → ℝ := fun x => f10 x * f6 x
noncomputable def f127 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f126 x
noncomputable def f128 : (Fin 6 → ℝ) → ℝ := fun x => f7 x * f18 x
noncomputable def f129 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f128 x
noncomputable def f130 : (Fin 6 → ℝ) → ℝ := fun x => f127 x + f129 x
noncomputable def f131 : (Fin 6 → ℝ) → ℝ := fun x => f10 x * f11 x
noncomputable def f132 : (Fin 6 → ℝ) → ℝ := fun x => f130 x + f131 x
noncomputable def f133 : (Fin 6 → ℝ) → ℝ := fun x => f6 x * f15 x
noncomputable def f134 : (Fin 6 → ℝ) → ℝ := fun x => f132 x + f133 x
noncomputable def f135 : (Fin 6 → ℝ) → ℝ := fun x => f11 x * f15 x
noncomputable def f136 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f135 x
noncomputable def f137 : (Fin 6 → ℝ) → ℝ := fun x => f134 x + f136 x
noncomputable def f138 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f7 x
noncomputable def f139 : (Fin 6 → ℝ) → ℝ := fun x => f138 x + f10 x
noncomputable def f140 : (Fin 6 → ℝ) → ℝ := fun x => f139 x + f6 x
noncomputable def f141 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f18 x
noncomputable def f142 : (Fin 6 → ℝ) → ℝ := fun x => f140 x + f141 x
noncomputable def f143 : (Fin 6 → ℝ) → ℝ := fun x => f142 x + f11 x
noncomputable def f144 : (Fin 6 → ℝ) → ℝ := fun x => f143 x + f15 x
noncomputable def f145 : (Fin 6 → ℝ) → ℝ := fun x => f7 x * f144 x
noncomputable def f146 : (Fin 6 → ℝ) → ℝ := fun x => f137 x + f145 x
noncomputable def f147 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f146 x
noncomputable def f148 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f149 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f150 : (Fin 6 → ℝ) → ℝ := fun x => f148 x * f149 x
noncomputable def f151 : (Fin 6 → ℝ) → ℝ := fun x => f150 x * f81 x
noncomputable def f152 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f151 x)
noncomputable def f153 : (Fin 6 → ℝ) → ℝ := fun x => (f152 x)⁻¹
noncomputable def f154 : (Fin 6 → ℝ) → ℝ := fun x => f147 x * f153 x
noncomputable def f155 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (f154 x)
noncomputable def f156 : (Fin 6 → ℝ) → ℝ := fun x => f125 x + f155 x
noncomputable def f157 : (Fin 6 → ℝ) → ℝ := fun x => f122 x + f156 x
noncomputable def f158 : (Fin 6 → ℝ) → ℝ := fun x => f157 x - f2 x
noncomputable def f159 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f160 : (Fin 6 → ℝ) → ℝ := fun _ => const1
noncomputable def f161 : (Fin 6 → ℝ) → ℝ := fun x => f159 x + f160 x
noncomputable def f162 : (Fin 6 → ℝ) → ℝ := fun x => f158 x * f161 x
noncomputable def f163 : (Fin 6 → ℝ) → ℝ := fun _ => (((63 : ℚ) / 25 : ℚ) : ℝ)
noncomputable def f164 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f165 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f164 x)
noncomputable def f166 : (Fin 6 → ℝ) → ℝ := fun x => f163 x - f165 x
noncomputable def f167 : (Fin 6 → ℝ) → ℝ := fun _ => (((25 : ℚ) / 13 : ℚ) : ℝ)
noncomputable def f168 : (Fin 6 → ℝ) → ℝ := fun x => f166 x * f167 x
noncomputable def f169 : (Fin 6 → ℝ) → ℝ := fun x => f168 x * f87 x
noncomputable def f170 : (Fin 6 → ℝ) → ℝ := fun _ => (((63 : ℚ) / 25 : ℚ) : ℝ)
noncomputable def f171 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f172 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f171 x)
noncomputable def f173 : (Fin 6 → ℝ) → ℝ := fun x => f170 x - f172 x
noncomputable def f174 : (Fin 6 → ℝ) → ℝ := fun _ => (((25 : ℚ) / 13 : ℚ) : ℝ)
noncomputable def f175 : (Fin 6 → ℝ) → ℝ := fun x => f173 x * f174 x
noncomputable def f176 : (Fin 6 → ℝ) → ℝ := fun x => f175 x * f121 x
noncomputable def f177 : (Fin 6 → ℝ) → ℝ := fun x => f169 x + f176 x
noncomputable def f178 : (Fin 6 → ℝ) → ℝ := fun _ => (((63 : ℚ) / 25 : ℚ) : ℝ)
noncomputable def f179 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f180 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f179 x)
noncomputable def f181 : (Fin 6 → ℝ) → ℝ := fun x => f178 x - f180 x
noncomputable def f182 : (Fin 6 → ℝ) → ℝ := fun _ => (((25 : ℚ) / 13 : ℚ) : ℝ)
noncomputable def f183 : (Fin 6 → ℝ) → ℝ := fun x => f181 x * f182 x
noncomputable def f184 : (Fin 6 → ℝ) → ℝ := fun x => f183 x * f156 x
noncomputable def f185 : (Fin 6 → ℝ) → ℝ := fun x => f177 x + f184 x
noncomputable def f186 : (Fin 6 → ℝ) → ℝ := fun x => f160 x * f185 x
noncomputable def f187 : (Fin 6 → ℝ) → ℝ := fun x => f162 x - f186 x
noncomputable def f188 : (Fin 6 → ℝ) → ℝ := fun x => f1 x - f187 x
noncomputable def f189 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f188 x
noncomputable def Fcert1 : (Fin 6 → ℝ) → ℝ := f189

set_option maxHeartbeats 8000000 in
theorem Fcert_eq_target_1 : Fcert1 = targetFun1 := by
  funext x
  show f189 x = targetFun1 x
  have h0 : f0 x = (0 : ℝ) := by norm_num [f0]
  have h1 : f1 x = (0 : ℝ) := by norm_num [f1]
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
  have h81 : f81 x = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    simp only [f0, f6, f7, f10, f11, f15, f18, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, f54, f55, f56, f57, f58, f59, f60, f61, f62, f63, f64, f65, f66, f67, f68, f69, f70, f71, f72, f73, f74, f75, f76, f77, f78, f79, f80, f81, h0]
    unfold deltaX
    ring
  have h88 : f88 x = (2 : ℝ) := by norm_num [f88]
  have h111 : f111 x = deltaX4 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) := by
    simp only [f0, f6, f7, f10, f11, f15, f18, f91, f92, f93, f94, f95, f96, f97, f98, f99, f100, f101, f102, f103, f104, f105, f106, f107, f108, f109, f110, f111, h0]
    unfold deltaX4
    ring
  have h113 : f113 x = (4 : ℝ) := by norm_num [f113]
  have h114 : f114 x = x 1 := rfl
  have h121 : f121 x = dihAtn2 x := by
    rw [show f121 x = f90 x + f120 x from rfl,
      show f90 x = f2 x * f89 x from rfl,
      h2,
      show f89 x = (f88 x)⁻¹ from rfl,
      h88,
      show f120 x = Real.arctan (f119 x) from rfl,
      show f119 x = f112 x * f118 x from rfl,
      show f112 x = f0 x - f111 x from rfl,
      h0,
      h111,
      show f118 x = (f117 x)⁻¹ from rfl,
      show f117 x = Real.sqrt (f116 x) from rfl,
      show f116 x = f115 x * f81 x from rfl,
      show f115 x = f113 x * f114 x from rfl,
      h113,
      h114,
      h81]
    congr 2
    rw [div_eq_mul_inv]
    ring
  have h81 : f81 x = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    simp only [f0, f6, f7, f10, f11, f15, f18, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, f54, f55, f56, f57, f58, f59, f60, f61, f62, f63, f64, f65, f66, f67, f68, f69, f70, f71, f72, f73, f74, f75, f76, f77, f78, f79, f80, f81, h0]
    unfold deltaX
    ring
  have h123 : f123 x = (2 : ℝ) := by norm_num [f123]
  have h146 : f146 x = deltaX4 (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) := by
    simp only [f0, f6, f7, f10, f11, f15, f18, f126, f127, f128, f129, f130, f131, f132, f133, f134, f135, f136, f137, f138, f139, f140, f141, f142, f143, f144, f145, f146, h0]
    unfold deltaX4
    ring
  have h148 : f148 x = (4 : ℝ) := by norm_num [f148]
  have h149 : f149 x = x 2 := rfl
  have h156 : f156 x = dihAtn3 x := by
    rw [show f156 x = f125 x + f155 x from rfl,
      show f125 x = f2 x * f124 x from rfl,
      h2,
      show f124 x = (f123 x)⁻¹ from rfl,
      h123,
      show f155 x = Real.arctan (f154 x) from rfl,
      show f154 x = f147 x * f153 x from rfl,
      show f147 x = f0 x - f146 x from rfl,
      h0,
      h146,
      show f153 x = (f152 x)⁻¹ from rfl,
      show f152 x = Real.sqrt (f151 x) from rfl,
      show f151 x = f150 x * f81 x from rfl,
      show f150 x = f148 x * f149 x from rfl,
      h148,
      h149,
      h81]
    congr 2
    rw [div_eq_mul_inv]
    ring
  have h159 : f159 x = (1 : ℝ) := by norm_num [f159]
  have h160 : f160 x = const1 := rfl
  have h163 : f163 x = ((63 : ℝ) / 25) := by norm_num [f163]
  have h164 : f164 x = x 0 := rfl
  have h167 : f167 x = ((25 : ℝ) / 13) := by norm_num [f167]
  have h170 : f170 x = ((63 : ℝ) / 25) := by norm_num [f170]
  have h171 : f171 x = x 1 := rfl
  have h174 : f174 x = ((25 : ℝ) / 13) := by norm_num [f174]
  have h178 : f178 x = ((63 : ℝ) / 25) := by norm_num [f178]
  have h179 : f179 x = x 2 := rfl
  have h182 : f182 x = ((25 : ℝ) / 13) := by norm_num [f182]
  rw [show f189 x = f0 x - f188 x from rfl,
    show f188 x = f1 x - f187 x from rfl,
    show f187 x = f162 x - f186 x from rfl,
    show f162 x = f158 x * f161 x from rfl,
    show f186 x = f160 x * f185 x from rfl,
    show f185 x = f177 x + f184 x from rfl,
    show f158 x = f157 x - f2 x from rfl,
    show f161 x = f159 x + f160 x from rfl,
    show f177 x = f169 x + f176 x from rfl,
    show f184 x = f183 x * f156 x from rfl,
    show f157 x = f122 x + f156 x from rfl,
    show f183 x = f181 x * f182 x from rfl,
    show f169 x = f168 x * f87 x from rfl,
    show f176 x = f175 x * f121 x from rfl,
    show f122 x = f87 x + f121 x from rfl,
    show f181 x = f178 x - f180 x from rfl,
    show f175 x = f173 x * f174 x from rfl,
    show f168 x = f166 x * f167 x from rfl,
    show f180 x = Real.sqrt (f179 x) from rfl,
    show f173 x = f170 x - f172 x from rfl,
    show f166 x = f163 x - f165 x from rfl,
    show f172 x = Real.sqrt (f171 x) from rfl,
    show f165 x = Real.sqrt (f164 x) from rfl,
    h0,
    h1,
    h87,
    h121,
    h156,
    h2,
    h159,
    h160,
    h163,
    h164,
    h167,
    h170,
    h171,
    h174,
    h178,
    h179,
    h182]
  simp only [targetFun1, taumAtn, solAtn, lyAtn]
  ring

#print axioms Fcert_eq_target_1

end D1

/-! ## Disjunct g f-chain (55 nodes; patterns [''] share topology) -/

namespace DG

noncomputable def f0 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f1 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f2 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f3 : (Fin 6 → ℝ) → ℝ := fun x => x 3
noncomputable def f4 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f3 x
noncomputable def f5 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f2 x
noncomputable def f6 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f7 : (Fin 6 → ℝ) → ℝ := fun x => f5 x + f6 x
noncomputable def f8 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f9 : (Fin 6 → ℝ) → ℝ := fun x => f7 x + f8 x
noncomputable def f10 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f3 x
noncomputable def f11 : (Fin 6 → ℝ) → ℝ := fun x => f9 x + f10 x
noncomputable def f12 : (Fin 6 → ℝ) → ℝ := fun x => x 4
noncomputable def f13 : (Fin 6 → ℝ) → ℝ := fun x => f11 x + f12 x
noncomputable def f14 : (Fin 6 → ℝ) → ℝ := fun x => x 5
noncomputable def f15 : (Fin 6 → ℝ) → ℝ := fun x => f13 x + f14 x
noncomputable def f16 : (Fin 6 → ℝ) → ℝ := fun x => f4 x * f15 x
noncomputable def f17 : (Fin 6 → ℝ) → ℝ := fun x => f6 x * f12 x
noncomputable def f18 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f6 x
noncomputable def f19 : (Fin 6 → ℝ) → ℝ := fun x => f2 x + f18 x
noncomputable def f20 : (Fin 6 → ℝ) → ℝ := fun x => f19 x + f8 x
noncomputable def f21 : (Fin 6 → ℝ) → ℝ := fun x => f20 x + f3 x
noncomputable def f22 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f12 x
noncomputable def f23 : (Fin 6 → ℝ) → ℝ := fun x => f21 x + f22 x
noncomputable def f24 : (Fin 6 → ℝ) → ℝ := fun x => f23 x + f14 x
noncomputable def f25 : (Fin 6 → ℝ) → ℝ := fun x => f17 x * f24 x
noncomputable def f26 : (Fin 6 → ℝ) → ℝ := fun x => f16 x + f25 x
noncomputable def f27 : (Fin 6 → ℝ) → ℝ := fun x => f8 x * f14 x
noncomputable def f28 : (Fin 6 → ℝ) → ℝ := fun x => f2 x + f6 x
noncomputable def f29 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f8 x
noncomputable def f30 : (Fin 6 → ℝ) → ℝ := fun x => f28 x + f29 x
noncomputable def f31 : (Fin 6 → ℝ) → ℝ := fun x => f30 x + f3 x
noncomputable def f32 : (Fin 6 → ℝ) → ℝ := fun x => f31 x + f12 x
noncomputable def f33 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f14 x
noncomputable def f34 : (Fin 6 → ℝ) → ℝ := fun x => f32 x + f33 x
noncomputable def f35 : (Fin 6 → ℝ) → ℝ := fun x => f27 x * f34 x
noncomputable def f36 : (Fin 6 → ℝ) → ℝ := fun x => f26 x + f35 x
noncomputable def f37 : (Fin 6 → ℝ) → ℝ := fun x => f6 x * f8 x
noncomputable def f38 : (Fin 6 → ℝ) → ℝ := fun x => f37 x * f3 x
noncomputable def f39 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f38 x
noncomputable def f40 : (Fin 6 → ℝ) → ℝ := fun x => f36 x + f39 x
noncomputable def f41 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f8 x
noncomputable def f42 : (Fin 6 → ℝ) → ℝ := fun x => f41 x * f12 x
noncomputable def f43 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f42 x
noncomputable def f44 : (Fin 6 → ℝ) → ℝ := fun x => f40 x + f43 x
noncomputable def f45 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f6 x
noncomputable def f46 : (Fin 6 → ℝ) → ℝ := fun x => f45 x * f14 x
noncomputable def f47 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f46 x
noncomputable def f48 : (Fin 6 → ℝ) → ℝ := fun x => f44 x + f47 x
noncomputable def f49 : (Fin 6 → ℝ) → ℝ := fun x => f3 x * f12 x
noncomputable def f50 : (Fin 6 → ℝ) → ℝ := fun x => f49 x * f14 x
noncomputable def f51 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f50 x
noncomputable def f52 : (Fin 6 → ℝ) → ℝ := fun x => f48 x + f51 x
noncomputable def f53 : (Fin 6 → ℝ) → ℝ := fun x => f1 x - f52 x
noncomputable def f54 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f53 x
noncomputable def Fcertg : (Fin 6 → ℝ) → ℝ := f54

set_option maxHeartbeats 8000000 in
theorem Fcert_eq_target_g : Fcertg = targetFunG := by
  funext x
  show f54 x = targetFunG x
  have h0 : f0 x = (0 : ℝ) := by norm_num [f0]
  have h1 : f1 x = (0 : ℝ) := by norm_num [f1]
  have h52 : f52 x = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    simp only [f0, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, h0]
    unfold deltaX
    ring
  rw [show f54 x = f0 x - f53 x from rfl,
    show f53 x = f1 x - f52 x from rfl,
    h0,
    h1,
    h52]
  simp only [targetFunG]
  ring

#print axioms Fcert_eq_target_g

end DG

end F6762190381
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
