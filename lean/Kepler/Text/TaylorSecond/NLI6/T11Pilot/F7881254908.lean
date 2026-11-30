/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.F7881254908 — lane `t11-bfarm-pilot-w1` (2026-11-30).

Gate 1 of the A4-align for T11 7881254908 (`taum > 0.696 - 2 * 0.11`):
the 149-node function chain `f0..f148` and the algebraic bridge
`Fcert_eq_target : f148 = targetFun` identifying the DAG root with
`taumAtn x - 476 / 1000`.

Generated whole-file by `gen_t11_modules.py`.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option` beyond `autoImplicit false`.
-/
import Kepler.Text.SphereKit

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot

open Kepler.Text

set_option autoImplicit false

/-- `dih_x` in x-space via `Real.arctan` (right-half-plane branch of `atn2`). -/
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

/-- Target positive function in x-space: `taumAtn x - 476 / 1000`. -/
noncomputable def targetFun (x : Fin 6 → ℝ) : ℝ :=
  taumAtn x - (476 : ℝ) / 1000

/-! ## The 149-node certificate function chain -/

noncomputable def f0 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f1 : (Fin 6 → ℝ) → ℝ := fun _ => (((119 : ℚ) / 250 : ℚ) : ℝ)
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
noncomputable def f35 : (Fin 6 → ℝ) → ℝ := fun x => f34 x * f10 x
noncomputable def f36 : (Fin 6 → ℝ) → ℝ := fun x => f12 x * f30 x
noncomputable def f37 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f6 x
noncomputable def f38 : (Fin 6 → ℝ) → ℝ := fun x => f10 x + f37 x
noncomputable def f39 : (Fin 6 → ℝ) → ℝ := fun x => f38 x + f7 x
noncomputable def f40 : (Fin 6 → ℝ) → ℝ := fun x => f39 x + f11 x
noncomputable def f41 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f15 x
noncomputable def f42 : (Fin 6 → ℝ) → ℝ := fun x => f40 x + f41 x
noncomputable def f43 : (Fin 6 → ℝ) → ℝ := fun x => f42 x + f18 x
noncomputable def f44 : (Fin 6 → ℝ) → ℝ := fun x => f16 x * f43 x
noncomputable def f45 : (Fin 6 → ℝ) → ℝ := fun x => f36 x + f44 x
noncomputable def f46 : (Fin 6 → ℝ) → ℝ := fun x => f10 x + f6 x
noncomputable def f47 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f7 x
noncomputable def f48 : (Fin 6 → ℝ) → ℝ := fun x => f46 x + f47 x
noncomputable def f49 : (Fin 6 → ℝ) → ℝ := fun x => f48 x + f11 x
noncomputable def f50 : (Fin 6 → ℝ) → ℝ := fun x => f49 x + f15 x
noncomputable def f51 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f18 x
noncomputable def f52 : (Fin 6 → ℝ) → ℝ := fun x => f50 x + f51 x
noncomputable def f53 : (Fin 6 → ℝ) → ℝ := fun x => f19 x * f52 x
noncomputable def f54 : (Fin 6 → ℝ) → ℝ := fun x => f45 x + f53 x
noncomputable def f55 : (Fin 6 → ℝ) → ℝ := fun x => f8 x * f11 x
noncomputable def f56 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f55 x
noncomputable def f57 : (Fin 6 → ℝ) → ℝ := fun x => f54 x + f56 x
noncomputable def f58 : (Fin 6 → ℝ) → ℝ := fun x => f10 x * f7 x
noncomputable def f59 : (Fin 6 → ℝ) → ℝ := fun x => f58 x * f15 x
noncomputable def f60 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f59 x
noncomputable def f61 : (Fin 6 → ℝ) → ℝ := fun x => f57 x + f60 x
noncomputable def f62 : (Fin 6 → ℝ) → ℝ := fun x => f10 x * f6 x
noncomputable def f63 : (Fin 6 → ℝ) → ℝ := fun x => f62 x * f18 x
noncomputable def f64 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f63 x
noncomputable def f65 : (Fin 6 → ℝ) → ℝ := fun x => f61 x + f64 x
noncomputable def f66 : (Fin 6 → ℝ) → ℝ := fun x => f11 x * f15 x
noncomputable def f67 : (Fin 6 → ℝ) → ℝ := fun x => f66 x * f18 x
noncomputable def f68 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f67 x
noncomputable def f69 : (Fin 6 → ℝ) → ℝ := fun x => f65 x + f68 x
noncomputable def f70 : (Fin 6 → ℝ) → ℝ := fun x => f35 x * f69 x
noncomputable def f71 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f70 x)
noncomputable def f72 : (Fin 6 → ℝ) → ℝ := fun x => (f71 x)⁻¹
noncomputable def f73 : (Fin 6 → ℝ) → ℝ := fun x => f33 x * f72 x
noncomputable def f74 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (f73 x)
noncomputable def f75 : (Fin 6 → ℝ) → ℝ := fun x => f5 x + f74 x
noncomputable def f76 : (Fin 6 → ℝ) → ℝ := fun x => f7 x * f10 x
noncomputable def f77 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f76 x
noncomputable def f78 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f16 x
noncomputable def f79 : (Fin 6 → ℝ) → ℝ := fun x => f77 x + f78 x
noncomputable def f80 : (Fin 6 → ℝ) → ℝ := fun x => f79 x + f19 x
noncomputable def f81 : (Fin 6 → ℝ) → ℝ := fun x => f80 x + f12 x
noncomputable def f82 : (Fin 6 → ℝ) → ℝ := fun x => f18 x * f11 x
noncomputable def f83 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f82 x
noncomputable def f84 : (Fin 6 → ℝ) → ℝ := fun x => f81 x + f83 x
noncomputable def f85 : (Fin 6 → ℝ) → ℝ := fun x => f37 x + f7 x
noncomputable def f86 : (Fin 6 → ℝ) → ℝ := fun x => f85 x + f10 x
noncomputable def f87 : (Fin 6 → ℝ) → ℝ := fun x => f86 x + f41 x
noncomputable def f88 : (Fin 6 → ℝ) → ℝ := fun x => f87 x + f18 x
noncomputable def f89 : (Fin 6 → ℝ) → ℝ := fun x => f88 x + f11 x
noncomputable def f90 : (Fin 6 → ℝ) → ℝ := fun x => f6 x * f89 x
noncomputable def f91 : (Fin 6 → ℝ) → ℝ := fun x => f84 x + f90 x
noncomputable def f92 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f91 x
noncomputable def f93 : (Fin 6 → ℝ) → ℝ := fun x => f34 x * f6 x
noncomputable def f94 : (Fin 6 → ℝ) → ℝ := fun x => f93 x * f69 x
noncomputable def f95 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f94 x)
noncomputable def f96 : (Fin 6 → ℝ) → ℝ := fun x => (f95 x)⁻¹
noncomputable def f97 : (Fin 6 → ℝ) → ℝ := fun x => f92 x * f96 x
noncomputable def f98 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (f97 x)
noncomputable def f99 : (Fin 6 → ℝ) → ℝ := fun x => f5 x + f98 x
noncomputable def f100 : (Fin 6 → ℝ) → ℝ := fun x => f75 x + f99 x
noncomputable def f101 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f62 x
noncomputable def f102 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f19 x
noncomputable def f103 : (Fin 6 → ℝ) → ℝ := fun x => f101 x + f102 x
noncomputable def f104 : (Fin 6 → ℝ) → ℝ := fun x => f103 x + f12 x
noncomputable def f105 : (Fin 6 → ℝ) → ℝ := fun x => f104 x + f16 x
noncomputable def f106 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f66 x
noncomputable def f107 : (Fin 6 → ℝ) → ℝ := fun x => f105 x + f106 x
noncomputable def f108 : (Fin 6 → ℝ) → ℝ := fun x => f47 x + f10 x
noncomputable def f109 : (Fin 6 → ℝ) → ℝ := fun x => f108 x + f6 x
noncomputable def f110 : (Fin 6 → ℝ) → ℝ := fun x => f109 x + f51 x
noncomputable def f111 : (Fin 6 → ℝ) → ℝ := fun x => f110 x + f11 x
noncomputable def f112 : (Fin 6 → ℝ) → ℝ := fun x => f111 x + f15 x
noncomputable def f113 : (Fin 6 → ℝ) → ℝ := fun x => f7 x * f112 x
noncomputable def f114 : (Fin 6 → ℝ) → ℝ := fun x => f107 x + f113 x
noncomputable def f115 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f114 x
noncomputable def f116 : (Fin 6 → ℝ) → ℝ := fun x => f34 x * f7 x
noncomputable def f117 : (Fin 6 → ℝ) → ℝ := fun x => f116 x * f69 x
noncomputable def f118 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f117 x)
noncomputable def f119 : (Fin 6 → ℝ) → ℝ := fun x => (f118 x)⁻¹
noncomputable def f120 : (Fin 6 → ℝ) → ℝ := fun x => f115 x * f119 x
noncomputable def f121 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (f120 x)
noncomputable def f122 : (Fin 6 → ℝ) → ℝ := fun x => f5 x + f121 x
noncomputable def f123 : (Fin 6 → ℝ) → ℝ := fun x => f100 x + f122 x
noncomputable def f124 : (Fin 6 → ℝ) → ℝ := fun x => f123 x - f2 x
noncomputable def f125 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f126 : (Fin 6 → ℝ) → ℝ := fun _ => const1
noncomputable def f127 : (Fin 6 → ℝ) → ℝ := fun x => f125 x + f126 x
noncomputable def f128 : (Fin 6 → ℝ) → ℝ := fun x => f124 x * f127 x
noncomputable def f129 : (Fin 6 → ℝ) → ℝ := fun _ => (((63 : ℚ) / 25 : ℚ) : ℝ)
noncomputable def f130 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f10 x)
noncomputable def f131 : (Fin 6 → ℝ) → ℝ := fun x => f129 x - f130 x
noncomputable def f132 : (Fin 6 → ℝ) → ℝ := fun _ => (((25 : ℚ) / 13 : ℚ) : ℝ)
noncomputable def f133 : (Fin 6 → ℝ) → ℝ := fun x => f131 x * f132 x
noncomputable def f134 : (Fin 6 → ℝ) → ℝ := fun x => f133 x * f75 x
noncomputable def f135 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f6 x)
noncomputable def f136 : (Fin 6 → ℝ) → ℝ := fun x => f129 x - f135 x
noncomputable def f137 : (Fin 6 → ℝ) → ℝ := fun x => f136 x * f132 x
noncomputable def f138 : (Fin 6 → ℝ) → ℝ := fun x => f137 x * f99 x
noncomputable def f139 : (Fin 6 → ℝ) → ℝ := fun x => f134 x + f138 x
noncomputable def f140 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f7 x)
noncomputable def f141 : (Fin 6 → ℝ) → ℝ := fun x => f129 x - f140 x
noncomputable def f142 : (Fin 6 → ℝ) → ℝ := fun x => f141 x * f132 x
noncomputable def f143 : (Fin 6 → ℝ) → ℝ := fun x => f142 x * f122 x
noncomputable def f144 : (Fin 6 → ℝ) → ℝ := fun x => f139 x + f143 x
noncomputable def f145 : (Fin 6 → ℝ) → ℝ := fun x => f126 x * f144 x
noncomputable def f146 : (Fin 6 → ℝ) → ℝ := fun x => f128 x - f145 x
noncomputable def f147 : (Fin 6 → ℝ) → ℝ := fun x => f1 x - f146 x
noncomputable def f148 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f147 x

noncomputable def Fcert : (Fin 6 → ℝ) → ℝ := f148

theorem Fcert_eq_target : Fcert = targetFun := by
  funext x
  unfold Fcert targetFun taumAtn solAtn lyAtn dihAtn1 dihAtn2 dihAtn3
  -- constant nodes
  have h0 : f0 x = 0 := by norm_num [f0]
  have h1 : f1 x = (476 : ℝ) / 1000 := by norm_num [f1]
  have h3 : f3 x = 2 := by norm_num [f3]
  have h34 : f34 x = 4 := by norm_num [f34]
  have h125 : f125 x = 1 := by norm_num [f125]
  have h129 : f129 x = (63 : ℝ) / 25 := by norm_num [f129]
  have h132 : f132 x = (25 : ℝ) / 13 := by norm_num [f132]
  have h5 : f5 x = Real.pi / 2 := by
    rw [show f5 x = f2 x * f4 x from rfl, show f2 x = Real.pi from rfl,
      show f4 x = (f3 x)⁻¹ from rfl, h3, div_eq_mul_inv]
  -- four polynomial identities (deltaX4, rot2, rot3, deltaX)
  have h32 : f32 x = deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    simp only [f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, h0]; unfold deltaX4; ring
  have h69 : f69 x = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    simp only [f6, f7, f8, f10, f11, f12, f15, f16, f18, f19, f24, f25, f26, f27, f28, f29, f30, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, f54, f55, f56, f57, f58, f59, f60, f61, f62, f63, f64, f65, f66, f67, f68, f69, h0]; unfold deltaX; ring
  have h91 : f91 x = deltaX4 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) := by
    simp only [f6, f7, f10, f11, f12, f15, f16, f18, f19, f37, f41, f76, f77, f78, f79, f80, f81, f82, f83, f84, f85, f86, f87, f88, f89, f90, f91, h0]; unfold deltaX4; ring
  have h114 : f114 x = deltaX4 (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) := by
    simp only [f6, f7, f10, f11, f12, f15, f16, f18, f19, f47, f51, f62, f66, f101, f102, f103, f104, f105, f106, f107, f108, f109, f110, f111, f112, f113, f114, h0]; unfold deltaX4; ring
  -- three dih branches
  have h75 : f75 x = Real.pi / 2 + Real.arctan ((-(deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))) /
      Real.sqrt (4 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))) := by
    rw [show f75 x = f5 x + f74 x from rfl, h5,
      show f74 x = Real.arctan (f73 x) from rfl,
      show f73 x = f33 x * f72 x from rfl,
      show f33 x = f0 x - f32 x from rfl, h0, h32,
      show f72 x = (f71 x)⁻¹ from rfl,
      show f71 x = Real.sqrt (f70 x) from rfl,
      show f70 x = f35 x * f69 x from rfl,
      show f35 x = f34 x * f10 x from rfl, h34, show f10 x = x 0 from rfl, h69]
    congr 2
    rw [div_eq_mul_inv]; ring
  have h99 : f99 x = Real.pi / 2 + Real.arctan ((-(deltaX4 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3))) /
      Real.sqrt (4 * x 1 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))) := by
    rw [show f99 x = f5 x + f98 x from rfl, h5,
      show f98 x = Real.arctan (f97 x) from rfl,
      show f97 x = f92 x * f96 x from rfl,
      show f92 x = f0 x - f91 x from rfl, h0, h91,
      show f96 x = (f95 x)⁻¹ from rfl,
      show f95 x = Real.sqrt (f94 x) from rfl,
      show f94 x = f93 x * f69 x from rfl,
      show f93 x = f34 x * f6 x from rfl, h34, show f6 x = x 1 from rfl, h69]
    congr 2
    rw [div_eq_mul_inv]; ring
  have h122 : f122 x = Real.pi / 2 + Real.arctan ((-(deltaX4 (x 2) (x 0) (x 1) (x 5) (x 3) (x 4))) /
      Real.sqrt (4 * x 2 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))) := by
    rw [show f122 x = f5 x + f121 x from rfl, h5,
      show f121 x = Real.arctan (f120 x) from rfl,
      show f120 x = f115 x * f119 x from rfl,
      show f115 x = f0 x - f114 x from rfl, h0, h114,
      show f119 x = (f118 x)⁻¹ from rfl,
      show f118 x = Real.sqrt (f117 x) from rfl,
      show f117 x = f116 x * f69 x from rfl,
      show f116 x = f34 x * f7 x from rfl, h34, show f7 x = x 2 from rfl, h69]
    congr 2
    rw [div_eq_mul_inv]; ring
  -- outer spine from node 148 down to dih1/2/3 and sqrt(x0..2)
  rw [show f148 x = f0 x - f147 x from rfl, h0,
    show f147 x = f1 x - f146 x from rfl, h1,
    show f146 x = f128 x - f145 x from rfl,
    show f128 x = f124 x * f127 x from rfl,
    show f127 x = f125 x + f126 x from rfl, h125, show f126 x = const1 from rfl,
    show f124 x = f123 x - f2 x from rfl, show f2 x = Real.pi from rfl,
    show f123 x = f100 x + f122 x from rfl,
    show f100 x = f75 x + f99 x from rfl,
    show f145 x = f126 x * f144 x from rfl, show f126 x = const1 from rfl,
    show f144 x = f139 x + f143 x from rfl,
    show f139 x = f134 x + f138 x from rfl,
    show f134 x = f133 x * f75 x from rfl,
    show f133 x = f131 x * f132 x from rfl, h132,
    show f131 x = f129 x - f130 x from rfl, h129,
    show f130 x = Real.sqrt (f10 x) from rfl, show f10 x = x 0 from rfl,
    show f138 x = f137 x * f99 x from rfl,
    show f137 x = f136 x * f132 x from rfl, h132,
    show f136 x = f129 x - f135 x from rfl, h129,
    show f135 x = Real.sqrt (f6 x) from rfl, show f6 x = x 1 from rfl,
    show f143 x = f142 x * f122 x from rfl,
    show f142 x = f141 x * f132 x from rfl, h132,
    show f141 x = f129 x - f140 x from rfl, h129,
    show f140 x = Real.sqrt (f7 x) from rfl, show f7 x = x 2 from rfl,
    h75, h99, h122]
  ring

#print axioms Fcert_eq_target

end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
