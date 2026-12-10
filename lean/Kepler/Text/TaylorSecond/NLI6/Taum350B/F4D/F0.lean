/-
Kepler.Text.TaylorSecond.NLI6.Taum350B.F4D.F0 — lane `lp350-routeB-w1` (2026-12-10).
Step 3 4D x-space certificate chain (123 nodes, orig-only) + `Fcert_eq_target`.
Trust: standard three only; zero new axioms.
-/
import Kepler.Text.SphereKit
import Kepler.Text.TaylorSecond.NLI6.Taum350B.Base

namespace Kepler.Text.TaylorSecond.NLI6.Taum350B.F4D.F0

open Kepler.Text
open Kepler.Text.TaylorSecond.NLI6.Taum350B (targetFun4D)
set_option autoImplicit false

noncomputable def f0 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f1 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f2 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f3 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f4 : (Fin 6 → ℝ) → ℝ := fun x => x 3
noncomputable def f5 : (Fin 6 → ℝ) → ℝ := fun x => x 4
noncomputable def f6 : (Fin 6 → ℝ) → ℝ := fun x => x 5
noncomputable def f7 : (Fin 6 → ℝ) → ℝ := fun x => f1 x * f4 x
noncomputable def f8 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f5 x
noncomputable def f9 : (Fin 6 → ℝ) → ℝ := fun x => f3 x * f6 x
noncomputable def f10 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f3 x
noncomputable def f11 : (Fin 6 → ℝ) → ℝ := fun x => f1 x * f3 x
noncomputable def f12 : (Fin 6 → ℝ) → ℝ := fun x => f1 x * f2 x
noncomputable def f13 : (Fin 6 → ℝ) → ℝ := fun x => f5 x * f6 x
noncomputable def f14 : (Fin 6 → ℝ) → ℝ := fun x => f4 x * f6 x
noncomputable def f15 : (Fin 6 → ℝ) → ℝ := fun x => f4 x * f5 x
noncomputable def f16 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f1 x
noncomputable def f17 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f2 x
noncomputable def f18 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f3 x
noncomputable def f19 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f4 x
noncomputable def f20 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f5 x
noncomputable def f21 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f6 x
noncomputable def f22 : (Fin 6 → ℝ) → ℝ := fun x => f16 x + f2 x
noncomputable def f23 : (Fin 6 → ℝ) → ℝ := fun x => f22 x + f3 x
noncomputable def f24 : (Fin 6 → ℝ) → ℝ := fun x => f23 x + f19 x
noncomputable def f25 : (Fin 6 → ℝ) → ℝ := fun x => f24 x + f5 x
noncomputable def f26 : (Fin 6 → ℝ) → ℝ := fun x => f25 x + f6 x
noncomputable def f27 : (Fin 6 → ℝ) → ℝ := fun x => f1 x + f17 x
noncomputable def f28 : (Fin 6 → ℝ) → ℝ := fun x => f27 x + f3 x
noncomputable def f29 : (Fin 6 → ℝ) → ℝ := fun x => f28 x + f4 x
noncomputable def f30 : (Fin 6 → ℝ) → ℝ := fun x => f29 x + f20 x
noncomputable def f31 : (Fin 6 → ℝ) → ℝ := fun x => f30 x + f6 x
noncomputable def f32 : (Fin 6 → ℝ) → ℝ := fun x => f1 x + f2 x
noncomputable def f33 : (Fin 6 → ℝ) → ℝ := fun x => f32 x + f18 x
noncomputable def f34 : (Fin 6 → ℝ) → ℝ := fun x => f33 x + f4 x
noncomputable def f35 : (Fin 6 → ℝ) → ℝ := fun x => f34 x + f5 x
noncomputable def f36 : (Fin 6 → ℝ) → ℝ := fun x => f35 x + f21 x
noncomputable def f37 : (Fin 6 → ℝ) → ℝ := fun x => f7 x * f26 x
noncomputable def f38 : (Fin 6 → ℝ) → ℝ := fun x => f8 x * f31 x
noncomputable def f39 : (Fin 6 → ℝ) → ℝ := fun x => f9 x * f36 x
noncomputable def f40 : (Fin 6 → ℝ) → ℝ := fun x => f10 x * f4 x
noncomputable def f41 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f40 x
noncomputable def f42 : (Fin 6 → ℝ) → ℝ := fun x => f11 x * f5 x
noncomputable def f43 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f42 x
noncomputable def f44 : (Fin 6 → ℝ) → ℝ := fun x => f12 x * f6 x
noncomputable def f45 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f44 x
noncomputable def f46 : (Fin 6 → ℝ) → ℝ := fun x => f15 x * f6 x
noncomputable def f47 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f46 x
noncomputable def f48 : (Fin 6 → ℝ) → ℝ := fun x => f37 x + f38 x
noncomputable def f49 : (Fin 6 → ℝ) → ℝ := fun x => f48 x + f39 x
noncomputable def f50 : (Fin 6 → ℝ) → ℝ := fun x => f49 x + f41 x
noncomputable def f51 : (Fin 6 → ℝ) → ℝ := fun x => f50 x + f43 x
noncomputable def f52 : (Fin 6 → ℝ) → ℝ := fun x => f51 x + f45 x
noncomputable def f53 : (Fin 6 → ℝ) → ℝ := fun x => f52 x + f47 x
noncomputable def f54 : (Fin 6 → ℝ) → ℝ := fun x => f10 x + f7 x
noncomputable def f55 : (Fin 6 → ℝ) → ℝ := fun x => f54 x + f13 x
noncomputable def f56 : (Fin 6 → ℝ) → ℝ := fun x => f1 x * f26 x
noncomputable def f57 : (Fin 6 → ℝ) → ℝ := fun x => f8 x + f9 x
noncomputable def f58 : (Fin 6 → ℝ) → ℝ := fun x => f57 x + f56 x
noncomputable def f59 : (Fin 6 → ℝ) → ℝ := fun x => f55 x - f58 x
noncomputable def f60 : (Fin 6 → ℝ) → ℝ := fun x => f11 x + f8 x
noncomputable def f61 : (Fin 6 → ℝ) → ℝ := fun x => f60 x + f14 x
noncomputable def f62 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f31 x
noncomputable def f63 : (Fin 6 → ℝ) → ℝ := fun x => f9 x + f7 x
noncomputable def f64 : (Fin 6 → ℝ) → ℝ := fun x => f63 x + f62 x
noncomputable def f65 : (Fin 6 → ℝ) → ℝ := fun x => f61 x - f64 x
noncomputable def f66 : (Fin 6 → ℝ) → ℝ := fun x => f12 x + f9 x
noncomputable def f67 : (Fin 6 → ℝ) → ℝ := fun x => f66 x + f15 x
noncomputable def f68 : (Fin 6 → ℝ) → ℝ := fun x => f3 x * f36 x
noncomputable def f69 : (Fin 6 → ℝ) → ℝ := fun x => f7 x + f8 x
noncomputable def f70 : (Fin 6 → ℝ) → ℝ := fun x => f69 x + f68 x
noncomputable def f71 : (Fin 6 → ℝ) → ℝ := fun x => f67 x - f70 x
noncomputable def f72 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f53 x)
noncomputable def f73 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f1 x)
noncomputable def f74 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f2 x)
noncomputable def f75 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f3 x)
noncomputable def f76 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f77 : (Fin 6 → ℝ) → ℝ := fun x => f73 x * f76 x
noncomputable def f78 : (Fin 6 → ℝ) → ℝ := fun x => f77 x * f72 x
noncomputable def f79 : (Fin 6 → ℝ) → ℝ := fun x => (f78 x)⁻¹
noncomputable def f80 : (Fin 6 → ℝ) → ℝ := fun x => f59 x * f79 x
noncomputable def f81 : (Fin 6 → ℝ) → ℝ := fun x => f74 x * f76 x
noncomputable def f82 : (Fin 6 → ℝ) → ℝ := fun x => f81 x * f72 x
noncomputable def f83 : (Fin 6 → ℝ) → ℝ := fun x => (f82 x)⁻¹
noncomputable def f84 : (Fin 6 → ℝ) → ℝ := fun x => f65 x * f83 x
noncomputable def f85 : (Fin 6 → ℝ) → ℝ := fun x => f75 x * f76 x
noncomputable def f86 : (Fin 6 → ℝ) → ℝ := fun x => f85 x * f72 x
noncomputable def f87 : (Fin 6 → ℝ) → ℝ := fun x => (f86 x)⁻¹
noncomputable def f88 : (Fin 6 → ℝ) → ℝ := fun x => f71 x * f87 x
noncomputable def f89 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f90 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (f80 x)
noncomputable def f91 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (f84 x)
noncomputable def f92 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (f88 x)
noncomputable def f93 : (Fin 6 → ℝ) → ℝ := fun _ => Real.pi
noncomputable def f94 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / 2 : ℚ) : ℝ)
noncomputable def f95 : (Fin 6 → ℝ) → ℝ := fun x => f94 x * f93 x
noncomputable def f96 : (Fin 6 → ℝ) → ℝ := fun x => f95 x + f90 x
noncomputable def f97 : (Fin 6 → ℝ) → ℝ := fun x => f95 x + f91 x
noncomputable def f98 : (Fin 6 → ℝ) → ℝ := fun x => f95 x + f92 x
noncomputable def f99 : (Fin 6 → ℝ) → ℝ := fun x => f73 x - f76 x
noncomputable def f100 : (Fin 6 → ℝ) → ℝ := fun x => f99 x * f96 x
noncomputable def f101 : (Fin 6 → ℝ) → ℝ := fun x => f74 x - f76 x
noncomputable def f102 : (Fin 6 → ℝ) → ℝ := fun x => f101 x * f97 x
noncomputable def f103 : (Fin 6 → ℝ) → ℝ := fun x => f75 x - f76 x
noncomputable def f104 : (Fin 6 → ℝ) → ℝ := fun x => f103 x * f98 x
noncomputable def f105 : (Fin 6 → ℝ) → ℝ := fun x => f100 x + f102 x
noncomputable def f106 : (Fin 6 → ℝ) → ℝ := fun x => f105 x + f104 x
noncomputable def f107 : (Fin 6 → ℝ) → ℝ := fun _ => (((25 : ℚ) / 13 : ℚ) : ℝ)
noncomputable def f108 : (Fin 6 → ℝ) → ℝ := fun _ => const1
noncomputable def f109 : (Fin 6 → ℝ) → ℝ := fun x => f107 x * f108 x
noncomputable def f110 : (Fin 6 → ℝ) → ℝ := fun x => f109 x * f106 x
noncomputable def f111 : (Fin 6 → ℝ) → ℝ := fun _ => (((17573 : ℚ) / 10000 : ℚ) : ℝ)
noncomputable def f112 : (Fin 6 → ℝ) → ℝ := fun x => f111 x * f90 x
noncomputable def f113 : (Fin 6 → ℝ) → ℝ := fun x => f112 x + f91 x
noncomputable def f114 : (Fin 6 → ℝ) → ℝ := fun x => f113 x + f92 x
noncomputable def f115 : (Fin 6 → ℝ) → ℝ := fun _ => (((17573 : ℚ) / 20000 : ℚ) : ℝ)
noncomputable def f116 : (Fin 6 → ℝ) → ℝ := fun x => f115 x * f93 x
noncomputable def f117 : (Fin 6 → ℝ) → ℝ := fun _ => sol0
noncomputable def f118 : (Fin 6 → ℝ) → ℝ := fun x => f116 x - f117 x
noncomputable def f119 : (Fin 6 → ℝ) → ℝ := fun _ => (((-1503 : ℚ) / 1000 : ℚ) : ℝ)
noncomputable def f120 : (Fin 6 → ℝ) → ℝ := fun x => f118 x + f119 x
noncomputable def f121 : (Fin 6 → ℝ) → ℝ := fun x => f114 x + f110 x
noncomputable def f122 : (Fin 6 → ℝ) → ℝ := fun x => f121 x + f120 x

noncomputable def Fcert : (Fin 6 → ℝ) → ℝ := f122

set_option maxHeartbeats 4000000 in
theorem Fcert_eq_target : Fcert = targetFun4D := by
  funext x
  unfold targetFun4D Kepler.Nli.Kc.taumComboTarget Kepler.Nli.Kc.comboTArg1
    Kepler.Nli.Kc.comboTArg2 Kepler.Nli.Kc.comboTArg3
  have hD : f53 x = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53]
    unfold deltaX; ring
  have hN0 : f59 x = -(deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
    simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, f54, f55, f56, f57, f58, f59]
    unfold deltaX4; ring
  have hN1 : f65 x = -(deltaX4 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3)) := by
    simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, f54, f55, f56, f57, f58, f59, f60, f61, f62, f63, f64, f65]
    unfold deltaX4; ring
  have hN2 : f71 x = -(deltaX4 (x 2) (x 0) (x 1) (x 5) (x 3) (x 4)) := by
    simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, f54, f55, f56, f57, f58, f59, f60, f61, f62, f63, f64, f65, f66, f67, f68, f69, f70, f71]
    unfold deltaX4; ring
  have hsD : f72 x = Real.sqrt (deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
    show Real.sqrt (f53 x) = _; rw [hD]
  have hy0 : f73 x = Real.sqrt (x 0) := rfl
  have hy1 : f74 x = Real.sqrt (x 1) := rfl
  have hy2 : f75 x = Real.sqrt (x 2) := rfl
  have hA0 : f80 x = -(deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) *
      ((Real.sqrt (x 0) * 2 * Real.sqrt (deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))⁻¹) := by
    simp only [f80, f79, f78, f77, f73, f76, f1, f2, f3, f4, f5, f6]
    rw [hN0, hsD]; norm_num
  have hA1 : f84 x = -(deltaX4 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3)) *
      ((Real.sqrt (x 1) * 2 * Real.sqrt (deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))⁻¹) := by
    simp only [f84, f83, f82, f81, f74, f76, f1, f2, f3, f4, f5, f6]
    rw [hN1, hsD]; norm_num
  have hA2 : f88 x = -(deltaX4 (x 2) (x 0) (x 1) (x 5) (x 3) (x 4)) *
      ((Real.sqrt (x 2) * 2 * Real.sqrt (deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))⁻¹) := by
    simp only [f88, f87, f86, f85, f75, f76, f1, f2, f3, f4, f5, f6]
    rw [hN2, hsD]; norm_num
  have hT0 : f90 x = Real.arctan (f80 x) := rfl
  have hT1 : f91 x = Real.arctan (f84 x) := rfl
  have hT2 : f92 x = Real.arctan (f88 x) := rfl
  simp only [Fcert, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f54, f55, f56, f57, f58, f60, f61, f62, f63, f64, f66, f67, f68, f69, f70, f76, f77, f78, f79, f81, f82, f83, f85, f86, f87, f89, f93, f94, f95, f96, f97, f98, f99, f100, f101, f102, f103, f104, f105, f106, f107, f108, f109, f110, f111, f112, f113, f114, f115, f116, f117, f118, f119, f120, f121, f122]
  rw [hy0, hy1, hy2, hT0, hT1, hT2, hA0, hA1, hA2]
  ring

#print axioms Fcert_eq_target
end Kepler.Text.TaylorSecond.NLI6.Taum350B.F4D.F0
