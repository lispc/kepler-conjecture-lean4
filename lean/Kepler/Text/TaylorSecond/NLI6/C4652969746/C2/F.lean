/-
Kepler.Text.TaylorSecond.NLI6.C4652969746.C2 — lane `lp-batchA-close-w1` (2026-12-09).

Gate 1 for case50_2 / LP #124 (4652969746 2): the 120-node reorganized certificate function chain
f0..f119 and the algebraic bridge `Fcert_eq_target` identifying the DAG root with
`taumComboTarget ((-39 : ℝ) / 125) ((-1 : ℝ) / 125) ((156 : ℝ) / 1250) x` (Kepler.Nli.Kc.TaumMonoBridge).

Generated whole-file by `emit_batcha.py`. Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.SphereKit
import Kepler.Nli.Kc.TaumMonoBridge

namespace Kepler.Text.TaylorSecond.NLI6.C4652969746.C2

open Kepler.Text

set_option autoImplicit false

/-- The certificate target: `taum + a·dihY + b + cpi·π` in reorganized x-space. -/
noncomputable def targetFun (x : Fin 6 → ℝ) : ℝ :=
  Kepler.Nli.Kc.taumComboTarget ((-39 : ℝ) / 125) ((-1 : ℝ) / 125) ((156 : ℝ) / 1250) x

/-! ## The 120-node certificate function chain -/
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
noncomputable def f73 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f74 : (Fin 6 → ℝ) → ℝ := fun x => f73 x * f72 x
noncomputable def f75 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f1 x)
noncomputable def f76 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f2 x)
noncomputable def f77 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f3 x)
noncomputable def f78 : (Fin 6 → ℝ) → ℝ := fun x => f75 x * f74 x
noncomputable def f79 : (Fin 6 → ℝ) → ℝ := fun x => (f78 x)⁻¹
noncomputable def f80 : (Fin 6 → ℝ) → ℝ := fun x => f59 x * f79 x
noncomputable def f81 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (f80 x)
noncomputable def f82 : (Fin 6 → ℝ) → ℝ := fun x => f76 x * f74 x
noncomputable def f83 : (Fin 6 → ℝ) → ℝ := fun x => (f82 x)⁻¹
noncomputable def f84 : (Fin 6 → ℝ) → ℝ := fun x => f65 x * f83 x
noncomputable def f85 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (f84 x)
noncomputable def f86 : (Fin 6 → ℝ) → ℝ := fun x => f77 x * f74 x
noncomputable def f87 : (Fin 6 → ℝ) → ℝ := fun x => (f86 x)⁻¹
noncomputable def f88 : (Fin 6 → ℝ) → ℝ := fun x => f71 x * f87 x
noncomputable def f89 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (f88 x)
noncomputable def f90 : (Fin 6 → ℝ) → ℝ := fun _ => Real.pi
noncomputable def f91 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / 2 : ℚ) : ℝ)
noncomputable def f92 : (Fin 6 → ℝ) → ℝ := fun x => f91 x * f90 x
noncomputable def f93 : (Fin 6 → ℝ) → ℝ := fun x => f92 x + f81 x
noncomputable def f94 : (Fin 6 → ℝ) → ℝ := fun x => f92 x + f85 x
noncomputable def f95 : (Fin 6 → ℝ) → ℝ := fun x => f92 x + f89 x
noncomputable def f96 : (Fin 6 → ℝ) → ℝ := fun x => f75 x - f73 x
noncomputable def f97 : (Fin 6 → ℝ) → ℝ := fun x => f96 x * f93 x
noncomputable def f98 : (Fin 6 → ℝ) → ℝ := fun x => f76 x - f73 x
noncomputable def f99 : (Fin 6 → ℝ) → ℝ := fun x => f98 x * f94 x
noncomputable def f100 : (Fin 6 → ℝ) → ℝ := fun x => f77 x - f73 x
noncomputable def f101 : (Fin 6 → ℝ) → ℝ := fun x => f100 x * f95 x
noncomputable def f102 : (Fin 6 → ℝ) → ℝ := fun x => f97 x + f99 x
noncomputable def f103 : (Fin 6 → ℝ) → ℝ := fun x => f102 x + f101 x
noncomputable def f104 : (Fin 6 → ℝ) → ℝ := fun _ => (((25 : ℚ) / 13 : ℚ) : ℝ)
noncomputable def f105 : (Fin 6 → ℝ) → ℝ := fun _ => const1
noncomputable def f106 : (Fin 6 → ℝ) → ℝ := fun x => f104 x * f105 x
noncomputable def f107 : (Fin 6 → ℝ) → ℝ := fun x => f106 x * f103 x
noncomputable def f108 : (Fin 6 → ℝ) → ℝ := fun _ => (((86 : ℚ) / 125 : ℚ) : ℝ)
noncomputable def f109 : (Fin 6 → ℝ) → ℝ := fun x => f108 x * f81 x
noncomputable def f110 : (Fin 6 → ℝ) → ℝ := fun x => f109 x + f85 x
noncomputable def f111 : (Fin 6 → ℝ) → ℝ := fun x => f110 x + f89 x
noncomputable def f112 : (Fin 6 → ℝ) → ℝ := fun _ => (((293 : ℚ) / 625 : ℚ) : ℝ)
noncomputable def f113 : (Fin 6 → ℝ) → ℝ := fun x => f112 x * f90 x
noncomputable def f114 : (Fin 6 → ℝ) → ℝ := fun _ => sol0
noncomputable def f115 : (Fin 6 → ℝ) → ℝ := fun x => f113 x - f114 x
noncomputable def f116 : (Fin 6 → ℝ) → ℝ := fun _ => (((-1 : ℚ) / 125 : ℚ) : ℝ)
noncomputable def f117 : (Fin 6 → ℝ) → ℝ := fun x => f115 x + f116 x
noncomputable def f118 : (Fin 6 → ℝ) → ℝ := fun x => f111 x + f107 x
noncomputable def f119 : (Fin 6 → ℝ) → ℝ := fun x => f118 x + f117 x

noncomputable def Fcert : (Fin 6 → ℝ) → ℝ := f119

set_option maxHeartbeats 2400000 in
theorem Fcert_eq_target : Fcert = targetFun := by
  funext x
  unfold targetFun Kepler.Nli.Kc.taumComboTarget Kepler.Nli.Kc.comboTArg1
    Kepler.Nli.Kc.comboTArg2 Kepler.Nli.Kc.comboTArg3
  have hz : f0 x = 0 := by norm_num [f0]
  have hD : f53 x = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, hz]
    unfold deltaX
    ring
  have hsD : f72 x = Real.sqrt (deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
    have hs : f72 x = Real.sqrt (f53 x) := rfl
    rw [hs, hD]
  have h2sD : f74 x = (2 : ℝ) * Real.sqrt (deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
    have hs : f74 x = f73 x * f72 x := rfl
    rw [hs, hsD]
    simp only [f73]
    ring
  have hN0 : f59 x = -(deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
    simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, f54, f55, f56, f57, f58, f59, hz]
    unfold deltaX4
    ring
  have hy0 : f75 x = Real.sqrt (x 0) := rfl
  have hm0 : f78 x = Real.sqrt (x 0) * ((2 : ℝ) * Real.sqrt (deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))) := by
    have hs : f78 x = f75 x * f74 x := rfl
    rw [hs, hy0, h2sD]
  have hiv0 : f79 x = (Real.sqrt (x 0) * ((2 : ℝ) * Real.sqrt (deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))⁻¹ := by
    have hs : f79 x = (f78 x)⁻¹ := rfl
    rw [hs, hm0]
  have hmu0 : f80 x = -(deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) *
      ((Real.sqrt (x 0) * ((2 : ℝ) * Real.sqrt (deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))⁻¹) := by
    have hs : f80 x = f59 x * f79 x := rfl
    rw [hs, hN0, hiv0]
  have ht0 : f81 x = Real.arctan (-(deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) *
      ((Real.sqrt (x 0) * ((2 : ℝ) * Real.sqrt (deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))⁻¹)) := by
    have hs : f81 x = Real.arctan (f80 x) := rfl
    rw [hs, hmu0]
  have hN1 : f65 x = -(deltaX4 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3)) := by
    simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, f54, f55, f56, f57, f58, f59, f60, f61, f62, f63, f64, f65, hz]
    unfold deltaX4
    ring
  have hy1 : f76 x = Real.sqrt (x 1) := rfl
  have hm1 : f82 x = Real.sqrt (x 1) * ((2 : ℝ) * Real.sqrt (deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))) := by
    have hs : f82 x = f76 x * f74 x := rfl
    rw [hs, hy1, h2sD]
  have hiv1 : f83 x = (Real.sqrt (x 1) * ((2 : ℝ) * Real.sqrt (deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))⁻¹ := by
    have hs : f83 x = (f82 x)⁻¹ := rfl
    rw [hs, hm1]
  have hmu1 : f84 x = -(deltaX4 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3)) *
      ((Real.sqrt (x 1) * ((2 : ℝ) * Real.sqrt (deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))⁻¹) := by
    have hs : f84 x = f65 x * f83 x := rfl
    rw [hs, hN1, hiv1]
  have ht1 : f85 x = Real.arctan (-(deltaX4 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3)) *
      ((Real.sqrt (x 1) * ((2 : ℝ) * Real.sqrt (deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))⁻¹)) := by
    have hs : f85 x = Real.arctan (f84 x) := rfl
    rw [hs, hmu1]
  have hN2 : f71 x = -(deltaX4 (x 2) (x 0) (x 1) (x 5) (x 3) (x 4)) := by
    simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, f54, f55, f56, f57, f58, f59, f60, f61, f62, f63, f64, f65, f66, f67, f68, f69, f70, f71, hz]
    unfold deltaX4
    ring
  have hy2 : f77 x = Real.sqrt (x 2) := rfl
  have hm2 : f86 x = Real.sqrt (x 2) * ((2 : ℝ) * Real.sqrt (deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))) := by
    have hs : f86 x = f77 x * f74 x := rfl
    rw [hs, hy2, h2sD]
  have hiv2 : f87 x = (Real.sqrt (x 2) * ((2 : ℝ) * Real.sqrt (deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))⁻¹ := by
    have hs : f87 x = (f86 x)⁻¹ := rfl
    rw [hs, hm2]
  have hmu2 : f88 x = -(deltaX4 (x 2) (x 0) (x 1) (x 5) (x 3) (x 4)) *
      ((Real.sqrt (x 2) * ((2 : ℝ) * Real.sqrt (deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))⁻¹) := by
    have hs : f88 x = f71 x * f87 x := rfl
    rw [hs, hN2, hiv2]
  have ht2 : f89 x = Real.arctan (-(deltaX4 (x 2) (x 0) (x 1) (x 5) (x 3) (x 4)) *
      ((Real.sqrt (x 2) * ((2 : ℝ) * Real.sqrt (deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))⁻¹)) := by
    have hs : f89 x = Real.arctan (f88 x) := rfl
    rw [hs, hmu2]
  have hexc : f107 x = (25 / 13) * const1 * (((Real.sqrt (x 0) - 2) * (Real.pi / 2 + f81 x) + (Real.sqrt (x 1) - 2) * (Real.pi / 2 + f85 x) + (Real.sqrt (x 2) - 2) * (Real.pi / 2 + f89 x))) := by
    have hsc : f106 x = f104 x * f105 x := rfl
    have hcc : f107 x = f106 x * ((f97 x + f99 x) + f101 x) := rfl
    rw [hcc, hsc]
    simp only [f104, f105]
    have hm0 : f97 x = (Real.sqrt (x 0) - 2) * (Real.pi / 2 + f81 x) := by
      have hs : f97 x = f96 x * f93 x := rfl
      have hsb : f96 x = Real.sqrt (x 0) - 2 := by
        have h1 : f96 x = f75 x - f73 x := rfl
        rw [h1, hy0]
        simp only [f73]
        ring
      have hdi : f93 x = Real.pi / 2 + f81 x := by
        have h1 : f93 x = f92 x + f81 x := rfl
        rw [h1]
        simp only [f92, f91, f90]
        ring
      rw [hs, hsb, hdi]
    have hm1 : f99 x = (Real.sqrt (x 1) - 2) * (Real.pi / 2 + f85 x) := by
      have hs : f99 x = f98 x * f94 x := rfl
      have hsb : f98 x = Real.sqrt (x 1) - 2 := by
        have h1 : f98 x = f76 x - f73 x := rfl
        rw [h1, hy1]
        simp only [f73]
        ring
      have hdi : f94 x = Real.pi / 2 + f85 x := by
        have h1 : f94 x = f92 x + f85 x := rfl
        rw [h1]
        simp only [f92, f91, f90]
        ring
      rw [hs, hsb, hdi]
    have hm2 : f101 x = (Real.sqrt (x 2) - 2) * (Real.pi / 2 + f89 x) := by
      have hs : f101 x = f100 x * f95 x := rfl
      have hsb : f100 x = Real.sqrt (x 2) - 2 := by
        have h1 : f100 x = f77 x - f73 x := rfl
        rw [h1, hy2]
        simp only [f73]
        ring
      have hdi : f95 x = Real.pi / 2 + f89 x := by
        have h1 : f95 x = f92 x + f89 x := rfl
        rw [h1]
        simp only [f92, f91, f90]
        ring
      rw [hs, hsb, hdi]
    rw [hm0, hm1, hm2]
    ring
  have hmain : f111 x = (((86 : ℝ) / 125)) * f81 x + f85 x + f89 x := by
    have hs0 : f111 x = f110 x + f89 x := rfl
    have hs1 : f110 x = f109 x + f85 x := rfl
    have hsM : f109 x = f108 x * f81 x := rfl
    have hc0 : f108 x = (((86 : ℝ) / 125)) := by norm_num [f108]
    rw [hs0, hs1, hsM, hc0]
  have hshift : f117 x = (((293 : ℝ) / 625)) * Real.pi - sol0 + (((-1 : ℝ) / 125)) := by
    have hs1 : f117 x = f115 x + f116 x := rfl
    have hs2 : f115 x = f113 x - f114 x := rfl
    have hs3 : f113 x = f112 x * f90 x := rfl
    rw [hs1, hs2, hs3]
    simp only [f112, f90, f114, f116]
    ring
  have hFc : Fcert x = f119 x := rfl
  have hrt : f119 x = (f111 x + f107 x) + f117 x := rfl
  rw [hFc, hrt, hmain, hexc, hshift, ht0, ht1, ht2]
  ring

#print axioms Fcert_eq_target

end Kepler.Text.TaylorSecond.NLI6.C4652969746.C2