/-
Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1.D — lane `lp350-routeB-w1` (2026-12-10).
Step 2 semi-factored dF/dy1 193-node y-space DAG (1 sqrt, 1 atan, orig-only).
Trust: standard three only; zero new axioms.
-/
import Kepler.Text.SphereKit
import Kepler.Text.TaylorSecond.NLI6.Taum350B.Base

namespace Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1

open Kepler.Text
open Kepler.Text.TaylorSecond.NLI6.Taum350B (dy1Target dyN5 dyN6 dyP dyZ4 dyZ5 dyZ6)
set_option autoImplicit false

noncomputable def f0 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f1 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f2 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f3 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f4 : (Fin 6 → ℝ) → ℝ := fun x => x 3
noncomputable def f5 : (Fin 6 → ℝ) → ℝ := fun x => x 4
noncomputable def f6 : (Fin 6 → ℝ) → ℝ := fun x => x 5
noncomputable def f7 : (Fin 6 → ℝ) → ℝ := fun x => f1 x * f1 x
noncomputable def f8 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f2 x
noncomputable def f9 : (Fin 6 → ℝ) → ℝ := fun x => f3 x * f3 x
noncomputable def f10 : (Fin 6 → ℝ) → ℝ := fun x => f4 x * f4 x
noncomputable def f11 : (Fin 6 → ℝ) → ℝ := fun x => f5 x * f5 x
noncomputable def f12 : (Fin 6 → ℝ) → ℝ := fun x => f6 x * f6 x
noncomputable def f13 : (Fin 6 → ℝ) → ℝ := fun x => f7 x * f10 x
noncomputable def f14 : (Fin 6 → ℝ) → ℝ := fun x => f8 x * f11 x
noncomputable def f15 : (Fin 6 → ℝ) → ℝ := fun x => f9 x * f12 x
noncomputable def f16 : (Fin 6 → ℝ) → ℝ := fun x => f8 x * f9 x
noncomputable def f17 : (Fin 6 → ℝ) → ℝ := fun x => f7 x * f9 x
noncomputable def f18 : (Fin 6 → ℝ) → ℝ := fun x => f7 x * f8 x
noncomputable def f19 : (Fin 6 → ℝ) → ℝ := fun x => f11 x * f12 x
noncomputable def f20 : (Fin 6 → ℝ) → ℝ := fun x => f10 x * f12 x
noncomputable def f21 : (Fin 6 → ℝ) → ℝ := fun x => f10 x * f11 x
noncomputable def f22 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f7 x
noncomputable def f23 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f8 x
noncomputable def f24 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f9 x
noncomputable def f25 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f10 x
noncomputable def f26 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f11 x
noncomputable def f27 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f12 x
noncomputable def f28 : (Fin 6 → ℝ) → ℝ := fun x => f22 x + f8 x
noncomputable def f29 : (Fin 6 → ℝ) → ℝ := fun x => f28 x + f9 x
noncomputable def f30 : (Fin 6 → ℝ) → ℝ := fun x => f29 x + f25 x
noncomputable def f31 : (Fin 6 → ℝ) → ℝ := fun x => f30 x + f11 x
noncomputable def f32 : (Fin 6 → ℝ) → ℝ := fun x => f31 x + f12 x
noncomputable def f33 : (Fin 6 → ℝ) → ℝ := fun x => f7 x + f23 x
noncomputable def f34 : (Fin 6 → ℝ) → ℝ := fun x => f33 x + f9 x
noncomputable def f35 : (Fin 6 → ℝ) → ℝ := fun x => f34 x + f10 x
noncomputable def f36 : (Fin 6 → ℝ) → ℝ := fun x => f35 x + f26 x
noncomputable def f37 : (Fin 6 → ℝ) → ℝ := fun x => f36 x + f12 x
noncomputable def f38 : (Fin 6 → ℝ) → ℝ := fun x => f7 x + f8 x
noncomputable def f39 : (Fin 6 → ℝ) → ℝ := fun x => f38 x + f24 x
noncomputable def f40 : (Fin 6 → ℝ) → ℝ := fun x => f39 x + f10 x
noncomputable def f41 : (Fin 6 → ℝ) → ℝ := fun x => f40 x + f11 x
noncomputable def f42 : (Fin 6 → ℝ) → ℝ := fun x => f41 x + f27 x
noncomputable def f43 : (Fin 6 → ℝ) → ℝ := fun x => f13 x * f32 x
noncomputable def f44 : (Fin 6 → ℝ) → ℝ := fun x => f14 x * f37 x
noncomputable def f45 : (Fin 6 → ℝ) → ℝ := fun x => f15 x * f42 x
noncomputable def f46 : (Fin 6 → ℝ) → ℝ := fun x => f16 x * f10 x
noncomputable def f47 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f46 x
noncomputable def f48 : (Fin 6 → ℝ) → ℝ := fun x => f17 x * f11 x
noncomputable def f49 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f48 x
noncomputable def f50 : (Fin 6 → ℝ) → ℝ := fun x => f18 x * f12 x
noncomputable def f51 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f50 x
noncomputable def f52 : (Fin 6 → ℝ) → ℝ := fun x => f21 x * f12 x
noncomputable def f53 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f52 x
noncomputable def f54 : (Fin 6 → ℝ) → ℝ := fun x => f43 x + f44 x
noncomputable def f55 : (Fin 6 → ℝ) → ℝ := fun x => f54 x + f45 x
noncomputable def f56 : (Fin 6 → ℝ) → ℝ := fun x => f55 x + f47 x
noncomputable def f57 : (Fin 6 → ℝ) → ℝ := fun x => f56 x + f49 x
noncomputable def f58 : (Fin 6 → ℝ) → ℝ := fun x => f57 x + f51 x
noncomputable def f59 : (Fin 6 → ℝ) → ℝ := fun x => f58 x + f53 x
noncomputable def f60 : (Fin 6 → ℝ) → ℝ := fun x => f16 x + f13 x
noncomputable def f61 : (Fin 6 → ℝ) → ℝ := fun x => f60 x + f19 x
noncomputable def f62 : (Fin 6 → ℝ) → ℝ := fun x => f7 x * f32 x
noncomputable def f63 : (Fin 6 → ℝ) → ℝ := fun x => f14 x + f15 x
noncomputable def f64 : (Fin 6 → ℝ) → ℝ := fun x => f63 x + f62 x
noncomputable def f65 : (Fin 6 → ℝ) → ℝ := fun x => f61 x - f64 x
noncomputable def f66 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f59 x)
noncomputable def f67 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f68 : (Fin 6 → ℝ) → ℝ := fun x => f1 x * f67 x
noncomputable def f69 : (Fin 6 → ℝ) → ℝ := fun x => f68 x * f66 x
noncomputable def f70 : (Fin 6 → ℝ) → ℝ := fun x => (f69 x)⁻¹
noncomputable def f71 : (Fin 6 → ℝ) → ℝ := fun x => f65 x * f70 x
noncomputable def f72 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f73 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (f71 x)
noncomputable def f74 : (Fin 6 → ℝ) → ℝ := fun _ => Real.pi
noncomputable def f75 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / 2 : ℚ) : ℝ)
noncomputable def f76 : (Fin 6 → ℝ) → ℝ := fun x => f75 x * f74 x
noncomputable def f77 : (Fin 6 → ℝ) → ℝ := fun x => f76 x + f73 x
noncomputable def f78 : (Fin 6 → ℝ) → ℝ := fun _ => const1
noncomputable def f79 : (Fin 6 → ℝ) → ℝ := fun _ => (((25 : ℚ) / 13 : ℚ) : ℝ)
noncomputable def f80 : (Fin 6 → ℝ) → ℝ := fun x => f79 x * f78 x
noncomputable def f81 : (Fin 6 → ℝ) → ℝ := fun x => f80 x * f77 x
noncomputable def f82 : (Fin 6 → ℝ) → ℝ := fun x => f1 x - f67 x
noncomputable def f83 : (Fin 6 → ℝ) → ℝ := fun x => f80 x * f82 x
noncomputable def f84 : (Fin 6 → ℝ) → ℝ := fun x => f72 x + f83 x
noncomputable def f85 : (Fin 6 → ℝ) → ℝ := fun _ => (((7573 : ℚ) / 10000 : ℚ) : ℝ)
noncomputable def f86 : (Fin 6 → ℝ) → ℝ := fun x => f84 x + f85 x
noncomputable def f87 : (Fin 6 → ℝ) → ℝ := fun x => f2 x - f67 x
noncomputable def f88 : (Fin 6 → ℝ) → ℝ := fun x => f80 x * f87 x
noncomputable def f89 : (Fin 6 → ℝ) → ℝ := fun x => f72 x + f88 x
noncomputable def f90 : (Fin 6 → ℝ) → ℝ := fun x => f3 x - f67 x
noncomputable def f91 : (Fin 6 → ℝ) → ℝ := fun x => f80 x * f90 x
noncomputable def f92 : (Fin 6 → ℝ) → ℝ := fun x => f72 x + f91 x
noncomputable def f93 : (Fin 6 → ℝ) → ℝ := fun x => f1 x * f2 x
noncomputable def f94 : (Fin 6 → ℝ) → ℝ := fun x => f93 x * f3 x
noncomputable def f95 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f96 : (Fin 6 → ℝ) → ℝ := fun x => f2 x - f3 x
noncomputable def f97 : (Fin 6 → ℝ) → ℝ := fun x => f1 x - f3 x
noncomputable def f98 : (Fin 6 → ℝ) → ℝ := fun x => f1 x - f2 x
noncomputable def f99 : (Fin 6 → ℝ) → ℝ := fun x => f95 x * f1 x
noncomputable def f100 : (Fin 6 → ℝ) → ℝ := fun x => f96 x * f96 x
noncomputable def f101 : (Fin 6 → ℝ) → ℝ := fun x => f10 x - f100 x
noncomputable def f102 : (Fin 6 → ℝ) → ℝ := fun x => f99 x * f101 x
noncomputable def f103 : (Fin 6 → ℝ) → ℝ := fun x => f95 x * f2 x
noncomputable def f104 : (Fin 6 → ℝ) → ℝ := fun x => f97 x * f97 x
noncomputable def f105 : (Fin 6 → ℝ) → ℝ := fun x => f11 x - f104 x
noncomputable def f106 : (Fin 6 → ℝ) → ℝ := fun x => f103 x * f105 x
noncomputable def f107 : (Fin 6 → ℝ) → ℝ := fun x => f95 x * f3 x
noncomputable def f108 : (Fin 6 → ℝ) → ℝ := fun x => f98 x * f98 x
noncomputable def f109 : (Fin 6 → ℝ) → ℝ := fun x => f12 x - f108 x
noncomputable def f110 : (Fin 6 → ℝ) → ℝ := fun x => f107 x * f109 x
noncomputable def f111 : (Fin 6 → ℝ) → ℝ := fun _ => (((8 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f112 : (Fin 6 → ℝ) → ℝ := fun x => f111 x * f94 x
noncomputable def f113 : (Fin 6 → ℝ) → ℝ := fun _ => (((16 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f114 : (Fin 6 → ℝ) → ℝ := fun x => f113 x * f94 x
noncomputable def f115 : (Fin 6 → ℝ) → ℝ := fun x => f114 x * f89 x
noncomputable def f116 : (Fin 6 → ℝ) → ℝ := fun x => f110 x - f112 x
noncomputable def f117 : (Fin 6 → ℝ) → ℝ := fun x => f116 x * f92 x
noncomputable def f118 : (Fin 6 → ℝ) → ℝ := fun x => f102 x - f112 x
noncomputable def f119 : (Fin 6 → ℝ) → ℝ := fun x => f118 x * f86 x
noncomputable def f120 : (Fin 6 → ℝ) → ℝ := fun x => f115 x + f117 x
noncomputable def f121 : (Fin 6 → ℝ) → ℝ := fun x => f120 x + f119 x
noncomputable def f122 : (Fin 6 → ℝ) → ℝ := fun x => f106 x * f121 x
noncomputable def f123 : (Fin 6 → ℝ) → ℝ := fun x => f106 x * f106 x
noncomputable def f124 : (Fin 6 → ℝ) → ℝ := fun x => f89 x * f123 x
noncomputable def f125 : (Fin 6 → ℝ) → ℝ := fun x => f110 x - f102 x
noncomputable def f126 : (Fin 6 → ℝ) → ℝ := fun x => f112 x * f125 x
noncomputable def f127 : (Fin 6 → ℝ) → ℝ := fun x => f92 x - f86 x
noncomputable def f128 : (Fin 6 → ℝ) → ℝ := fun x => f126 x * f127 x
noncomputable def f129 : (Fin 6 → ℝ) → ℝ := fun x => f124 x + f128 x
noncomputable def f130 : (Fin 6 → ℝ) → ℝ := fun x => f122 x - f129 x
noncomputable def f131 : (Fin 6 → ℝ) → ℝ := fun x => f114 x * f92 x
noncomputable def f132 : (Fin 6 → ℝ) → ℝ := fun x => f106 x - f112 x
noncomputable def f133 : (Fin 6 → ℝ) → ℝ := fun x => f132 x * f89 x
noncomputable def f134 : (Fin 6 → ℝ) → ℝ := fun x => f131 x + f119 x
noncomputable def f135 : (Fin 6 → ℝ) → ℝ := fun x => f134 x + f133 x
noncomputable def f136 : (Fin 6 → ℝ) → ℝ := fun x => f110 x * f135 x
noncomputable def f137 : (Fin 6 → ℝ) → ℝ := fun x => f110 x * f110 x
noncomputable def f138 : (Fin 6 → ℝ) → ℝ := fun x => f92 x * f137 x
noncomputable def f139 : (Fin 6 → ℝ) → ℝ := fun x => f102 x - f106 x
noncomputable def f140 : (Fin 6 → ℝ) → ℝ := fun x => f112 x * f139 x
noncomputable def f141 : (Fin 6 → ℝ) → ℝ := fun x => f86 x - f89 x
noncomputable def f142 : (Fin 6 → ℝ) → ℝ := fun x => f140 x * f141 x
noncomputable def f143 : (Fin 6 → ℝ) → ℝ := fun x => f138 x + f142 x
noncomputable def f144 : (Fin 6 → ℝ) → ℝ := fun x => f136 x - f143 x
noncomputable def f145 : (Fin 6 → ℝ) → ℝ := fun x => f7 x * f7 x
noncomputable def f146 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f145 x
noncomputable def f147 : (Fin 6 → ℝ) → ℝ := fun x => f9 x * f9 x
noncomputable def f148 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f147 x
noncomputable def f149 : (Fin 6 → ℝ) → ℝ := fun x => f11 x * f11 x
noncomputable def f150 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f149 x
noncomputable def f151 : (Fin 6 → ℝ) → ℝ := fun x => f7 x * f11 x
noncomputable def f152 : (Fin 6 → ℝ) → ℝ := fun x => f67 x * f151 x
noncomputable def f153 : (Fin 6 → ℝ) → ℝ := fun x => f67 x * f17 x
noncomputable def f154 : (Fin 6 → ℝ) → ℝ := fun x => f9 x * f11 x
noncomputable def f155 : (Fin 6 → ℝ) → ℝ := fun x => f67 x * f154 x
noncomputable def f156 : (Fin 6 → ℝ) → ℝ := fun x => f146 x + f148 x
noncomputable def f157 : (Fin 6 → ℝ) → ℝ := fun x => f156 x + f150 x
noncomputable def f158 : (Fin 6 → ℝ) → ℝ := fun x => f157 x + f152 x
noncomputable def f159 : (Fin 6 → ℝ) → ℝ := fun x => f158 x + f153 x
noncomputable def f160 : (Fin 6 → ℝ) → ℝ := fun x => f159 x + f155 x
noncomputable def f161 : (Fin 6 → ℝ) → ℝ := fun x => f8 x * f8 x
noncomputable def f162 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f161 x
noncomputable def f163 : (Fin 6 → ℝ) → ℝ := fun x => f12 x * f12 x
noncomputable def f164 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f163 x
noncomputable def f165 : (Fin 6 → ℝ) → ℝ := fun x => f7 x * f12 x
noncomputable def f166 : (Fin 6 → ℝ) → ℝ := fun x => f67 x * f165 x
noncomputable def f167 : (Fin 6 → ℝ) → ℝ := fun x => f67 x * f18 x
noncomputable def f168 : (Fin 6 → ℝ) → ℝ := fun x => f8 x * f12 x
noncomputable def f169 : (Fin 6 → ℝ) → ℝ := fun x => f67 x * f168 x
noncomputable def f170 : (Fin 6 → ℝ) → ℝ := fun x => f146 x + f162 x
noncomputable def f171 : (Fin 6 → ℝ) → ℝ := fun x => f170 x + f164 x
noncomputable def f172 : (Fin 6 → ℝ) → ℝ := fun x => f171 x + f166 x
noncomputable def f173 : (Fin 6 → ℝ) → ℝ := fun x => f172 x + f167 x
noncomputable def f174 : (Fin 6 → ℝ) → ℝ := fun x => f173 x + f169 x
noncomputable def f175 : (Fin 6 → ℝ) → ℝ := fun x => f7 x - f9 x
noncomputable def f176 : (Fin 6 → ℝ) → ℝ := fun x => f175 x + f11 x
noncomputable def f177 : (Fin 6 → ℝ) → ℝ := fun x => f130 x * f176 x
noncomputable def f178 : (Fin 6 → ℝ) → ℝ := fun x => f7 x - f8 x
noncomputable def f179 : (Fin 6 → ℝ) → ℝ := fun x => f178 x + f12 x
noncomputable def f180 : (Fin 6 → ℝ) → ℝ := fun x => f144 x * f179 x
noncomputable def f181 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f160 x
noncomputable def f182 : (Fin 6 → ℝ) → ℝ := fun x => (f181 x)⁻¹
noncomputable def f183 : (Fin 6 → ℝ) → ℝ := fun x => f177 x * f182 x
noncomputable def f184 : (Fin 6 → ℝ) → ℝ := fun x => f3 x * f174 x
noncomputable def f185 : (Fin 6 → ℝ) → ℝ := fun x => (f184 x)⁻¹
noncomputable def f186 : (Fin 6 → ℝ) → ℝ := fun x => f180 x * f185 x
noncomputable def f187 : (Fin 6 → ℝ) → ℝ := fun x => f113 x * f1 x
noncomputable def f188 : (Fin 6 → ℝ) → ℝ := fun x => f187 x * f66 x
noncomputable def f189 : (Fin 6 → ℝ) → ℝ := fun x => (f188 x)⁻¹
noncomputable def f190 : (Fin 6 → ℝ) → ℝ := fun x => f183 x + f186 x
noncomputable def f191 : (Fin 6 → ℝ) → ℝ := fun x => f189 x * f190 x
noncomputable def f192 : (Fin 6 → ℝ) → ℝ := fun x => f81 x - f191 x

noncomputable def Dcert : (Fin 6 → ℝ) → ℝ := f192

set_option maxHeartbeats 4000000 in
theorem Dcert_eq_target : Dcert = dy1Target := by
  funext y
  unfold dy1Target
  have hD : f59 y = deltaX (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 * y 4) (y 5 * y 5) := by
    simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, f54, f55, f56, f57, f58, f59]
    unfold deltaX; ring
  have hN4 : f65 y = -(deltaX4 (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 * y 4) (y 5 * y 5)) := by
    simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, f54, f55, f56, f57, f58, f59, f60, f61, f62, f63, f64, f65]
    unfold deltaX4; ring
  have hsD : f66 y = Real.sqrt (deltaX (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 * y 4) (y 5 * y 5)) := by
    show Real.sqrt (f59 y) = _; rw [hD]
  have hA1 : f71 y = -(deltaX4 (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 * y 4) (y 5 * y 5)) *
      ((y 0 * 2 * Real.sqrt (deltaX (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 * y 4) (y 5 * y 5)))⁻¹) := by
    simp only [f71, f70, f69, f68, f1, f67]
    rw [hN4, hsD]; norm_num
  have hdih1 : f77 y = Real.pi / 2 + Real.arctan (-(deltaX4 (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 * y 4) (y 5 * y 5)) *
      ((y 0 * 2 * Real.sqrt (deltaX (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 * y 4) (y 5 * y 5)))⁻¹)) := by
    simp only [f77, f76, f75, f74, f73]
    rw [hA1]; norm_num; ring
  have hR0 : rho (y 0) = 1 + (25 / 13) * const1 * (y 0 - 2) := Kepler.Nli.Kc.rho_eq _
  have hR1 : rho (y 1) = 1 + (25 / 13) * const1 * (y 1 - 2) := Kepler.Nli.Kc.rho_eq _
  have hR2 : rho (y 2) = 1 + (25 / 13) * const1 * (y 2 - 2) := Kepler.Nli.Kc.rho_eq _
  have hN5 : f130 y = dyN5 y := by
    unfold dyN5 dyP dyZ4 dyZ5 dyZ6
    simp only [f1, f2, f3, f4, f5, f6, f10, f11, f12, f67, f72, f78, f79, f80, f82, f83, f84, f85, f86, f87, f88, f89, f90, f91, f92, f93, f94, f95, f96, f97, f98, f99, f100, f101, f102, f103, f104, f105, f106, f107, f108, f109, f110, f111, f112, f113, f114, f115, f116, f117, f118, f119, f120, f121, f122, f123, f124, f125, f126, f127, f128, f129, f130, hR0, hR1, hR2]
    ring
  have hN6 : f144 y = dyN6 y := by
    unfold dyN6 dyP dyZ4 dyZ5 dyZ6
    simp only [f1, f2, f3, f4, f5, f6, f10, f11, f12, f67, f72, f78, f79, f80, f82, f83, f84, f85, f86, f87, f88, f89, f90, f91, f92, f93, f94, f95, f96, f97, f98, f99, f100, f101, f102, f103, f104, f105, f106, f107, f108, f109, f110, f111, f112, f113, f114, f118, f119, f131, f132, f133, f134, f135, f136, f137, f138, f139, f140, f141, f142, f143, f144, hR0, hR1, hR2]
    ring
  have hu5 : f160 y = upsX (y 0 * y 0) (y 2 * y 2) (y 4 * y 4) := by
    unfold upsX
    simp only [f0, f1, f3, f5, f7, f9, f11, f17, f67, f145, f146, f147, f148, f149, f150, f151, f152, f153, f154, f155, f156, f157, f158, f159, f160]
    ring
  have hu6 : f174 y = upsX (y 0 * y 0) (y 1 * y 1) (y 5 * y 5) := by
    unfold upsX
    simp only [f0, f1, f2, f6, f7, f8, f12, f18, f67, f145, f146, f161, f162, f163, f164, f165, f166, f167, f168, f169, f170, f171, f172, f173, f174]
    ring
  simp only [Dcert, f1, f2, f3, f5, f6, f7, f8, f9, f11, f12, f78, f79, f80, f81, f113, f175, f176, f177, f178, f179, f180, f181, f182, f183, f184, f185, f186, f187, f188, f189, f190, f191, f192]
  rw [hsD, hdih1, hN5, hN6, hu5, hu6]
  norm_num

#print axioms Dcert_eq_target
end Kepler.Text.TaylorSecond.NLI6.Taum350B.DY1
