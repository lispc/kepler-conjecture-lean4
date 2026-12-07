/-
P2F — lane `t11-222-land-w1` (2026-12-06).

The six 755 branch function chains: `main` (407 nodes), `c234`/`c126`/`c135`
(55 each) and `s45`/`s56` (7 each), from the fleet emitter's ASTs.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.LocalAuto1
import Kepler.Text.SphereKit

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot755

open Kepler.Text

set_option autoImplicit false

namespace Fmain

/-- The main branch function chain (407 nodes; node 0 is the zero sentinel). -/
noncomputable def f0 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f1 : (Fin 6 → ℝ) → ℝ := fun _ => (((89 : ℚ) / (125 : ℕ) : ℚ) : ℝ)
noncomputable def f2 : (Fin 6 → ℝ) → ℝ := fun _ => Real.pi
noncomputable def f3 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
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
noncomputable def f34 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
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
noncomputable def f88 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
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
noncomputable def f113 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f114 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f115 : (Fin 6 → ℝ) → ℝ := fun x => f113 x * f114 x
noncomputable def f116 : (Fin 6 → ℝ) → ℝ := fun x => f115 x * f81 x
noncomputable def f117 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f116 x)
noncomputable def f118 : (Fin 6 → ℝ) → ℝ := fun x => (f117 x)⁻¹
noncomputable def f119 : (Fin 6 → ℝ) → ℝ := fun x => f112 x * f118 x
noncomputable def f120 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (f119 x)
noncomputable def f121 : (Fin 6 → ℝ) → ℝ := fun x => f90 x + f120 x
noncomputable def f122 : (Fin 6 → ℝ) → ℝ := fun x => f87 x + f121 x
noncomputable def f123 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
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
noncomputable def f148 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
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
noncomputable def f159 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f160 : (Fin 6 → ℝ) → ℝ := fun _ => const1
noncomputable def f161 : (Fin 6 → ℝ) → ℝ := fun x => f159 x + f160 x
noncomputable def f162 : (Fin 6 → ℝ) → ℝ := fun x => f158 x * f161 x
noncomputable def f163 : (Fin 6 → ℝ) → ℝ := fun _ => (((63 : ℚ) / (25 : ℕ) : ℚ) : ℝ)
noncomputable def f164 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f165 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f164 x)
noncomputable def f166 : (Fin 6 → ℝ) → ℝ := fun x => f163 x - f165 x
noncomputable def f167 : (Fin 6 → ℝ) → ℝ := fun _ => (((25 : ℚ) / (13 : ℕ) : ℚ) : ℝ)
noncomputable def f168 : (Fin 6 → ℝ) → ℝ := fun x => f166 x * f167 x
noncomputable def f169 : (Fin 6 → ℝ) → ℝ := fun x => f168 x * f87 x
noncomputable def f170 : (Fin 6 → ℝ) → ℝ := fun _ => (((63 : ℚ) / (25 : ℕ) : ℚ) : ℝ)
noncomputable def f171 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f172 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f171 x)
noncomputable def f173 : (Fin 6 → ℝ) → ℝ := fun x => f170 x - f172 x
noncomputable def f174 : (Fin 6 → ℝ) → ℝ := fun _ => (((25 : ℚ) / (13 : ℕ) : ℚ) : ℝ)
noncomputable def f175 : (Fin 6 → ℝ) → ℝ := fun x => f173 x * f174 x
noncomputable def f176 : (Fin 6 → ℝ) → ℝ := fun x => f175 x * f121 x
noncomputable def f177 : (Fin 6 → ℝ) → ℝ := fun x => f169 x + f176 x
noncomputable def f178 : (Fin 6 → ℝ) → ℝ := fun _ => (((63 : ℚ) / (25 : ℕ) : ℚ) : ℝ)
noncomputable def f179 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f180 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f179 x)
noncomputable def f181 : (Fin 6 → ℝ) → ℝ := fun x => f178 x - f180 x
noncomputable def f182 : (Fin 6 → ℝ) → ℝ := fun _ => (((25 : ℚ) / (13 : ℕ) : ℚ) : ℝ)
noncomputable def f183 : (Fin 6 → ℝ) → ℝ := fun x => f181 x * f182 x
noncomputable def f184 : (Fin 6 → ℝ) → ℝ := fun x => f183 x * f156 x
noncomputable def f185 : (Fin 6 → ℝ) → ℝ := fun x => f177 x + f184 x
noncomputable def f186 : (Fin 6 → ℝ) → ℝ := fun x => f160 x * f185 x
noncomputable def f187 : (Fin 6 → ℝ) → ℝ := fun x => f162 x - f186 x
noncomputable def f188 : (Fin 6 → ℝ) → ℝ := fun _ => (((3 : ℚ) / (250 : ℕ) : ℚ) : ℝ)
noncomputable def f189 : (Fin 6 → ℝ) → ℝ := fun _ => (((7 : ℚ) / (100 : ℕ) : ℚ) : ℝ)
noncomputable def f190 : (Fin 6 → ℝ) → ℝ := fun _ => (((63 : ℚ) / (25 : ℕ) : ℚ) : ℝ)
noncomputable def f191 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f192 : (Fin 6 → ℝ) → ℝ := fun x => f190 x - f191 x
noncomputable def f193 : (Fin 6 → ℝ) → ℝ := fun x => f189 x * f192 x
noncomputable def f194 : (Fin 6 → ℝ) → ℝ := fun x => f188 x + f193 x
noncomputable def f195 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / (100 : ℕ) : ℚ) : ℝ)
noncomputable def f196 : (Fin 6 → ℝ) → ℝ := fun _ => (((126 : ℚ) / (25 : ℕ) : ℚ) : ℝ)
noncomputable def f197 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f198 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f197 x)
noncomputable def f199 : (Fin 6 → ℝ) → ℝ := fun x => f196 x - f198 x
noncomputable def f200 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f201 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f200 x)
noncomputable def f202 : (Fin 6 → ℝ) → ℝ := fun x => f199 x - f201 x
noncomputable def f203 : (Fin 6 → ℝ) → ℝ := fun x => f195 x * f202 x
noncomputable def f204 : (Fin 6 → ℝ) → ℝ := fun x => f194 x + f203 x
noncomputable def f205 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f206 : (Fin 6 → ℝ) → ℝ := fun x => x 3
noncomputable def f207 : (Fin 6 → ℝ) → ℝ := fun x => f205 x * f206 x
noncomputable def f208 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f205 x
noncomputable def f209 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f210 : (Fin 6 → ℝ) → ℝ := fun x => f208 x + f209 x
noncomputable def f211 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f212 : (Fin 6 → ℝ) → ℝ := fun x => f210 x + f211 x
noncomputable def f213 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f206 x
noncomputable def f214 : (Fin 6 → ℝ) → ℝ := fun x => f212 x + f213 x
noncomputable def f215 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f216 : (Fin 6 → ℝ) → ℝ := fun x => f214 x + f215 x
noncomputable def f217 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f218 : (Fin 6 → ℝ) → ℝ := fun x => f216 x + f217 x
noncomputable def f219 : (Fin 6 → ℝ) → ℝ := fun x => f207 x * f218 x
noncomputable def f220 : (Fin 6 → ℝ) → ℝ := fun x => f209 x * f215 x
noncomputable def f221 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f209 x
noncomputable def f222 : (Fin 6 → ℝ) → ℝ := fun x => f205 x + f221 x
noncomputable def f223 : (Fin 6 → ℝ) → ℝ := fun x => f222 x + f211 x
noncomputable def f224 : (Fin 6 → ℝ) → ℝ := fun x => f223 x + f206 x
noncomputable def f225 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f215 x
noncomputable def f226 : (Fin 6 → ℝ) → ℝ := fun x => f224 x + f225 x
noncomputable def f227 : (Fin 6 → ℝ) → ℝ := fun x => f226 x + f217 x
noncomputable def f228 : (Fin 6 → ℝ) → ℝ := fun x => f220 x * f227 x
noncomputable def f229 : (Fin 6 → ℝ) → ℝ := fun x => f219 x + f228 x
noncomputable def f230 : (Fin 6 → ℝ) → ℝ := fun x => f211 x * f217 x
noncomputable def f231 : (Fin 6 → ℝ) → ℝ := fun x => f205 x + f209 x
noncomputable def f232 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f211 x
noncomputable def f233 : (Fin 6 → ℝ) → ℝ := fun x => f231 x + f232 x
noncomputable def f234 : (Fin 6 → ℝ) → ℝ := fun x => f233 x + f206 x
noncomputable def f235 : (Fin 6 → ℝ) → ℝ := fun x => f234 x + f215 x
noncomputable def f236 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f217 x
noncomputable def f237 : (Fin 6 → ℝ) → ℝ := fun x => f235 x + f236 x
noncomputable def f238 : (Fin 6 → ℝ) → ℝ := fun x => f230 x * f237 x
noncomputable def f239 : (Fin 6 → ℝ) → ℝ := fun x => f229 x + f238 x
noncomputable def f240 : (Fin 6 → ℝ) → ℝ := fun x => f209 x * f211 x
noncomputable def f241 : (Fin 6 → ℝ) → ℝ := fun x => f240 x * f206 x
noncomputable def f242 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f241 x
noncomputable def f243 : (Fin 6 → ℝ) → ℝ := fun x => f239 x + f242 x
noncomputable def f244 : (Fin 6 → ℝ) → ℝ := fun x => f205 x * f211 x
noncomputable def f245 : (Fin 6 → ℝ) → ℝ := fun x => f244 x * f215 x
noncomputable def f246 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f245 x
noncomputable def f247 : (Fin 6 → ℝ) → ℝ := fun x => f243 x + f246 x
noncomputable def f248 : (Fin 6 → ℝ) → ℝ := fun x => f205 x * f209 x
noncomputable def f249 : (Fin 6 → ℝ) → ℝ := fun x => f248 x * f217 x
noncomputable def f250 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f249 x
noncomputable def f251 : (Fin 6 → ℝ) → ℝ := fun x => f247 x + f250 x
noncomputable def f252 : (Fin 6 → ℝ) → ℝ := fun x => f206 x * f215 x
noncomputable def f253 : (Fin 6 → ℝ) → ℝ := fun x => f252 x * f217 x
noncomputable def f254 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f253 x
noncomputable def f255 : (Fin 6 → ℝ) → ℝ := fun x => f251 x + f254 x
noncomputable def f256 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f255 x)
noncomputable def f257 : (Fin 6 → ℝ) → ℝ := fun x => f204 x * f256 x
noncomputable def f258 : (Fin 6 → ℝ) → ℝ := fun _ => sol0
noncomputable def f259 : (Fin 6 → ℝ) → ℝ := fun x => f257 x - f258 x
noncomputable def f260 : (Fin 6 → ℝ) → ℝ := fun x => f187 x + f259 x
noncomputable def f261 : (Fin 6 → ℝ) → ℝ := fun _ => (((3 : ℚ) / (250 : ℕ) : ℚ) : ℝ)
noncomputable def f262 : (Fin 6 → ℝ) → ℝ := fun _ => (((7 : ℚ) / (100 : ℕ) : ℚ) : ℝ)
noncomputable def f263 : (Fin 6 → ℝ) → ℝ := fun _ => (((63 : ℚ) / (25 : ℕ) : ℚ) : ℝ)
noncomputable def f264 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f265 : (Fin 6 → ℝ) → ℝ := fun x => f263 x - f264 x
noncomputable def f266 : (Fin 6 → ℝ) → ℝ := fun x => f262 x * f265 x
noncomputable def f267 : (Fin 6 → ℝ) → ℝ := fun x => f261 x + f266 x
noncomputable def f268 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / (100 : ℕ) : ℚ) : ℝ)
noncomputable def f269 : (Fin 6 → ℝ) → ℝ := fun _ => (((126 : ℚ) / (25 : ℕ) : ℚ) : ℝ)
noncomputable def f270 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f271 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f270 x)
noncomputable def f272 : (Fin 6 → ℝ) → ℝ := fun x => f269 x - f271 x
noncomputable def f273 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f274 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f273 x)
noncomputable def f275 : (Fin 6 → ℝ) → ℝ := fun x => f272 x - f274 x
noncomputable def f276 : (Fin 6 → ℝ) → ℝ := fun x => f268 x * f275 x
noncomputable def f277 : (Fin 6 → ℝ) → ℝ := fun x => f267 x + f276 x
noncomputable def f278 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f279 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f280 : (Fin 6 → ℝ) → ℝ := fun x => f278 x * f279 x
noncomputable def f281 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f278 x
noncomputable def f282 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f283 : (Fin 6 → ℝ) → ℝ := fun x => f281 x + f282 x
noncomputable def f284 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f285 : (Fin 6 → ℝ) → ℝ := fun x => f283 x + f284 x
noncomputable def f286 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f279 x
noncomputable def f287 : (Fin 6 → ℝ) → ℝ := fun x => f285 x + f286 x
noncomputable def f288 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f289 : (Fin 6 → ℝ) → ℝ := fun x => f287 x + f288 x
noncomputable def f290 : (Fin 6 → ℝ) → ℝ := fun x => x 5
noncomputable def f291 : (Fin 6 → ℝ) → ℝ := fun x => f289 x + f290 x
noncomputable def f292 : (Fin 6 → ℝ) → ℝ := fun x => f280 x * f291 x
noncomputable def f293 : (Fin 6 → ℝ) → ℝ := fun x => f282 x * f288 x
noncomputable def f294 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f282 x
noncomputable def f295 : (Fin 6 → ℝ) → ℝ := fun x => f278 x + f294 x
noncomputable def f296 : (Fin 6 → ℝ) → ℝ := fun x => f295 x + f284 x
noncomputable def f297 : (Fin 6 → ℝ) → ℝ := fun x => f296 x + f279 x
noncomputable def f298 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f288 x
noncomputable def f299 : (Fin 6 → ℝ) → ℝ := fun x => f297 x + f298 x
noncomputable def f300 : (Fin 6 → ℝ) → ℝ := fun x => f299 x + f290 x
noncomputable def f301 : (Fin 6 → ℝ) → ℝ := fun x => f293 x * f300 x
noncomputable def f302 : (Fin 6 → ℝ) → ℝ := fun x => f292 x + f301 x
noncomputable def f303 : (Fin 6 → ℝ) → ℝ := fun x => f284 x * f290 x
noncomputable def f304 : (Fin 6 → ℝ) → ℝ := fun x => f278 x + f282 x
noncomputable def f305 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f284 x
noncomputable def f306 : (Fin 6 → ℝ) → ℝ := fun x => f304 x + f305 x
noncomputable def f307 : (Fin 6 → ℝ) → ℝ := fun x => f306 x + f279 x
noncomputable def f308 : (Fin 6 → ℝ) → ℝ := fun x => f307 x + f288 x
noncomputable def f309 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f290 x
noncomputable def f310 : (Fin 6 → ℝ) → ℝ := fun x => f308 x + f309 x
noncomputable def f311 : (Fin 6 → ℝ) → ℝ := fun x => f303 x * f310 x
noncomputable def f312 : (Fin 6 → ℝ) → ℝ := fun x => f302 x + f311 x
noncomputable def f313 : (Fin 6 → ℝ) → ℝ := fun x => f282 x * f284 x
noncomputable def f314 : (Fin 6 → ℝ) → ℝ := fun x => f313 x * f279 x
noncomputable def f315 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f314 x
noncomputable def f316 : (Fin 6 → ℝ) → ℝ := fun x => f312 x + f315 x
noncomputable def f317 : (Fin 6 → ℝ) → ℝ := fun x => f278 x * f284 x
noncomputable def f318 : (Fin 6 → ℝ) → ℝ := fun x => f317 x * f288 x
noncomputable def f319 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f318 x
noncomputable def f320 : (Fin 6 → ℝ) → ℝ := fun x => f316 x + f319 x
noncomputable def f321 : (Fin 6 → ℝ) → ℝ := fun x => f278 x * f282 x
noncomputable def f322 : (Fin 6 → ℝ) → ℝ := fun x => f321 x * f290 x
noncomputable def f323 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f322 x
noncomputable def f324 : (Fin 6 → ℝ) → ℝ := fun x => f320 x + f323 x
noncomputable def f325 : (Fin 6 → ℝ) → ℝ := fun x => f279 x * f288 x
noncomputable def f326 : (Fin 6 → ℝ) → ℝ := fun x => f325 x * f290 x
noncomputable def f327 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f326 x
noncomputable def f328 : (Fin 6 → ℝ) → ℝ := fun x => f324 x + f327 x
noncomputable def f329 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f328 x)
noncomputable def f330 : (Fin 6 → ℝ) → ℝ := fun x => f277 x * f329 x
noncomputable def f331 : (Fin 6 → ℝ) → ℝ := fun x => f330 x - f258 x
noncomputable def f332 : (Fin 6 → ℝ) → ℝ := fun x => f260 x + f331 x
noncomputable def f333 : (Fin 6 → ℝ) → ℝ := fun _ => (((3 : ℚ) / (250 : ℕ) : ℚ) : ℝ)
noncomputable def f334 : (Fin 6 → ℝ) → ℝ := fun _ => (((7 : ℚ) / (100 : ℕ) : ℚ) : ℝ)
noncomputable def f335 : (Fin 6 → ℝ) → ℝ := fun _ => (((63 : ℚ) / (25 : ℕ) : ℚ) : ℝ)
noncomputable def f336 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f337 : (Fin 6 → ℝ) → ℝ := fun x => f335 x - f336 x
noncomputable def f338 : (Fin 6 → ℝ) → ℝ := fun x => f334 x * f337 x
noncomputable def f339 : (Fin 6 → ℝ) → ℝ := fun x => f333 x + f338 x
noncomputable def f340 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / (100 : ℕ) : ℚ) : ℝ)
noncomputable def f341 : (Fin 6 → ℝ) → ℝ := fun _ => (((126 : ℚ) / (25 : ℕ) : ℚ) : ℝ)
noncomputable def f342 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f343 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f342 x)
noncomputable def f344 : (Fin 6 → ℝ) → ℝ := fun x => f341 x - f343 x
noncomputable def f345 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f346 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f345 x)
noncomputable def f347 : (Fin 6 → ℝ) → ℝ := fun x => f344 x - f346 x
noncomputable def f348 : (Fin 6 → ℝ) → ℝ := fun x => f340 x * f347 x
noncomputable def f349 : (Fin 6 → ℝ) → ℝ := fun x => f339 x + f348 x
noncomputable def f350 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f351 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f352 : (Fin 6 → ℝ) → ℝ := fun x => f350 x * f351 x
noncomputable def f353 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f350 x
noncomputable def f354 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f355 : (Fin 6 → ℝ) → ℝ := fun x => f353 x + f354 x
noncomputable def f356 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f357 : (Fin 6 → ℝ) → ℝ := fun x => f355 x + f356 x
noncomputable def f358 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f351 x
noncomputable def f359 : (Fin 6 → ℝ) → ℝ := fun x => f357 x + f358 x
noncomputable def f360 : (Fin 6 → ℝ) → ℝ := fun x => x 4
noncomputable def f361 : (Fin 6 → ℝ) → ℝ := fun x => f359 x + f360 x
noncomputable def f362 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f363 : (Fin 6 → ℝ) → ℝ := fun x => f361 x + f362 x
noncomputable def f364 : (Fin 6 → ℝ) → ℝ := fun x => f352 x * f363 x
noncomputable def f365 : (Fin 6 → ℝ) → ℝ := fun x => f354 x * f360 x
noncomputable def f366 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f354 x
noncomputable def f367 : (Fin 6 → ℝ) → ℝ := fun x => f350 x + f366 x
noncomputable def f368 : (Fin 6 → ℝ) → ℝ := fun x => f367 x + f356 x
noncomputable def f369 : (Fin 6 → ℝ) → ℝ := fun x => f368 x + f351 x
noncomputable def f370 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f360 x
noncomputable def f371 : (Fin 6 → ℝ) → ℝ := fun x => f369 x + f370 x
noncomputable def f372 : (Fin 6 → ℝ) → ℝ := fun x => f371 x + f362 x
noncomputable def f373 : (Fin 6 → ℝ) → ℝ := fun x => f365 x * f372 x
noncomputable def f374 : (Fin 6 → ℝ) → ℝ := fun x => f364 x + f373 x
noncomputable def f375 : (Fin 6 → ℝ) → ℝ := fun x => f356 x * f362 x
noncomputable def f376 : (Fin 6 → ℝ) → ℝ := fun x => f350 x + f354 x
noncomputable def f377 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f356 x
noncomputable def f378 : (Fin 6 → ℝ) → ℝ := fun x => f376 x + f377 x
noncomputable def f379 : (Fin 6 → ℝ) → ℝ := fun x => f378 x + f351 x
noncomputable def f380 : (Fin 6 → ℝ) → ℝ := fun x => f379 x + f360 x
noncomputable def f381 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f362 x
noncomputable def f382 : (Fin 6 → ℝ) → ℝ := fun x => f380 x + f381 x
noncomputable def f383 : (Fin 6 → ℝ) → ℝ := fun x => f375 x * f382 x
noncomputable def f384 : (Fin 6 → ℝ) → ℝ := fun x => f374 x + f383 x
noncomputable def f385 : (Fin 6 → ℝ) → ℝ := fun x => f354 x * f356 x
noncomputable def f386 : (Fin 6 → ℝ) → ℝ := fun x => f385 x * f351 x
noncomputable def f387 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f386 x
noncomputable def f388 : (Fin 6 → ℝ) → ℝ := fun x => f384 x + f387 x
noncomputable def f389 : (Fin 6 → ℝ) → ℝ := fun x => f350 x * f356 x
noncomputable def f390 : (Fin 6 → ℝ) → ℝ := fun x => f389 x * f360 x
noncomputable def f391 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f390 x
noncomputable def f392 : (Fin 6 → ℝ) → ℝ := fun x => f388 x + f391 x
noncomputable def f393 : (Fin 6 → ℝ) → ℝ := fun x => f350 x * f354 x
noncomputable def f394 : (Fin 6 → ℝ) → ℝ := fun x => f393 x * f362 x
noncomputable def f395 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f394 x
noncomputable def f396 : (Fin 6 → ℝ) → ℝ := fun x => f392 x + f395 x
noncomputable def f397 : (Fin 6 → ℝ) → ℝ := fun x => f351 x * f360 x
noncomputable def f398 : (Fin 6 → ℝ) → ℝ := fun x => f397 x * f362 x
noncomputable def f399 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f398 x
noncomputable def f400 : (Fin 6 → ℝ) → ℝ := fun x => f396 x + f399 x
noncomputable def f401 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f400 x)
noncomputable def f402 : (Fin 6 → ℝ) → ℝ := fun x => f349 x * f401 x
noncomputable def f403 : (Fin 6 → ℝ) → ℝ := fun x => f402 x - f258 x
noncomputable def f404 : (Fin 6 → ℝ) → ℝ := fun x => f332 x + f403 x
noncomputable def f405 : (Fin 6 → ℝ) → ℝ := fun x => f1 x - f404 x
noncomputable def f406 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f405 x

/-- The main certificate root. -/
noncomputable def Fcert : (Fin 6 → ℝ) → ℝ := f406

end Fmain

namespace Fc234

/-- The c234 branch function chain (55 nodes; node 0 is the zero sentinel). -/
noncomputable def f0 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f1 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f2 : (Fin 6 → ℝ) → ℝ := fun x => x 3
noncomputable def f3 : (Fin 6 → ℝ) → ℝ := fun x => f1 x * f2 x
noncomputable def f4 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f1 x
noncomputable def f5 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f6 : (Fin 6 → ℝ) → ℝ := fun x => f4 x + f5 x
noncomputable def f7 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f8 : (Fin 6 → ℝ) → ℝ := fun x => f6 x + f7 x
noncomputable def f9 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f2 x
noncomputable def f10 : (Fin 6 → ℝ) → ℝ := fun x => f8 x + f9 x
noncomputable def f11 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f12 : (Fin 6 → ℝ) → ℝ := fun x => f10 x + f11 x
noncomputable def f13 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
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
noncomputable def f52 : (Fin 6 → ℝ) → ℝ := fun _ => (((100 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f53 : (Fin 6 → ℝ) → ℝ := fun x => f51 x - f52 x
noncomputable def f54 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f53 x

/-- The c234 certificate root. -/
noncomputable def Fcert : (Fin 6 → ℝ) → ℝ := f54

end Fc234

namespace Fc126

/-- The c126 branch function chain (55 nodes; node 0 is the zero sentinel). -/
noncomputable def f0 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f1 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f2 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f3 : (Fin 6 → ℝ) → ℝ := fun x => f1 x * f2 x
noncomputable def f4 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f1 x
noncomputable def f5 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f6 : (Fin 6 → ℝ) → ℝ := fun x => f4 x + f5 x
noncomputable def f7 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f8 : (Fin 6 → ℝ) → ℝ := fun x => f6 x + f7 x
noncomputable def f9 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f2 x
noncomputable def f10 : (Fin 6 → ℝ) → ℝ := fun x => f8 x + f9 x
noncomputable def f11 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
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
noncomputable def f52 : (Fin 6 → ℝ) → ℝ := fun _ => (((100 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f53 : (Fin 6 → ℝ) → ℝ := fun x => f51 x - f52 x
noncomputable def f54 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f53 x

/-- The c126 certificate root. -/
noncomputable def Fcert : (Fin 6 → ℝ) → ℝ := f54

end Fc126

namespace Fc135

/-- The c135 branch function chain (55 nodes; node 0 is the zero sentinel). -/
noncomputable def f0 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f1 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f2 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f3 : (Fin 6 → ℝ) → ℝ := fun x => f1 x * f2 x
noncomputable def f4 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f1 x
noncomputable def f5 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f6 : (Fin 6 → ℝ) → ℝ := fun x => f4 x + f5 x
noncomputable def f7 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f8 : (Fin 6 → ℝ) → ℝ := fun x => f6 x + f7 x
noncomputable def f9 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f2 x
noncomputable def f10 : (Fin 6 → ℝ) → ℝ := fun x => f8 x + f9 x
noncomputable def f11 : (Fin 6 → ℝ) → ℝ := fun x => x 4
noncomputable def f12 : (Fin 6 → ℝ) → ℝ := fun x => f10 x + f11 x
noncomputable def f13 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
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
noncomputable def f52 : (Fin 6 → ℝ) → ℝ := fun _ => (((100 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f53 : (Fin 6 → ℝ) → ℝ := fun x => f51 x - f52 x
noncomputable def f54 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f53 x

/-- The c135 certificate root. -/
noncomputable def Fcert : (Fin 6 → ℝ) → ℝ := f54

end Fc135

namespace Fs45

/-- The s45 branch function chain (7 nodes; node 0 is the zero sentinel). -/
noncomputable def f0 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f1 : (Fin 6 → ℝ) → ℝ := fun x => x 5
noncomputable def f2 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f1 x)
noncomputable def f3 : (Fin 6 → ℝ) → ℝ := fun x => x 3
noncomputable def f4 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f3 x)
noncomputable def f5 : (Fin 6 → ℝ) → ℝ := fun x => f2 x - f4 x
noncomputable def f6 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f5 x

/-- The s45 certificate root. -/
noncomputable def Fcert : (Fin 6 → ℝ) → ℝ := f6

end Fs45

namespace Fs56

/-- The s56 branch function chain (7 nodes; node 0 is the zero sentinel). -/
noncomputable def f0 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / (1 : ℕ) : ℚ) : ℝ)
noncomputable def f1 : (Fin 6 → ℝ) → ℝ := fun x => x 4
noncomputable def f2 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f1 x)
noncomputable def f3 : (Fin 6 → ℝ) → ℝ := fun x => x 5
noncomputable def f4 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f3 x)
noncomputable def f5 : (Fin 6 → ℝ) → ℝ := fun x => f2 x - f4 x
noncomputable def f6 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f5 x

/-- The s56 certificate root. -/
noncomputable def Fcert : (Fin 6 → ℝ) → ℝ := f6

end Fs56

end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
