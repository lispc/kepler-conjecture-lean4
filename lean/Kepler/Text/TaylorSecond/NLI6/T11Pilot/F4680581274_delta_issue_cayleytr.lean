/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.F4680581274_delta_issue_cayleytr — lane `t11-cayley-geom-land-w1` (2026-12-01).

F-chain(s) and algebraic bridges for T11 B-farm entry `4680581274_delta_issue_cayleytr` (1 disjunct target(s)).
Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option` beyond `autoImplicit false`.
-/

import Kepler.Text.LocalAuto1
import Kepler.Text.SphereKit

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace F4680581274_delta_issue_cayleytr

open Kepler.Text

set_option autoImplicit false

/-- Target function for disjunct 0: `target - 0.0`. -/
noncomputable def targetFun0 (x : Fin 6 → ℝ) : ℝ :=
  (2 : ℝ) * upsX (x 1) (x 2) (x 3) * (90601 / 10000) + cayleytr_t11 (x 2) (x 1) (x 0) (x 4) (x 3) (4 : ℝ) (4 : ℝ) (4 : ℝ) (90601 / 10000) (0 : ℝ)

/-! ## Disjunct 0 f-chain (162 nodes; patterns [''] share topology) -/

namespace D0

noncomputable def f0 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f1 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f2 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f3 : (Fin 6 → ℝ) → ℝ := fun x => x 1
noncomputable def f4 : (Fin 6 → ℝ) → ℝ := fun x => f3 x * f3 x
noncomputable def f5 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f4 x
noncomputable def f6 : (Fin 6 → ℝ) → ℝ := fun x => x 2
noncomputable def f7 : (Fin 6 → ℝ) → ℝ := fun x => f6 x * f6 x
noncomputable def f8 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f7 x
noncomputable def f9 : (Fin 6 → ℝ) → ℝ := fun x => f5 x + f8 x
noncomputable def f10 : (Fin 6 → ℝ) → ℝ := fun x => x 3
noncomputable def f11 : (Fin 6 → ℝ) → ℝ := fun x => f10 x * f10 x
noncomputable def f12 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f11 x
noncomputable def f13 : (Fin 6 → ℝ) → ℝ := fun x => f9 x + f12 x
noncomputable def f14 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f3 x
noncomputable def f15 : (Fin 6 → ℝ) → ℝ := fun x => f14 x * f10 x
noncomputable def f16 : (Fin 6 → ℝ) → ℝ := fun x => f13 x + f15 x
noncomputable def f17 : (Fin 6 → ℝ) → ℝ := fun x => f14 x * f6 x
noncomputable def f18 : (Fin 6 → ℝ) → ℝ := fun x => f16 x + f17 x
noncomputable def f19 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f6 x
noncomputable def f20 : (Fin 6 → ℝ) → ℝ := fun x => f19 x * f10 x
noncomputable def f21 : (Fin 6 → ℝ) → ℝ := fun x => f18 x + f20 x
noncomputable def f22 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f21 x
noncomputable def f23 : (Fin 6 → ℝ) → ℝ := fun _ => (((90601 : ℚ) / 10000 : ℚ) : ℝ)
noncomputable def f24 : (Fin 6 → ℝ) → ℝ := fun x => f22 x * f23 x
noncomputable def f25 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f10 x
noncomputable def f26 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f27 : (Fin 6 → ℝ) → ℝ := fun x => f25 x * f26 x
noncomputable def f28 : (Fin 6 → ℝ) → ℝ := fun x => f27 x * f26 x
noncomputable def f29 : (Fin 6 → ℝ) → ℝ := fun x => f27 x * f23 x
noncomputable def f30 : (Fin 6 → ℝ) → ℝ := fun x => f28 x + f29 x
noncomputable def f31 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f32 : (Fin 6 → ℝ) → ℝ := fun x => f11 x * f31 x
noncomputable def f33 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f32 x
noncomputable def f34 : (Fin 6 → ℝ) → ℝ := fun x => f30 x + f33 x
noncomputable def f35 : (Fin 6 → ℝ) → ℝ := fun x => x 4
noncomputable def f36 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f35 x
noncomputable def f37 : (Fin 6 → ℝ) → ℝ := fun x => f36 x * f10 x
noncomputable def f38 : (Fin 6 → ℝ) → ℝ := fun x => f37 x * f26 x
noncomputable def f39 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f38 x
noncomputable def f40 : (Fin 6 → ℝ) → ℝ := fun x => f34 x + f39 x
noncomputable def f41 : (Fin 6 → ℝ) → ℝ := fun x => f40 x + f39 x
noncomputable def f42 : (Fin 6 → ℝ) → ℝ := fun x => f36 x * f11 x
noncomputable def f43 : (Fin 6 → ℝ) → ℝ := fun x => f41 x + f42 x
noncomputable def f44 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f45 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f44 x
noncomputable def f46 : (Fin 6 → ℝ) → ℝ := fun x => f45 x * f10 x
noncomputable def f47 : (Fin 6 → ℝ) → ℝ := fun x => f46 x * f23 x
noncomputable def f48 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f47 x
noncomputable def f49 : (Fin 6 → ℝ) → ℝ := fun x => f43 x + f48 x
noncomputable def f50 : (Fin 6 → ℝ) → ℝ := fun x => f46 x * f26 x
noncomputable def f51 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f50 x
noncomputable def f52 : (Fin 6 → ℝ) → ℝ := fun x => f49 x + f51 x
noncomputable def f53 : (Fin 6 → ℝ) → ℝ := fun x => f45 x * f11 x
noncomputable def f54 : (Fin 6 → ℝ) → ℝ := fun x => f52 x + f53 x
noncomputable def f55 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / 1 : ℚ) : ℝ)
noncomputable def f56 : (Fin 6 → ℝ) → ℝ := fun x => f55 x * f44 x
noncomputable def f57 : (Fin 6 → ℝ) → ℝ := fun x => f56 x * f35 x
noncomputable def f58 : (Fin 6 → ℝ) → ℝ := fun x => f57 x * f10 x
noncomputable def f59 : (Fin 6 → ℝ) → ℝ := fun x => f54 x + f58 x
noncomputable def f60 : (Fin 6 → ℝ) → ℝ := fun x => f14 x * f26 x
noncomputable def f61 : (Fin 6 → ℝ) → ℝ := fun x => f60 x * f26 x
noncomputable def f62 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f61 x
noncomputable def f63 : (Fin 6 → ℝ) → ℝ := fun x => f59 x + f62 x
noncomputable def f64 : (Fin 6 → ℝ) → ℝ := fun x => f60 x * f23 x
noncomputable def f65 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f64 x
noncomputable def f66 : (Fin 6 → ℝ) → ℝ := fun x => f63 x + f65 x
noncomputable def f67 : (Fin 6 → ℝ) → ℝ := fun x => f55 x * f3 x
noncomputable def f68 : (Fin 6 → ℝ) → ℝ := fun x => f67 x * f26 x
noncomputable def f69 : (Fin 6 → ℝ) → ℝ := fun x => f68 x * f26 x
noncomputable def f70 : (Fin 6 → ℝ) → ℝ := fun x => f66 x + f69 x
noncomputable def f71 : (Fin 6 → ℝ) → ℝ := fun x => f15 x * f31 x
noncomputable def f72 : (Fin 6 → ℝ) → ℝ := fun x => f70 x + f71 x
noncomputable def f73 : (Fin 6 → ℝ) → ℝ := fun x => f15 x * f26 x
noncomputable def f74 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f73 x
noncomputable def f75 : (Fin 6 → ℝ) → ℝ := fun x => f72 x + f74 x
noncomputable def f76 : (Fin 6 → ℝ) → ℝ := fun x => f75 x + f74 x
noncomputable def f77 : (Fin 6 → ℝ) → ℝ := fun x => f14 x * f35 x
noncomputable def f78 : (Fin 6 → ℝ) → ℝ := fun x => f77 x * f26 x
noncomputable def f79 : (Fin 6 → ℝ) → ℝ := fun x => f76 x + f78 x
noncomputable def f80 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f78 x
noncomputable def f81 : (Fin 6 → ℝ) → ℝ := fun x => f79 x + f80 x
noncomputable def f82 : (Fin 6 → ℝ) → ℝ := fun x => f77 x * f10 x
noncomputable def f83 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f82 x
noncomputable def f84 : (Fin 6 → ℝ) → ℝ := fun x => f81 x + f83 x
noncomputable def f85 : (Fin 6 → ℝ) → ℝ := fun x => f14 x * f44 x
noncomputable def f86 : (Fin 6 → ℝ) → ℝ := fun x => f85 x * f23 x
noncomputable def f87 : (Fin 6 → ℝ) → ℝ := fun x => f84 x + f86 x
noncomputable def f88 : (Fin 6 → ℝ) → ℝ := fun x => f85 x * f26 x
noncomputable def f89 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f88 x
noncomputable def f90 : (Fin 6 → ℝ) → ℝ := fun x => f87 x + f89 x
noncomputable def f91 : (Fin 6 → ℝ) → ℝ := fun x => f85 x * f10 x
noncomputable def f92 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f91 x
noncomputable def f93 : (Fin 6 → ℝ) → ℝ := fun x => f90 x + f92 x
noncomputable def f94 : (Fin 6 → ℝ) → ℝ := fun x => f4 x * f31 x
noncomputable def f95 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f94 x
noncomputable def f96 : (Fin 6 → ℝ) → ℝ := fun x => f93 x + f95 x
noncomputable def f97 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f4 x
noncomputable def f98 : (Fin 6 → ℝ) → ℝ := fun x => f97 x * f26 x
noncomputable def f99 : (Fin 6 → ℝ) → ℝ := fun x => f96 x + f98 x
noncomputable def f100 : (Fin 6 → ℝ) → ℝ := fun x => f99 x + f98 x
noncomputable def f101 : (Fin 6 → ℝ) → ℝ := fun x => f55 x * f6 x
noncomputable def f102 : (Fin 6 → ℝ) → ℝ := fun x => f101 x * f26 x
noncomputable def f103 : (Fin 6 → ℝ) → ℝ := fun x => f102 x * f23 x
noncomputable def f104 : (Fin 6 → ℝ) → ℝ := fun x => f100 x + f103 x
noncomputable def f105 : (Fin 6 → ℝ) → ℝ := fun x => f19 x * f26 x
noncomputable def f106 : (Fin 6 → ℝ) → ℝ := fun x => f105 x * f26 x
noncomputable def f107 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f106 x
noncomputable def f108 : (Fin 6 → ℝ) → ℝ := fun x => f104 x + f107 x
noncomputable def f109 : (Fin 6 → ℝ) → ℝ := fun x => f105 x * f23 x
noncomputable def f110 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f109 x
noncomputable def f111 : (Fin 6 → ℝ) → ℝ := fun x => f108 x + f110 x
noncomputable def f112 : (Fin 6 → ℝ) → ℝ := fun x => f20 x * f31 x
noncomputable def f113 : (Fin 6 → ℝ) → ℝ := fun x => f111 x + f112 x
noncomputable def f114 : (Fin 6 → ℝ) → ℝ := fun x => f20 x * f23 x
noncomputable def f115 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f114 x
noncomputable def f116 : (Fin 6 → ℝ) → ℝ := fun x => f113 x + f115 x
noncomputable def f117 : (Fin 6 → ℝ) → ℝ := fun x => f20 x * f26 x
noncomputable def f118 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f117 x
noncomputable def f119 : (Fin 6 → ℝ) → ℝ := fun x => f116 x + f118 x
noncomputable def f120 : (Fin 6 → ℝ) → ℝ := fun x => f19 x * f35 x
noncomputable def f121 : (Fin 6 → ℝ) → ℝ := fun x => f120 x * f26 x
noncomputable def f122 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f121 x
noncomputable def f123 : (Fin 6 → ℝ) → ℝ := fun x => f119 x + f122 x
noncomputable def f124 : (Fin 6 → ℝ) → ℝ := fun x => f123 x + f121 x
noncomputable def f125 : (Fin 6 → ℝ) → ℝ := fun x => f120 x * f10 x
noncomputable def f126 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f125 x
noncomputable def f127 : (Fin 6 → ℝ) → ℝ := fun x => f124 x + f126 x
noncomputable def f128 : (Fin 6 → ℝ) → ℝ := fun x => f19 x * f44 x
noncomputable def f129 : (Fin 6 → ℝ) → ℝ := fun x => f128 x * f23 x
noncomputable def f130 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f129 x
noncomputable def f131 : (Fin 6 → ℝ) → ℝ := fun x => f127 x + f130 x
noncomputable def f132 : (Fin 6 → ℝ) → ℝ := fun x => f128 x * f26 x
noncomputable def f133 : (Fin 6 → ℝ) → ℝ := fun x => f131 x + f132 x
noncomputable def f134 : (Fin 6 → ℝ) → ℝ := fun x => f128 x * f10 x
noncomputable def f135 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f134 x
noncomputable def f136 : (Fin 6 → ℝ) → ℝ := fun x => f133 x + f135 x
noncomputable def f137 : (Fin 6 → ℝ) → ℝ := fun x => f19 x * f3 x
noncomputable def f138 : (Fin 6 → ℝ) → ℝ := fun x => f137 x * f31 x
noncomputable def f139 : (Fin 6 → ℝ) → ℝ := fun x => f136 x + f138 x
noncomputable def f140 : (Fin 6 → ℝ) → ℝ := fun x => f137 x * f23 x
noncomputable def f141 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f140 x
noncomputable def f142 : (Fin 6 → ℝ) → ℝ := fun x => f139 x + f141 x
noncomputable def f143 : (Fin 6 → ℝ) → ℝ := fun x => f137 x * f26 x
noncomputable def f144 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f143 x
noncomputable def f145 : (Fin 6 → ℝ) → ℝ := fun x => f142 x + f144 x
noncomputable def f146 : (Fin 6 → ℝ) → ℝ := fun x => f145 x + f144 x
noncomputable def f147 : (Fin 6 → ℝ) → ℝ := fun x => f146 x + f144 x
noncomputable def f148 : (Fin 6 → ℝ) → ℝ := fun x => f101 x * f3 x
noncomputable def f149 : (Fin 6 → ℝ) → ℝ := fun x => f148 x * f10 x
noncomputable def f150 : (Fin 6 → ℝ) → ℝ := fun x => f147 x + f149 x
noncomputable def f151 : (Fin 6 → ℝ) → ℝ := fun x => f7 x * f31 x
noncomputable def f152 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f151 x
noncomputable def f153 : (Fin 6 → ℝ) → ℝ := fun x => f150 x + f152 x
noncomputable def f154 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f7 x
noncomputable def f155 : (Fin 6 → ℝ) → ℝ := fun x => f154 x * f23 x
noncomputable def f156 : (Fin 6 → ℝ) → ℝ := fun x => f153 x + f155 x
noncomputable def f157 : (Fin 6 → ℝ) → ℝ := fun x => f154 x * f26 x
noncomputable def f158 : (Fin 6 → ℝ) → ℝ := fun x => f156 x + f157 x
noncomputable def f159 : (Fin 6 → ℝ) → ℝ := fun x => f24 x + f158 x
noncomputable def f160 : (Fin 6 → ℝ) → ℝ := fun x => f1 x - f159 x
noncomputable def f161 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f160 x
noncomputable def Fcert0 : (Fin 6 → ℝ) → ℝ := f161

set_option maxHeartbeats 8000000 in
theorem Fcert_eq_target_0 : Fcert0 = targetFun0 := by
  funext x
  show f161 x = targetFun0 x
  simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, f54, f55, f56, f57, f58, f59, f60, f61, f62, f63, f64, f65, f66, f67, f68, f69, f70, f71, f72, f73, f74, f75, f76, f77, f78, f79, f80, f81, f82, f83, f84, f85, f86, f87, f88, f89, f90, f91, f92, f93, f94, f95, f96, f97, f98, f99, f100, f101, f102, f103, f104, f105, f106, f107, f108, f109, f110, f111, f112, f113, f114, f115, f116, f117, f118, f119, f120, f121, f122, f123, f124, f125, f126, f127, f128, f129, f130, f131, f132, f133, f134, f135, f136, f137, f138, f139, f140, f141, f142, f143, f144, f145, f146, f147, f148, f149, f150, f151, f152, f153, f154, f155, f156, f157, f158, f159, f160, f161]
  unfold targetFun0 cayleytr_t11 upsX
  ring

#print axioms Fcert_eq_target_0

end D0

end F4680581274_delta_issue_cayleytr
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
