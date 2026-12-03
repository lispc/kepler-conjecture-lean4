/-
Kepler.Text.TaylorCert.Hl23Fun — lane `iyouobf-hl23-assembly-w1` (2026-12-03).

The hL23 value bridge: the 359-node halfatn4 certificate DAG (`f0..f358`,
mirroring `fStepPS` node shapes, `hstp := rfl`) equals
`gamma4fgcy (x 0) 2 2 (x 3) 2 2 lmfun` on the hL23 root box.

Proof structure:
* `f`-chain mirror of the NLI6 certificate nodes (one def per node);
* six dih atoms: the certificate's `16 * atan (halfatn4 t)` nodes equal
  `Real.pi / 2 + Real.arctan t'` by `AtanHalf.atan_halfatn4_eq`, where `t'`
  keeps `deltaX4`/`deltaX` as atoms;
* one `deltaX` atom for `volY`, one `lmfun` atom for the `y4` coefficient;
* the quotient above those atoms is expanded and closed against the unfolded
  `gamma4fgcy` by `ring`.

No `axiom` / `sorry` / `admit` / `native_decide`; standard three only.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.AlignKit
import Kepler.Text.TaylorSecond.NLI6.AtanHalf
import Kepler.Text.PackingAuto20
import Kepler.Text.PackingAuto2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Kepler.Text.Hl23

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dZeroI QR.toQ)

/-- The hL23 target function (`y1 = x 0`, `y4 = x 3`, other coordinates 2). -/
noncomputable def targetFun (x : Fin 6 → ℝ) : ℝ :=
  gamma4fgcy (x 0) 2 2 (x 3) 2 2 lmfun

/-- AST `halfatn` shape (folded `x*x`, `x*x+1`) is `AtanHalf.halfatn`. -/
theorem hl23_halfatn_eq (x : ℝ) :
    x * (Real.sqrt (x * x + 1) + 1)⁻¹ = halfatn x := by
  unfold halfatn
  rw [show x * x + 1 = 1 + x ^ 2 from by ring]

/-- `(2:ℝ)*2 = 4` rewrite (Lean-side `dihXf` squares vs AST folded 4). -/
theorem hl23_two_two : (2 : ℝ) * 2 = 4 := by norm_num


/-! ## The certificate chain (node `k` ↔ `f k`) -/

noncomputable def f0 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ)
noncomputable def f1 : (Fin 6 → ℝ) → ℝ := fun x => x 0
noncomputable def f2 : (Fin 6 → ℝ) → ℝ := fun x => f1 x * f1 x
noncomputable def f3 : (Fin 6 → ℝ) → ℝ := fun x => x 3
noncomputable def f4 : (Fin 6 → ℝ) → ℝ := fun x => f3 x * f3 x
noncomputable def f5 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f4 x
noncomputable def f6 : (Fin 6 → ℝ) → ℝ := fun _ => (((8 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ)
noncomputable def f7 : (Fin 6 → ℝ) → ℝ := fun x => f6 x - f2 x
noncomputable def f8 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ)
noncomputable def f9 : (Fin 6 → ℝ) → ℝ := fun x => f7 x + f8 x
noncomputable def f10 : (Fin 6 → ℝ) → ℝ := fun x => f8 x - f4 x
noncomputable def f11 : (Fin 6 → ℝ) → ℝ := fun x => f9 x + f10 x
noncomputable def f12 : (Fin 6 → ℝ) → ℝ := fun x => f5 x * f11 x
noncomputable def f13 : (Fin 6 → ℝ) → ℝ := fun _ => (((16 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ)
noncomputable def f14 : (Fin 6 → ℝ) → ℝ := fun x => f2 x - f8 x
noncomputable def f15 : (Fin 6 → ℝ) → ℝ := fun x => f14 x + f8 x
noncomputable def f16 : (Fin 6 → ℝ) → ℝ := fun x => f15 x - f8 x
noncomputable def f17 : (Fin 6 → ℝ) → ℝ := fun x => f4 x + f8 x
noncomputable def f18 : (Fin 6 → ℝ) → ℝ := fun x => f16 x + f17 x
noncomputable def f19 : (Fin 6 → ℝ) → ℝ := fun x => f13 x * f18 x
noncomputable def f20 : (Fin 6 → ℝ) → ℝ := fun x => f12 x + f19 x
noncomputable def f21 : (Fin 6 → ℝ) → ℝ := fun x => f2 x + f8 x
noncomputable def f22 : (Fin 6 → ℝ) → ℝ := fun x => f21 x - f8 x
noncomputable def f23 : (Fin 6 → ℝ) → ℝ := fun x => f22 x + f4 x
noncomputable def f24 : (Fin 6 → ℝ) → ℝ := fun x => f23 x + f8 x
noncomputable def f25 : (Fin 6 → ℝ) → ℝ := fun x => f24 x - f8 x
noncomputable def f26 : (Fin 6 → ℝ) → ℝ := fun x => f13 x * f25 x
noncomputable def f27 : (Fin 6 → ℝ) → ℝ := fun x => f20 x + f26 x
noncomputable def f28 : (Fin 6 → ℝ) → ℝ := fun x => f13 x * f4 x
noncomputable def f29 : (Fin 6 → ℝ) → ℝ := fun x => f27 x - f28 x
noncomputable def f30 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f8 x
noncomputable def f31 : (Fin 6 → ℝ) → ℝ := fun x => f30 x * f8 x
noncomputable def f32 : (Fin 6 → ℝ) → ℝ := fun x => f29 x - f31 x
noncomputable def f33 : (Fin 6 → ℝ) → ℝ := fun x => f32 x - f31 x
noncomputable def f34 : (Fin 6 → ℝ) → ℝ := fun x => f4 x * f8 x
noncomputable def f35 : (Fin 6 → ℝ) → ℝ := fun x => f34 x * f8 x
noncomputable def f36 : (Fin 6 → ℝ) → ℝ := fun x => f33 x - f35 x
noncomputable def f37 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f36 x)
noncomputable def f38 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / ((11 + 1 : Nat) : ℚ) : ℚ) : ℝ)
noncomputable def f39 : (Fin 6 → ℝ) → ℝ := fun x => f37 x * f38 x
noncomputable def f40 : (Fin 6 → ℝ) → ℝ := fun _ => (((2 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ)
noncomputable def f41 : (Fin 6 → ℝ) → ℝ := fun _ => Kepler.Text.sol0
noncomputable def f42 : (Fin 6 → ℝ) → ℝ := fun _ => (((8 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ)
noncomputable def f43 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f42 x)
noncomputable def f44 : (Fin 6 → ℝ) → ℝ := fun x => f41 x * f43 x
noncomputable def f45 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ)
noncomputable def f46 : (Fin 6 → ℝ) → ℝ := fun _ => Real.pi
noncomputable def f47 : (Fin 6 → ℝ) → ℝ := fun x => f45 x * f46 x
noncomputable def f48 : (Fin 6 → ℝ) → ℝ := fun _ => (((20 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ)
noncomputable def f49 : (Fin 6 → ℝ) → ℝ := fun x => f48 x * f41 x
noncomputable def f50 : (Fin 6 → ℝ) → ℝ := fun x => f47 x - f49 x
noncomputable def f51 : (Fin 6 → ℝ) → ℝ := fun x => (f50 x)⁻¹
noncomputable def f52 : (Fin 6 → ℝ) → ℝ := fun x => f44 x * f51 x
noncomputable def f53 : (Fin 6 → ℝ) → ℝ := fun x => f40 x * f52 x
noncomputable def f54 : (Fin 6 → ℝ) → ℝ := fun x => (f46 x)⁻¹
noncomputable def f55 : (Fin 6 → ℝ) → ℝ := fun x => f53 x * f54 x
noncomputable def f56 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / ((1 + 1 : Nat) : ℚ) : ℚ) : ℝ)
noncomputable def f57 : (Fin 6 → ℝ) → ℝ := fun x => f46 x * f56 x
noncomputable def f58 : (Fin 6 → ℝ) → ℝ := fun _ => (((16 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ)
noncomputable def f59 : (Fin 6 → ℝ) → ℝ := fun _ => (((-16 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ)
noncomputable def f60 : (Fin 6 → ℝ) → ℝ := fun x => f59 x - f5 x
noncomputable def f61 : (Fin 6 → ℝ) → ℝ := fun x => f60 x + f13 x
noncomputable def f62 : (Fin 6 → ℝ) → ℝ := fun x => f61 x + f13 x
noncomputable def f63 : (Fin 6 → ℝ) → ℝ := fun _ => (((16 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ)
noncomputable def f64 : (Fin 6 → ℝ) → ℝ := fun x => f62 x - f63 x
noncomputable def f65 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ)
noncomputable def f66 : (Fin 6 → ℝ) → ℝ := fun x => f64 x - f65 x
noncomputable def f67 : (Fin 6 → ℝ) → ℝ := fun x => f2 x * f11 x
noncomputable def f68 : (Fin 6 → ℝ) → ℝ := fun x => f66 x + f67 x
noncomputable def f69 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f68 x
noncomputable def f70 : (Fin 6 → ℝ) → ℝ := fun _ => (((4 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ)
noncomputable def f71 : (Fin 6 → ℝ) → ℝ := fun x => f70 x * f2 x
noncomputable def f72 : (Fin 6 → ℝ) → ℝ := fun x => f71 x * f36 x
noncomputable def f73 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f72 x)
noncomputable def f74 : (Fin 6 → ℝ) → ℝ := fun x => (f73 x)⁻¹
noncomputable def f75 : (Fin 6 → ℝ) → ℝ := fun x => f69 x * f74 x
noncomputable def f76 : (Fin 6 → ℝ) → ℝ := fun x => f75 x * f75 x
noncomputable def f77 : (Fin 6 → ℝ) → ℝ := fun _ => (((1 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ)
noncomputable def f78 : (Fin 6 → ℝ) → ℝ := fun x => f76 x + f77 x
noncomputable def f79 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f78 x)
noncomputable def f80 : (Fin 6 → ℝ) → ℝ := fun x => f79 x + f77 x
noncomputable def f81 : (Fin 6 → ℝ) → ℝ := fun x => (f80 x)⁻¹
noncomputable def f82 : (Fin 6 → ℝ) → ℝ := fun x => f75 x * f81 x
noncomputable def f83 : (Fin 6 → ℝ) → ℝ := fun x => f82 x * f82 x
noncomputable def f84 : (Fin 6 → ℝ) → ℝ := fun x => f83 x + f77 x
noncomputable def f85 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f84 x)
noncomputable def f86 : (Fin 6 → ℝ) → ℝ := fun x => f85 x + f77 x
noncomputable def f87 : (Fin 6 → ℝ) → ℝ := fun x => (f86 x)⁻¹
noncomputable def f88 : (Fin 6 → ℝ) → ℝ := fun x => f82 x * f87 x
noncomputable def f89 : (Fin 6 → ℝ) → ℝ := fun x => f88 x * f88 x
noncomputable def f90 : (Fin 6 → ℝ) → ℝ := fun x => f89 x + f77 x
noncomputable def f91 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f90 x)
noncomputable def f92 : (Fin 6 → ℝ) → ℝ := fun x => f91 x + f77 x
noncomputable def f93 : (Fin 6 → ℝ) → ℝ := fun x => (f92 x)⁻¹
noncomputable def f94 : (Fin 6 → ℝ) → ℝ := fun x => f88 x * f93 x
noncomputable def f95 : (Fin 6 → ℝ) → ℝ := fun x => f94 x * f94 x
noncomputable def f96 : (Fin 6 → ℝ) → ℝ := fun x => f95 x + f77 x
noncomputable def f97 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f96 x)
noncomputable def f98 : (Fin 6 → ℝ) → ℝ := fun x => f97 x + f77 x
noncomputable def f99 : (Fin 6 → ℝ) → ℝ := fun x => (f98 x)⁻¹
noncomputable def f100 : (Fin 6 → ℝ) → ℝ := fun x => f94 x * f99 x
noncomputable def f101 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (f100 x)
noncomputable def f102 : (Fin 6 → ℝ) → ℝ := fun x => f58 x * f101 x
noncomputable def f103 : (Fin 6 → ℝ) → ℝ := fun x => f57 x + f102 x
noncomputable def f104 : (Fin 6 → ℝ) → ℝ := fun x => f8 x * f2 x
noncomputable def f105 : (Fin 6 → ℝ) → ℝ := fun x => f65 x - f104 x
noncomputable def f106 : (Fin 6 → ℝ) → ℝ := fun x => f105 x - f13 x
noncomputable def f107 : (Fin 6 → ℝ) → ℝ := fun x => f106 x + f13 x
noncomputable def f108 : (Fin 6 → ℝ) → ℝ := fun x => f107 x + f5 x
noncomputable def f109 : (Fin 6 → ℝ) → ℝ := fun x => f8 x * f4 x
noncomputable def f110 : (Fin 6 → ℝ) → ℝ := fun x => f109 x - f65 x
noncomputable def f111 : (Fin 6 → ℝ) → ℝ := fun x => f108 x - f110 x
noncomputable def f112 : (Fin 6 → ℝ) → ℝ := fun x => f111 x - f65 x
noncomputable def f113 : (Fin 6 → ℝ) → ℝ := fun x => f8 x + f2 x
noncomputable def f114 : (Fin 6 → ℝ) → ℝ := fun x => f113 x - f8 x
noncomputable def f115 : (Fin 6 → ℝ) → ℝ := fun x => f114 x + f8 x
noncomputable def f116 : (Fin 6 → ℝ) → ℝ := fun x => f4 x - f8 x
noncomputable def f117 : (Fin 6 → ℝ) → ℝ := fun x => f115 x + f116 x
noncomputable def f118 : (Fin 6 → ℝ) → ℝ := fun x => f8 x * f117 x
noncomputable def f119 : (Fin 6 → ℝ) → ℝ := fun x => f112 x + f118 x
noncomputable def f120 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f119 x
noncomputable def f121 : (Fin 6 → ℝ) → ℝ := fun _ => (((16 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ)
noncomputable def f122 : (Fin 6 → ℝ) → ℝ := fun x => f121 x * f36 x
noncomputable def f123 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f122 x)
noncomputable def f124 : (Fin 6 → ℝ) → ℝ := fun x => (f123 x)⁻¹
noncomputable def f125 : (Fin 6 → ℝ) → ℝ := fun x => f120 x * f124 x
noncomputable def f126 : (Fin 6 → ℝ) → ℝ := fun x => f125 x * f125 x
noncomputable def f127 : (Fin 6 → ℝ) → ℝ := fun x => f126 x + f77 x
noncomputable def f128 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f127 x)
noncomputable def f129 : (Fin 6 → ℝ) → ℝ := fun x => f128 x + f77 x
noncomputable def f130 : (Fin 6 → ℝ) → ℝ := fun x => (f129 x)⁻¹
noncomputable def f131 : (Fin 6 → ℝ) → ℝ := fun x => f125 x * f130 x
noncomputable def f132 : (Fin 6 → ℝ) → ℝ := fun x => f131 x * f131 x
noncomputable def f133 : (Fin 6 → ℝ) → ℝ := fun x => f132 x + f77 x
noncomputable def f134 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f133 x)
noncomputable def f135 : (Fin 6 → ℝ) → ℝ := fun x => f134 x + f77 x
noncomputable def f136 : (Fin 6 → ℝ) → ℝ := fun x => (f135 x)⁻¹
noncomputable def f137 : (Fin 6 → ℝ) → ℝ := fun x => f131 x * f136 x
noncomputable def f138 : (Fin 6 → ℝ) → ℝ := fun x => f137 x * f137 x
noncomputable def f139 : (Fin 6 → ℝ) → ℝ := fun x => f138 x + f77 x
noncomputable def f140 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f139 x)
noncomputable def f141 : (Fin 6 → ℝ) → ℝ := fun x => f140 x + f77 x
noncomputable def f142 : (Fin 6 → ℝ) → ℝ := fun x => (f141 x)⁻¹
noncomputable def f143 : (Fin 6 → ℝ) → ℝ := fun x => f137 x * f142 x
noncomputable def f144 : (Fin 6 → ℝ) → ℝ := fun x => f143 x * f143 x
noncomputable def f145 : (Fin 6 → ℝ) → ℝ := fun x => f144 x + f77 x
noncomputable def f146 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f145 x)
noncomputable def f147 : (Fin 6 → ℝ) → ℝ := fun x => f146 x + f77 x
noncomputable def f148 : (Fin 6 → ℝ) → ℝ := fun x => (f147 x)⁻¹
noncomputable def f149 : (Fin 6 → ℝ) → ℝ := fun x => f143 x * f148 x
noncomputable def f150 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (f149 x)
noncomputable def f151 : (Fin 6 → ℝ) → ℝ := fun x => f58 x * f150 x
noncomputable def f152 : (Fin 6 → ℝ) → ℝ := fun x => f57 x + f151 x
noncomputable def f153 : (Fin 6 → ℝ) → ℝ := fun x => f103 x + f152 x
noncomputable def f154 : (Fin 6 → ℝ) → ℝ := fun x => f65 x - f30 x
noncomputable def f155 : (Fin 6 → ℝ) → ℝ := fun x => f154 x - f13 x
noncomputable def f156 : (Fin 6 → ℝ) → ℝ := fun x => f155 x + f5 x
noncomputable def f157 : (Fin 6 → ℝ) → ℝ := fun x => f156 x + f13 x
noncomputable def f158 : (Fin 6 → ℝ) → ℝ := fun x => f34 x - f65 x
noncomputable def f159 : (Fin 6 → ℝ) → ℝ := fun x => f157 x - f158 x
noncomputable def f160 : (Fin 6 → ℝ) → ℝ := fun x => f159 x - f65 x
noncomputable def f161 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ)
noncomputable def f162 : (Fin 6 → ℝ) → ℝ := fun x => f23 x + f161 x
noncomputable def f163 : (Fin 6 → ℝ) → ℝ := fun x => f8 x * f162 x
noncomputable def f164 : (Fin 6 → ℝ) → ℝ := fun x => f160 x + f163 x
noncomputable def f165 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f164 x
noncomputable def f166 : (Fin 6 → ℝ) → ℝ := fun x => f165 x * f124 x
noncomputable def f167 : (Fin 6 → ℝ) → ℝ := fun x => f166 x * f166 x
noncomputable def f168 : (Fin 6 → ℝ) → ℝ := fun x => f167 x + f77 x
noncomputable def f169 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f168 x)
noncomputable def f170 : (Fin 6 → ℝ) → ℝ := fun x => f169 x + f77 x
noncomputable def f171 : (Fin 6 → ℝ) → ℝ := fun x => (f170 x)⁻¹
noncomputable def f172 : (Fin 6 → ℝ) → ℝ := fun x => f166 x * f171 x
noncomputable def f173 : (Fin 6 → ℝ) → ℝ := fun x => f172 x * f172 x
noncomputable def f174 : (Fin 6 → ℝ) → ℝ := fun x => f173 x + f77 x
noncomputable def f175 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f174 x)
noncomputable def f176 : (Fin 6 → ℝ) → ℝ := fun x => f175 x + f77 x
noncomputable def f177 : (Fin 6 → ℝ) → ℝ := fun x => (f176 x)⁻¹
noncomputable def f178 : (Fin 6 → ℝ) → ℝ := fun x => f172 x * f177 x
noncomputable def f179 : (Fin 6 → ℝ) → ℝ := fun x => f178 x * f178 x
noncomputable def f180 : (Fin 6 → ℝ) → ℝ := fun x => f179 x + f77 x
noncomputable def f181 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f180 x)
noncomputable def f182 : (Fin 6 → ℝ) → ℝ := fun x => f181 x + f77 x
noncomputable def f183 : (Fin 6 → ℝ) → ℝ := fun x => (f182 x)⁻¹
noncomputable def f184 : (Fin 6 → ℝ) → ℝ := fun x => f178 x * f183 x
noncomputable def f185 : (Fin 6 → ℝ) → ℝ := fun x => f184 x * f184 x
noncomputable def f186 : (Fin 6 → ℝ) → ℝ := fun x => f185 x + f77 x
noncomputable def f187 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f186 x)
noncomputable def f188 : (Fin 6 → ℝ) → ℝ := fun x => f187 x + f77 x
noncomputable def f189 : (Fin 6 → ℝ) → ℝ := fun x => (f188 x)⁻¹
noncomputable def f190 : (Fin 6 → ℝ) → ℝ := fun x => f184 x * f189 x
noncomputable def f191 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (f190 x)
noncomputable def f192 : (Fin 6 → ℝ) → ℝ := fun x => f58 x * f191 x
noncomputable def f193 : (Fin 6 → ℝ) → ℝ := fun x => f57 x + f192 x
noncomputable def f194 : (Fin 6 → ℝ) → ℝ := fun x => f153 x + f193 x
noncomputable def f195 : (Fin 6 → ℝ) → ℝ := fun x => f194 x - f46 x
noncomputable def f196 : (Fin 6 → ℝ) → ℝ := fun x => f195 x + f195 x
noncomputable def f197 : (Fin 6 → ℝ) → ℝ := fun x => f4 x * f2 x
noncomputable def f198 : (Fin 6 → ℝ) → ℝ := fun x => f59 x - f197 x
noncomputable def f199 : (Fin 6 → ℝ) → ℝ := fun x => f198 x + f13 x
noncomputable def f200 : (Fin 6 → ℝ) → ℝ := fun x => f199 x + f13 x
noncomputable def f201 : (Fin 6 → ℝ) → ℝ := fun x => f200 x - f63 x
noncomputable def f202 : (Fin 6 → ℝ) → ℝ := fun x => f201 x - f65 x
noncomputable def f203 : (Fin 6 → ℝ) → ℝ := fun x => f6 x - f4 x
noncomputable def f204 : (Fin 6 → ℝ) → ℝ := fun x => f203 x + f8 x
noncomputable def f205 : (Fin 6 → ℝ) → ℝ := fun x => f8 x - f2 x
noncomputable def f206 : (Fin 6 → ℝ) → ℝ := fun x => f204 x + f205 x
noncomputable def f207 : (Fin 6 → ℝ) → ℝ := fun x => f4 x * f206 x
noncomputable def f208 : (Fin 6 → ℝ) → ℝ := fun x => f202 x + f207 x
noncomputable def f209 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f208 x
noncomputable def f210 : (Fin 6 → ℝ) → ℝ := fun x => f70 x * f4 x
noncomputable def f211 : (Fin 6 → ℝ) → ℝ := fun x => f210 x * f36 x
noncomputable def f212 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f211 x)
noncomputable def f213 : (Fin 6 → ℝ) → ℝ := fun x => (f212 x)⁻¹
noncomputable def f214 : (Fin 6 → ℝ) → ℝ := fun x => f209 x * f213 x
noncomputable def f215 : (Fin 6 → ℝ) → ℝ := fun x => f214 x * f214 x
noncomputable def f216 : (Fin 6 → ℝ) → ℝ := fun x => f215 x + f77 x
noncomputable def f217 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f216 x)
noncomputable def f218 : (Fin 6 → ℝ) → ℝ := fun x => f217 x + f77 x
noncomputable def f219 : (Fin 6 → ℝ) → ℝ := fun x => (f218 x)⁻¹
noncomputable def f220 : (Fin 6 → ℝ) → ℝ := fun x => f214 x * f219 x
noncomputable def f221 : (Fin 6 → ℝ) → ℝ := fun x => f220 x * f220 x
noncomputable def f222 : (Fin 6 → ℝ) → ℝ := fun x => f221 x + f77 x
noncomputable def f223 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f222 x)
noncomputable def f224 : (Fin 6 → ℝ) → ℝ := fun x => f223 x + f77 x
noncomputable def f225 : (Fin 6 → ℝ) → ℝ := fun x => (f224 x)⁻¹
noncomputable def f226 : (Fin 6 → ℝ) → ℝ := fun x => f220 x * f225 x
noncomputable def f227 : (Fin 6 → ℝ) → ℝ := fun x => f226 x * f226 x
noncomputable def f228 : (Fin 6 → ℝ) → ℝ := fun x => f227 x + f77 x
noncomputable def f229 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f228 x)
noncomputable def f230 : (Fin 6 → ℝ) → ℝ := fun x => f229 x + f77 x
noncomputable def f231 : (Fin 6 → ℝ) → ℝ := fun x => (f230 x)⁻¹
noncomputable def f232 : (Fin 6 → ℝ) → ℝ := fun x => f226 x * f231 x
noncomputable def f233 : (Fin 6 → ℝ) → ℝ := fun x => f232 x * f232 x
noncomputable def f234 : (Fin 6 → ℝ) → ℝ := fun x => f233 x + f77 x
noncomputable def f235 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f234 x)
noncomputable def f236 : (Fin 6 → ℝ) → ℝ := fun x => f235 x + f77 x
noncomputable def f237 : (Fin 6 → ℝ) → ℝ := fun x => (f236 x)⁻¹
noncomputable def f238 : (Fin 6 → ℝ) → ℝ := fun x => f232 x * f237 x
noncomputable def f239 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (f238 x)
noncomputable def f240 : (Fin 6 → ℝ) → ℝ := fun x => f58 x * f239 x
noncomputable def f241 : (Fin 6 → ℝ) → ℝ := fun x => f57 x + f240 x
noncomputable def f242 : (Fin 6 → ℝ) → ℝ := fun x => f65 x - f109 x
noncomputable def f243 : (Fin 6 → ℝ) → ℝ := fun x => f242 x - f13 x
noncomputable def f244 : (Fin 6 → ℝ) → ℝ := fun x => f243 x + f13 x
noncomputable def f245 : (Fin 6 → ℝ) → ℝ := fun x => f244 x + f197 x
noncomputable def f246 : (Fin 6 → ℝ) → ℝ := fun x => f104 x - f65 x
noncomputable def f247 : (Fin 6 → ℝ) → ℝ := fun x => f245 x - f246 x
noncomputable def f248 : (Fin 6 → ℝ) → ℝ := fun x => f247 x - f65 x
noncomputable def f249 : (Fin 6 → ℝ) → ℝ := fun x => f8 x + f4 x
noncomputable def f250 : (Fin 6 → ℝ) → ℝ := fun x => f249 x - f8 x
noncomputable def f251 : (Fin 6 → ℝ) → ℝ := fun x => f250 x + f8 x
noncomputable def f252 : (Fin 6 → ℝ) → ℝ := fun x => f251 x + f14 x
noncomputable def f253 : (Fin 6 → ℝ) → ℝ := fun x => f8 x * f252 x
noncomputable def f254 : (Fin 6 → ℝ) → ℝ := fun x => f248 x + f253 x
noncomputable def f255 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f254 x
noncomputable def f256 : (Fin 6 → ℝ) → ℝ := fun x => f255 x * f124 x
noncomputable def f257 : (Fin 6 → ℝ) → ℝ := fun x => f256 x * f256 x
noncomputable def f258 : (Fin 6 → ℝ) → ℝ := fun x => f257 x + f77 x
noncomputable def f259 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f258 x)
noncomputable def f260 : (Fin 6 → ℝ) → ℝ := fun x => f259 x + f77 x
noncomputable def f261 : (Fin 6 → ℝ) → ℝ := fun x => (f260 x)⁻¹
noncomputable def f262 : (Fin 6 → ℝ) → ℝ := fun x => f256 x * f261 x
noncomputable def f263 : (Fin 6 → ℝ) → ℝ := fun x => f262 x * f262 x
noncomputable def f264 : (Fin 6 → ℝ) → ℝ := fun x => f263 x + f77 x
noncomputable def f265 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f264 x)
noncomputable def f266 : (Fin 6 → ℝ) → ℝ := fun x => f265 x + f77 x
noncomputable def f267 : (Fin 6 → ℝ) → ℝ := fun x => (f266 x)⁻¹
noncomputable def f268 : (Fin 6 → ℝ) → ℝ := fun x => f262 x * f267 x
noncomputable def f269 : (Fin 6 → ℝ) → ℝ := fun x => f268 x * f268 x
noncomputable def f270 : (Fin 6 → ℝ) → ℝ := fun x => f269 x + f77 x
noncomputable def f271 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f270 x)
noncomputable def f272 : (Fin 6 → ℝ) → ℝ := fun x => f271 x + f77 x
noncomputable def f273 : (Fin 6 → ℝ) → ℝ := fun x => (f272 x)⁻¹
noncomputable def f274 : (Fin 6 → ℝ) → ℝ := fun x => f268 x * f273 x
noncomputable def f275 : (Fin 6 → ℝ) → ℝ := fun x => f274 x * f274 x
noncomputable def f276 : (Fin 6 → ℝ) → ℝ := fun x => f275 x + f77 x
noncomputable def f277 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f276 x)
noncomputable def f278 : (Fin 6 → ℝ) → ℝ := fun x => f277 x + f77 x
noncomputable def f279 : (Fin 6 → ℝ) → ℝ := fun x => (f278 x)⁻¹
noncomputable def f280 : (Fin 6 → ℝ) → ℝ := fun x => f274 x * f279 x
noncomputable def f281 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (f280 x)
noncomputable def f282 : (Fin 6 → ℝ) → ℝ := fun x => f58 x * f281 x
noncomputable def f283 : (Fin 6 → ℝ) → ℝ := fun x => f57 x + f282 x
noncomputable def f284 : (Fin 6 → ℝ) → ℝ := fun x => f241 x + f283 x
noncomputable def f285 : (Fin 6 → ℝ) → ℝ := fun x => f65 x - f34 x
noncomputable def f286 : (Fin 6 → ℝ) → ℝ := fun x => f285 x - f13 x
noncomputable def f287 : (Fin 6 → ℝ) → ℝ := fun x => f286 x + f197 x
noncomputable def f288 : (Fin 6 → ℝ) → ℝ := fun x => f287 x + f13 x
noncomputable def f289 : (Fin 6 → ℝ) → ℝ := fun x => f30 x - f65 x
noncomputable def f290 : (Fin 6 → ℝ) → ℝ := fun x => f288 x - f289 x
noncomputable def f291 : (Fin 6 → ℝ) → ℝ := fun x => f290 x - f65 x
noncomputable def f292 : (Fin 6 → ℝ) → ℝ := fun x => f17 x - f8 x
noncomputable def f293 : (Fin 6 → ℝ) → ℝ := fun x => f292 x + f2 x
noncomputable def f294 : (Fin 6 → ℝ) → ℝ := fun x => f293 x + f161 x
noncomputable def f295 : (Fin 6 → ℝ) → ℝ := fun x => f8 x * f294 x
noncomputable def f296 : (Fin 6 → ℝ) → ℝ := fun x => f291 x + f295 x
noncomputable def f297 : (Fin 6 → ℝ) → ℝ := fun x => f0 x - f296 x
noncomputable def f298 : (Fin 6 → ℝ) → ℝ := fun x => f297 x * f124 x
noncomputable def f299 : (Fin 6 → ℝ) → ℝ := fun x => f298 x * f298 x
noncomputable def f300 : (Fin 6 → ℝ) → ℝ := fun x => f299 x + f77 x
noncomputable def f301 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f300 x)
noncomputable def f302 : (Fin 6 → ℝ) → ℝ := fun x => f301 x + f77 x
noncomputable def f303 : (Fin 6 → ℝ) → ℝ := fun x => (f302 x)⁻¹
noncomputable def f304 : (Fin 6 → ℝ) → ℝ := fun x => f298 x * f303 x
noncomputable def f305 : (Fin 6 → ℝ) → ℝ := fun x => f304 x * f304 x
noncomputable def f306 : (Fin 6 → ℝ) → ℝ := fun x => f305 x + f77 x
noncomputable def f307 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f306 x)
noncomputable def f308 : (Fin 6 → ℝ) → ℝ := fun x => f307 x + f77 x
noncomputable def f309 : (Fin 6 → ℝ) → ℝ := fun x => (f308 x)⁻¹
noncomputable def f310 : (Fin 6 → ℝ) → ℝ := fun x => f304 x * f309 x
noncomputable def f311 : (Fin 6 → ℝ) → ℝ := fun x => f310 x * f310 x
noncomputable def f312 : (Fin 6 → ℝ) → ℝ := fun x => f311 x + f77 x
noncomputable def f313 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f312 x)
noncomputable def f314 : (Fin 6 → ℝ) → ℝ := fun x => f313 x + f77 x
noncomputable def f315 : (Fin 6 → ℝ) → ℝ := fun x => (f314 x)⁻¹
noncomputable def f316 : (Fin 6 → ℝ) → ℝ := fun x => f310 x * f315 x
noncomputable def f317 : (Fin 6 → ℝ) → ℝ := fun x => f316 x * f316 x
noncomputable def f318 : (Fin 6 → ℝ) → ℝ := fun x => f317 x + f77 x
noncomputable def f319 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f318 x)
noncomputable def f320 : (Fin 6 → ℝ) → ℝ := fun x => f319 x + f77 x
noncomputable def f321 : (Fin 6 → ℝ) → ℝ := fun x => (f320 x)⁻¹
noncomputable def f322 : (Fin 6 → ℝ) → ℝ := fun x => f316 x * f321 x
noncomputable def f323 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (f322 x)
noncomputable def f324 : (Fin 6 → ℝ) → ℝ := fun x => f58 x * f323 x
noncomputable def f325 : (Fin 6 → ℝ) → ℝ := fun x => f57 x + f324 x
noncomputable def f326 : (Fin 6 → ℝ) → ℝ := fun x => f284 x + f325 x
noncomputable def f327 : (Fin 6 → ℝ) → ℝ := fun x => f326 x - f46 x
noncomputable def f328 : (Fin 6 → ℝ) → ℝ := fun x => f327 x + f327 x
noncomputable def f329 : (Fin 6 → ℝ) → ℝ := fun x => f196 x + f328 x
noncomputable def f330 : (Fin 6 → ℝ) → ℝ := fun x => f55 x * f329 x
noncomputable def f331 : (Fin 6 → ℝ) → ℝ := fun _ => (((6 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ)
noncomputable def f332 : (Fin 6 → ℝ) → ℝ := fun x => f331 x * f41 x
noncomputable def f333 : (Fin 6 → ℝ) → ℝ := fun x => f332 x - f46 x
noncomputable def f334 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f40 x)
noncomputable def f335 : (Fin 6 → ℝ) → ℝ := fun x => f333 x * f334 x
noncomputable def f336 : (Fin 6 → ℝ) → ℝ := fun x => f331 x * f50 x
noncomputable def f337 : (Fin 6 → ℝ) → ℝ := fun x => (f336 x)⁻¹
noncomputable def f338 : (Fin 6 → ℝ) → ℝ := fun x => f335 x * f337 x
noncomputable def f339 : (Fin 6 → ℝ) → ℝ := fun x => f42 x * f338 x
noncomputable def f340 : (Fin 6 → ℝ) → ℝ := fun x => f339 x * f54 x
noncomputable def f341 : (Fin 6 → ℝ) → ℝ := fun _ => (((0 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ)
noncomputable def f342 : (Fin 6 → ℝ) → ℝ := fun x => f341 x * f103 x
noncomputable def f343 : (Fin 6 → ℝ) → ℝ := fun x => f77 x * f152 x
noncomputable def f344 : (Fin 6 → ℝ) → ℝ := fun x => f342 x + f343 x
noncomputable def f345 : (Fin 6 → ℝ) → ℝ := fun x => f77 x * f193 x
noncomputable def f346 : (Fin 6 → ℝ) → ℝ := fun x => f344 x + f345 x
noncomputable def f347 : (Fin 6 → ℝ) → ℝ := fun _ => (((63 : ℚ) / ((49 + 1 : Nat) : ℚ) : ℚ) : ℝ)
noncomputable def f348 : (Fin 6 → ℝ) → ℝ := fun x => f3 x * f56 x
noncomputable def f349 : (Fin 6 → ℝ) → ℝ := fun x => f347 x - f348 x
noncomputable def f350 : (Fin 6 → ℝ) → ℝ := fun _ => (((50 : ℚ) / ((12 + 1 : Nat) : ℚ) : ℚ) : ℝ)
noncomputable def f351 : (Fin 6 → ℝ) → ℝ := fun x => f349 x * f350 x
noncomputable def f352 : (Fin 6 → ℝ) → ℝ := fun x => f351 x * f241 x
noncomputable def f353 : (Fin 6 → ℝ) → ℝ := fun x => f346 x + f352 x
noncomputable def f354 : (Fin 6 → ℝ) → ℝ := fun x => f353 x + f345 x
noncomputable def f355 : (Fin 6 → ℝ) → ℝ := fun x => f354 x + f345 x
noncomputable def f356 : (Fin 6 → ℝ) → ℝ := fun x => f340 x * f355 x
noncomputable def f357 : (Fin 6 → ℝ) → ℝ := fun x => f330 x - f356 x
noncomputable def f358 : (Fin 6 → ℝ) → ℝ := fun x => f39 x - f357 x

/-- The certificate root function. -/
noncomputable def Fcert0_ : (Fin 6 → ℝ) → ℝ := f358

/-! ## Rational literal casts (f-chain forms → plain real numerals) -/

theorem hl23_cast_m16_0 : (((-16 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ) = (-16 : ℝ) := by
  norm_num

theorem hl23_cast_0_0 : (((0 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ) = (0 : ℝ) := by
  norm_num

theorem hl23_cast_1_0 : (((1 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ) = (1 : ℝ) := by
  norm_num

theorem hl23_cast_1_1 : (((1 : ℚ) / ((1 + 1 : Nat) : ℚ) : ℚ) : ℝ) = ((1 : ℝ) / 2) := by
  norm_num

theorem hl23_cast_1_11 : (((1 : ℚ) / ((11 + 1 : Nat) : ℚ) : ℚ) : ℝ) = ((1 : ℝ) / 12) := by
  norm_num

theorem hl23_cast_2_0 : (((2 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ) = (2 : ℝ) := by
  norm_num

theorem hl23_cast_4_0 : (((4 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ) = (4 : ℝ) := by
  norm_num

theorem hl23_cast_6_0 : (((6 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ) = (6 : ℝ) := by
  norm_num

theorem hl23_cast_8_0 : (((8 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ) = (8 : ℝ) := by
  norm_num

theorem hl23_cast_16_0 : (((16 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ) = (16 : ℝ) := by
  norm_num

theorem hl23_cast_20_0 : (((20 : ℚ) / ((0 + 1 : Nat) : ℚ) : ℚ) : ℝ) = (20 : ℝ) := by
  norm_num

theorem hl23_cast_50_12 : (((50 : ℚ) / ((12 + 1 : Nat) : ℚ) : ℚ) : ℝ) = ((50 : ℝ) / 13) := by
  norm_num

theorem hl23_cast_63_49 : (((63 : ℚ) / ((49 + 1 : Nat) : ℚ) : ℚ) : ℝ) = ((63 : ℝ) / 50) := by
  norm_num

/-! ## deltaX atoms per dih tuple -/

/-- The `deltaX` value on the hL23 slice at tuple `A` (symmetric). -/
theorem hl23_deltaX_A (x : Fin 6 → ℝ) :
    deltaX (x 0 * x 0) (2 * 2) (2 * 2) (x 3 * x 3) (2 * 2) (2 * 2) =
      (x 0 * x 0) * (x 3 * x 3) * (16 - x 0 * x 0 - x 3 * x 3) := by
  unfold deltaX
  ring


/-- The `deltaX` value on the hL23 slice at tuple `B` (symmetric). -/
theorem hl23_deltaX_B (x : Fin 6 → ℝ) :
    deltaX (2 * 2) (2 * 2) (x 0 * x 0) (2 * 2) (2 * 2) (x 3 * x 3) =
      (x 0 * x 0) * (x 3 * x 3) * (16 - x 0 * x 0 - x 3 * x 3) := by
  unfold deltaX
  ring


/-- The `deltaX` value on the hL23 slice at tuple `C` (symmetric). -/
theorem hl23_deltaX_C (x : Fin 6 → ℝ) :
    deltaX (2 * 2) (x 0 * x 0) (2 * 2) (2 * 2) (x 3 * x 3) (2 * 2) =
      (x 0 * x 0) * (x 3 * x 3) * (16 - x 0 * x 0 - x 3 * x 3) := by
  unfold deltaX
  ring


/-- The `deltaX` value on the hL23 slice at tuple `D` (symmetric). -/
theorem hl23_deltaX_D (x : Fin 6 → ℝ) :
    deltaX (x 3 * x 3) (2 * 2) (2 * 2) (x 0 * x 0) (2 * 2) (2 * 2) =
      (x 0 * x 0) * (x 3 * x 3) * (16 - x 0 * x 0 - x 3 * x 3) := by
  unfold deltaX
  ring


/-- The `deltaX` value on the hL23 slice at tuple `E` (symmetric). -/
theorem hl23_deltaX_E (x : Fin 6 → ℝ) :
    deltaX (2 * 2) (2 * 2) (x 3 * x 3) (2 * 2) (2 * 2) (x 0 * x 0) =
      (x 0 * x 0) * (x 3 * x 3) * (16 - x 0 * x 0 - x 3 * x 3) := by
  unfold deltaX
  ring


/-- The `deltaX` value on the hL23 slice at tuple `F` (symmetric). -/
theorem hl23_deltaX_F (x : Fin 6 → ℝ) :
    deltaX (2 * 2) (x 3 * x 3) (2 * 2) (2 * 2) (x 0 * x 0) (2 * 2) =
      (x 0 * x 0) * (x 3 * x 3) * (16 - x 0 * x 0 - x 3 * x 3) := by
  unfold deltaX
  ring


/-- `deltaX > 0` on the hL23 root box (any tuple order). -/
theorem hl23_deltaX_pos (x : Fin 6 → ℝ)
    (h1 : (2.6508 : ℝ) ≤ x 0) (h1' : x 0 ≤ (2828427124747 : ℝ) / 1000000000000)
    (h4 : (2.05 : ℝ) ≤ x 3) (h4' : x 3 ≤ (15397 : ℝ) / 6250) :
    (0 : ℝ) < (x 0 * x 0) * (x 3 * x 3) * (16 - x 0 * x 0 - x 3 * x 3) := by
  have hA : (0 : ℝ) < x 0 * x 0 := by nlinarith
  have hB : (0 : ℝ) < x 3 * x 3 := by nlinarith
  have hC : (0 : ℝ) < 16 - x 0 * x 0 - x 3 * x 3 := by nlinarith
  positivity


/-- dih atom `A`: `dihY tuple = pi/2 + atan (bridge argument)`. -/
theorem hl23_dih_A (x : Fin 6 → ℝ)
    (h1 : (2.6508 : ℝ) ≤ x 0) (h1' : x 0 ≤ (2828427124747 : ℝ) / 1000000000000)
    (h4 : (2.05 : ℝ) ≤ x 3) (h4' : x 3 ≤ (15397 : ℝ) / 6250) :
    dihY (x 0) 2 2 (x 3) 2 2 = Real.pi / 2 + Real.arctan ((-deltaX4 (x 0 * x 0) 4 4 (x 3 * x 3) 4 4) * (Real.sqrt ((((4 : ℝ) * (x 0 * x 0)) * deltaX (x 0 * x 0) 4 4 (x 3 * x 3) 4 4)))⁻¹) := by
  unfold dihY dihXf
  have hd : (0 : ℝ) < deltaX (x 0 * x 0) (2 * 2) (2 * 2) (x 3 * x 3) (2 * 2) (2 * 2) := by
    rw [hl23_deltaX_A x]
    exact hl23_deltaX_pos x h1 h1' h4 h4'
  have hs : (0 : ℝ) < Real.sqrt (4 * (x 0 * x 0) * deltaX (x 0 * x 0) (2 * 2) (2 * 2) (x 3 * x 3) (2 * 2) (2 * 2)) := by
    apply Real.sqrt_pos.mpr
    have hfac : (0 : ℝ) < 4 * (x 0 * x 0) := by nlinarith
    exact mul_pos hfac hd
  rw [atn2_eq_arctan hs, div_eq_mul_inv]
  rw [hl23_two_two]
  skip
  rfl

/-- dih atom `B`: `dihY tuple = pi/2 + atan (bridge argument)`. -/
theorem hl23_dih_B (x : Fin 6 → ℝ)
    (h1 : (2.6508 : ℝ) ≤ x 0) (h1' : x 0 ≤ (2828427124747 : ℝ) / 1000000000000)
    (h4 : (2.05 : ℝ) ≤ x 3) (h4' : x 3 ≤ (15397 : ℝ) / 6250) :
    dihY 2 2 (x 0) 2 2 (x 3) = Real.pi / 2 + Real.arctan ((-deltaX4 4 4 (x 0 * x 0) 4 4 (x 3 * x 3)) * (Real.sqrt (((16 : ℝ) * deltaX 4 4 (x 0 * x 0) 4 4 (x 3 * x 3))))⁻¹) := by
  unfold dihY dihXf
  have hd : (0 : ℝ) < deltaX (2 * 2) (2 * 2) (x 0 * x 0) (2 * 2) (2 * 2) (x 3 * x 3) := by
    rw [hl23_deltaX_B x]
    exact hl23_deltaX_pos x h1 h1' h4 h4'
  have hs : (0 : ℝ) < Real.sqrt (4 * (2 * 2) * deltaX (2 * 2) (2 * 2) (x 0 * x 0) (2 * 2) (2 * 2) (x 3 * x 3)) := by
    apply Real.sqrt_pos.mpr
    have hfac : (0 : ℝ) < 4 * (2 * 2) := by norm_num
    exact mul_pos hfac hd
  rw [atn2_eq_arctan hs, div_eq_mul_inv]
  rw [hl23_two_two]
  rw [show (4 : ℝ) * 4 = 16 from by norm_num]
  rfl

/-- dih atom `C`: `dihY tuple = pi/2 + atan (bridge argument)`. -/
theorem hl23_dih_C (x : Fin 6 → ℝ)
    (h1 : (2.6508 : ℝ) ≤ x 0) (h1' : x 0 ≤ (2828427124747 : ℝ) / 1000000000000)
    (h4 : (2.05 : ℝ) ≤ x 3) (h4' : x 3 ≤ (15397 : ℝ) / 6250) :
    dihY 2 (x 0) 2 2 (x 3) 2 = Real.pi / 2 + Real.arctan ((-deltaX4 4 (x 0 * x 0) 4 4 (x 3 * x 3) 4) * (Real.sqrt (((16 : ℝ) * deltaX 4 (x 0 * x 0) 4 4 (x 3 * x 3) 4)))⁻¹) := by
  unfold dihY dihXf
  have hd : (0 : ℝ) < deltaX (2 * 2) (x 0 * x 0) (2 * 2) (2 * 2) (x 3 * x 3) (2 * 2) := by
    rw [hl23_deltaX_C x]
    exact hl23_deltaX_pos x h1 h1' h4 h4'
  have hs : (0 : ℝ) < Real.sqrt (4 * (2 * 2) * deltaX (2 * 2) (x 0 * x 0) (2 * 2) (2 * 2) (x 3 * x 3) (2 * 2)) := by
    apply Real.sqrt_pos.mpr
    have hfac : (0 : ℝ) < 4 * (2 * 2) := by norm_num
    exact mul_pos hfac hd
  rw [atn2_eq_arctan hs, div_eq_mul_inv]
  rw [hl23_two_two]
  rw [show (4 : ℝ) * 4 = 16 from by norm_num]
  rfl

/-- dih atom `D`: `dihY tuple = pi/2 + atan (bridge argument)`. -/
theorem hl23_dih_D (x : Fin 6 → ℝ)
    (h1 : (2.6508 : ℝ) ≤ x 0) (h1' : x 0 ≤ (2828427124747 : ℝ) / 1000000000000)
    (h4 : (2.05 : ℝ) ≤ x 3) (h4' : x 3 ≤ (15397 : ℝ) / 6250) :
    dihY (x 3) 2 2 (x 0) 2 2 = Real.pi / 2 + Real.arctan ((-deltaX4 (x 3 * x 3) 4 4 (x 0 * x 0) 4 4) * (Real.sqrt ((((4 : ℝ) * (x 3 * x 3)) * deltaX (x 3 * x 3) 4 4 (x 0 * x 0) 4 4)))⁻¹) := by
  unfold dihY dihXf
  have hd : (0 : ℝ) < deltaX (x 3 * x 3) (2 * 2) (2 * 2) (x 0 * x 0) (2 * 2) (2 * 2) := by
    rw [hl23_deltaX_D x]
    exact hl23_deltaX_pos x h1 h1' h4 h4'
  have hs : (0 : ℝ) < Real.sqrt (4 * (x 3 * x 3) * deltaX (x 3 * x 3) (2 * 2) (2 * 2) (x 0 * x 0) (2 * 2) (2 * 2)) := by
    apply Real.sqrt_pos.mpr
    have hfac : (0 : ℝ) < 4 * (x 3 * x 3) := by nlinarith
    exact mul_pos hfac hd
  rw [atn2_eq_arctan hs, div_eq_mul_inv]
  rw [hl23_two_two]
  skip
  rfl

/-- dih atom `E`: `dihY tuple = pi/2 + atan (bridge argument)`. -/
theorem hl23_dih_E (x : Fin 6 → ℝ)
    (h1 : (2.6508 : ℝ) ≤ x 0) (h1' : x 0 ≤ (2828427124747 : ℝ) / 1000000000000)
    (h4 : (2.05 : ℝ) ≤ x 3) (h4' : x 3 ≤ (15397 : ℝ) / 6250) :
    dihY 2 2 (x 3) 2 2 (x 0) = Real.pi / 2 + Real.arctan ((-deltaX4 4 4 (x 3 * x 3) 4 4 (x 0 * x 0)) * (Real.sqrt (((16 : ℝ) * deltaX 4 4 (x 3 * x 3) 4 4 (x 0 * x 0))))⁻¹) := by
  unfold dihY dihXf
  have hd : (0 : ℝ) < deltaX (2 * 2) (2 * 2) (x 3 * x 3) (2 * 2) (2 * 2) (x 0 * x 0) := by
    rw [hl23_deltaX_E x]
    exact hl23_deltaX_pos x h1 h1' h4 h4'
  have hs : (0 : ℝ) < Real.sqrt (4 * (2 * 2) * deltaX (2 * 2) (2 * 2) (x 3 * x 3) (2 * 2) (2 * 2) (x 0 * x 0)) := by
    apply Real.sqrt_pos.mpr
    have hfac : (0 : ℝ) < 4 * (2 * 2) := by norm_num
    exact mul_pos hfac hd
  rw [atn2_eq_arctan hs, div_eq_mul_inv]
  rw [hl23_two_two]
  rw [show (4 : ℝ) * 4 = 16 from by norm_num]
  rfl

/-- dih atom `F`: `dihY tuple = pi/2 + atan (bridge argument)`. -/
theorem hl23_dih_F (x : Fin 6 → ℝ)
    (h1 : (2.6508 : ℝ) ≤ x 0) (h1' : x 0 ≤ (2828427124747 : ℝ) / 1000000000000)
    (h4 : (2.05 : ℝ) ≤ x 3) (h4' : x 3 ≤ (15397 : ℝ) / 6250) :
    dihY 2 (x 3) 2 2 (x 0) 2 = Real.pi / 2 + Real.arctan ((-deltaX4 4 (x 3 * x 3) 4 4 (x 0 * x 0) 4) * (Real.sqrt (((16 : ℝ) * deltaX 4 (x 3 * x 3) 4 4 (x 0 * x 0) 4)))⁻¹) := by
  unfold dihY dihXf
  have hd : (0 : ℝ) < deltaX (2 * 2) (x 3 * x 3) (2 * 2) (2 * 2) (x 0 * x 0) (2 * 2) := by
    rw [hl23_deltaX_F x]
    exact hl23_deltaX_pos x h1 h1' h4 h4'
  have hs : (0 : ℝ) < Real.sqrt (4 * (2 * 2) * deltaX (2 * 2) (x 3 * x 3) (2 * 2) (2 * 2) (x 0 * x 0) (2 * 2)) := by
    apply Real.sqrt_pos.mpr
    have hfac : (0 : ℝ) < 4 * (2 * 2) := by norm_num
    exact mul_pos hfac hd
  rw [atn2_eq_arctan hs, div_eq_mul_inv]
  rw [hl23_two_two]
  rw [show (4 : ℝ) * 4 = 16 from by norm_num]
  rfl

/-- base-t atom `A`: the certificate argument equals the bridge argument. -/
theorem hl23_base_A (x : Fin 6 → ℝ) :
    f75 x = ((-deltaX4 (x 0 * x 0) 4 4 (x 3 * x 3) 4 4) * (Real.sqrt ((((4 : ℝ) * (x 0 * x 0)) * deltaX (x 0 * x 0) 4 4 (x 3 * x 3) 4 4)))⁻¹) := by
  simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f59, f60, f61, f62, f63, f64, f65, f66, f67, f68, f69, f70, f71, f72, f73, f74, f75]
  simp only [hl23_cast_m16_0, hl23_cast_0_0, hl23_cast_1_0, hl23_cast_1_1, hl23_cast_1_11, hl23_cast_2_0, hl23_cast_4_0, hl23_cast_6_0, hl23_cast_8_0, hl23_cast_16_0, hl23_cast_20_0, hl23_cast_50_12, hl23_cast_63_49]
  rw [show (((((((-16 : ℝ) - ((x 0 * x 0) * (x 3 * x 3))) + (16 : ℝ)) + (16 : ℝ)) - (16 : ℝ)) - (0 : ℝ)) + ((x 0 * x 0) * ((((8 : ℝ) - (x 0 * x 0)) + (4 : ℝ)) + ((4 : ℝ) - (x 3 * x 3))))) = deltaX4 (x 0 * x 0) 4 4 (x 3 * x 3) 4 4 from by unfold deltaX4; ring,
      show (((((((((x 0 * x 0) * (x 3 * x 3)) * ((((8 : ℝ) - (x 0 * x 0)) + (4 : ℝ)) + ((4 : ℝ) - (x 3 * x 3)))) + ((16 : ℝ) * (((((x 0 * x 0) - (4 : ℝ)) + (4 : ℝ)) - (4 : ℝ)) + ((x 3 * x 3) + (4 : ℝ))))) + ((16 : ℝ) * ((((((x 0 * x 0) + (4 : ℝ)) - (4 : ℝ)) + (x 3 * x 3)) + (4 : ℝ)) - (4 : ℝ)))) - ((16 : ℝ) * (x 3 * x 3))) - (((x 0 * x 0) * (4 : ℝ)) * (4 : ℝ))) - (((x 0 * x 0) * (4 : ℝ)) * (4 : ℝ))) - (((x 3 * x 3) * (4 : ℝ)) * (4 : ℝ))) = deltaX (x 0 * x 0) 4 4 (x 3 * x 3) 4 4 from by unfold deltaX; ring,
      zero_sub]

/-- base-t atom `B`: the certificate argument equals the bridge argument. -/
theorem hl23_base_B (x : Fin 6 → ℝ) :
    f125 x = ((-deltaX4 4 4 (x 0 * x 0) 4 4 (x 3 * x 3)) * (Real.sqrt (((16 : ℝ) * deltaX 4 4 (x 0 * x 0) 4 4 (x 3 * x 3))))⁻¹) := by
  simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f65, f104, f105, f106, f107, f108, f109, f110, f111, f112, f113, f114, f115, f116, f117, f118, f119, f120, f121, f122, f123, f124, f125]
  simp only [hl23_cast_m16_0, hl23_cast_0_0, hl23_cast_1_0, hl23_cast_1_1, hl23_cast_1_11, hl23_cast_2_0, hl23_cast_4_0, hl23_cast_6_0, hl23_cast_8_0, hl23_cast_16_0, hl23_cast_20_0, hl23_cast_50_12, hl23_cast_63_49]
  rw [show ((((((((0 : ℝ) - ((4 : ℝ) * (x 0 * x 0))) - (16 : ℝ)) + (16 : ℝ)) + ((x 0 * x 0) * (x 3 * x 3))) - (((4 : ℝ) * (x 3 * x 3)) - (0 : ℝ))) - (0 : ℝ)) + ((4 : ℝ) * (((((4 : ℝ) + (x 0 * x 0)) - (4 : ℝ)) + (4 : ℝ)) + ((x 3 * x 3) - (4 : ℝ))))) = deltaX4 4 4 (x 0 * x 0) 4 4 (x 3 * x 3) from by unfold deltaX4; ring,
      show (((((((((x 0 * x 0) * (x 3 * x 3)) * ((((8 : ℝ) - (x 0 * x 0)) + (4 : ℝ)) + ((4 : ℝ) - (x 3 * x 3)))) + ((16 : ℝ) * (((((x 0 * x 0) - (4 : ℝ)) + (4 : ℝ)) - (4 : ℝ)) + ((x 3 * x 3) + (4 : ℝ))))) + ((16 : ℝ) * ((((((x 0 * x 0) + (4 : ℝ)) - (4 : ℝ)) + (x 3 * x 3)) + (4 : ℝ)) - (4 : ℝ)))) - ((16 : ℝ) * (x 3 * x 3))) - (((x 0 * x 0) * (4 : ℝ)) * (4 : ℝ))) - (((x 0 * x 0) * (4 : ℝ)) * (4 : ℝ))) - (((x 3 * x 3) * (4 : ℝ)) * (4 : ℝ))) = deltaX 4 4 (x 0 * x 0) 4 4 (x 3 * x 3) from by unfold deltaX; ring,
      zero_sub]

/-- base-t atom `C`: the certificate argument equals the bridge argument. -/
theorem hl23_base_C (x : Fin 6 → ℝ) :
    f166 x = ((-deltaX4 4 (x 0 * x 0) 4 4 (x 3 * x 3) 4) * (Real.sqrt (((16 : ℝ) * deltaX 4 (x 0 * x 0) 4 4 (x 3 * x 3) 4)))⁻¹) := by
  simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f65, f121, f122, f123, f124, f154, f155, f156, f157, f158, f159, f160, f161, f162, f163, f164, f165, f166]
  simp only [hl23_cast_m16_0, hl23_cast_0_0, hl23_cast_1_0, hl23_cast_1_1, hl23_cast_1_11, hl23_cast_2_0, hl23_cast_4_0, hl23_cast_6_0, hl23_cast_8_0, hl23_cast_16_0, hl23_cast_20_0, hl23_cast_50_12, hl23_cast_63_49]
  rw [show ((((((((0 : ℝ) - ((x 0 * x 0) * (4 : ℝ))) - (16 : ℝ)) + ((x 0 * x 0) * (x 3 * x 3))) + (16 : ℝ)) - (((x 3 * x 3) * (4 : ℝ)) - (0 : ℝ))) - (0 : ℝ)) + ((4 : ℝ) * (((((x 0 * x 0) + (4 : ℝ)) - (4 : ℝ)) + (x 3 * x 3)) + (0 : ℝ)))) = deltaX4 4 (x 0 * x 0) 4 4 (x 3 * x 3) 4 from by unfold deltaX4; ring,
      show (((((((((x 0 * x 0) * (x 3 * x 3)) * ((((8 : ℝ) - (x 0 * x 0)) + (4 : ℝ)) + ((4 : ℝ) - (x 3 * x 3)))) + ((16 : ℝ) * (((((x 0 * x 0) - (4 : ℝ)) + (4 : ℝ)) - (4 : ℝ)) + ((x 3 * x 3) + (4 : ℝ))))) + ((16 : ℝ) * ((((((x 0 * x 0) + (4 : ℝ)) - (4 : ℝ)) + (x 3 * x 3)) + (4 : ℝ)) - (4 : ℝ)))) - ((16 : ℝ) * (x 3 * x 3))) - (((x 0 * x 0) * (4 : ℝ)) * (4 : ℝ))) - (((x 0 * x 0) * (4 : ℝ)) * (4 : ℝ))) - (((x 3 * x 3) * (4 : ℝ)) * (4 : ℝ))) = deltaX 4 (x 0 * x 0) 4 4 (x 3 * x 3) 4 from by unfold deltaX; ring,
      zero_sub]

/-- base-t atom `D`: the certificate argument equals the bridge argument. -/
theorem hl23_base_D (x : Fin 6 → ℝ) :
    f214 x = ((-deltaX4 (x 3 * x 3) 4 4 (x 0 * x 0) 4 4) * (Real.sqrt ((((4 : ℝ) * (x 3 * x 3)) * deltaX (x 3 * x 3) 4 4 (x 0 * x 0) 4 4)))⁻¹) := by
  simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f59, f63, f65, f70, f197, f198, f199, f200, f201, f202, f203, f204, f205, f206, f207, f208, f209, f210, f211, f212, f213, f214]
  simp only [hl23_cast_m16_0, hl23_cast_0_0, hl23_cast_1_0, hl23_cast_1_1, hl23_cast_1_11, hl23_cast_2_0, hl23_cast_4_0, hl23_cast_6_0, hl23_cast_8_0, hl23_cast_16_0, hl23_cast_20_0, hl23_cast_50_12, hl23_cast_63_49]
  rw [show (((((((-16 : ℝ) - ((x 3 * x 3) * (x 0 * x 0))) + (16 : ℝ)) + (16 : ℝ)) - (16 : ℝ)) - (0 : ℝ)) + ((x 3 * x 3) * ((((8 : ℝ) - (x 3 * x 3)) + (4 : ℝ)) + ((4 : ℝ) - (x 0 * x 0))))) = deltaX4 (x 3 * x 3) 4 4 (x 0 * x 0) 4 4 from by unfold deltaX4; ring,
      show (((((((((x 0 * x 0) * (x 3 * x 3)) * ((((8 : ℝ) - (x 0 * x 0)) + (4 : ℝ)) + ((4 : ℝ) - (x 3 * x 3)))) + ((16 : ℝ) * (((((x 0 * x 0) - (4 : ℝ)) + (4 : ℝ)) - (4 : ℝ)) + ((x 3 * x 3) + (4 : ℝ))))) + ((16 : ℝ) * ((((((x 0 * x 0) + (4 : ℝ)) - (4 : ℝ)) + (x 3 * x 3)) + (4 : ℝ)) - (4 : ℝ)))) - ((16 : ℝ) * (x 3 * x 3))) - (((x 0 * x 0) * (4 : ℝ)) * (4 : ℝ))) - (((x 0 * x 0) * (4 : ℝ)) * (4 : ℝ))) - (((x 3 * x 3) * (4 : ℝ)) * (4 : ℝ))) = deltaX (x 3 * x 3) 4 4 (x 0 * x 0) 4 4 from by unfold deltaX; ring,
      zero_sub]

/-- base-t atom `E`: the certificate argument equals the bridge argument. -/
theorem hl23_base_E (x : Fin 6 → ℝ) :
    f256 x = ((-deltaX4 4 4 (x 3 * x 3) 4 4 (x 0 * x 0)) * (Real.sqrt (((16 : ℝ) * deltaX 4 4 (x 3 * x 3) 4 4 (x 0 * x 0))))⁻¹) := by
  simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f65, f104, f109, f121, f122, f123, f124, f197, f242, f243, f244, f245, f246, f247, f248, f249, f250, f251, f252, f253, f254, f255, f256]
  simp only [hl23_cast_m16_0, hl23_cast_0_0, hl23_cast_1_0, hl23_cast_1_1, hl23_cast_1_11, hl23_cast_2_0, hl23_cast_4_0, hl23_cast_6_0, hl23_cast_8_0, hl23_cast_16_0, hl23_cast_20_0, hl23_cast_50_12, hl23_cast_63_49]
  rw [show ((((((((0 : ℝ) - ((4 : ℝ) * (x 3 * x 3))) - (16 : ℝ)) + (16 : ℝ)) + ((x 3 * x 3) * (x 0 * x 0))) - (((4 : ℝ) * (x 0 * x 0)) - (0 : ℝ))) - (0 : ℝ)) + ((4 : ℝ) * (((((4 : ℝ) + (x 3 * x 3)) - (4 : ℝ)) + (4 : ℝ)) + ((x 0 * x 0) - (4 : ℝ))))) = deltaX4 4 4 (x 3 * x 3) 4 4 (x 0 * x 0) from by unfold deltaX4; ring,
      show (((((((((x 0 * x 0) * (x 3 * x 3)) * ((((8 : ℝ) - (x 0 * x 0)) + (4 : ℝ)) + ((4 : ℝ) - (x 3 * x 3)))) + ((16 : ℝ) * (((((x 0 * x 0) - (4 : ℝ)) + (4 : ℝ)) - (4 : ℝ)) + ((x 3 * x 3) + (4 : ℝ))))) + ((16 : ℝ) * ((((((x 0 * x 0) + (4 : ℝ)) - (4 : ℝ)) + (x 3 * x 3)) + (4 : ℝ)) - (4 : ℝ)))) - ((16 : ℝ) * (x 3 * x 3))) - (((x 0 * x 0) * (4 : ℝ)) * (4 : ℝ))) - (((x 0 * x 0) * (4 : ℝ)) * (4 : ℝ))) - (((x 3 * x 3) * (4 : ℝ)) * (4 : ℝ))) = deltaX 4 4 (x 3 * x 3) 4 4 (x 0 * x 0) from by unfold deltaX; ring,
      zero_sub]

/-- base-t atom `F`: the certificate argument equals the bridge argument. -/
theorem hl23_base_F (x : Fin 6 → ℝ) :
    f298 x = ((-deltaX4 4 (x 3 * x 3) 4 4 (x 0 * x 0) 4) * (Real.sqrt (((16 : ℝ) * deltaX 4 (x 3 * x 3) 4 4 (x 0 * x 0) 4)))⁻¹) := by
  simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f65, f121, f122, f123, f124, f161, f197, f285, f286, f287, f288, f289, f290, f291, f292, f293, f294, f295, f296, f297, f298]
  simp only [hl23_cast_m16_0, hl23_cast_0_0, hl23_cast_1_0, hl23_cast_1_1, hl23_cast_1_11, hl23_cast_2_0, hl23_cast_4_0, hl23_cast_6_0, hl23_cast_8_0, hl23_cast_16_0, hl23_cast_20_0, hl23_cast_50_12, hl23_cast_63_49]
  rw [show ((((((((0 : ℝ) - ((x 3 * x 3) * (4 : ℝ))) - (16 : ℝ)) + ((x 3 * x 3) * (x 0 * x 0))) + (16 : ℝ)) - (((x 0 * x 0) * (4 : ℝ)) - (0 : ℝ))) - (0 : ℝ)) + ((4 : ℝ) * (((((x 3 * x 3) + (4 : ℝ)) - (4 : ℝ)) + (x 0 * x 0)) + (0 : ℝ)))) = deltaX4 4 (x 3 * x 3) 4 4 (x 0 * x 0) 4 from by unfold deltaX4; ring,
      show (((((((((x 0 * x 0) * (x 3 * x 3)) * ((((8 : ℝ) - (x 0 * x 0)) + (4 : ℝ)) + ((4 : ℝ) - (x 3 * x 3)))) + ((16 : ℝ) * (((((x 0 * x 0) - (4 : ℝ)) + (4 : ℝ)) - (4 : ℝ)) + ((x 3 * x 3) + (4 : ℝ))))) + ((16 : ℝ) * ((((((x 0 * x 0) + (4 : ℝ)) - (4 : ℝ)) + (x 3 * x 3)) + (4 : ℝ)) - (4 : ℝ)))) - ((16 : ℝ) * (x 3 * x 3))) - (((x 0 * x 0) * (4 : ℝ)) * (4 : ℝ))) - (((x 0 * x 0) * (4 : ℝ)) * (4 : ℝ))) - (((x 3 * x 3) * (4 : ℝ)) * (4 : ℝ))) = deltaX 4 (x 3 * x 3) 4 4 (x 0 * x 0) 4 from by unfold deltaX; ring,
      zero_sub]

/-- certificate dih atom `A` (`16 * atan (halfatn4 t)` → `pi/2 + atan t'`). -/
theorem hl23_atom_A (x : Fin 6 → ℝ) :
    f103 x = Real.pi / 2 + Real.arctan ((-deltaX4 (x 0 * x 0) 4 4 (x 3 * x 3) 4 4) * (Real.sqrt ((((4 : ℝ) * (x 0 * x 0)) * deltaX (x 0 * x 0) 4 4 (x 3 * x 3) 4 4)))⁻¹) := by
  simp only [f103, f102, f101, f46, f56, f57, f58, f76, f77, f78, f79, f80, f81, f82, f83, f84, f85, f86, f87, f88, f89, f90, f91, f92, f93, f94, f95, f96, f97, f98, f99, f100, f101, f102, f103]
  simp only [hl23_cast_m16_0, hl23_cast_0_0, hl23_cast_1_0, hl23_cast_1_1, hl23_cast_1_11, hl23_cast_2_0, hl23_cast_4_0, hl23_cast_6_0, hl23_cast_8_0, hl23_cast_16_0, hl23_cast_20_0, hl23_cast_50_12, hl23_cast_63_49]
  rw [hl23_halfatn_eq, hl23_halfatn_eq, hl23_halfatn_eq, hl23_halfatn_eq]
  rw [show halfatn (halfatn (halfatn (halfatn (f75 x)))) = halfatn4 (f75 x) from rfl]
  rw [atan_halfatn4_eq (f75 x)]
  rw [hl23_base_A x]
  ring

/-- certificate dih atom `B` (`16 * atan (halfatn4 t)` → `pi/2 + atan t'`). -/
theorem hl23_atom_B (x : Fin 6 → ℝ) :
    f152 x = Real.pi / 2 + Real.arctan ((-deltaX4 4 4 (x 0 * x 0) 4 4 (x 3 * x 3)) * (Real.sqrt (((16 : ℝ) * deltaX 4 4 (x 0 * x 0) 4 4 (x 3 * x 3))))⁻¹) := by
  simp only [f152, f151, f150, f46, f56, f57, f58, f77, f126, f127, f128, f129, f130, f131, f132, f133, f134, f135, f136, f137, f138, f139, f140, f141, f142, f143, f144, f145, f146, f147, f148, f149, f150, f151, f152]
  simp only [hl23_cast_m16_0, hl23_cast_0_0, hl23_cast_1_0, hl23_cast_1_1, hl23_cast_1_11, hl23_cast_2_0, hl23_cast_4_0, hl23_cast_6_0, hl23_cast_8_0, hl23_cast_16_0, hl23_cast_20_0, hl23_cast_50_12, hl23_cast_63_49]
  rw [hl23_halfatn_eq, hl23_halfatn_eq, hl23_halfatn_eq, hl23_halfatn_eq]
  rw [show halfatn (halfatn (halfatn (halfatn (f125 x)))) = halfatn4 (f125 x) from rfl]
  rw [atan_halfatn4_eq (f125 x)]
  rw [hl23_base_B x]
  ring

/-- certificate dih atom `C` (`16 * atan (halfatn4 t)` → `pi/2 + atan t'`). -/
theorem hl23_atom_C (x : Fin 6 → ℝ) :
    f193 x = Real.pi / 2 + Real.arctan ((-deltaX4 4 (x 0 * x 0) 4 4 (x 3 * x 3) 4) * (Real.sqrt (((16 : ℝ) * deltaX 4 (x 0 * x 0) 4 4 (x 3 * x 3) 4)))⁻¹) := by
  simp only [f193, f192, f191, f46, f56, f57, f58, f77, f167, f168, f169, f170, f171, f172, f173, f174, f175, f176, f177, f178, f179, f180, f181, f182, f183, f184, f185, f186, f187, f188, f189, f190, f191, f192, f193]
  simp only [hl23_cast_m16_0, hl23_cast_0_0, hl23_cast_1_0, hl23_cast_1_1, hl23_cast_1_11, hl23_cast_2_0, hl23_cast_4_0, hl23_cast_6_0, hl23_cast_8_0, hl23_cast_16_0, hl23_cast_20_0, hl23_cast_50_12, hl23_cast_63_49]
  rw [hl23_halfatn_eq, hl23_halfatn_eq, hl23_halfatn_eq, hl23_halfatn_eq]
  rw [show halfatn (halfatn (halfatn (halfatn (f166 x)))) = halfatn4 (f166 x) from rfl]
  rw [atan_halfatn4_eq (f166 x)]
  rw [hl23_base_C x]
  ring

/-- certificate dih atom `D` (`16 * atan (halfatn4 t)` → `pi/2 + atan t'`). -/
theorem hl23_atom_D (x : Fin 6 → ℝ) :
    f241 x = Real.pi / 2 + Real.arctan ((-deltaX4 (x 3 * x 3) 4 4 (x 0 * x 0) 4 4) * (Real.sqrt ((((4 : ℝ) * (x 3 * x 3)) * deltaX (x 3 * x 3) 4 4 (x 0 * x 0) 4 4)))⁻¹) := by
  simp only [f241, f240, f239, f46, f56, f57, f58, f77, f215, f216, f217, f218, f219, f220, f221, f222, f223, f224, f225, f226, f227, f228, f229, f230, f231, f232, f233, f234, f235, f236, f237, f238, f239, f240, f241]
  simp only [hl23_cast_m16_0, hl23_cast_0_0, hl23_cast_1_0, hl23_cast_1_1, hl23_cast_1_11, hl23_cast_2_0, hl23_cast_4_0, hl23_cast_6_0, hl23_cast_8_0, hl23_cast_16_0, hl23_cast_20_0, hl23_cast_50_12, hl23_cast_63_49]
  rw [hl23_halfatn_eq, hl23_halfatn_eq, hl23_halfatn_eq, hl23_halfatn_eq]
  rw [show halfatn (halfatn (halfatn (halfatn (f214 x)))) = halfatn4 (f214 x) from rfl]
  rw [atan_halfatn4_eq (f214 x)]
  rw [hl23_base_D x]
  ring

/-- certificate dih atom `E` (`16 * atan (halfatn4 t)` → `pi/2 + atan t'`). -/
theorem hl23_atom_E (x : Fin 6 → ℝ) :
    f283 x = Real.pi / 2 + Real.arctan ((-deltaX4 4 4 (x 3 * x 3) 4 4 (x 0 * x 0)) * (Real.sqrt (((16 : ℝ) * deltaX 4 4 (x 3 * x 3) 4 4 (x 0 * x 0))))⁻¹) := by
  simp only [f283, f282, f281, f46, f56, f57, f58, f77, f257, f258, f259, f260, f261, f262, f263, f264, f265, f266, f267, f268, f269, f270, f271, f272, f273, f274, f275, f276, f277, f278, f279, f280, f281, f282, f283]
  simp only [hl23_cast_m16_0, hl23_cast_0_0, hl23_cast_1_0, hl23_cast_1_1, hl23_cast_1_11, hl23_cast_2_0, hl23_cast_4_0, hl23_cast_6_0, hl23_cast_8_0, hl23_cast_16_0, hl23_cast_20_0, hl23_cast_50_12, hl23_cast_63_49]
  rw [hl23_halfatn_eq, hl23_halfatn_eq, hl23_halfatn_eq, hl23_halfatn_eq]
  rw [show halfatn (halfatn (halfatn (halfatn (f256 x)))) = halfatn4 (f256 x) from rfl]
  rw [atan_halfatn4_eq (f256 x)]
  rw [hl23_base_E x]
  ring

/-- certificate dih atom `F` (`16 * atan (halfatn4 t)` → `pi/2 + atan t'`). -/
theorem hl23_atom_F (x : Fin 6 → ℝ) :
    f325 x = Real.pi / 2 + Real.arctan ((-deltaX4 4 (x 3 * x 3) 4 4 (x 0 * x 0) 4) * (Real.sqrt (((16 : ℝ) * deltaX 4 (x 3 * x 3) 4 4 (x 0 * x 0) 4)))⁻¹) := by
  simp only [f325, f324, f323, f46, f56, f57, f58, f77, f299, f300, f301, f302, f303, f304, f305, f306, f307, f308, f309, f310, f311, f312, f313, f314, f315, f316, f317, f318, f319, f320, f321, f322, f323, f324, f325]
  simp only [hl23_cast_m16_0, hl23_cast_0_0, hl23_cast_1_0, hl23_cast_1_1, hl23_cast_1_11, hl23_cast_2_0, hl23_cast_4_0, hl23_cast_6_0, hl23_cast_8_0, hl23_cast_16_0, hl23_cast_20_0, hl23_cast_50_12, hl23_cast_63_49]
  rw [hl23_halfatn_eq, hl23_halfatn_eq, hl23_halfatn_eq, hl23_halfatn_eq]
  rw [show halfatn (halfatn (halfatn (halfatn (f298 x)))) = halfatn4 (f298 x) from rfl]
  rw [atan_halfatn4_eq (f298 x)]
  rw [hl23_base_F x]
  ring

/-- certificate `f(y4/2)` coefficient atom. -/
theorem hl23_lm_atom (x : Fin 6 → ℝ) :
    f351 x = ((((63 : ℝ) / 50) - (x 3 * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) := by
  simp only [f3, f56, f347, f348, f349, f350, f351]
  simp only [hl23_cast_m16_0, hl23_cast_0_0, hl23_cast_1_0, hl23_cast_1_1, hl23_cast_1_11, hl23_cast_2_0, hl23_cast_4_0, hl23_cast_6_0, hl23_cast_8_0, hl23_cast_16_0, hl23_cast_20_0, hl23_cast_50_12, hl23_cast_63_49]

/-- certificate `deltaX` atom (inside `volY`). -/
theorem hl23_delta_atom (x : Fin 6 → ℝ) :
    f36 x = deltaX (x 0 * x 0) 4 4 (x 3 * x 3) 4 4 := by
  simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36]
  simp only [hl23_cast_m16_0, hl23_cast_0_0, hl23_cast_1_0, hl23_cast_1_1, hl23_cast_1_11, hl23_cast_2_0, hl23_cast_4_0, hl23_cast_6_0, hl23_cast_8_0, hl23_cast_16_0, hl23_cast_20_0, hl23_cast_50_12, hl23_cast_63_49]
  rw [show (((((((((x 0 * x 0) * (x 3 * x 3)) * ((((8 : ℝ) - (x 0 * x 0)) + (4 : ℝ)) + ((4 : ℝ) - (x 3 * x 3)))) + ((16 : ℝ) * (((((x 0 * x 0) - (4 : ℝ)) + (4 : ℝ)) - (4 : ℝ)) + ((x 3 * x 3) + (4 : ℝ))))) + ((16 : ℝ) * ((((((x 0 * x 0) + (4 : ℝ)) - (4 : ℝ)) + (x 3 * x 3)) + (4 : ℝ)) - (4 : ℝ)))) - ((16 : ℝ) * (x 3 * x 3))) - (((x 0 * x 0) * (4 : ℝ)) * (4 : ℝ))) - (((x 0 * x 0) * (4 : ℝ)) * (4 : ℝ))) - (((x 3 * x 3) * (4 : ℝ)) * (4 : ℝ))) = deltaX (x 0 * x 0) 4 4 (x 3 * x 3) 4 4 from by unfold deltaX; ring]

/-- **The hL23 bridge**: the certificate root equals `gamma4fgcy` on the
root box `[2.6508, 2.828427124747] × [2.05, 2.46352]`. -/
theorem Fcert_eq_target (x : Fin 6 → ℝ)
    (h1 : (2.6508 : ℝ) ≤ x 0) (h1' : x 0 ≤ (2828427124747 : ℝ) / 1000000000000)
    (h4 : (2.05 : ℝ) ≤ x 3) (h4' : x 3 ≤ (15397 : ℝ) / 6250) :
    Fcert0_ x = targetFun x := by
  -- certificate side: expand the quotient, then the eight atoms
  simp only [Fcert0_, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, f54, f55, f56, f57, f58, f59, f60, f61, f62, f63, f64, f65, f66, f67, f68, f69, f70, f71, f72, f73, f74, f75, f76, f77, f78, f79, f80, f81, f82, f83, f84, f85, f86, f87, f88, f89, f90, f91, f92, f93, f94, f95, f96, f97, f98, f99, f100, f101, f102, f104, f105, f106, f107, f108, f109, f110, f111, f112, f113, f114, f115, f116, f117, f118, f119, f120, f121, f122, f123, f124, f125, f126, f127, f128, f129, f130, f131, f132, f133, f134, f135, f136, f137, f138, f139, f140, f141, f142, f143, f144, f145, f146, f147, f148, f149, f150, f151, f153, f154, f155, f156, f157, f158, f159, f160, f161, f162, f163, f164, f165, f166, f167, f168, f169, f170, f171, f172, f173, f174, f175, f176, f177, f178, f179, f180, f181, f182, f183, f184, f185, f186, f187, f188, f189, f190, f191, f192, f194, f195, f196, f197, f198, f199, f200, f201, f202, f203, f204, f205, f206, f207, f208, f209, f210, f211, f212, f213, f214, f215, f216, f217, f218, f219, f220, f221, f222, f223, f224, f225, f226, f227, f228, f229, f230, f231, f232, f233, f234, f235, f236, f237, f238, f239, f240, f242, f243, f244, f245, f246, f247, f248, f249, f250, f251, f252, f253, f254, f255, f256, f257, f258, f259, f260, f261, f262, f263, f264, f265, f266, f267, f268, f269, f270, f271, f272, f273, f274, f275, f276, f277, f278, f279, f280, f281, f282, f284, f285, f286, f287, f288, f289, f290, f291, f292, f293, f294, f295, f296, f297, f298, f299, f300, f301, f302, f303, f304, f305, f306, f307, f308, f309, f310, f311, f312, f313, f314, f315, f316, f317, f318, f319, f320, f321, f322, f323, f324, f326, f327, f328, f329, f330, f331, f332, f333, f334, f335, f336, f337, f338, f339, f340, f341, f342, f343, f344, f345, f346, f347, f348, f349, f350, f352, f353, f354, f355, f356, f357, f358]
  rw [hl23_atom_A x, hl23_atom_B x, hl23_atom_C x, hl23_atom_D x, hl23_atom_E x, hl23_atom_F x, hl23_delta_atom x, hl23_lm_atom x]
  simp only [hl23_cast_m16_0, hl23_cast_0_0, hl23_cast_1_0, hl23_cast_1_1, hl23_cast_1_11, hl23_cast_2_0, hl23_cast_4_0, hl23_cast_6_0, hl23_cast_8_0, hl23_cast_16_0, hl23_cast_20_0, hl23_cast_50_12, hl23_cast_63_49]
  -- target side
  rw [show targetFun x = gamma4fgcy (x 0) 2 2 (x 3) 2 2 lmfun from rfl]
  unfold gamma4fgcy volY vol4f volXf solY mm1 mm2 tau0 lmfun h0
  rw [hl23_dih_A x h1 h1' h4 h4', hl23_dih_B x h1 h1' h4 h4', hl23_dih_C x h1 h1' h4 h4', hl23_dih_D x h1 h1' h4 h4', hl23_dih_E x h1 h1' h4 h4', hl23_dih_F x h1 h1' h4 h4']
  -- lmfun branches on the root box
  rw [if_neg (by linarith : ¬ (x 0 / 2 ≤ (1.26 : ℝ)))]
  rw [if_pos (by linarith : x 3 / 2 ≤ (1.26 : ℝ))]
  rw [if_pos (by norm_num : (2 : ℝ) / 2 ≤ (1.26 : ℝ))]
  ring_nf

#print axioms hl23_dih_A
#print axioms hl23_dih_B
#print axioms hl23_dih_C
#print axioms hl23_dih_D
#print axioms hl23_dih_E
#print axioms hl23_dih_F
#print axioms hl23_base_A
#print axioms hl23_atom_A
#print axioms hl23_delta_atom
#print axioms hl23_lm_atom
#print axioms Fcert_eq_target

end Kepler.Text.Hl23
