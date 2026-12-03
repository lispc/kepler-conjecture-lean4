/-
Kepler.Text.OxRibcyxu.OxRibcyxuBridge — lane `ox-wave0-align-w1` (2026-12-03).

**Box-free expression bridge** for the Ox 413-node `gamma4fgcy` value DAG
(tag-11 wide `atan`): `f412 x = gamma4Lin x` whenever all coordinates are
positive and `deltaX` is positive.  The proof body is the landed
`QitnpeaAlign.Fcert_eq_target` `have`-chain (one `have` per DAG node, the 14
`dihAtnP*_eq_dihY` rewrites, one closing `ring_nf`); only the box-hypothesis
preamble is replaced by the two explicit side conditions, so the same lemma
serves every leaf box in the `Delta > 0` region.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.QitnpeaAlignKit
import Kepler.Text.TaylorCert.QAL0000Align

namespace Kepler.Text.OxRibcyxu

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero)
open Kepler.Text.QitnpeaAlign

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- **The DAG function is `gamma4Lin`** (box-free: `x_i > 0` and `Delta > 0`). -/
theorem Fcert_eq_target_rib (x : Fin 6 → ℝ)
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx2 : 0 < x 2)
    (hx3 : 0 < x 3) (hx4 : 0 < x 4) (hx5 : 0 < x 5)
    (hD0 : 0 < deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) :
    f412 x = gamma4Lin (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  have hDp0 : (0 : ℝ) < deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by
    rw [← deltaX_sym0]; exact hD0
  have hDp1 : (0 : ℝ) < deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) := by
    rw [← deltaX_sym1]; exact hD0
  have hDp2 : (0 : ℝ) < deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) := by
    rw [← deltaX_sym2]; exact hD0
  have hDp3 : (0 : ℝ) < deltaX (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) := by
    rw [← deltaX_sym3]; exact hD0
  have hDp4 : (0 : ℝ) < deltaX (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2) := by
    rw [← deltaX_sym4]; exact hD0
  have hDp5 : (0 : ℝ) < deltaX (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) := by
    rw [← deltaX_sym5]; exact hD0
  have hDp6 : (0 : ℝ) < deltaX (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) := by
    rw [← deltaX_sym6]; exact hD0
  have hDp7 : (0 : ℝ) < deltaX (x 4 * x 4) (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) := by
    rw [← deltaX_sym7]; exact hD0
  have hDp8 : (0 : ℝ) < deltaX (x 3 * x 3) (x 4 * x 4) (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) := by
    rw [← deltaX_sym8]; exact hD0
  have hDp9 : (0 : ℝ) < deltaX (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) := by
    rw [← deltaX_sym9]; exact hD0
  have hDp10 : (0 : ℝ) < deltaX (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) := by
    rw [← deltaX_sym10]; exact hD0
  have hDp11 : (0 : ℝ) < deltaX (x 3 * x 3) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) := by
    rw [← deltaX_sym11]; exact hD0
  have hDp12 : (0 : ℝ) < deltaX (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) (x 2 * x 2) (x 0 * x 0) := by
    rw [← deltaX_sym12]; exact hD0
  have hDp13 : (0 : ℝ) < deltaX (x 5 * x 5) (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) := by
    rw [← deltaX_sym13]; exact hD0
  have h0 : f0 x = (0 : ℝ) := by norm_num [f0]
  have h1 : f1 x = (x 0) := rfl
  have h2 : f2 x = ((x 0) * (x 0)) := by
    rw [show f2 x = f1 x * f1 x from rfl, h1]
  have h3 : f3 x = (x 3) := rfl
  have h4 : f4 x = ((x 3) * (x 3)) := by
    rw [show f4 x = f3 x * f3 x from rfl, h3]
  have h5 : f5 x = (((x 0) * (x 0)) * ((x 3) * (x 3))) := by
    rw [show f5 x = f2 x * f4 x from rfl, h2, h4]
  have h6 : f6 x = (x 1) := rfl
  have h7 : f7 x = ((x 1) * (x 1)) := by
    rw [show f7 x = f6 x * f6 x from rfl, h6]
  have h8 : f8 x = (x 2) := rfl
  have h9 : f9 x = ((x 2) * (x 2)) := by
    rw [show f9 x = f8 x * f8 x from rfl, h8]
  have h10 : f10 x = (((x 1) * (x 1)) + ((x 2) * (x 2))) := by
    rw [show f10 x = f7 x + f9 x from rfl, h7, h9]
  have h11 : f11 x = ((((x 1) * (x 1)) + ((x 2) * (x 2))) - ((x 0) * (x 0))) := by
    rw [show f11 x = f10 x - f2 x from rfl, h10, h2]
  have h12 : f12 x = (x 4) := rfl
  have h13 : f13 x = ((x 4) * (x 4)) := by
    rw [show f13 x = f12 x * f12 x from rfl, h12]
  have h14 : f14 x = (((((x 1) * (x 1)) + ((x 2) * (x 2))) - ((x 0) * (x 0))) + ((x 4) * (x 4))) := by
    rw [show f14 x = f11 x + f13 x from rfl, h11, h13]
  have h15 : f15 x = (x 5) := rfl
  have h16 : f16 x = ((x 5) * (x 5)) := by
    rw [show f16 x = f15 x * f15 x from rfl, h15]
  have h17 : f17 x = (((x 5) * (x 5)) - ((x 3) * (x 3))) := by
    rw [show f17 x = f16 x - f4 x from rfl, h16, h4]
  have h18 : f18 x = ((((((x 1) * (x 1)) + ((x 2) * (x 2))) - ((x 0) * (x 0))) + ((x 4) * (x 4))) + (((x 5) * (x 5)) - ((x 3) * (x 3)))) := by
    rw [show f18 x = f14 x + f17 x from rfl, h14, h17]
  have h19 : f19 x = ((((x 0) * (x 0)) * ((x 3) * (x 3))) * ((((((x 1) * (x 1)) + ((x 2) * (x 2))) - ((x 0) * (x 0))) + ((x 4) * (x 4))) + (((x 5) * (x 5)) - ((x 3) * (x 3))))) := by
    rw [show f19 x = f5 x * f18 x from rfl, h5, h18]
  have h20 : f20 x = (((x 1) * (x 1)) * ((x 4) * (x 4))) := by
    rw [show f20 x = f7 x * f13 x from rfl, h7, h13]
  have h21 : f21 x = (((x 0) * (x 0)) - ((x 1) * (x 1))) := by
    rw [show f21 x = f2 x - f7 x from rfl, h2, h7]
  have h22 : f22 x = ((((x 0) * (x 0)) - ((x 1) * (x 1))) + ((x 2) * (x 2))) := by
    rw [show f22 x = f21 x + f9 x from rfl, h21, h9]
  have h23 : f23 x = (((((x 0) * (x 0)) - ((x 1) * (x 1))) + ((x 2) * (x 2))) - ((x 4) * (x 4))) := by
    rw [show f23 x = f22 x - f13 x from rfl, h22, h13]
  have h24 : f24 x = (((x 3) * (x 3)) + ((x 5) * (x 5))) := by
    rw [show f24 x = f4 x + f16 x from rfl, h4, h16]
  have h25 : f25 x = ((((((x 0) * (x 0)) - ((x 1) * (x 1))) + ((x 2) * (x 2))) - ((x 4) * (x 4))) + (((x 3) * (x 3)) + ((x 5) * (x 5)))) := by
    rw [show f25 x = f23 x + f24 x from rfl, h23, h24]
  have h26 : f26 x = ((((x 1) * (x 1)) * ((x 4) * (x 4))) * ((((((x 0) * (x 0)) - ((x 1) * (x 1))) + ((x 2) * (x 2))) - ((x 4) * (x 4))) + (((x 3) * (x 3)) + ((x 5) * (x 5))))) := by
    rw [show f26 x = f20 x * f25 x from rfl, h20, h25]
  have h27 : f27 x = (((((x 0) * (x 0)) * ((x 3) * (x 3))) * ((((((x 1) * (x 1)) + ((x 2) * (x 2))) - ((x 0) * (x 0))) + ((x 4) * (x 4))) + (((x 5) * (x 5)) - ((x 3) * (x 3))))) + ((((x 1) * (x 1)) * ((x 4) * (x 4))) * ((((((x 0) * (x 0)) - ((x 1) * (x 1))) + ((x 2) * (x 2))) - ((x 4) * (x 4))) + (((x 3) * (x 3)) + ((x 5) * (x 5)))))) := by
    rw [show f27 x = f19 x + f26 x from rfl, h19, h26]
  have h28 : f28 x = (((x 2) * (x 2)) * ((x 5) * (x 5))) := by
    rw [show f28 x = f9 x * f16 x from rfl, h9, h16]
  have h29 : f29 x = (((x 0) * (x 0)) + ((x 1) * (x 1))) := by
    rw [show f29 x = f2 x + f7 x from rfl, h2, h7]
  have h30 : f30 x = ((((x 0) * (x 0)) + ((x 1) * (x 1))) - ((x 2) * (x 2))) := by
    rw [show f30 x = f29 x - f9 x from rfl, h29, h9]
  have h31 : f31 x = (((((x 0) * (x 0)) + ((x 1) * (x 1))) - ((x 2) * (x 2))) + ((x 3) * (x 3))) := by
    rw [show f31 x = f30 x + f4 x from rfl, h30, h4]
  have h32 : f32 x = ((((((x 0) * (x 0)) + ((x 1) * (x 1))) - ((x 2) * (x 2))) + ((x 3) * (x 3))) + ((x 4) * (x 4))) := by
    rw [show f32 x = f31 x + f13 x from rfl, h31, h13]
  have h33 : f33 x = (((((((x 0) * (x 0)) + ((x 1) * (x 1))) - ((x 2) * (x 2))) + ((x 3) * (x 3))) + ((x 4) * (x 4))) - ((x 5) * (x 5))) := by
    rw [show f33 x = f32 x - f16 x from rfl, h32, h16]
  have h34 : f34 x = ((((x 2) * (x 2)) * ((x 5) * (x 5))) * (((((((x 0) * (x 0)) + ((x 1) * (x 1))) - ((x 2) * (x 2))) + ((x 3) * (x 3))) + ((x 4) * (x 4))) - ((x 5) * (x 5)))) := by
    rw [show f34 x = f28 x * f33 x from rfl, h28, h33]
  have h35 : f35 x = ((((((x 0) * (x 0)) * ((x 3) * (x 3))) * ((((((x 1) * (x 1)) + ((x 2) * (x 2))) - ((x 0) * (x 0))) + ((x 4) * (x 4))) + (((x 5) * (x 5)) - ((x 3) * (x 3))))) + ((((x 1) * (x 1)) * ((x 4) * (x 4))) * ((((((x 0) * (x 0)) - ((x 1) * (x 1))) + ((x 2) * (x 2))) - ((x 4) * (x 4))) + (((x 3) * (x 3)) + ((x 5) * (x 5)))))) + ((((x 2) * (x 2)) * ((x 5) * (x 5))) * (((((((x 0) * (x 0)) + ((x 1) * (x 1))) - ((x 2) * (x 2))) + ((x 3) * (x 3))) + ((x 4) * (x 4))) - ((x 5) * (x 5))))) := by
    rw [show f35 x = f27 x + f34 x from rfl, h27, h34]
  have h36 : f36 x = (((x 1) * (x 1)) * ((x 2) * (x 2))) := by
    rw [show f36 x = f7 x * f9 x from rfl, h7, h9]
  have h37 : f37 x = ((((x 1) * (x 1)) * ((x 2) * (x 2))) * ((x 3) * (x 3))) := by
    rw [show f37 x = f36 x * f4 x from rfl, h36, h4]
  have h38 : f38 x = (((((((x 0) * (x 0)) * ((x 3) * (x 3))) * ((((((x 1) * (x 1)) + ((x 2) * (x 2))) - ((x 0) * (x 0))) + ((x 4) * (x 4))) + (((x 5) * (x 5)) - ((x 3) * (x 3))))) + ((((x 1) * (x 1)) * ((x 4) * (x 4))) * ((((((x 0) * (x 0)) - ((x 1) * (x 1))) + ((x 2) * (x 2))) - ((x 4) * (x 4))) + (((x 3) * (x 3)) + ((x 5) * (x 5)))))) + ((((x 2) * (x 2)) * ((x 5) * (x 5))) * (((((((x 0) * (x 0)) + ((x 1) * (x 1))) - ((x 2) * (x 2))) + ((x 3) * (x 3))) + ((x 4) * (x 4))) - ((x 5) * (x 5))))) - ((((x 1) * (x 1)) * ((x 2) * (x 2))) * ((x 3) * (x 3)))) := by
    rw [show f38 x = f35 x - f37 x from rfl, h35, h37]
  have h39 : f39 x = (((x 0) * (x 0)) * ((x 2) * (x 2))) := by
    rw [show f39 x = f2 x * f9 x from rfl, h2, h9]
  have h40 : f40 x = ((((x 0) * (x 0)) * ((x 2) * (x 2))) * ((x 4) * (x 4))) := by
    rw [show f40 x = f39 x * f13 x from rfl, h39, h13]
  have h41 : f41 x = ((((((((x 0) * (x 0)) * ((x 3) * (x 3))) * ((((((x 1) * (x 1)) + ((x 2) * (x 2))) - ((x 0) * (x 0))) + ((x 4) * (x 4))) + (((x 5) * (x 5)) - ((x 3) * (x 3))))) + ((((x 1) * (x 1)) * ((x 4) * (x 4))) * ((((((x 0) * (x 0)) - ((x 1) * (x 1))) + ((x 2) * (x 2))) - ((x 4) * (x 4))) + (((x 3) * (x 3)) + ((x 5) * (x 5)))))) + ((((x 2) * (x 2)) * ((x 5) * (x 5))) * (((((((x 0) * (x 0)) + ((x 1) * (x 1))) - ((x 2) * (x 2))) + ((x 3) * (x 3))) + ((x 4) * (x 4))) - ((x 5) * (x 5))))) - ((((x 1) * (x 1)) * ((x 2) * (x 2))) * ((x 3) * (x 3)))) - ((((x 0) * (x 0)) * ((x 2) * (x 2))) * ((x 4) * (x 4)))) := by
    rw [show f41 x = f38 x - f40 x from rfl, h38, h40]
  have h42 : f42 x = (((x 0) * (x 0)) * ((x 1) * (x 1))) := by
    rw [show f42 x = f2 x * f7 x from rfl, h2, h7]
  have h43 : f43 x = ((((x 0) * (x 0)) * ((x 1) * (x 1))) * ((x 5) * (x 5))) := by
    rw [show f43 x = f42 x * f16 x from rfl, h42, h16]
  have h44 : f44 x = (((((((((x 0) * (x 0)) * ((x 3) * (x 3))) * ((((((x 1) * (x 1)) + ((x 2) * (x 2))) - ((x 0) * (x 0))) + ((x 4) * (x 4))) + (((x 5) * (x 5)) - ((x 3) * (x 3))))) + ((((x 1) * (x 1)) * ((x 4) * (x 4))) * ((((((x 0) * (x 0)) - ((x 1) * (x 1))) + ((x 2) * (x 2))) - ((x 4) * (x 4))) + (((x 3) * (x 3)) + ((x 5) * (x 5)))))) + ((((x 2) * (x 2)) * ((x 5) * (x 5))) * (((((((x 0) * (x 0)) + ((x 1) * (x 1))) - ((x 2) * (x 2))) + ((x 3) * (x 3))) + ((x 4) * (x 4))) - ((x 5) * (x 5))))) - ((((x 1) * (x 1)) * ((x 2) * (x 2))) * ((x 3) * (x 3)))) - ((((x 0) * (x 0)) * ((x 2) * (x 2))) * ((x 4) * (x 4)))) - ((((x 0) * (x 0)) * ((x 1) * (x 1))) * ((x 5) * (x 5)))) := by
    rw [show f44 x = f41 x - f43 x from rfl, h41, h43]
  have h45 : f45 x = (((x 3) * (x 3)) * ((x 4) * (x 4))) := by
    rw [show f45 x = f4 x * f13 x from rfl, h4, h13]
  have h46 : f46 x = ((((x 3) * (x 3)) * ((x 4) * (x 4))) * ((x 5) * (x 5))) := by
    rw [show f46 x = f45 x * f16 x from rfl, h45, h16]
  have h47 : f47 x = (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) := by
    rw [show f47 x = f44 x - f46 x from rfl, h44, h46]
    unfold deltaX; ring
  have h48 : f48 x = Real.sqrt ((deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5))) := by
    rw [show f48 x = Real.sqrt (f47 x) from rfl, h47]
  have h49 : f49 x = ((1 : ℝ) / 12) := by norm_num [f49]
  have h50 : f50 x = (Real.sqrt ((deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5))) * ((1 : ℝ) / 12)) := by
    rw [show f50 x = f48 x * f49 x from rfl, h48, h49]
  have h51 : f51 x = (2 : ℝ) := by norm_num [f51]
  have h52 : f52 x = sol0 := rfl
  have h53 : f53 x = (8 : ℝ) := by norm_num [f53]
  have h54 : f54 x = Real.sqrt ((8 : ℝ)) := by
    rw [show f54 x = Real.sqrt (f53 x) from rfl, h53]
  have h55 : f55 x = (sol0 * Real.sqrt ((8 : ℝ))) := by
    rw [show f55 x = f52 x * f54 x from rfl, h52, h54]
  have h56 : f56 x = (4 : ℝ) := by norm_num [f56]
  have h57 : f57 x = Real.pi := rfl
  have h58 : f58 x = ((4 : ℝ) * Real.pi) := by
    rw [show f58 x = f56 x * f57 x from rfl, h56, h57]
  have h59 : f59 x = (20 : ℝ) := by norm_num [f59]
  have h60 : f60 x = ((20 : ℝ) * sol0) := by
    rw [show f60 x = f59 x * f52 x from rfl, h59, h52]
  have h61 : f61 x = (((4 : ℝ) * Real.pi) - ((20 : ℝ) * sol0)) := by
    rw [show f61 x = f58 x - f60 x from rfl, h58, h60]
  have h62 : f62 x = ((((4 : ℝ) * Real.pi) - ((20 : ℝ) * sol0)))⁻¹ := by
    rw [show f62 x = (f61 x)⁻¹ from rfl, h61]
  have h63 : f63 x = ((sol0 * Real.sqrt ((8 : ℝ))) * ((((4 : ℝ) * Real.pi) - ((20 : ℝ) * sol0)))⁻¹) := by
    rw [show f63 x = f55 x * f62 x from rfl, h55, h62]
  have h64 : f64 x = ((2 : ℝ) * ((sol0 * Real.sqrt ((8 : ℝ))) * ((((4 : ℝ) * Real.pi) - ((20 : ℝ) * sol0)))⁻¹)) := by
    rw [show f64 x = f51 x * f63 x from rfl, h51, h63]
  have h65 : f65 x = (Real.pi)⁻¹ := by
    rw [show f65 x = (f57 x)⁻¹ from rfl, h57]
  have h66 : f66 x = (((2 : ℝ) * ((sol0 * Real.sqrt ((8 : ℝ))) * ((((4 : ℝ) * Real.pi) - ((20 : ℝ) * sol0)))⁻¹)) * (Real.pi)⁻¹) := by
    rw [show f66 x = f64 x * f65 x from rfl, h64, h65]
  have h67 : f67 x = ((1 : ℝ) / 2) := by norm_num [f67]
  have h68 : f68 x = (Real.pi * ((1 : ℝ) / 2)) := by
    rw [show f68 x = f57 x * f67 x from rfl, h57, h67]
  have h69 : f69 x = (0 : ℝ) := by norm_num [f69]
  have h70 : f70 x = ((0 : ℝ) - (((x 1) * (x 1)) * ((x 2) * (x 2)))) := by
    rw [show f70 x = f69 x - f36 x from rfl, h69, h36]
  have h71 : f71 x = (((0 : ℝ) - (((x 1) * (x 1)) * ((x 2) * (x 2)))) - (((x 0) * (x 0)) * ((x 3) * (x 3)))) := by
    rw [show f71 x = f70 x - f5 x from rfl, h70, h5]
  have h72 : f72 x = ((((0 : ℝ) - (((x 1) * (x 1)) * ((x 2) * (x 2)))) - (((x 0) * (x 0)) * ((x 3) * (x 3)))) + (((x 1) * (x 1)) * ((x 4) * (x 4)))) := by
    rw [show f72 x = f71 x + f20 x from rfl, h71, h20]
  have h73 : f73 x = (((((0 : ℝ) - (((x 1) * (x 1)) * ((x 2) * (x 2)))) - (((x 0) * (x 0)) * ((x 3) * (x 3)))) + (((x 1) * (x 1)) * ((x 4) * (x 4)))) + (((x 2) * (x 2)) * ((x 5) * (x 5)))) := by
    rw [show f73 x = f72 x + f28 x from rfl, h72, h28]
  have h74 : f74 x = (((x 4) * (x 4)) * ((x 5) * (x 5))) := by
    rw [show f74 x = f13 x * f16 x from rfl, h13, h16]
  have h75 : f75 x = ((((x 4) * (x 4)) * ((x 5) * (x 5))) - (0 : ℝ)) := by
    rw [show f75 x = f74 x - f69 x from rfl, h74, h69]
  have h76 : f76 x = ((((((0 : ℝ) - (((x 1) * (x 1)) * ((x 2) * (x 2)))) - (((x 0) * (x 0)) * ((x 3) * (x 3)))) + (((x 1) * (x 1)) * ((x 4) * (x 4)))) + (((x 2) * (x 2)) * ((x 5) * (x 5)))) - ((((x 4) * (x 4)) * ((x 5) * (x 5))) - (0 : ℝ))) := by
    rw [show f76 x = f73 x - f75 x from rfl, h73, h75]
  have h77 : f77 x = (((((((0 : ℝ) - (((x 1) * (x 1)) * ((x 2) * (x 2)))) - (((x 0) * (x 0)) * ((x 3) * (x 3)))) + (((x 1) * (x 1)) * ((x 4) * (x 4)))) + (((x 2) * (x 2)) * ((x 5) * (x 5)))) - ((((x 4) * (x 4)) * ((x 5) * (x 5))) - (0 : ℝ))) - (0 : ℝ)) := by
    rw [show f77 x = f76 x - f69 x from rfl, h76, h69]
  have h78 : f78 x = (((x 0) * (x 0)) * ((((((x 1) * (x 1)) + ((x 2) * (x 2))) - ((x 0) * (x 0))) + ((x 4) * (x 4))) + (((x 5) * (x 5)) - ((x 3) * (x 3))))) := by
    rw [show f78 x = f2 x * f18 x from rfl, h2, h18]
  have h79 : f79 x = (deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) := by
    rw [show f79 x = f77 x + f78 x from rfl, h77, h78]
    unfold deltaX4; ring
  have h80 : f80 x = ((0 : ℝ) - (deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5))) := by
    rw [show f80 x = f0 x - f79 x from rfl, h0, h79]
  have h81 : f81 x = ((4 : ℝ) * ((x 0) * (x 0))) := by
    rw [show f81 x = f56 x * f2 x from rfl, h56, h2]
  have h82 : f82 x = (((4 : ℝ) * ((x 0) * (x 0))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5))) := by
    rw [show f82 x = f81 x * f47 x from rfl, h81, h47]
  have h83 : f83 x = Real.sqrt ((((4 : ℝ) * ((x 0) * (x 0))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))) := by
    rw [show f83 x = Real.sqrt (f82 x) from rfl, h82]
  have h84 : f84 x = (Real.sqrt ((((4 : ℝ) * ((x 0) * (x 0))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹ := by
    rw [show f84 x = (f83 x)⁻¹ from rfl, h83]
  have h85 : f85 x = (((0 : ℝ) - (deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5))) * (Real.sqrt ((((4 : ℝ) * ((x 0) * (x 0))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹) := by
    rw [show f85 x = f80 x * f84 x from rfl, h80, h84]
  have h86 : f86 x = Real.arctan ((((0 : ℝ) - (deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5))) * (Real.sqrt ((((4 : ℝ) * ((x 0) * (x 0))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹)) := by
    rw [show f86 x = Real.arctan (f85 x) from rfl, h85]
  have h87 : f87 x = (dihAtnP0 x) := by
    rw [show f87 x = f68 x + f86 x from rfl, h68, h86, deltaX_sym0]
    unfold dihAtnP0
    congr 1
    ring
  have h88 : f88 x = (((x 2) * (x 2)) * ((x 0) * (x 0))) := by
    rw [show f88 x = f9 x * f2 x from rfl, h9, h2]
  have h89 : f89 x = ((0 : ℝ) - (((x 2) * (x 2)) * ((x 0) * (x 0)))) := by
    rw [show f89 x = f69 x - f88 x from rfl, h69, h88]
  have h90 : f90 x = (((0 : ℝ) - (((x 2) * (x 2)) * ((x 0) * (x 0)))) - (((x 1) * (x 1)) * ((x 4) * (x 4)))) := by
    rw [show f90 x = f89 x - f20 x from rfl, h89, h20]
  have h91 : f91 x = ((((0 : ℝ) - (((x 2) * (x 2)) * ((x 0) * (x 0)))) - (((x 1) * (x 1)) * ((x 4) * (x 4)))) + (((x 2) * (x 2)) * ((x 5) * (x 5)))) := by
    rw [show f91 x = f90 x + f28 x from rfl, h90, h28]
  have h92 : f92 x = (((((0 : ℝ) - (((x 2) * (x 2)) * ((x 0) * (x 0)))) - (((x 1) * (x 1)) * ((x 4) * (x 4)))) + (((x 2) * (x 2)) * ((x 5) * (x 5)))) + (((x 0) * (x 0)) * ((x 3) * (x 3)))) := by
    rw [show f92 x = f91 x + f5 x from rfl, h91, h5]
  have h93 : f93 x = (((x 5) * (x 5)) * ((x 3) * (x 3))) := by
    rw [show f93 x = f16 x * f4 x from rfl, h16, h4]
  have h94 : f94 x = ((((x 5) * (x 5)) * ((x 3) * (x 3))) - (0 : ℝ)) := by
    rw [show f94 x = f93 x - f69 x from rfl, h93, h69]
  have h95 : f95 x = ((((((0 : ℝ) - (((x 2) * (x 2)) * ((x 0) * (x 0)))) - (((x 1) * (x 1)) * ((x 4) * (x 4)))) + (((x 2) * (x 2)) * ((x 5) * (x 5)))) + (((x 0) * (x 0)) * ((x 3) * (x 3)))) - ((((x 5) * (x 5)) * ((x 3) * (x 3))) - (0 : ℝ))) := by
    rw [show f95 x = f92 x - f94 x from rfl, h92, h94]
  have h96 : f96 x = (((((((0 : ℝ) - (((x 2) * (x 2)) * ((x 0) * (x 0)))) - (((x 1) * (x 1)) * ((x 4) * (x 4)))) + (((x 2) * (x 2)) * ((x 5) * (x 5)))) + (((x 0) * (x 0)) * ((x 3) * (x 3)))) - ((((x 5) * (x 5)) * ((x 3) * (x 3))) - (0 : ℝ))) - (0 : ℝ)) := by
    rw [show f96 x = f95 x - f69 x from rfl, h95, h69]
  have h97 : f97 x = (((x 2) * (x 2)) + ((x 0) * (x 0))) := by
    rw [show f97 x = f9 x + f2 x from rfl, h9, h2]
  have h98 : f98 x = ((((x 2) * (x 2)) + ((x 0) * (x 0))) - ((x 1) * (x 1))) := by
    rw [show f98 x = f97 x - f7 x from rfl, h97, h7]
  have h99 : f99 x = (((((x 2) * (x 2)) + ((x 0) * (x 0))) - ((x 1) * (x 1))) + ((x 5) * (x 5))) := by
    rw [show f99 x = f98 x + f16 x from rfl, h98, h16]
  have h100 : f100 x = (((x 3) * (x 3)) - ((x 4) * (x 4))) := by
    rw [show f100 x = f4 x - f13 x from rfl, h4, h13]
  have h101 : f101 x = ((((((x 2) * (x 2)) + ((x 0) * (x 0))) - ((x 1) * (x 1))) + ((x 5) * (x 5))) + (((x 3) * (x 3)) - ((x 4) * (x 4)))) := by
    rw [show f101 x = f99 x + f100 x from rfl, h99, h100]
  have h102 : f102 x = (((x 1) * (x 1)) * ((((((x 2) * (x 2)) + ((x 0) * (x 0))) - ((x 1) * (x 1))) + ((x 5) * (x 5))) + (((x 3) * (x 3)) - ((x 4) * (x 4))))) := by
    rw [show f102 x = f7 x * f101 x from rfl, h7, h101]
  have h103 : f103 x = (deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3)) := by
    rw [show f103 x = f96 x + f102 x from rfl, h96, h102]
    unfold deltaX4; ring
  have h104 : f104 x = ((0 : ℝ) - (deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3))) := by
    rw [show f104 x = f0 x - f103 x from rfl, h0, h103]
  have h105 : f105 x = ((4 : ℝ) * ((x 1) * (x 1))) := by
    rw [show f105 x = f56 x * f7 x from rfl, h56, h7]
  have h106 : f106 x = (((4 : ℝ) * ((x 1) * (x 1))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5))) := by
    rw [show f106 x = f105 x * f47 x from rfl, h105, h47]
  have h107 : f107 x = Real.sqrt ((((4 : ℝ) * ((x 1) * (x 1))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))) := by
    rw [show f107 x = Real.sqrt (f106 x) from rfl, h106]
  have h108 : f108 x = (Real.sqrt ((((4 : ℝ) * ((x 1) * (x 1))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹ := by
    rw [show f108 x = (f107 x)⁻¹ from rfl, h107]
  have h109 : f109 x = (((0 : ℝ) - (deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3))) * (Real.sqrt ((((4 : ℝ) * ((x 1) * (x 1))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹) := by
    rw [show f109 x = f104 x * f108 x from rfl, h104, h108]
  have h110 : f110 x = Real.arctan ((((0 : ℝ) - (deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3))) * (Real.sqrt ((((4 : ℝ) * ((x 1) * (x 1))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹)) := by
    rw [show f110 x = Real.arctan (f109 x) from rfl, h109]
  have h111 : f111 x = (dihAtnP1 x) := by
    rw [show f111 x = f68 x + f110 x from rfl, h68, h110, deltaX_sym1]
    unfold dihAtnP1
    congr 1
    ring
  have h112 : f112 x = ((dihAtnP0 x) + (dihAtnP1 x)) := by
    rw [show f112 x = f87 x + f111 x from rfl, h87, h111]
  have h113 : f113 x = ((0 : ℝ) - (((x 0) * (x 0)) * ((x 1) * (x 1)))) := by
    rw [show f113 x = f69 x - f42 x from rfl, h69, h42]
  have h114 : f114 x = (((0 : ℝ) - (((x 0) * (x 0)) * ((x 1) * (x 1)))) - (((x 2) * (x 2)) * ((x 5) * (x 5)))) := by
    rw [show f114 x = f113 x - f28 x from rfl, h113, h28]
  have h115 : f115 x = ((((0 : ℝ) - (((x 0) * (x 0)) * ((x 1) * (x 1)))) - (((x 2) * (x 2)) * ((x 5) * (x 5)))) + (((x 0) * (x 0)) * ((x 3) * (x 3)))) := by
    rw [show f115 x = f114 x + f5 x from rfl, h114, h5]
  have h116 : f116 x = (((((0 : ℝ) - (((x 0) * (x 0)) * ((x 1) * (x 1)))) - (((x 2) * (x 2)) * ((x 5) * (x 5)))) + (((x 0) * (x 0)) * ((x 3) * (x 3)))) + (((x 1) * (x 1)) * ((x 4) * (x 4)))) := by
    rw [show f116 x = f115 x + f20 x from rfl, h115, h20]
  have h117 : f117 x = ((((x 3) * (x 3)) * ((x 4) * (x 4))) - (0 : ℝ)) := by
    rw [show f117 x = f45 x - f69 x from rfl, h45, h69]
  have h118 : f118 x = ((((((0 : ℝ) - (((x 0) * (x 0)) * ((x 1) * (x 1)))) - (((x 2) * (x 2)) * ((x 5) * (x 5)))) + (((x 0) * (x 0)) * ((x 3) * (x 3)))) + (((x 1) * (x 1)) * ((x 4) * (x 4)))) - ((((x 3) * (x 3)) * ((x 4) * (x 4))) - (0 : ℝ))) := by
    rw [show f118 x = f116 x - f117 x from rfl, h116, h117]
  have h119 : f119 x = (((((((0 : ℝ) - (((x 0) * (x 0)) * ((x 1) * (x 1)))) - (((x 2) * (x 2)) * ((x 5) * (x 5)))) + (((x 0) * (x 0)) * ((x 3) * (x 3)))) + (((x 1) * (x 1)) * ((x 4) * (x 4)))) - ((((x 3) * (x 3)) * ((x 4) * (x 4))) - (0 : ℝ))) - (0 : ℝ)) := by
    rw [show f119 x = f118 x - f69 x from rfl, h118, h69]
  have h120 : f120 x = (((x 4) * (x 4)) - ((x 5) * (x 5))) := by
    rw [show f120 x = f13 x - f16 x from rfl, h13, h16]
  have h121 : f121 x = ((((((x 0) * (x 0)) + ((x 1) * (x 1))) - ((x 2) * (x 2))) + ((x 3) * (x 3))) + (((x 4) * (x 4)) - ((x 5) * (x 5)))) := by
    rw [show f121 x = f31 x + f120 x from rfl, h31, h120]
  have h122 : f122 x = (((x 2) * (x 2)) * ((((((x 0) * (x 0)) + ((x 1) * (x 1))) - ((x 2) * (x 2))) + ((x 3) * (x 3))) + (((x 4) * (x 4)) - ((x 5) * (x 5))))) := by
    rw [show f122 x = f9 x * f121 x from rfl, h9, h121]
  have h123 : f123 x = (deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4)) := by
    rw [show f123 x = f119 x + f122 x from rfl, h119, h122]
    unfold deltaX4; ring
  have h124 : f124 x = ((0 : ℝ) - (deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4))) := by
    rw [show f124 x = f0 x - f123 x from rfl, h0, h123]
  have h125 : f125 x = ((4 : ℝ) * ((x 2) * (x 2))) := by
    rw [show f125 x = f56 x * f9 x from rfl, h56, h9]
  have h126 : f126 x = (((4 : ℝ) * ((x 2) * (x 2))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5))) := by
    rw [show f126 x = f125 x * f47 x from rfl, h125, h47]
  have h127 : f127 x = Real.sqrt ((((4 : ℝ) * ((x 2) * (x 2))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))) := by
    rw [show f127 x = Real.sqrt (f126 x) from rfl, h126]
  have h128 : f128 x = (Real.sqrt ((((4 : ℝ) * ((x 2) * (x 2))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹ := by
    rw [show f128 x = (f127 x)⁻¹ from rfl, h127]
  have h129 : f129 x = (((0 : ℝ) - (deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4))) * (Real.sqrt ((((4 : ℝ) * ((x 2) * (x 2))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹) := by
    rw [show f129 x = f124 x * f128 x from rfl, h124, h128]
  have h130 : f130 x = Real.arctan ((((0 : ℝ) - (deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4))) * (Real.sqrt ((((4 : ℝ) * ((x 2) * (x 2))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹)) := by
    rw [show f130 x = Real.arctan (f129 x) from rfl, h129]
  have h131 : f131 x = (dihAtnP2 x) := by
    rw [show f131 x = f68 x + f130 x from rfl, h68, h130, deltaX_sym2]
    unfold dihAtnP2
    congr 1
    ring
  have h132 : f132 x = (((dihAtnP0 x) + (dihAtnP1 x)) + (dihAtnP2 x)) := by
    rw [show f132 x = f112 x + f131 x from rfl, h112, h131]
  have h133 : f133 x = ((((dihAtnP0 x) + (dihAtnP1 x)) + (dihAtnP2 x)) - Real.pi) := by
    rw [show f133 x = f132 x - f57 x from rfl, h132, h57]
  have h134 : f134 x = ((0 : ℝ) - (((x 4) * (x 4)) * ((x 5) * (x 5)))) := by
    rw [show f134 x = f69 x - f74 x from rfl, h69, h74]
  have h135 : f135 x = (((0 : ℝ) - (((x 4) * (x 4)) * ((x 5) * (x 5)))) - (((x 0) * (x 0)) * ((x 3) * (x 3)))) := by
    rw [show f135 x = f134 x - f5 x from rfl, h134, h5]
  have h136 : f136 x = (((x 4) * (x 4)) * ((x 1) * (x 1))) := by
    rw [show f136 x = f13 x * f7 x from rfl, h13, h7]
  have h137 : f137 x = ((((0 : ℝ) - (((x 4) * (x 4)) * ((x 5) * (x 5)))) - (((x 0) * (x 0)) * ((x 3) * (x 3)))) + (((x 4) * (x 4)) * ((x 1) * (x 1)))) := by
    rw [show f137 x = f135 x + f136 x from rfl, h135, h136]
  have h138 : f138 x = (((x 5) * (x 5)) * ((x 2) * (x 2))) := by
    rw [show f138 x = f16 x * f9 x from rfl, h16, h9]
  have h139 : f139 x = (((((0 : ℝ) - (((x 4) * (x 4)) * ((x 5) * (x 5)))) - (((x 0) * (x 0)) * ((x 3) * (x 3)))) + (((x 4) * (x 4)) * ((x 1) * (x 1)))) + (((x 5) * (x 5)) * ((x 2) * (x 2)))) := by
    rw [show f139 x = f137 x + f138 x from rfl, h137, h138]
  have h140 : f140 x = ((((x 1) * (x 1)) * ((x 2) * (x 2))) - (0 : ℝ)) := by
    rw [show f140 x = f36 x - f69 x from rfl, h36, h69]
  have h141 : f141 x = ((((((0 : ℝ) - (((x 4) * (x 4)) * ((x 5) * (x 5)))) - (((x 0) * (x 0)) * ((x 3) * (x 3)))) + (((x 4) * (x 4)) * ((x 1) * (x 1)))) + (((x 5) * (x 5)) * ((x 2) * (x 2)))) - ((((x 1) * (x 1)) * ((x 2) * (x 2))) - (0 : ℝ))) := by
    rw [show f141 x = f139 x - f140 x from rfl, h139, h140]
  have h142 : f142 x = (((((((0 : ℝ) - (((x 4) * (x 4)) * ((x 5) * (x 5)))) - (((x 0) * (x 0)) * ((x 3) * (x 3)))) + (((x 4) * (x 4)) * ((x 1) * (x 1)))) + (((x 5) * (x 5)) * ((x 2) * (x 2)))) - ((((x 1) * (x 1)) * ((x 2) * (x 2))) - (0 : ℝ))) - (0 : ℝ)) := by
    rw [show f142 x = f141 x - f69 x from rfl, h141, h69]
  have h143 : f143 x = (((x 4) * (x 4)) + ((x 5) * (x 5))) := by
    rw [show f143 x = f13 x + f16 x from rfl, h13, h16]
  have h144 : f144 x = ((((x 4) * (x 4)) + ((x 5) * (x 5))) - ((x 0) * (x 0))) := by
    rw [show f144 x = f143 x - f2 x from rfl, h143, h2]
  have h145 : f145 x = (((((x 4) * (x 4)) + ((x 5) * (x 5))) - ((x 0) * (x 0))) + ((x 1) * (x 1))) := by
    rw [show f145 x = f144 x + f7 x from rfl, h144, h7]
  have h146 : f146 x = (((x 2) * (x 2)) - ((x 3) * (x 3))) := by
    rw [show f146 x = f9 x - f4 x from rfl, h9, h4]
  have h147 : f147 x = ((((((x 4) * (x 4)) + ((x 5) * (x 5))) - ((x 0) * (x 0))) + ((x 1) * (x 1))) + (((x 2) * (x 2)) - ((x 3) * (x 3)))) := by
    rw [show f147 x = f145 x + f146 x from rfl, h145, h146]
  have h148 : f148 x = (((x 0) * (x 0)) * ((((((x 4) * (x 4)) + ((x 5) * (x 5))) - ((x 0) * (x 0))) + ((x 1) * (x 1))) + (((x 2) * (x 2)) - ((x 3) * (x 3))))) := by
    rw [show f148 x = f2 x * f147 x from rfl, h2, h147]
  have h149 : f149 x = (deltaX4 (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) (x 1 * x 1) (x 2 * x 2)) := by
    rw [show f149 x = f142 x + f148 x from rfl, h142, h148]
    unfold deltaX4; ring
  have h150 : f150 x = ((0 : ℝ) - (deltaX4 (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) (x 1 * x 1) (x 2 * x 2))) := by
    rw [show f150 x = f0 x - f149 x from rfl, h0, h149]
  have h151 : f151 x = (((0 : ℝ) - (deltaX4 (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) (x 1 * x 1) (x 2 * x 2))) * (Real.sqrt ((((4 : ℝ) * ((x 0) * (x 0))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹) := by
    rw [show f151 x = f150 x * f84 x from rfl, h150, h84]
  have h152 : f152 x = Real.arctan ((((0 : ℝ) - (deltaX4 (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) (x 1 * x 1) (x 2 * x 2))) * (Real.sqrt ((((4 : ℝ) * ((x 0) * (x 0))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹)) := by
    rw [show f152 x = Real.arctan (f151 x) from rfl, h151]
  have h153 : f153 x = (dihAtnP6 x) := by
    rw [show f153 x = f68 x + f152 x from rfl, h68, h152, deltaX_sym6]
    unfold dihAtnP6
    congr 1
    ring
  have h154 : f154 x = (((x 5) * (x 5)) * ((x 0) * (x 0))) := by
    rw [show f154 x = f16 x * f2 x from rfl, h16, h2]
  have h155 : f155 x = ((0 : ℝ) - (((x 5) * (x 5)) * ((x 0) * (x 0)))) := by
    rw [show f155 x = f69 x - f154 x from rfl, h69, h154]
  have h156 : f156 x = (((0 : ℝ) - (((x 5) * (x 5)) * ((x 0) * (x 0)))) - (((x 4) * (x 4)) * ((x 1) * (x 1)))) := by
    rw [show f156 x = f155 x - f136 x from rfl, h155, h136]
  have h157 : f157 x = ((((0 : ℝ) - (((x 5) * (x 5)) * ((x 0) * (x 0)))) - (((x 4) * (x 4)) * ((x 1) * (x 1)))) + (((x 5) * (x 5)) * ((x 2) * (x 2)))) := by
    rw [show f157 x = f156 x + f138 x from rfl, h156, h138]
  have h158 : f158 x = (((((0 : ℝ) - (((x 5) * (x 5)) * ((x 0) * (x 0)))) - (((x 4) * (x 4)) * ((x 1) * (x 1)))) + (((x 5) * (x 5)) * ((x 2) * (x 2)))) + (((x 0) * (x 0)) * ((x 3) * (x 3)))) := by
    rw [show f158 x = f157 x + f5 x from rfl, h157, h5]
  have h159 : f159 x = (((x 2) * (x 2)) * ((x 3) * (x 3))) := by
    rw [show f159 x = f9 x * f4 x from rfl, h9, h4]
  have h160 : f160 x = ((((x 2) * (x 2)) * ((x 3) * (x 3))) - (0 : ℝ)) := by
    rw [show f160 x = f159 x - f69 x from rfl, h159, h69]
  have h161 : f161 x = ((((((0 : ℝ) - (((x 5) * (x 5)) * ((x 0) * (x 0)))) - (((x 4) * (x 4)) * ((x 1) * (x 1)))) + (((x 5) * (x 5)) * ((x 2) * (x 2)))) + (((x 0) * (x 0)) * ((x 3) * (x 3)))) - ((((x 2) * (x 2)) * ((x 3) * (x 3))) - (0 : ℝ))) := by
    rw [show f161 x = f158 x - f160 x from rfl, h158, h160]
  have h162 : f162 x = (((((((0 : ℝ) - (((x 5) * (x 5)) * ((x 0) * (x 0)))) - (((x 4) * (x 4)) * ((x 1) * (x 1)))) + (((x 5) * (x 5)) * ((x 2) * (x 2)))) + (((x 0) * (x 0)) * ((x 3) * (x 3)))) - ((((x 2) * (x 2)) * ((x 3) * (x 3))) - (0 : ℝ))) - (0 : ℝ)) := by
    rw [show f162 x = f161 x - f69 x from rfl, h161, h69]
  have h163 : f163 x = (((x 5) * (x 5)) + ((x 0) * (x 0))) := by
    rw [show f163 x = f16 x + f2 x from rfl, h16, h2]
  have h164 : f164 x = ((((x 5) * (x 5)) + ((x 0) * (x 0))) - ((x 4) * (x 4))) := by
    rw [show f164 x = f163 x - f13 x from rfl, h163, h13]
  have h165 : f165 x = (((((x 5) * (x 5)) + ((x 0) * (x 0))) - ((x 4) * (x 4))) + ((x 2) * (x 2))) := by
    rw [show f165 x = f164 x + f9 x from rfl, h164, h9]
  have h166 : f166 x = (((x 3) * (x 3)) - ((x 1) * (x 1))) := by
    rw [show f166 x = f4 x - f7 x from rfl, h4, h7]
  have h167 : f167 x = ((((((x 5) * (x 5)) + ((x 0) * (x 0))) - ((x 4) * (x 4))) + ((x 2) * (x 2))) + (((x 3) * (x 3)) - ((x 1) * (x 1)))) := by
    rw [show f167 x = f165 x + f166 x from rfl, h165, h166]
  have h168 : f168 x = (((x 4) * (x 4)) * ((((((x 5) * (x 5)) + ((x 0) * (x 0))) - ((x 4) * (x 4))) + ((x 2) * (x 2))) + (((x 3) * (x 3)) - ((x 1) * (x 1))))) := by
    rw [show f168 x = f13 x * f167 x from rfl, h13, h167]
  have h169 : f169 x = (deltaX4 (x 4 * x 4) (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)) := by
    rw [show f169 x = f162 x + f168 x from rfl, h162, h168]
    unfold deltaX4; ring
  have h170 : f170 x = ((0 : ℝ) - (deltaX4 (x 4 * x 4) (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))) := by
    rw [show f170 x = f0 x - f169 x from rfl, h0, h169]
  have h171 : f171 x = ((4 : ℝ) * ((x 4) * (x 4))) := by
    rw [show f171 x = f56 x * f13 x from rfl, h56, h13]
  have h172 : f172 x = (((4 : ℝ) * ((x 4) * (x 4))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5))) := by
    rw [show f172 x = f171 x * f47 x from rfl, h171, h47]
  have h173 : f173 x = Real.sqrt ((((4 : ℝ) * ((x 4) * (x 4))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))) := by
    rw [show f173 x = Real.sqrt (f172 x) from rfl, h172]
  have h174 : f174 x = (Real.sqrt ((((4 : ℝ) * ((x 4) * (x 4))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹ := by
    rw [show f174 x = (f173 x)⁻¹ from rfl, h173]
  have h175 : f175 x = (((0 : ℝ) - (deltaX4 (x 4 * x 4) (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))) * (Real.sqrt ((((4 : ℝ) * ((x 4) * (x 4))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹) := by
    rw [show f175 x = f170 x * f174 x from rfl, h170, h174]
  have h176 : f176 x = Real.arctan ((((0 : ℝ) - (deltaX4 (x 4 * x 4) (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))) * (Real.sqrt ((((4 : ℝ) * ((x 4) * (x 4))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹)) := by
    rw [show f176 x = Real.arctan (f175 x) from rfl, h175]
  have h177 : f177 x = (dihAtnP7 x) := by
    rw [show f177 x = f68 x + f176 x from rfl, h68, h176, deltaX_sym7]
    unfold dihAtnP7
    congr 1
    ring
  have h178 : f178 x = ((dihAtnP6 x) + (dihAtnP7 x)) := by
    rw [show f178 x = f153 x + f177 x from rfl, h153, h177]
  have h179 : f179 x = (((x 0) * (x 0)) * ((x 4) * (x 4))) := by
    rw [show f179 x = f2 x * f13 x from rfl, h2, h13]
  have h180 : f180 x = ((0 : ℝ) - (((x 0) * (x 0)) * ((x 4) * (x 4)))) := by
    rw [show f180 x = f69 x - f179 x from rfl, h69, h179]
  have h181 : f181 x = (((0 : ℝ) - (((x 0) * (x 0)) * ((x 4) * (x 4)))) - (((x 5) * (x 5)) * ((x 2) * (x 2)))) := by
    rw [show f181 x = f180 x - f138 x from rfl, h180, h138]
  have h182 : f182 x = ((((0 : ℝ) - (((x 0) * (x 0)) * ((x 4) * (x 4)))) - (((x 5) * (x 5)) * ((x 2) * (x 2)))) + (((x 0) * (x 0)) * ((x 3) * (x 3)))) := by
    rw [show f182 x = f181 x + f5 x from rfl, h181, h5]
  have h183 : f183 x = (((((0 : ℝ) - (((x 0) * (x 0)) * ((x 4) * (x 4)))) - (((x 5) * (x 5)) * ((x 2) * (x 2)))) + (((x 0) * (x 0)) * ((x 3) * (x 3)))) + (((x 4) * (x 4)) * ((x 1) * (x 1)))) := by
    rw [show f183 x = f182 x + f136 x from rfl, h182, h136]
  have h184 : f184 x = (((x 3) * (x 3)) * ((x 1) * (x 1))) := by
    rw [show f184 x = f4 x * f7 x from rfl, h4, h7]
  have h185 : f185 x = ((((x 3) * (x 3)) * ((x 1) * (x 1))) - (0 : ℝ)) := by
    rw [show f185 x = f184 x - f69 x from rfl, h184, h69]
  have h186 : f186 x = ((((((0 : ℝ) - (((x 0) * (x 0)) * ((x 4) * (x 4)))) - (((x 5) * (x 5)) * ((x 2) * (x 2)))) + (((x 0) * (x 0)) * ((x 3) * (x 3)))) + (((x 4) * (x 4)) * ((x 1) * (x 1)))) - ((((x 3) * (x 3)) * ((x 1) * (x 1))) - (0 : ℝ))) := by
    rw [show f186 x = f183 x - f185 x from rfl, h183, h185]
  have h187 : f187 x = (((((((0 : ℝ) - (((x 0) * (x 0)) * ((x 4) * (x 4)))) - (((x 5) * (x 5)) * ((x 2) * (x 2)))) + (((x 0) * (x 0)) * ((x 3) * (x 3)))) + (((x 4) * (x 4)) * ((x 1) * (x 1)))) - ((((x 3) * (x 3)) * ((x 1) * (x 1))) - (0 : ℝ))) - (0 : ℝ)) := by
    rw [show f187 x = f186 x - f69 x from rfl, h186, h69]
  have h188 : f188 x = (((x 0) * (x 0)) + ((x 4) * (x 4))) := by
    rw [show f188 x = f2 x + f13 x from rfl, h2, h13]
  have h189 : f189 x = ((((x 0) * (x 0)) + ((x 4) * (x 4))) - ((x 5) * (x 5))) := by
    rw [show f189 x = f188 x - f16 x from rfl, h188, h16]
  have h190 : f190 x = (((((x 0) * (x 0)) + ((x 4) * (x 4))) - ((x 5) * (x 5))) + ((x 3) * (x 3))) := by
    rw [show f190 x = f189 x + f4 x from rfl, h189, h4]
  have h191 : f191 x = (((x 1) * (x 1)) - ((x 2) * (x 2))) := by
    rw [show f191 x = f7 x - f9 x from rfl, h7, h9]
  have h192 : f192 x = ((((((x 0) * (x 0)) + ((x 4) * (x 4))) - ((x 5) * (x 5))) + ((x 3) * (x 3))) + (((x 1) * (x 1)) - ((x 2) * (x 2)))) := by
    rw [show f192 x = f190 x + f191 x from rfl, h190, h191]
  have h193 : f193 x = (((x 5) * (x 5)) * ((((((x 0) * (x 0)) + ((x 4) * (x 4))) - ((x 5) * (x 5))) + ((x 3) * (x 3))) + (((x 1) * (x 1)) - ((x 2) * (x 2))))) := by
    rw [show f193 x = f16 x * f192 x from rfl, h16, h192]
  have h194 : f194 x = (deltaX4 (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1)) := by
    rw [show f194 x = f187 x + f193 x from rfl, h187, h193]
    unfold deltaX4; ring
  have h195 : f195 x = ((0 : ℝ) - (deltaX4 (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1))) := by
    rw [show f195 x = f0 x - f194 x from rfl, h0, h194]
  have h196 : f196 x = ((4 : ℝ) * ((x 5) * (x 5))) := by
    rw [show f196 x = f56 x * f16 x from rfl, h56, h16]
  have h197 : f197 x = (((4 : ℝ) * ((x 5) * (x 5))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5))) := by
    rw [show f197 x = f196 x * f47 x from rfl, h196, h47]
  have h198 : f198 x = Real.sqrt ((((4 : ℝ) * ((x 5) * (x 5))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))) := by
    rw [show f198 x = Real.sqrt (f197 x) from rfl, h197]
  have h199 : f199 x = (Real.sqrt ((((4 : ℝ) * ((x 5) * (x 5))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹ := by
    rw [show f199 x = (f198 x)⁻¹ from rfl, h198]
  have h200 : f200 x = (((0 : ℝ) - (deltaX4 (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1))) * (Real.sqrt ((((4 : ℝ) * ((x 5) * (x 5))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹) := by
    rw [show f200 x = f195 x * f199 x from rfl, h195, h199]
  have h201 : f201 x = Real.arctan ((((0 : ℝ) - (deltaX4 (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1))) * (Real.sqrt ((((4 : ℝ) * ((x 5) * (x 5))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹)) := by
    rw [show f201 x = Real.arctan (f200 x) from rfl, h200]
  have h202 : f202 x = (dihAtnP5 x) := by
    rw [show f202 x = f68 x + f201 x from rfl, h68, h201, deltaX_sym5]
    unfold dihAtnP5
    congr 1
    ring
  have h203 : f203 x = (((dihAtnP6 x) + (dihAtnP7 x)) + (dihAtnP5 x)) := by
    rw [show f203 x = f178 x + f202 x from rfl, h178, h202]
  have h204 : f204 x = ((((dihAtnP6 x) + (dihAtnP7 x)) + (dihAtnP5 x)) - Real.pi) := by
    rw [show f204 x = f203 x - f57 x from rfl, h203, h57]
  have h205 : f205 x = (((((dihAtnP0 x) + (dihAtnP1 x)) + (dihAtnP2 x)) - Real.pi) + ((((dihAtnP6 x) + (dihAtnP7 x)) + (dihAtnP5 x)) - Real.pi)) := by
    rw [show f205 x = f133 x + f204 x from rfl, h133, h204]
  have h206 : f206 x = (((x 4) * (x 4)) * ((x 2) * (x 2))) := by
    rw [show f206 x = f13 x * f9 x from rfl, h13, h9]
  have h207 : f207 x = ((0 : ℝ) - (((x 4) * (x 4)) * ((x 2) * (x 2)))) := by
    rw [show f207 x = f69 x - f206 x from rfl, h69, h206]
  have h208 : f208 x = (((x 3) * (x 3)) * ((x 0) * (x 0))) := by
    rw [show f208 x = f4 x * f2 x from rfl, h4, h2]
  have h209 : f209 x = (((0 : ℝ) - (((x 4) * (x 4)) * ((x 2) * (x 2)))) - (((x 3) * (x 3)) * ((x 0) * (x 0)))) := by
    rw [show f209 x = f207 x - f208 x from rfl, h207, h208]
  have h210 : f210 x = ((((0 : ℝ) - (((x 4) * (x 4)) * ((x 2) * (x 2)))) - (((x 3) * (x 3)) * ((x 0) * (x 0)))) + (((x 4) * (x 4)) * ((x 1) * (x 1)))) := by
    rw [show f210 x = f209 x + f136 x from rfl, h209, h136]
  have h211 : f211 x = (((((0 : ℝ) - (((x 4) * (x 4)) * ((x 2) * (x 2)))) - (((x 3) * (x 3)) * ((x 0) * (x 0)))) + (((x 4) * (x 4)) * ((x 1) * (x 1)))) + (((x 2) * (x 2)) * ((x 5) * (x 5)))) := by
    rw [show f211 x = f210 x + f28 x from rfl, h210, h28]
  have h212 : f212 x = (((x 1) * (x 1)) * ((x 5) * (x 5))) := by
    rw [show f212 x = f7 x * f16 x from rfl, h7, h16]
  have h213 : f213 x = ((((x 1) * (x 1)) * ((x 5) * (x 5))) - (0 : ℝ)) := by
    rw [show f213 x = f212 x - f69 x from rfl, h212, h69]
  have h214 : f214 x = ((((((0 : ℝ) - (((x 4) * (x 4)) * ((x 2) * (x 2)))) - (((x 3) * (x 3)) * ((x 0) * (x 0)))) + (((x 4) * (x 4)) * ((x 1) * (x 1)))) + (((x 2) * (x 2)) * ((x 5) * (x 5)))) - ((((x 1) * (x 1)) * ((x 5) * (x 5))) - (0 : ℝ))) := by
    rw [show f214 x = f211 x - f213 x from rfl, h211, h213]
  have h215 : f215 x = (((((((0 : ℝ) - (((x 4) * (x 4)) * ((x 2) * (x 2)))) - (((x 3) * (x 3)) * ((x 0) * (x 0)))) + (((x 4) * (x 4)) * ((x 1) * (x 1)))) + (((x 2) * (x 2)) * ((x 5) * (x 5)))) - ((((x 1) * (x 1)) * ((x 5) * (x 5))) - (0 : ℝ))) - (0 : ℝ)) := by
    rw [show f215 x = f214 x - f69 x from rfl, h214, h69]
  have h216 : f216 x = (((x 4) * (x 4)) + ((x 2) * (x 2))) := by
    rw [show f216 x = f13 x + f9 x from rfl, h13, h9]
  have h217 : f217 x = ((((x 4) * (x 4)) + ((x 2) * (x 2))) - ((x 3) * (x 3))) := by
    rw [show f217 x = f216 x - f4 x from rfl, h216, h4]
  have h218 : f218 x = (((((x 4) * (x 4)) + ((x 2) * (x 2))) - ((x 3) * (x 3))) + ((x 1) * (x 1))) := by
    rw [show f218 x = f217 x + f7 x from rfl, h217, h7]
  have h219 : f219 x = (((x 5) * (x 5)) - ((x 0) * (x 0))) := by
    rw [show f219 x = f16 x - f2 x from rfl, h16, h2]
  have h220 : f220 x = ((((((x 4) * (x 4)) + ((x 2) * (x 2))) - ((x 3) * (x 3))) + ((x 1) * (x 1))) + (((x 5) * (x 5)) - ((x 0) * (x 0)))) := by
    rw [show f220 x = f218 x + f219 x from rfl, h218, h219]
  have h221 : f221 x = (((x 3) * (x 3)) * ((((((x 4) * (x 4)) + ((x 2) * (x 2))) - ((x 3) * (x 3))) + ((x 1) * (x 1))) + (((x 5) * (x 5)) - ((x 0) * (x 0))))) := by
    rw [show f221 x = f4 x * f220 x from rfl, h4, h220]
  have h222 : f222 x = (deltaX4 (x 3 * x 3) (x 4 * x 4) (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) := by
    rw [show f222 x = f215 x + f221 x from rfl, h215, h221]
    unfold deltaX4; ring
  have h223 : f223 x = ((0 : ℝ) - (deltaX4 (x 3 * x 3) (x 4 * x 4) (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))) := by
    rw [show f223 x = f0 x - f222 x from rfl, h0, h222]
  have h224 : f224 x = ((4 : ℝ) * ((x 3) * (x 3))) := by
    rw [show f224 x = f56 x * f4 x from rfl, h56, h4]
  have h225 : f225 x = (((4 : ℝ) * ((x 3) * (x 3))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5))) := by
    rw [show f225 x = f224 x * f47 x from rfl, h224, h47]
  have h226 : f226 x = Real.sqrt ((((4 : ℝ) * ((x 3) * (x 3))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))) := by
    rw [show f226 x = Real.sqrt (f225 x) from rfl, h225]
  have h227 : f227 x = (Real.sqrt ((((4 : ℝ) * ((x 3) * (x 3))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹ := by
    rw [show f227 x = (f226 x)⁻¹ from rfl, h226]
  have h228 : f228 x = (((0 : ℝ) - (deltaX4 (x 3 * x 3) (x 4 * x 4) (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))) * (Real.sqrt ((((4 : ℝ) * ((x 3) * (x 3))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹) := by
    rw [show f228 x = f223 x * f227 x from rfl, h223, h227]
  have h229 : f229 x = Real.arctan ((((0 : ℝ) - (deltaX4 (x 3 * x 3) (x 4 * x 4) (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))) * (Real.sqrt ((((4 : ℝ) * ((x 3) * (x 3))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹)) := by
    rw [show f229 x = Real.arctan (f228 x) from rfl, h228]
  have h230 : f230 x = (dihAtnP8 x) := by
    rw [show f230 x = f68 x + f229 x from rfl, h68, h229, deltaX_sym8]
    unfold dihAtnP8
    congr 1
    ring
  have h231 : f231 x = ((0 : ℝ) - (((x 2) * (x 2)) * ((x 3) * (x 3)))) := by
    rw [show f231 x = f69 x - f159 x from rfl, h69, h159]
  have h232 : f232 x = (((0 : ℝ) - (((x 2) * (x 2)) * ((x 3) * (x 3)))) - (((x 4) * (x 4)) * ((x 1) * (x 1)))) := by
    rw [show f232 x = f231 x - f136 x from rfl, h231, h136]
  have h233 : f233 x = ((((0 : ℝ) - (((x 2) * (x 2)) * ((x 3) * (x 3)))) - (((x 4) * (x 4)) * ((x 1) * (x 1)))) + (((x 2) * (x 2)) * ((x 5) * (x 5)))) := by
    rw [show f233 x = f232 x + f28 x from rfl, h232, h28]
  have h234 : f234 x = (((((0 : ℝ) - (((x 2) * (x 2)) * ((x 3) * (x 3)))) - (((x 4) * (x 4)) * ((x 1) * (x 1)))) + (((x 2) * (x 2)) * ((x 5) * (x 5)))) + (((x 3) * (x 3)) * ((x 0) * (x 0)))) := by
    rw [show f234 x = f233 x + f208 x from rfl, h233, h208]
  have h235 : f235 x = ((((x 5) * (x 5)) * ((x 0) * (x 0))) - (0 : ℝ)) := by
    rw [show f235 x = f154 x - f69 x from rfl, h154, h69]
  have h236 : f236 x = ((((((0 : ℝ) - (((x 2) * (x 2)) * ((x 3) * (x 3)))) - (((x 4) * (x 4)) * ((x 1) * (x 1)))) + (((x 2) * (x 2)) * ((x 5) * (x 5)))) + (((x 3) * (x 3)) * ((x 0) * (x 0)))) - ((((x 5) * (x 5)) * ((x 0) * (x 0))) - (0 : ℝ))) := by
    rw [show f236 x = f234 x - f235 x from rfl, h234, h235]
  have h237 : f237 x = (((((((0 : ℝ) - (((x 2) * (x 2)) * ((x 3) * (x 3)))) - (((x 4) * (x 4)) * ((x 1) * (x 1)))) + (((x 2) * (x 2)) * ((x 5) * (x 5)))) + (((x 3) * (x 3)) * ((x 0) * (x 0)))) - ((((x 5) * (x 5)) * ((x 0) * (x 0))) - (0 : ℝ))) - (0 : ℝ)) := by
    rw [show f237 x = f236 x - f69 x from rfl, h236, h69]
  have h238 : f238 x = (((x 2) * (x 2)) + ((x 3) * (x 3))) := by
    rw [show f238 x = f9 x + f4 x from rfl, h9, h4]
  have h239 : f239 x = ((((x 2) * (x 2)) + ((x 3) * (x 3))) - ((x 4) * (x 4))) := by
    rw [show f239 x = f238 x - f13 x from rfl, h238, h13]
  have h240 : f240 x = (((((x 2) * (x 2)) + ((x 3) * (x 3))) - ((x 4) * (x 4))) + ((x 5) * (x 5))) := by
    rw [show f240 x = f239 x + f16 x from rfl, h239, h16]
  have h241 : f241 x = ((((((x 2) * (x 2)) + ((x 3) * (x 3))) - ((x 4) * (x 4))) + ((x 5) * (x 5))) + (((x 0) * (x 0)) - ((x 1) * (x 1)))) := by
    rw [show f241 x = f240 x + f21 x from rfl, h240, h21]
  have h242 : f242 x = (((x 4) * (x 4)) * ((((((x 2) * (x 2)) + ((x 3) * (x 3))) - ((x 4) * (x 4))) + ((x 5) * (x 5))) + (((x 0) * (x 0)) - ((x 1) * (x 1))))) := by
    rw [show f242 x = f13 x * f241 x from rfl, h13, h241]
  have h243 : f243 x = (deltaX4 (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0)) := by
    rw [show f243 x = f237 x + f242 x from rfl, h237, h242]
    unfold deltaX4; ring
  have h244 : f244 x = ((0 : ℝ) - (deltaX4 (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0))) := by
    rw [show f244 x = f0 x - f243 x from rfl, h0, h243]
  have h245 : f245 x = (((0 : ℝ) - (deltaX4 (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0))) * (Real.sqrt ((((4 : ℝ) * ((x 4) * (x 4))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹) := by
    rw [show f245 x = f244 x * f174 x from rfl, h244, h174]
  have h246 : f246 x = Real.arctan ((((0 : ℝ) - (deltaX4 (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0))) * (Real.sqrt ((((4 : ℝ) * ((x 4) * (x 4))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹)) := by
    rw [show f246 x = Real.arctan (f245 x) from rfl, h245]
  have h247 : f247 x = (dihAtnP9 x) := by
    rw [show f247 x = f68 x + f246 x from rfl, h68, h246, deltaX_sym9]
    unfold dihAtnP9
    congr 1
    ring
  have h248 : f248 x = ((dihAtnP8 x) + (dihAtnP9 x)) := by
    rw [show f248 x = f230 x + f247 x from rfl, h230, h247]
  have h249 : f249 x = ((0 : ℝ) - (((x 3) * (x 3)) * ((x 4) * (x 4)))) := by
    rw [show f249 x = f69 x - f45 x from rfl, h69, h45]
  have h250 : f250 x = (((0 : ℝ) - (((x 3) * (x 3)) * ((x 4) * (x 4)))) - (((x 2) * (x 2)) * ((x 5) * (x 5)))) := by
    rw [show f250 x = f249 x - f28 x from rfl, h249, h28]
  have h251 : f251 x = ((((0 : ℝ) - (((x 3) * (x 3)) * ((x 4) * (x 4)))) - (((x 2) * (x 2)) * ((x 5) * (x 5)))) + (((x 3) * (x 3)) * ((x 0) * (x 0)))) := by
    rw [show f251 x = f250 x + f208 x from rfl, h250, h208]
  have h252 : f252 x = (((((0 : ℝ) - (((x 3) * (x 3)) * ((x 4) * (x 4)))) - (((x 2) * (x 2)) * ((x 5) * (x 5)))) + (((x 3) * (x 3)) * ((x 0) * (x 0)))) + (((x 4) * (x 4)) * ((x 1) * (x 1)))) := by
    rw [show f252 x = f251 x + f136 x from rfl, h251, h136]
  have h253 : f253 x = ((((x 0) * (x 0)) * ((x 1) * (x 1))) - (0 : ℝ)) := by
    rw [show f253 x = f42 x - f69 x from rfl, h42, h69]
  have h254 : f254 x = ((((((0 : ℝ) - (((x 3) * (x 3)) * ((x 4) * (x 4)))) - (((x 2) * (x 2)) * ((x 5) * (x 5)))) + (((x 3) * (x 3)) * ((x 0) * (x 0)))) + (((x 4) * (x 4)) * ((x 1) * (x 1)))) - ((((x 0) * (x 0)) * ((x 1) * (x 1))) - (0 : ℝ))) := by
    rw [show f254 x = f252 x - f253 x from rfl, h252, h253]
  have h255 : f255 x = (((((((0 : ℝ) - (((x 3) * (x 3)) * ((x 4) * (x 4)))) - (((x 2) * (x 2)) * ((x 5) * (x 5)))) + (((x 3) * (x 3)) * ((x 0) * (x 0)))) + (((x 4) * (x 4)) * ((x 1) * (x 1)))) - ((((x 0) * (x 0)) * ((x 1) * (x 1))) - (0 : ℝ))) - (0 : ℝ)) := by
    rw [show f255 x = f254 x - f69 x from rfl, h254, h69]
  have h256 : f256 x = (((x 3) * (x 3)) + ((x 4) * (x 4))) := by
    rw [show f256 x = f4 x + f13 x from rfl, h4, h13]
  have h257 : f257 x = ((((x 3) * (x 3)) + ((x 4) * (x 4))) - ((x 2) * (x 2))) := by
    rw [show f257 x = f256 x - f9 x from rfl, h256, h9]
  have h258 : f258 x = (((((x 3) * (x 3)) + ((x 4) * (x 4))) - ((x 2) * (x 2))) + ((x 0) * (x 0))) := by
    rw [show f258 x = f257 x + f2 x from rfl, h257, h2]
  have h259 : f259 x = (((x 1) * (x 1)) - ((x 5) * (x 5))) := by
    rw [show f259 x = f7 x - f16 x from rfl, h7, h16]
  have h260 : f260 x = ((((((x 3) * (x 3)) + ((x 4) * (x 4))) - ((x 2) * (x 2))) + ((x 0) * (x 0))) + (((x 1) * (x 1)) - ((x 5) * (x 5)))) := by
    rw [show f260 x = f258 x + f259 x from rfl, h258, h259]
  have h261 : f261 x = (((x 2) * (x 2)) * ((((((x 3) * (x 3)) + ((x 4) * (x 4))) - ((x 2) * (x 2))) + ((x 0) * (x 0))) + (((x 1) * (x 1)) - ((x 5) * (x 5))))) := by
    rw [show f261 x = f9 x * f260 x from rfl, h9, h260]
  have h262 : f262 x = (deltaX4 (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) (x 0 * x 0) (x 1 * x 1)) := by
    rw [show f262 x = f255 x + f261 x from rfl, h255, h261]
    unfold deltaX4; ring
  have h263 : f263 x = ((0 : ℝ) - (deltaX4 (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) (x 0 * x 0) (x 1 * x 1))) := by
    rw [show f263 x = f0 x - f262 x from rfl, h0, h262]
  have h264 : f264 x = (((0 : ℝ) - (deltaX4 (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) (x 0 * x 0) (x 1 * x 1))) * (Real.sqrt ((((4 : ℝ) * ((x 2) * (x 2))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹) := by
    rw [show f264 x = f263 x * f128 x from rfl, h263, h128]
  have h265 : f265 x = Real.arctan ((((0 : ℝ) - (deltaX4 (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) (x 0 * x 0) (x 1 * x 1))) * (Real.sqrt ((((4 : ℝ) * ((x 2) * (x 2))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹)) := by
    rw [show f265 x = Real.arctan (f264 x) from rfl, h264]
  have h266 : f266 x = (dihAtnP10 x) := by
    rw [show f266 x = f68 x + f265 x from rfl, h68, h265, deltaX_sym10]
    unfold dihAtnP10
    congr 1
    ring
  have h267 : f267 x = (((dihAtnP8 x) + (dihAtnP9 x)) + (dihAtnP10 x)) := by
    rw [show f267 x = f248 x + f266 x from rfl, h248, h266]
  have h268 : f268 x = ((((dihAtnP8 x) + (dihAtnP9 x)) + (dihAtnP10 x)) - Real.pi) := by
    rw [show f268 x = f267 x - f57 x from rfl, h267, h57]
  have h269 : f269 x = ((0 : ℝ) - (((x 1) * (x 1)) * ((x 5) * (x 5)))) := by
    rw [show f269 x = f69 x - f212 x from rfl, h69, h212]
  have h270 : f270 x = (((0 : ℝ) - (((x 1) * (x 1)) * ((x 5) * (x 5)))) - (((x 3) * (x 3)) * ((x 0) * (x 0)))) := by
    rw [show f270 x = f269 x - f208 x from rfl, h269, h208]
  have h271 : f271 x = ((((0 : ℝ) - (((x 1) * (x 1)) * ((x 5) * (x 5)))) - (((x 3) * (x 3)) * ((x 0) * (x 0)))) + (((x 1) * (x 1)) * ((x 4) * (x 4)))) := by
    rw [show f271 x = f270 x + f20 x from rfl, h270, h20]
  have h272 : f272 x = (((((0 : ℝ) - (((x 1) * (x 1)) * ((x 5) * (x 5)))) - (((x 3) * (x 3)) * ((x 0) * (x 0)))) + (((x 1) * (x 1)) * ((x 4) * (x 4)))) + (((x 5) * (x 5)) * ((x 2) * (x 2)))) := by
    rw [show f272 x = f271 x + f138 x from rfl, h271, h138]
  have h273 : f273 x = ((((x 4) * (x 4)) * ((x 2) * (x 2))) - (0 : ℝ)) := by
    rw [show f273 x = f206 x - f69 x from rfl, h206, h69]
  have h274 : f274 x = ((((((0 : ℝ) - (((x 1) * (x 1)) * ((x 5) * (x 5)))) - (((x 3) * (x 3)) * ((x 0) * (x 0)))) + (((x 1) * (x 1)) * ((x 4) * (x 4)))) + (((x 5) * (x 5)) * ((x 2) * (x 2)))) - ((((x 4) * (x 4)) * ((x 2) * (x 2))) - (0 : ℝ))) := by
    rw [show f274 x = f272 x - f273 x from rfl, h272, h273]
  have h275 : f275 x = (((((((0 : ℝ) - (((x 1) * (x 1)) * ((x 5) * (x 5)))) - (((x 3) * (x 3)) * ((x 0) * (x 0)))) + (((x 1) * (x 1)) * ((x 4) * (x 4)))) + (((x 5) * (x 5)) * ((x 2) * (x 2)))) - ((((x 4) * (x 4)) * ((x 2) * (x 2))) - (0 : ℝ))) - (0 : ℝ)) := by
    rw [show f275 x = f274 x - f69 x from rfl, h274, h69]
  have h276 : f276 x = (((x 1) * (x 1)) + ((x 5) * (x 5))) := by
    rw [show f276 x = f7 x + f16 x from rfl, h7, h16]
  have h277 : f277 x = ((((x 1) * (x 1)) + ((x 5) * (x 5))) - ((x 3) * (x 3))) := by
    rw [show f277 x = f276 x - f4 x from rfl, h276, h4]
  have h278 : f278 x = (((((x 1) * (x 1)) + ((x 5) * (x 5))) - ((x 3) * (x 3))) + ((x 4) * (x 4))) := by
    rw [show f278 x = f277 x + f13 x from rfl, h277, h13]
  have h279 : f279 x = (((x 2) * (x 2)) - ((x 0) * (x 0))) := by
    rw [show f279 x = f9 x - f2 x from rfl, h9, h2]
  have h280 : f280 x = ((((((x 1) * (x 1)) + ((x 5) * (x 5))) - ((x 3) * (x 3))) + ((x 4) * (x 4))) + (((x 2) * (x 2)) - ((x 0) * (x 0)))) := by
    rw [show f280 x = f278 x + f279 x from rfl, h278, h279]
  have h281 : f281 x = (((x 3) * (x 3)) * ((((((x 1) * (x 1)) + ((x 5) * (x 5))) - ((x 3) * (x 3))) + ((x 4) * (x 4))) + (((x 2) * (x 2)) - ((x 0) * (x 0))))) := by
    rw [show f281 x = f4 x * f280 x from rfl, h4, h280]
  have h282 : f282 x = (deltaX4 (x 3 * x 3) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2)) := by
    rw [show f282 x = f275 x + f281 x from rfl, h275, h281]
    unfold deltaX4; ring
  have h283 : f283 x = ((0 : ℝ) - (deltaX4 (x 3 * x 3) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2))) := by
    rw [show f283 x = f0 x - f282 x from rfl, h0, h282]
  have h284 : f284 x = (((0 : ℝ) - (deltaX4 (x 3 * x 3) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2))) * (Real.sqrt ((((4 : ℝ) * ((x 3) * (x 3))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹) := by
    rw [show f284 x = f283 x * f227 x from rfl, h283, h227]
  have h285 : f285 x = Real.arctan ((((0 : ℝ) - (deltaX4 (x 3 * x 3) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2))) * (Real.sqrt ((((4 : ℝ) * ((x 3) * (x 3))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹)) := by
    rw [show f285 x = Real.arctan (f284 x) from rfl, h284]
  have h286 : f286 x = (dihAtnP11 x) := by
    rw [show f286 x = f68 x + f285 x from rfl, h68, h285, deltaX_sym11]
    unfold dihAtnP11
    congr 1
    ring
  have h287 : f287 x = ((0 : ℝ) - (((x 5) * (x 5)) * ((x 3) * (x 3)))) := by
    rw [show f287 x = f69 x - f93 x from rfl, h69, h93]
  have h288 : f288 x = (((0 : ℝ) - (((x 5) * (x 5)) * ((x 3) * (x 3)))) - (((x 1) * (x 1)) * ((x 4) * (x 4)))) := by
    rw [show f288 x = f287 x - f20 x from rfl, h287, h20]
  have h289 : f289 x = ((((0 : ℝ) - (((x 5) * (x 5)) * ((x 3) * (x 3)))) - (((x 1) * (x 1)) * ((x 4) * (x 4)))) + (((x 5) * (x 5)) * ((x 2) * (x 2)))) := by
    rw [show f289 x = f288 x + f138 x from rfl, h288, h138]
  have h290 : f290 x = (((((0 : ℝ) - (((x 5) * (x 5)) * ((x 3) * (x 3)))) - (((x 1) * (x 1)) * ((x 4) * (x 4)))) + (((x 5) * (x 5)) * ((x 2) * (x 2)))) + (((x 3) * (x 3)) * ((x 0) * (x 0)))) := by
    rw [show f290 x = f289 x + f208 x from rfl, h289, h208]
  have h291 : f291 x = ((((x 2) * (x 2)) * ((x 0) * (x 0))) - (0 : ℝ)) := by
    rw [show f291 x = f88 x - f69 x from rfl, h88, h69]
  have h292 : f292 x = ((((((0 : ℝ) - (((x 5) * (x 5)) * ((x 3) * (x 3)))) - (((x 1) * (x 1)) * ((x 4) * (x 4)))) + (((x 5) * (x 5)) * ((x 2) * (x 2)))) + (((x 3) * (x 3)) * ((x 0) * (x 0)))) - ((((x 2) * (x 2)) * ((x 0) * (x 0))) - (0 : ℝ))) := by
    rw [show f292 x = f290 x - f291 x from rfl, h290, h291]
  have h293 : f293 x = (((((((0 : ℝ) - (((x 5) * (x 5)) * ((x 3) * (x 3)))) - (((x 1) * (x 1)) * ((x 4) * (x 4)))) + (((x 5) * (x 5)) * ((x 2) * (x 2)))) + (((x 3) * (x 3)) * ((x 0) * (x 0)))) - ((((x 2) * (x 2)) * ((x 0) * (x 0))) - (0 : ℝ))) - (0 : ℝ)) := by
    rw [show f293 x = f292 x - f69 x from rfl, h292, h69]
  have h294 : f294 x = (((x 5) * (x 5)) + ((x 3) * (x 3))) := by
    rw [show f294 x = f16 x + f4 x from rfl, h16, h4]
  have h295 : f295 x = ((((x 5) * (x 5)) + ((x 3) * (x 3))) - ((x 1) * (x 1))) := by
    rw [show f295 x = f294 x - f7 x from rfl, h294, h7]
  have h296 : f296 x = (((((x 5) * (x 5)) + ((x 3) * (x 3))) - ((x 1) * (x 1))) + ((x 2) * (x 2))) := by
    rw [show f296 x = f295 x + f9 x from rfl, h295, h9]
  have h297 : f297 x = (((x 0) * (x 0)) - ((x 4) * (x 4))) := by
    rw [show f297 x = f2 x - f13 x from rfl, h2, h13]
  have h298 : f298 x = ((((((x 5) * (x 5)) + ((x 3) * (x 3))) - ((x 1) * (x 1))) + ((x 2) * (x 2))) + (((x 0) * (x 0)) - ((x 4) * (x 4)))) := by
    rw [show f298 x = f296 x + f297 x from rfl, h296, h297]
  have h299 : f299 x = (((x 1) * (x 1)) * ((((((x 5) * (x 5)) + ((x 3) * (x 3))) - ((x 1) * (x 1))) + ((x 2) * (x 2))) + (((x 0) * (x 0)) - ((x 4) * (x 4))))) := by
    rw [show f299 x = f7 x * f298 x from rfl, h7, h298]
  have h300 : f300 x = (deltaX4 (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) (x 2 * x 2) (x 0 * x 0)) := by
    rw [show f300 x = f293 x + f299 x from rfl, h293, h299]
    unfold deltaX4; ring
  have h301 : f301 x = ((0 : ℝ) - (deltaX4 (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) (x 2 * x 2) (x 0 * x 0))) := by
    rw [show f301 x = f0 x - f300 x from rfl, h0, h300]
  have h302 : f302 x = (((0 : ℝ) - (deltaX4 (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) (x 2 * x 2) (x 0 * x 0))) * (Real.sqrt ((((4 : ℝ) * ((x 1) * (x 1))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹) := by
    rw [show f302 x = f301 x * f108 x from rfl, h301, h108]
  have h303 : f303 x = Real.arctan ((((0 : ℝ) - (deltaX4 (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) (x 2 * x 2) (x 0 * x 0))) * (Real.sqrt ((((4 : ℝ) * ((x 1) * (x 1))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹)) := by
    rw [show f303 x = Real.arctan (f302 x) from rfl, h302]
  have h304 : f304 x = (dihAtnP12 x) := by
    rw [show f304 x = f68 x + f303 x from rfl, h68, h303, deltaX_sym12]
    unfold dihAtnP12
    congr 1
    ring
  have h305 : f305 x = ((dihAtnP11 x) + (dihAtnP12 x)) := by
    rw [show f305 x = f286 x + f304 x from rfl, h286, h304]
  have h306 : f306 x = ((0 : ℝ) - (((x 3) * (x 3)) * ((x 1) * (x 1)))) := by
    rw [show f306 x = f69 x - f184 x from rfl, h69, h184]
  have h307 : f307 x = (((0 : ℝ) - (((x 3) * (x 3)) * ((x 1) * (x 1)))) - (((x 5) * (x 5)) * ((x 2) * (x 2)))) := by
    rw [show f307 x = f306 x - f138 x from rfl, h306, h138]
  have h308 : f308 x = ((((0 : ℝ) - (((x 3) * (x 3)) * ((x 1) * (x 1)))) - (((x 5) * (x 5)) * ((x 2) * (x 2)))) + (((x 3) * (x 3)) * ((x 0) * (x 0)))) := by
    rw [show f308 x = f307 x + f208 x from rfl, h307, h208]
  have h309 : f309 x = (((((0 : ℝ) - (((x 3) * (x 3)) * ((x 1) * (x 1)))) - (((x 5) * (x 5)) * ((x 2) * (x 2)))) + (((x 3) * (x 3)) * ((x 0) * (x 0)))) + (((x 1) * (x 1)) * ((x 4) * (x 4)))) := by
    rw [show f309 x = f308 x + f20 x from rfl, h308, h20]
  have h310 : f310 x = ((((x 0) * (x 0)) * ((x 4) * (x 4))) - (0 : ℝ)) := by
    rw [show f310 x = f179 x - f69 x from rfl, h179, h69]
  have h311 : f311 x = ((((((0 : ℝ) - (((x 3) * (x 3)) * ((x 1) * (x 1)))) - (((x 5) * (x 5)) * ((x 2) * (x 2)))) + (((x 3) * (x 3)) * ((x 0) * (x 0)))) + (((x 1) * (x 1)) * ((x 4) * (x 4)))) - ((((x 0) * (x 0)) * ((x 4) * (x 4))) - (0 : ℝ))) := by
    rw [show f311 x = f309 x - f310 x from rfl, h309, h310]
  have h312 : f312 x = (((((((0 : ℝ) - (((x 3) * (x 3)) * ((x 1) * (x 1)))) - (((x 5) * (x 5)) * ((x 2) * (x 2)))) + (((x 3) * (x 3)) * ((x 0) * (x 0)))) + (((x 1) * (x 1)) * ((x 4) * (x 4)))) - ((((x 0) * (x 0)) * ((x 4) * (x 4))) - (0 : ℝ))) - (0 : ℝ)) := by
    rw [show f312 x = f311 x - f69 x from rfl, h311, h69]
  have h313 : f313 x = (((x 3) * (x 3)) + ((x 1) * (x 1))) := by
    rw [show f313 x = f4 x + f7 x from rfl, h4, h7]
  have h314 : f314 x = ((((x 3) * (x 3)) + ((x 1) * (x 1))) - ((x 5) * (x 5))) := by
    rw [show f314 x = f313 x - f16 x from rfl, h313, h16]
  have h315 : f315 x = (((((x 3) * (x 3)) + ((x 1) * (x 1))) - ((x 5) * (x 5))) + ((x 0) * (x 0))) := by
    rw [show f315 x = f314 x + f2 x from rfl, h314, h2]
  have h316 : f316 x = (((x 4) * (x 4)) - ((x 2) * (x 2))) := by
    rw [show f316 x = f13 x - f9 x from rfl, h13, h9]
  have h317 : f317 x = ((((((x 3) * (x 3)) + ((x 1) * (x 1))) - ((x 5) * (x 5))) + ((x 0) * (x 0))) + (((x 4) * (x 4)) - ((x 2) * (x 2)))) := by
    rw [show f317 x = f315 x + f316 x from rfl, h315, h316]
  have h318 : f318 x = (((x 5) * (x 5)) * ((((((x 3) * (x 3)) + ((x 1) * (x 1))) - ((x 5) * (x 5))) + ((x 0) * (x 0))) + (((x 4) * (x 4)) - ((x 2) * (x 2))))) := by
    rw [show f318 x = f16 x * f317 x from rfl, h16, h317]
  have h319 : f319 x = (deltaX4 (x 5 * x 5) (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4)) := by
    rw [show f319 x = f312 x + f318 x from rfl, h312, h318]
    unfold deltaX4; ring
  have h320 : f320 x = ((0 : ℝ) - (deltaX4 (x 5 * x 5) (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4))) := by
    rw [show f320 x = f0 x - f319 x from rfl, h0, h319]
  have h321 : f321 x = (((0 : ℝ) - (deltaX4 (x 5 * x 5) (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4))) * (Real.sqrt ((((4 : ℝ) * ((x 5) * (x 5))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹) := by
    rw [show f321 x = f320 x * f199 x from rfl, h320, h199]
  have h322 : f322 x = Real.arctan ((((0 : ℝ) - (deltaX4 (x 5 * x 5) (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4))) * (Real.sqrt ((((4 : ℝ) * ((x 5) * (x 5))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹)) := by
    rw [show f322 x = Real.arctan (f321 x) from rfl, h321]
  have h323 : f323 x = (dihAtnP13 x) := by
    rw [show f323 x = f68 x + f322 x from rfl, h68, h322, deltaX_sym13]
    unfold dihAtnP13
    congr 1
    ring
  have h324 : f324 x = (((dihAtnP11 x) + (dihAtnP12 x)) + (dihAtnP13 x)) := by
    rw [show f324 x = f305 x + f323 x from rfl, h305, h323]
  have h325 : f325 x = ((((dihAtnP11 x) + (dihAtnP12 x)) + (dihAtnP13 x)) - Real.pi) := by
    rw [show f325 x = f324 x - f57 x from rfl, h324, h57]
  have h326 : f326 x = (((((dihAtnP8 x) + (dihAtnP9 x)) + (dihAtnP10 x)) - Real.pi) + ((((dihAtnP11 x) + (dihAtnP12 x)) + (dihAtnP13 x)) - Real.pi)) := by
    rw [show f326 x = f268 x + f325 x from rfl, h268, h325]
  have h327 : f327 x = ((((((dihAtnP0 x) + (dihAtnP1 x)) + (dihAtnP2 x)) - Real.pi) + ((((dihAtnP6 x) + (dihAtnP7 x)) + (dihAtnP5 x)) - Real.pi)) + (((((dihAtnP8 x) + (dihAtnP9 x)) + (dihAtnP10 x)) - Real.pi) + ((((dihAtnP11 x) + (dihAtnP12 x)) + (dihAtnP13 x)) - Real.pi))) := by
    rw [show f327 x = f205 x + f326 x from rfl, h205, h326]
  have h328 : f328 x = ((((2 : ℝ) * ((sol0 * Real.sqrt ((8 : ℝ))) * ((((4 : ℝ) * Real.pi) - ((20 : ℝ) * sol0)))⁻¹)) * (Real.pi)⁻¹) * ((((((dihAtnP0 x) + (dihAtnP1 x)) + (dihAtnP2 x)) - Real.pi) + ((((dihAtnP6 x) + (dihAtnP7 x)) + (dihAtnP5 x)) - Real.pi)) + (((((dihAtnP8 x) + (dihAtnP9 x)) + (dihAtnP10 x)) - Real.pi) + ((((dihAtnP11 x) + (dihAtnP12 x)) + (dihAtnP13 x)) - Real.pi)))) := by
    rw [show f328 x = f66 x * f327 x from rfl, h66, h327]
  have h329 : f329 x = (6 : ℝ) := by norm_num [f329]
  have h330 : f330 x = ((6 : ℝ) * sol0) := by
    rw [show f330 x = f329 x * f52 x from rfl, h329, h52]
  have h331 : f331 x = (((6 : ℝ) * sol0) - Real.pi) := by
    rw [show f331 x = f330 x - f57 x from rfl, h330, h57]
  have h332 : f332 x = Real.sqrt ((2 : ℝ)) := by
    rw [show f332 x = Real.sqrt (f51 x) from rfl, h51]
  have h333 : f333 x = ((((6 : ℝ) * sol0) - Real.pi) * Real.sqrt ((2 : ℝ))) := by
    rw [show f333 x = f331 x * f332 x from rfl, h331, h332]
  have h334 : f334 x = ((6 : ℝ) * (((4 : ℝ) * Real.pi) - ((20 : ℝ) * sol0))) := by
    rw [show f334 x = f329 x * f61 x from rfl, h329, h61]
  have h335 : f335 x = (((6 : ℝ) * (((4 : ℝ) * Real.pi) - ((20 : ℝ) * sol0))))⁻¹ := by
    rw [show f335 x = (f334 x)⁻¹ from rfl, h334]
  have h336 : f336 x = (((((6 : ℝ) * sol0) - Real.pi) * Real.sqrt ((2 : ℝ))) * (((6 : ℝ) * (((4 : ℝ) * Real.pi) - ((20 : ℝ) * sol0))))⁻¹) := by
    rw [show f336 x = f333 x * f335 x from rfl, h333, h335]
  have h337 : f337 x = ((8 : ℝ) * (((((6 : ℝ) * sol0) - Real.pi) * Real.sqrt ((2 : ℝ))) * (((6 : ℝ) * (((4 : ℝ) * Real.pi) - ((20 : ℝ) * sol0))))⁻¹)) := by
    rw [show f337 x = f53 x * f336 x from rfl, h53, h336]
  have h338 : f338 x = (((8 : ℝ) * (((((6 : ℝ) * sol0) - Real.pi) * Real.sqrt ((2 : ℝ))) * (((6 : ℝ) * (((4 : ℝ) * Real.pi) - ((20 : ℝ) * sol0))))⁻¹)) * (Real.pi)⁻¹) := by
    rw [show f338 x = f337 x * f65 x from rfl, h337, h65]
  have h339 : f339 x = ((63 : ℝ) / 50) := by norm_num [f339]
  have h340 : f340 x = ((x 0) * ((1 : ℝ) / 2)) := by
    rw [show f340 x = f1 x * f67 x from rfl, h1, h67]
  have h341 : f341 x = (((63 : ℝ) / 50) - ((x 0) * ((1 : ℝ) / 2))) := by
    rw [show f341 x = f339 x - f340 x from rfl, h339, h340]
  have h342 : f342 x = ((50 : ℝ) / 13) := by norm_num [f342]
  have h343 : f343 x = ((((63 : ℝ) / 50) - ((x 0) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) := by
    rw [show f343 x = f341 x * f342 x from rfl, h341, h342]
  have h344 : f344 x = (((((63 : ℝ) / 50) - ((x 0) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP0 x)) := by
    rw [show f344 x = f343 x * f87 x from rfl, h343, h87]
  have h345 : f345 x = ((x 1) * ((1 : ℝ) / 2)) := by
    rw [show f345 x = f6 x * f67 x from rfl, h6, h67]
  have h346 : f346 x = (((63 : ℝ) / 50) - ((x 1) * ((1 : ℝ) / 2))) := by
    rw [show f346 x = f339 x - f345 x from rfl, h339, h345]
  have h347 : f347 x = ((((63 : ℝ) / 50) - ((x 1) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) := by
    rw [show f347 x = f346 x * f342 x from rfl, h346, h342]
  have h348 : f348 x = (((((63 : ℝ) / 50) - ((x 1) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP1 x)) := by
    rw [show f348 x = f347 x * f111 x from rfl, h347, h111]
  have h349 : f349 x = ((((((63 : ℝ) / 50) - ((x 0) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP0 x)) + (((((63 : ℝ) / 50) - ((x 1) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP1 x))) := by
    rw [show f349 x = f344 x + f348 x from rfl, h344, h348]
  have h350 : f350 x = ((x 2) * ((1 : ℝ) / 2)) := by
    rw [show f350 x = f8 x * f67 x from rfl, h8, h67]
  have h351 : f351 x = (((63 : ℝ) / 50) - ((x 2) * ((1 : ℝ) / 2))) := by
    rw [show f351 x = f339 x - f350 x from rfl, h339, h350]
  have h352 : f352 x = ((((63 : ℝ) / 50) - ((x 2) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) := by
    rw [show f352 x = f351 x * f342 x from rfl, h351, h342]
  have h353 : f353 x = (((((63 : ℝ) / 50) - ((x 2) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP2 x)) := by
    rw [show f353 x = f352 x * f131 x from rfl, h352, h131]
  have h354 : f354 x = ((x 3) * ((1 : ℝ) / 2)) := by
    rw [show f354 x = f3 x * f67 x from rfl, h3, h67]
  have h355 : f355 x = (((63 : ℝ) / 50) - ((x 3) * ((1 : ℝ) / 2))) := by
    rw [show f355 x = f339 x - f354 x from rfl, h339, h354]
  have h356 : f356 x = ((((63 : ℝ) / 50) - ((x 3) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) := by
    rw [show f356 x = f355 x * f342 x from rfl, h355, h342]
  have h357 : f357 x = (((x 2) * (x 2)) * ((x 4) * (x 4))) := by
    rw [show f357 x = f9 x * f13 x from rfl, h9, h13]
  have h358 : f358 x = ((0 : ℝ) - (((x 2) * (x 2)) * ((x 4) * (x 4)))) := by
    rw [show f358 x = f69 x - f357 x from rfl, h69, h357]
  have h359 : f359 x = (((0 : ℝ) - (((x 2) * (x 2)) * ((x 4) * (x 4)))) - (((x 3) * (x 3)) * ((x 0) * (x 0)))) := by
    rw [show f359 x = f358 x - f208 x from rfl, h358, h208]
  have h360 : f360 x = ((((0 : ℝ) - (((x 2) * (x 2)) * ((x 4) * (x 4)))) - (((x 3) * (x 3)) * ((x 0) * (x 0)))) + (((x 2) * (x 2)) * ((x 5) * (x 5)))) := by
    rw [show f360 x = f359 x + f28 x from rfl, h359, h28]
  have h361 : f361 x = (((((0 : ℝ) - (((x 2) * (x 2)) * ((x 4) * (x 4)))) - (((x 3) * (x 3)) * ((x 0) * (x 0)))) + (((x 2) * (x 2)) * ((x 5) * (x 5)))) + (((x 4) * (x 4)) * ((x 1) * (x 1)))) := by
    rw [show f361 x = f360 x + f136 x from rfl, h360, h136]
  have h362 : f362 x = (((x 5) * (x 5)) * ((x 1) * (x 1))) := by
    rw [show f362 x = f16 x * f7 x from rfl, h16, h7]
  have h363 : f363 x = ((((x 5) * (x 5)) * ((x 1) * (x 1))) - (0 : ℝ)) := by
    rw [show f363 x = f362 x - f69 x from rfl, h362, h69]
  have h364 : f364 x = ((((((0 : ℝ) - (((x 2) * (x 2)) * ((x 4) * (x 4)))) - (((x 3) * (x 3)) * ((x 0) * (x 0)))) + (((x 2) * (x 2)) * ((x 5) * (x 5)))) + (((x 4) * (x 4)) * ((x 1) * (x 1)))) - ((((x 5) * (x 5)) * ((x 1) * (x 1))) - (0 : ℝ))) := by
    rw [show f364 x = f361 x - f363 x from rfl, h361, h363]
  have h365 : f365 x = (((((((0 : ℝ) - (((x 2) * (x 2)) * ((x 4) * (x 4)))) - (((x 3) * (x 3)) * ((x 0) * (x 0)))) + (((x 2) * (x 2)) * ((x 5) * (x 5)))) + (((x 4) * (x 4)) * ((x 1) * (x 1)))) - ((((x 5) * (x 5)) * ((x 1) * (x 1))) - (0 : ℝ))) - (0 : ℝ)) := by
    rw [show f365 x = f364 x - f69 x from rfl, h364, h69]
  have h366 : f366 x = (((x 2) * (x 2)) + ((x 4) * (x 4))) := by
    rw [show f366 x = f9 x + f13 x from rfl, h9, h13]
  have h367 : f367 x = ((((x 2) * (x 2)) + ((x 4) * (x 4))) - ((x 3) * (x 3))) := by
    rw [show f367 x = f366 x - f4 x from rfl, h366, h4]
  have h368 : f368 x = (((((x 2) * (x 2)) + ((x 4) * (x 4))) - ((x 3) * (x 3))) + ((x 5) * (x 5))) := by
    rw [show f368 x = f367 x + f16 x from rfl, h367, h16]
  have h369 : f369 x = (((x 1) * (x 1)) - ((x 0) * (x 0))) := by
    rw [show f369 x = f7 x - f2 x from rfl, h7, h2]
  have h370 : f370 x = ((((((x 2) * (x 2)) + ((x 4) * (x 4))) - ((x 3) * (x 3))) + ((x 5) * (x 5))) + (((x 1) * (x 1)) - ((x 0) * (x 0)))) := by
    rw [show f370 x = f368 x + f369 x from rfl, h368, h369]
  have h371 : f371 x = (((x 3) * (x 3)) * ((((((x 2) * (x 2)) + ((x 4) * (x 4))) - ((x 3) * (x 3))) + ((x 5) * (x 5))) + (((x 1) * (x 1)) - ((x 0) * (x 0))))) := by
    rw [show f371 x = f4 x * f370 x from rfl, h4, h370]
  have h372 : f372 x = (deltaX4 (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1)) := by
    rw [show f372 x = f365 x + f371 x from rfl, h365, h371]
    unfold deltaX4; ring
  have h373 : f373 x = ((0 : ℝ) - (deltaX4 (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1))) := by
    rw [show f373 x = f0 x - f372 x from rfl, h0, h372]
  have h374 : f374 x = (((0 : ℝ) - (deltaX4 (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1))) * (Real.sqrt ((((4 : ℝ) * ((x 3) * (x 3))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹) := by
    rw [show f374 x = f373 x * f227 x from rfl, h373, h227]
  have h375 : f375 x = Real.arctan ((((0 : ℝ) - (deltaX4 (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1))) * (Real.sqrt ((((4 : ℝ) * ((x 3) * (x 3))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹)) := by
    rw [show f375 x = Real.arctan (f374 x) from rfl, h374]
  have h376 : f376 x = (dihAtnP3 x) := by
    rw [show f376 x = f68 x + f375 x from rfl, h68, h375, deltaX_sym3]
    unfold dihAtnP3
    congr 1
    ring
  have h377 : f377 x = (((((63 : ℝ) / 50) - ((x 3) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP3 x)) := by
    rw [show f377 x = f356 x * f376 x from rfl, h356, h376]
  have h378 : f378 x = ((x 4) * ((1 : ℝ) / 2)) := by
    rw [show f378 x = f12 x * f67 x from rfl, h12, h67]
  have h379 : f379 x = (((63 : ℝ) / 50) - ((x 4) * ((1 : ℝ) / 2))) := by
    rw [show f379 x = f339 x - f378 x from rfl, h339, h378]
  have h380 : f380 x = ((((63 : ℝ) / 50) - ((x 4) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) := by
    rw [show f380 x = f379 x * f342 x from rfl, h379, h342]
  have h381 : f381 x = (((x 0) * (x 0)) * ((x 5) * (x 5))) := by
    rw [show f381 x = f2 x * f16 x from rfl, h2, h16]
  have h382 : f382 x = ((0 : ℝ) - (((x 0) * (x 0)) * ((x 5) * (x 5)))) := by
    rw [show f382 x = f69 x - f381 x from rfl, h69, h381]
  have h383 : f383 x = (((0 : ℝ) - (((x 0) * (x 0)) * ((x 5) * (x 5)))) - (((x 4) * (x 4)) * ((x 1) * (x 1)))) := by
    rw [show f383 x = f382 x - f136 x from rfl, h382, h136]
  have h384 : f384 x = ((((0 : ℝ) - (((x 0) * (x 0)) * ((x 5) * (x 5)))) - (((x 4) * (x 4)) * ((x 1) * (x 1)))) + (((x 0) * (x 0)) * ((x 3) * (x 3)))) := by
    rw [show f384 x = f383 x + f5 x from rfl, h383, h5]
  have h385 : f385 x = (((((0 : ℝ) - (((x 0) * (x 0)) * ((x 5) * (x 5)))) - (((x 4) * (x 4)) * ((x 1) * (x 1)))) + (((x 0) * (x 0)) * ((x 3) * (x 3)))) + (((x 5) * (x 5)) * ((x 2) * (x 2)))) := by
    rw [show f385 x = f384 x + f138 x from rfl, h384, h138]
  have h386 : f386 x = (((x 3) * (x 3)) * ((x 2) * (x 2))) := by
    rw [show f386 x = f4 x * f9 x from rfl, h4, h9]
  have h387 : f387 x = ((((x 3) * (x 3)) * ((x 2) * (x 2))) - (0 : ℝ)) := by
    rw [show f387 x = f386 x - f69 x from rfl, h386, h69]
  have h388 : f388 x = ((((((0 : ℝ) - (((x 0) * (x 0)) * ((x 5) * (x 5)))) - (((x 4) * (x 4)) * ((x 1) * (x 1)))) + (((x 0) * (x 0)) * ((x 3) * (x 3)))) + (((x 5) * (x 5)) * ((x 2) * (x 2)))) - ((((x 3) * (x 3)) * ((x 2) * (x 2))) - (0 : ℝ))) := by
    rw [show f388 x = f385 x - f387 x from rfl, h385, h387]
  have h389 : f389 x = (((((((0 : ℝ) - (((x 0) * (x 0)) * ((x 5) * (x 5)))) - (((x 4) * (x 4)) * ((x 1) * (x 1)))) + (((x 0) * (x 0)) * ((x 3) * (x 3)))) + (((x 5) * (x 5)) * ((x 2) * (x 2)))) - ((((x 3) * (x 3)) * ((x 2) * (x 2))) - (0 : ℝ))) - (0 : ℝ)) := by
    rw [show f389 x = f388 x - f69 x from rfl, h388, h69]
  have h390 : f390 x = (((x 0) * (x 0)) + ((x 5) * (x 5))) := by
    rw [show f390 x = f2 x + f16 x from rfl, h2, h16]
  have h391 : f391 x = ((((x 0) * (x 0)) + ((x 5) * (x 5))) - ((x 4) * (x 4))) := by
    rw [show f391 x = f390 x - f13 x from rfl, h390, h13]
  have h392 : f392 x = (((((x 0) * (x 0)) + ((x 5) * (x 5))) - ((x 4) * (x 4))) + ((x 3) * (x 3))) := by
    rw [show f392 x = f391 x + f4 x from rfl, h391, h4]
  have h393 : f393 x = (((x 2) * (x 2)) - ((x 1) * (x 1))) := by
    rw [show f393 x = f9 x - f7 x from rfl, h9, h7]
  have h394 : f394 x = ((((((x 0) * (x 0)) + ((x 5) * (x 5))) - ((x 4) * (x 4))) + ((x 3) * (x 3))) + (((x 2) * (x 2)) - ((x 1) * (x 1)))) := by
    rw [show f394 x = f392 x + f393 x from rfl, h392, h393]
  have h395 : f395 x = (((x 4) * (x 4)) * ((((((x 0) * (x 0)) + ((x 5) * (x 5))) - ((x 4) * (x 4))) + ((x 3) * (x 3))) + (((x 2) * (x 2)) - ((x 1) * (x 1))))) := by
    rw [show f395 x = f13 x * f394 x from rfl, h13, h394]
  have h396 : f396 x = (deltaX4 (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2)) := by
    rw [show f396 x = f389 x + f395 x from rfl, h389, h395]
    unfold deltaX4; ring
  have h397 : f397 x = ((0 : ℝ) - (deltaX4 (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2))) := by
    rw [show f397 x = f0 x - f396 x from rfl, h0, h396]
  have h398 : f398 x = (((0 : ℝ) - (deltaX4 (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2))) * (Real.sqrt ((((4 : ℝ) * ((x 4) * (x 4))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹) := by
    rw [show f398 x = f397 x * f174 x from rfl, h397, h174]
  have h399 : f399 x = Real.arctan ((((0 : ℝ) - (deltaX4 (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2))) * (Real.sqrt ((((4 : ℝ) * ((x 4) * (x 4))) * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))))⁻¹)) := by
    rw [show f399 x = Real.arctan (f398 x) from rfl, h398]
  have h400 : f400 x = (dihAtnP4 x) := by
    rw [show f400 x = f68 x + f399 x from rfl, h68, h399, deltaX_sym4]
    unfold dihAtnP4
    congr 1
    ring
  have h401 : f401 x = (((((63 : ℝ) / 50) - ((x 4) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP4 x)) := by
    rw [show f401 x = f380 x * f400 x from rfl, h380, h400]
  have h402 : f402 x = ((x 5) * ((1 : ℝ) / 2)) := by
    rw [show f402 x = f15 x * f67 x from rfl, h15, h67]
  have h403 : f403 x = (((63 : ℝ) / 50) - ((x 5) * ((1 : ℝ) / 2))) := by
    rw [show f403 x = f339 x - f402 x from rfl, h339, h402]
  have h404 : f404 x = ((((63 : ℝ) / 50) - ((x 5) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) := by
    rw [show f404 x = f403 x * f342 x from rfl, h403, h342]
  have h405 : f405 x = (((((63 : ℝ) / 50) - ((x 5) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP5 x)) := by
    rw [show f405 x = f404 x * f202 x from rfl, h404, h202]
  have h406 : f406 x = ((((((63 : ℝ) / 50) - ((x 4) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP4 x)) + (((((63 : ℝ) / 50) - ((x 5) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP5 x))) := by
    rw [show f406 x = f401 x + f405 x from rfl, h401, h405]
  have h407 : f407 x = ((((((63 : ℝ) / 50) - ((x 3) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP3 x)) + ((((((63 : ℝ) / 50) - ((x 4) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP4 x)) + (((((63 : ℝ) / 50) - ((x 5) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP5 x)))) := by
    rw [show f407 x = f377 x + f406 x from rfl, h377, h406]
  have h408 : f408 x = ((((((63 : ℝ) / 50) - ((x 2) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP2 x)) + ((((((63 : ℝ) / 50) - ((x 3) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP3 x)) + ((((((63 : ℝ) / 50) - ((x 4) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP4 x)) + (((((63 : ℝ) / 50) - ((x 5) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP5 x))))) := by
    rw [show f408 x = f353 x + f407 x from rfl, h353, h407]
  have h409 : f409 x = (((((((63 : ℝ) / 50) - ((x 0) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP0 x)) + (((((63 : ℝ) / 50) - ((x 1) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP1 x))) + ((((((63 : ℝ) / 50) - ((x 2) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP2 x)) + ((((((63 : ℝ) / 50) - ((x 3) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP3 x)) + ((((((63 : ℝ) / 50) - ((x 4) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP4 x)) + (((((63 : ℝ) / 50) - ((x 5) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP5 x)))))) := by
    rw [show f409 x = f349 x + f408 x from rfl, h349, h408]
  have h410 : f410 x = ((((8 : ℝ) * (((((6 : ℝ) * sol0) - Real.pi) * Real.sqrt ((2 : ℝ))) * (((6 : ℝ) * (((4 : ℝ) * Real.pi) - ((20 : ℝ) * sol0))))⁻¹)) * (Real.pi)⁻¹) * (((((((63 : ℝ) / 50) - ((x 0) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP0 x)) + (((((63 : ℝ) / 50) - ((x 1) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP1 x))) + ((((((63 : ℝ) / 50) - ((x 2) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP2 x)) + ((((((63 : ℝ) / 50) - ((x 3) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP3 x)) + ((((((63 : ℝ) / 50) - ((x 4) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP4 x)) + (((((63 : ℝ) / 50) - ((x 5) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP5 x))))))) := by
    rw [show f410 x = f338 x * f409 x from rfl, h338, h409]
  have h411 : f411 x = (((((2 : ℝ) * ((sol0 * Real.sqrt ((8 : ℝ))) * ((((4 : ℝ) * Real.pi) - ((20 : ℝ) * sol0)))⁻¹)) * (Real.pi)⁻¹) * ((((((dihAtnP0 x) + (dihAtnP1 x)) + (dihAtnP2 x)) - Real.pi) + ((((dihAtnP6 x) + (dihAtnP7 x)) + (dihAtnP5 x)) - Real.pi)) + (((((dihAtnP8 x) + (dihAtnP9 x)) + (dihAtnP10 x)) - Real.pi) + ((((dihAtnP11 x) + (dihAtnP12 x)) + (dihAtnP13 x)) - Real.pi)))) - ((((8 : ℝ) * (((((6 : ℝ) * sol0) - Real.pi) * Real.sqrt ((2 : ℝ))) * (((6 : ℝ) * (((4 : ℝ) * Real.pi) - ((20 : ℝ) * sol0))))⁻¹)) * (Real.pi)⁻¹) * (((((((63 : ℝ) / 50) - ((x 0) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP0 x)) + (((((63 : ℝ) / 50) - ((x 1) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP1 x))) + ((((((63 : ℝ) / 50) - ((x 2) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP2 x)) + ((((((63 : ℝ) / 50) - ((x 3) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP3 x)) + ((((((63 : ℝ) / 50) - ((x 4) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP4 x)) + (((((63 : ℝ) / 50) - ((x 5) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP5 x)))))))) := by
    rw [show f411 x = f328 x - f410 x from rfl, h328, h410]
  have h412 : f412 x = ((Real.sqrt ((deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5))) * ((1 : ℝ) / 12)) - (((((2 : ℝ) * ((sol0 * Real.sqrt ((8 : ℝ))) * ((((4 : ℝ) * Real.pi) - ((20 : ℝ) * sol0)))⁻¹)) * (Real.pi)⁻¹) * ((((((dihAtnP0 x) + (dihAtnP1 x)) + (dihAtnP2 x)) - Real.pi) + ((((dihAtnP6 x) + (dihAtnP7 x)) + (dihAtnP5 x)) - Real.pi)) + (((((dihAtnP8 x) + (dihAtnP9 x)) + (dihAtnP10 x)) - Real.pi) + ((((dihAtnP11 x) + (dihAtnP12 x)) + (dihAtnP13 x)) - Real.pi)))) - ((((8 : ℝ) * (((((6 : ℝ) * sol0) - Real.pi) * Real.sqrt ((2 : ℝ))) * (((6 : ℝ) * (((4 : ℝ) * Real.pi) - ((20 : ℝ) * sol0))))⁻¹)) * (Real.pi)⁻¹) * (((((((63 : ℝ) / 50) - ((x 0) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP0 x)) + (((((63 : ℝ) / 50) - ((x 1) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP1 x))) + ((((((63 : ℝ) / 50) - ((x 2) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP2 x)) + ((((((63 : ℝ) / 50) - ((x 3) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP3 x)) + ((((((63 : ℝ) / 50) - ((x 4) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP4 x)) + (((((63 : ℝ) / 50) - ((x 5) * ((1 : ℝ) / 2))) * ((50 : ℝ) / 13)) * (dihAtnP5 x))))))))) := by
    rw [show f412 x = f50 x - f411 x from rfl, h50, h411]
  rw [h412]
  rw [dihAtnP0_eq_dihY x hx0 hDp0]
  rw [dihAtnP1_eq_dihY x hx1 hDp1]
  rw [dihAtnP2_eq_dihY x hx2 hDp2]
  rw [dihAtnP3_eq_dihY x hx3 hDp3]
  rw [dihAtnP4_eq_dihY x hx4 hDp4]
  rw [dihAtnP5_eq_dihY x hx5 hDp5]
  rw [dihAtnP6_eq_dihY x hx0 hDp6]
  rw [dihAtnP7_eq_dihY x hx4 hDp7]
  rw [dihAtnP8_eq_dihY x hx3 hDp8]
  rw [dihAtnP9_eq_dihY x hx4 hDp9]
  rw [dihAtnP10_eq_dihY x hx2 hDp10]
  rw [dihAtnP11_eq_dihY x hx3 hDp11]
  rw [dihAtnP12_eq_dihY x hx1 hDp12]
  rw [dihAtnP13_eq_dihY x hx5 hDp13]
  simp only [gamma4Lin, vol4fLin, solYSum, dihTermLin, volY, volXf, solY, lmfunLin, mm1, mm2, tau0]
  ring_nf


end Kepler.Text.OxRibcyxu
