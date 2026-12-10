/-
Kepler.Nli.Engines.LpCompact.Bridges — Analytic Bridges & DAG Fold Soundness for `LpCompact`.

Compiled ONCE for the entire LP debt family (all 89 open LP debts).
Contents:
1. **Dirty-slot `taumCombo` derivative & monotonicity** (`dirtyDerivAlg`,
   `taumCombo_hasDerivAt_y1_alg`, `taumCombo_monoOn_y1/y2/y3_alg`,
   `taumCombo_antiOn_y1/y2/y3_alg`, plus `slotDerivY3` wrapper `taumCombo_monoOn_y3`).
2. **Euler-factored `taumCombo` identity** (`taumCombo_eq_eulerTaum`) via landed
   `EulerAssembly.ea4_sol_x_sol_euler_x`.
3. **Zero-`atan` Cosine Elimination (`CosElim`)** (`cos_dihY_eq_d4_div_sqrt_ups`,
   `sin_poly11_bound`, `dihY_gt_of_cosElim`, `dihY_lt_of_cosElim`) covering ALL 56
   `LP-DIH-AFFINE` debts via `-sin(L - pi/2)` degree-11 Taylor polynomial.
4. **Exp-Concavity unimodality lemma** (`min_at_endpoints_of_exp_concave`, W1–W3 ready).
5. **Compositional `FoldI evalLpFunI` & end-to-end tree soundness** for all 4 DAG
   builders (`cleanDeriv_pos_of_tree`, `dirtyDeriv_pos_of_tree`,
   `eulerTaum_pos_of_tree`, `cosElim_pos_of_tree`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.Engines.LpCompact.CoreSound
import Kepler.Nli.Kc.Kit.TaumSlotKitDirty
import Kepler.Text.Gamma4Deriv4
import Kepler.Text.EulerAssembly

namespace Kepler.Nli.Engines.LpCompact

open Kepler.Text
open Kepler.Text.TaylorSecond.NLI6 (idxGetG nthOptG)
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ FoldI fold_append idxGetG_append
  idxGetG_cons_old idxGetG_cons_top fold_cons_eq fold_append_chain arctan_shift_lo
  euler_deltaX_eq dX4_S_eq deltaXY sumX)
open Kepler.Nli.Engines.OxCompact (mk2 mkc mks mk7)
open Kepler.OxIslandBridge (tNNode tQR)
open Filter
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 400000

/-! ## 1. Analytic Bridge 1: Direct Algebraic Dirty-Slot Derivative (`y1 / y2 / y3`) -/

/-- Exact 1-`atan` algebraic derivative of `taumCombo` in the first slot (for arbitrary
weights `(e1, e2, e3)` on `(dih1, dih2, dih3)` with `e1 = rho y1 + a1`, `e2 = rho y2 + a2`,
`e3 = rho y3 + a3`, matching `mkDirtyDerivNodes` verbatim). -/
noncomputable def dirtyDerivCore (e1 e2 e3 y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
  let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
  let u126 := upsX x1 x2 x6
  let u135 := upsX x1 x3 x5
  let d4_1 := deltaX4 x1 x2 x3 x4 x5 x6
  let d4_2 := deltaX4 x2 x3 x1 x5 x6 x4
  let d4_3 := deltaX4 x3 x1 x2 x6 x4 x5
  let g1 := -(-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6) +
    d4_1 * ((x2 + x6 - x1) * u126⁻¹ + (x3 + x5 - x1) * u135⁻¹)
  let g2 := (y1 * y2⁻¹) * (-(x2 - x3 + x4) + d4_2 * ((x2 + x6 - x1) * u126⁻¹))
  let g3 := (y1 * y3⁻¹) * (-(x3 - x2 + x4) + d4_3 * ((x3 + x5 - x1) * u135⁻¹))
  dihY y1 y2 y3 y4 y5 y6 * ((25 / 13 : ℝ) * const1) +
    (e1 * g1 + e2 * g2 + e3 * g3) * (Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))⁻¹

/-- Slot-indexed dirty derivative matching `mkDirtyDerivNodes kDirty false aDih`. -/
noncomputable def dirtyDerivSlot (kDirty : Fin 3) (a y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  match kDirty.val with
  | 0 => dirtyDerivCore (rho y1 + a) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6
  | 1 => dirtyDerivCore (rho y2) (rho y3) (rho y1 + a) y2 y3 y1 y5 y6 y4
  | _ => dirtyDerivCore (rho y3) (rho y1 + a) (rho y2) y3 y1 y2 y6 y4 y5

private theorem sqrt_4_mul_sq_mul {y d : ℝ} (hy : 0 < y) :
    Real.sqrt (4 * (y * y) * d) = 2 * y * Real.sqrt d := by
  have h4y : (0 : ℝ) ≤ 4 * (y * y) := by positivity
  rw [Real.sqrt_mul h4y d, show (4 : ℝ) * (y * y) = (2 * y) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]

private theorem g4dDihX1_num_id (x1 x2 x3 x4 x5 x6 : ℝ) :
    2 * (deltaX4 x1 x2 x3 x4 x5 x6 * deltaX x1 x2 x3 x4 x5 x6 +
        x1 * deltaX4 x1 x2 x3 x4 x5 x6 * g4dDX1 x1 x2 x3 x4 x5 x6 -
        2 * x1 * deltaX x1 x2 x3 x4 x5 x6 * (-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6)) =
      -(-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6) * (upsX x1 x2 x6 * upsX x1 x3 x5) +
      deltaX4 x1 x2 x3 x4 x5 x6 *
        ((x2 + x6 - x1) * upsX x1 x3 x5 + (x3 + x5 - x1) * upsX x1 x2 x6) := by
  have h1 : upsX x1 x2 x6 * upsX x1 x3 x5 =
      4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 := by
    unfold upsX deltaX deltaX4; ring
  have h2 : 2 * deltaX x1 x2 x3 x4 x5 x6 + 2 * x1 * g4dDX1 x1 x2 x3 x4 x5 x6 +
      (-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6) * deltaX4 x1 x2 x3 x4 x5 x6 =
      (x2 + x6 - x1) * upsX x1 x3 x5 + (x3 + x5 - x1) * upsX x1 x2 x6 := by
    unfold deltaX deltaX4 g4dDX1 upsX; ring
  linear_combination (-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6) * h1 + deltaX4 x1 x2 x3 x4 x5 x6 * h2

private theorem g4dDDihY1_eq_g1 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 0 < y1) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5)) :
    g4dDDihY1 y1 y2 y3 y4 y5 y6 =
      (-(-2 * (y1 * y1) + y2 * y2 + y3 * y3 - 2 * (y4 * y4) + y5 * y5 + y6 * y6) +
        deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
          ((y2 * y2 + y6 * y6 - y1 * y1) * (upsX (y1 * y1) (y2 * y2) (y6 * y6))⁻¹ +
           (y3 * y3 + y5 * y5 - y1 * y1) * (upsX (y1 * y1) (y3 * y3) (y5 * y5))⁻¹)) *
      (Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))⁻¹ := by
  unfold g4dDDihY1 g4dDihX1
  have hΔ : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := hd
  rw [sqrt_4_mul_sq_mul hy1]
  set sD := Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
  set u1 := upsX (y1 * y1) (y2 * y2) (y6 * y6)
  set u2 := upsX (y1 * y1) (y3 * y3) (y5 * y5)
  have hsD : sD ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hΔ)
  have hu1 : u1 ≠ 0 := ne_of_gt hu126
  have hu2 : u2 ≠ 0 := ne_of_gt hu135
  have hy1ne : y1 ≠ 0 := ne_of_gt hy1
  have hden : 2 * y1 * sD * (u1 * u2) ≠ 0 := by positivity
  unfold deltaY
  apply mul_right_cancel₀ hden
  have hL : 2 * y1 * (2 * (deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
        deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) +
        y1 * y1 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
          g4dDX1 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) -
        2 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
          (-2 * (y1 * y1) + y2 * y2 + y3 * y3 - 2 * (y4 * y4) + y5 * y5 + y6 * y6)) /
      (2 * y1 * sD * (u1 * u2))) * (2 * y1 * sD * (u1 * u2)) =
      2 * y1 * (2 * (deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
        deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) +
        y1 * y1 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
          g4dDX1 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) -
        2 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
          (-2 * (y1 * y1) + y2 * y2 + y3 * y3 - 2 * (y4 * y4) + y5 * y5 + y6 * y6))) := by
    rw [mul_assoc, div_mul_cancel₀ _ hden]
  have hR : (-(-2 * (y1 * y1) + y2 * y2 + y3 * y3 - 2 * (y4 * y4) + y5 * y5 + y6 * y6) +
        deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
          ((y2 * y2 + y6 * y6 - y1 * y1) * u1⁻¹ + (y3 * y3 + y5 * y5 - y1 * y1) * u2⁻¹)) *
      sD⁻¹ * (2 * y1 * sD * (u1 * u2)) =
      2 * y1 * (-(-2 * (y1 * y1) + y2 * y2 + y3 * y3 - 2 * (y4 * y4) + y5 * y5 + y6 * y6) * (u1 * u2) +
        deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
          ((y2 * y2 + y6 * y6 - y1 * y1) * u2 + (y3 * y3 + y5 * y5 - y1 * y1) * u1)) := by
    have hs : sD⁻¹ * sD = 1 := inv_mul_cancel₀ hsD
    have h1 : u1⁻¹ * u1 = 1 := inv_mul_cancel₀ hu1
    have h2 : u2⁻¹ * u2 = 1 := inv_mul_cancel₀ hu2
    linear_combination
      ((-(-2 * (y1 * y1) + y2 * y2 + y3 * y3 - 2 * (y4 * y4) + y5 * y5 + y6 * y6) +
        deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
          ((y2 * y2 + y6 * y6 - y1 * y1) * u1⁻¹ + (y3 * y3 + y5 * y5 - y1 * y1) * u2⁻¹)) *
        (2 * y1 * (u1 * u2))) * hs +
      (2 * y1 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
        (y2 * y2 + y6 * y6 - y1 * y1) * u2) * h1 +
      (2 * y1 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
        (y3 * y3 + y5 * y5 - y1 * y1) * u1) * h2
  rw [hL, hR]
  exact congrArg (2 * y1 * ·) (g4dDihX1_num_id (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))

private theorem g4dDihX3_num_id (x1 x2 x3 x4 x5 x6 : ℝ) :
    -2 * x2 * g4dDX2 x2 x3 x1 x5 x6 x4 =
      -(x2 - x3 + x4) * upsX x1 x2 x6 + deltaX4 x2 x3 x1 x5 x6 x4 * (x2 + x6 - x1) := by
  unfold deltaX4 g4dDX2 upsX; ring

private theorem g4dDihX2_num_id (x1 x2 x3 x4 x5 x6 : ℝ) :
    -2 * x3 * g4dDX3 x3 x1 x2 x6 x4 x5 =
      -(x3 - x2 + x4) * upsX x1 x3 x5 + deltaX4 x3 x1 x2 x6 x4 x5 * (x3 + x5 - x1) := by
  unfold deltaX4 g4dDX3 upsX; ring

private theorem g4dDDihY3_rot_eq_g2 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy2 : 0 < y2) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6)) :
    g4dDDihY3 y2 y3 y1 y5 y6 y4 =
      ((y1 * y2⁻¹) * (-(y2 * y2 - y3 * y3 + y4 * y4) +
        deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) *
          ((y2 * y2 + y6 * y6 - y1 * y1) * (upsX (y1 * y1) (y2 * y2) (y6 * y6))⁻¹))) *
      (Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))⁻¹ := by
  unfold g4dDDihY3 g4dDihX3
  have hsym : deltaX (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) =
      deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
  have husym : upsX (y2 * y2) (y1 * y1) (y6 * y6) = upsX (y1 * y1) (y2 * y2) (y6 * y6) := by
    unfold upsX; ring
  rw [hsym, husym, sqrt_4_mul_sq_mul hy2]
  set sD := Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)
  set u1 := upsX (y1 * y1) (y2 * y2) (y6 * y6)
  have hsD : sD ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hu1 : u1 ≠ 0 := ne_of_gt hu126
  have hy2ne : y2 ≠ 0 := ne_of_gt hy2
  have hden : 2 * y2 * sD * u1 ≠ 0 := by positivity
  apply mul_right_cancel₀ hden
  have hL : 2 * y1 * (-2 * (y2 * y2) * g4dDX2 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) /
      (2 * y2 * sD * u1)) * (2 * y2 * sD * u1) =
      2 * y1 * (-2 * (y2 * y2) * g4dDX2 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4)) := by
    rw [mul_assoc, div_mul_cancel₀ _ hden]
  have hR : ((y1 * y2⁻¹) * (-(y2 * y2 - y3 * y3 + y4 * y4) +
        deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) *
          ((y2 * y2 + y6 * y6 - y1 * y1) * u1⁻¹))) * sD⁻¹ * (2 * y2 * sD * u1) =
      2 * y1 * (-(y2 * y2 - y3 * y3 + y4 * y4) * u1 +
        deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) * (y2 * y2 + y6 * y6 - y1 * y1)) := by
    have hs : sD⁻¹ * sD = 1 := inv_mul_cancel₀ hsD
    have h1 : u1⁻¹ * u1 = 1 := inv_mul_cancel₀ hu1
    have hy : y2⁻¹ * y2 = 1 := inv_mul_cancel₀ hy2ne
    linear_combination
      (((y1 * y2⁻¹) * (-(y2 * y2 - y3 * y3 + y4 * y4) +
        deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) *
          ((y2 * y2 + y6 * y6 - y1 * y1) * u1⁻¹))) * (2 * y2 * u1)) * hs +
      (2 * y1 * (-(y2 * y2 - y3 * y3 + y4 * y4) +
        deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) *
          ((y2 * y2 + y6 * y6 - y1 * y1) * u1⁻¹)) * u1) * hy +
      (2 * y1 * deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) *
        (y2 * y2 + y6 * y6 - y1 * y1)) * h1
  rw [hL, hR]
  exact congrArg (2 * y1 * ·) (g4dDihX3_num_id (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))

private theorem g4dDDihY2_rot_eq_g3 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy3 : 0 < y3) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5)) :
    g4dDDihY2 y3 y1 y2 y6 y4 y5 =
      ((y1 * y3⁻¹) * (-(y3 * y3 - y2 * y2 + y4 * y4) +
        deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) *
          ((y3 * y3 + y5 * y5 - y1 * y1) * (upsX (y1 * y1) (y3 * y3) (y5 * y5))⁻¹))) *
      (Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))⁻¹ := by
  unfold g4dDDihY2 g4dDihX2
  have hsym : deltaX (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) =
      deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
  have husym : upsX (y3 * y3) (y1 * y1) (y5 * y5) = upsX (y1 * y1) (y3 * y3) (y5 * y5) := by
    unfold upsX; ring
  rw [hsym, husym, sqrt_4_mul_sq_mul hy3]
  set sD := Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)
  set u2 := upsX (y1 * y1) (y3 * y3) (y5 * y5)
  have hsD : sD ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hu2 : u2 ≠ 0 := ne_of_gt hu135
  have hy3ne : y3 ≠ 0 := ne_of_gt hy3
  have hden : 2 * y3 * sD * u2 ≠ 0 := by positivity
  apply mul_right_cancel₀ hden
  have hL : 2 * y1 * (-2 * (y3 * y3) * g4dDX3 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) /
      (2 * y3 * sD * u2)) * (2 * y3 * sD * u2) =
      2 * y1 * (-2 * (y3 * y3) * g4dDX3 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5)) := by
    rw [mul_assoc, div_mul_cancel₀ _ hden]
  have hR : ((y1 * y3⁻¹) * (-(y3 * y3 - y2 * y2 + y4 * y4) +
        deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) *
          ((y3 * y3 + y5 * y5 - y1 * y1) * u2⁻¹))) * sD⁻¹ * (2 * y3 * sD * u2) =
      2 * y1 * (-(y3 * y3 - y2 * y2 + y4 * y4) * u2 +
        deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) * (y3 * y3 + y5 * y5 - y1 * y1)) := by
    have hs : sD⁻¹ * sD = 1 := inv_mul_cancel₀ hsD
    have h2 : u2⁻¹ * u2 = 1 := inv_mul_cancel₀ hu2
    have hy : y3⁻¹ * y3 = 1 := inv_mul_cancel₀ hy3ne
    linear_combination
      (((y1 * y3⁻¹) * (-(y3 * y3 - y2 * y2 + y4 * y4) +
        deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) *
          ((y3 * y3 + y5 * y5 - y1 * y1) * u2⁻¹))) * (2 * y3 * u2)) * hs +
      (2 * y1 * (-(y3 * y3 - y2 * y2 + y4 * y4) +
        deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) *
          ((y3 * y3 + y5 * y5 - y1 * y1) * u2⁻¹)) * u2) * hy +
      (2 * y1 * deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) *
        (y3 * y3 + y5 * y5 - y1 * y1)) * h2
  rw [hL, hR]
  exact congrArg (2 * y1 * ·) (g4dDihX2_num_id (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))

/-- Direct `HasDerivAt` for `y1`-slot of `(rho y1 + a1)*dih1 + (rho y2 + a2)*dih2 + (rho y3 + a3)*dih3 - (pi+sol0)`. -/
theorem taumWeighted_hasDerivAt_y1 (a1 a2 a3 y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5)) :
    HasDerivAt
      (fun q => (rho q + a1) * dihY q y2 y3 y4 y5 y6 +
        (rho y2 + a2) * dihY y2 y3 q y5 y6 y4 +
        (rho y3 + a3) * dihY y3 q y2 y6 y4 y5 - (Real.pi + sol0))
      (dirtyDerivCore (rho y1 + a1) (rho y2 + a2) (rho y3 + a3) y1 y2 y3 y4 y5 y6) y1 := by
  have hd2 : 0 < deltaY y2 y3 y1 y5 y6 y4 := by
    have : deltaY y2 y3 y1 y5 y6 y4 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
    rwa [this]
  have hd3 : 0 < deltaY y3 y1 y2 y6 y4 y5 := by
    have : deltaY y3 y1 y2 y6 y4 y5 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
    rwa [this]
  have h1 := dihY_hasDerivAt_y1 y1 y2 y3 y4 y5 y6 hy1 hd
  have h2 := dihY_hasDerivAt_y3 y2 y3 y1 y5 y6 y4 hy2 hd2
  have h3 := dihY_hasDerivAt_y2 y3 y1 y2 y6 y4 y5 hy3 hd3
  have hr : HasDerivAt (fun q => rho q + a1) ((25 / 13 : ℝ) * const1) y1 :=
    ((rho_hasDerivAt y1).add (hasDerivAt_const (x := y1) a1)).congr_deriv (by ring)
  have hsum := (((hr.mul h1).add (h2.const_mul (rho y2 + a2))).add
    (h3.const_mul (rho y3 + a3))).sub (hasDerivAt_const (x := y1) (Real.pi + sol0))
  refine hsum.congr_deriv ?_
  rw [g4dDDihY1_eq_g1 hy1 hd hu126 hu135,
      g4dDDihY3_rot_eq_g2 hy2 hd hu126,
      g4dDDihY2_rot_eq_g3 hy3 hd hu135]
  unfold dirtyDerivCore
  ring

private theorem taumCombo_eq_weighted (a y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 + a * dihY y1 y2 y3 y4 y5 y6 =
      (rho y1 + a) * dihY y1 y2 y3 y4 y5 y6 +
      (rho y2 + 0) * dihY y2 y3 y1 y5 y6 y4 +
      (rho y3 + 0) * dihY y3 y1 y2 y6 y4 y5 - (Real.pi + sol0) := by
  rw [taum_eq_rhoDih]; ring

theorem taumCombo_hasDerivAt_y1_alg (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5)) :
    HasDerivAt (fun q => taum q y2 y3 y4 y5 y6 + a * dihY q y2 y3 y4 y5 y6)
      (dirtyDerivSlot 0 a y1 y2 y3 y4 y5 y6) y1 := by
  have h := taumWeighted_hasDerivAt_y1 a 0 0 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hd hu126 hu135
  have hfun : (fun q => (rho q + a) * dihY q y2 y3 y4 y5 y6 +
        (rho y2 + 0) * dihY y2 y3 q y5 y6 y4 +
        (rho y3 + 0) * dihY y3 q y2 y6 y4 y5 - (Real.pi + sol0)) =
      (fun q => taum q y2 y3 y4 y5 y6 + a * dihY q y2 y3 y4 y5 y6) := by
    funext q; exact (taumCombo_eq_weighted a q y2 y3 y4 y5 y6).symm
  rw [hfun] at h
  change HasDerivAt _ (dirtyDerivCore (rho y1 + a) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6) y1
  simpa only [add_zero] using h

theorem taumCombo_hasDerivAt_y2_alg (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu234 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6)) :
    HasDerivAt (fun q => taum y1 q y3 y4 y5 y6 + a * dihY y1 q y3 y4 y5 y6)
      (dirtyDerivSlot 1 a y1 y2 y3 y4 y5 y6) y2 := by
  have hd' : 0 < deltaY y2 y3 y1 y5 y6 y4 := by
    have : deltaY y2 y3 y1 y5 y6 y4 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
    rwa [this]
  have hu216 : 0 < upsX (y2 * y2) (y1 * y1) (y6 * y6) := by
    have : upsX (y2 * y2) (y1 * y1) (y6 * y6) = upsX (y1 * y1) (y2 * y2) (y6 * y6) := by unfold upsX; ring
    rwa [this]
  have h := taumWeighted_hasDerivAt_y1 0 0 a y2 y3 y1 y5 y6 y4 hy2 hy3 hy1 hd' hu234 hu216
  have hfun : (fun q => (rho q + 0) * dihY q y3 y1 y5 y6 y4 +
        (rho y3 + 0) * dihY y3 y1 q y6 y4 y5 +
        (rho y1 + a) * dihY y1 q y3 y4 y5 y6 - (Real.pi + sol0)) =
      (fun q => taum y1 q y3 y4 y5 y6 + a * dihY y1 q y3 y4 y5 y6) := by
    funext q; rw [taum_eq_rhoDih]; ring
  rw [hfun] at h
  change HasDerivAt _ (dirtyDerivCore (rho y2) (rho y3) (rho y1 + a) y2 y3 y1 y5 y6 y4) y2
  simpa only [add_zero] using h

theorem taumCombo_hasDerivAt_y3_alg (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hu234 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4)) :
    HasDerivAt (fun q => taum y1 y2 q y4 y5 y6 + a * dihY y1 y2 q y4 y5 y6)
      (dirtyDerivSlot 2 a y1 y2 y3 y4 y5 y6) y3 := by
  have hd' : 0 < deltaY y3 y1 y2 y6 y4 y5 := by
    have : deltaY y3 y1 y2 y6 y4 y5 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
    rwa [this]
  have hu315 : 0 < upsX (y3 * y3) (y1 * y1) (y5 * y5) := by
    have : upsX (y3 * y3) (y1 * y1) (y5 * y5) = upsX (y1 * y1) (y3 * y3) (y5 * y5) := by unfold upsX; ring
    rwa [this]
  have hu324 : 0 < upsX (y3 * y3) (y2 * y2) (y4 * y4) := by
    have : upsX (y3 * y3) (y2 * y2) (y4 * y4) = upsX (y2 * y2) (y3 * y3) (y4 * y4) := by unfold upsX; ring
    rwa [this]
  have h := taumWeighted_hasDerivAt_y1 0 a 0 y3 y1 y2 y6 y4 y5 hy3 hy1 hy2 hd' hu315 hu324
  have hfun : (fun q => (rho q + 0) * dihY q y1 y2 y6 y4 y5 +
        (rho y1 + a) * dihY y1 y2 q y4 y5 y6 +
        (rho y2 + 0) * dihY y2 q y1 y5 y6 y4 - (Real.pi + sol0)) =
      (fun q => taum y1 y2 q y4 y5 y6 + a * dihY y1 y2 q y4 y5 y6) := by
    funext q; rw [taum_eq_rhoDih]; ring
  rw [hfun] at h
  change HasDerivAt _ (dirtyDerivCore (rho y3) (rho y1 + a) (rho y2) y3 y1 y2 y6 y4 y5) y3
  simpa only [add_zero] using h

/-- `y2`-slot monotonicity from `0 < dirtyDerivSlot 1`. -/
theorem taumCombo_monoOn_y2 (a y1 p q y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy3 : 0 < y3) (hp : 0 < p)
    (hbox : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 c y3 y4 y5 y6 ∧
      0 < upsX (c * c) (y3 * y3) (y4 * y4) ∧ 0 < upsX (y1 * y1) (c * c) (y6 * y6))
    (hpos : ∀ c ∈ Set.Icc p q, 0 < dirtyDerivSlot 1 a y1 c y3 y4 y5 y6) :
    MonotoneOn (fun c => taum y1 c y3 y4 y5 y6 + a * dihY y1 c y3 y4 y5 y6) (Set.Icc p q) := by
  have hhd : ∀ c ∈ Set.Icc p q, HasDerivAt
      (fun t => taum y1 t y3 y4 y5 y6 + a * dihY y1 t y3 y4 y5 y6)
      (dirtyDerivSlot 1 a y1 c y3 y4 y5 y6) c := fun c hc => by
    obtain ⟨hd, hu1, hu2⟩ := hbox c hc
    exact taumCombo_hasDerivAt_y2_alg a y1 c y3 y4 y5 y6 hy1 (lt_of_lt_of_le hp hc.1) hy3 hd hu1 hu2
  refine monotoneOn_of_deriv_nonneg (convex_Icc p q)
    (fun c hc => (hhd c hc).continuousAt.continuousWithinAt)
    (by rw [interior_Icc]; exact fun c hc => (hhd c (Set.Ioo_subset_Icc_self hc)).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; intro c hc; rw [(hhd c (Set.Ioo_subset_Icc_self hc)).deriv]; exact le_of_lt (hpos c (Set.Ioo_subset_Icc_self hc)))

/-- `y3`-slot monotonicity from `0 < dirtyDerivSlot 2`. -/
theorem taumCombo_monoOn_y3 (a y1 y2 p q y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hp : 0 < p)
    (hbox : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 y2 c y4 y5 y6 ∧
      0 < upsX (y1 * y1) (c * c) (y5 * y5) ∧ 0 < upsX (y2 * y2) (c * c) (y4 * y4))
    (hpos : ∀ c ∈ Set.Icc p q, 0 < dirtyDerivSlot 2 a y1 y2 c y4 y5 y6) :
    MonotoneOn (fun c => taum y1 y2 c y4 y5 y6 + a * dihY y1 y2 c y4 y5 y6) (Set.Icc p q) := by
  have hhd : ∀ c ∈ Set.Icc p q, HasDerivAt
      (fun t => taum y1 y2 t y4 y5 y6 + a * dihY y1 y2 t y4 y5 y6)
      (dirtyDerivSlot 2 a y1 y2 c y4 y5 y6) c := fun c hc => by
    obtain ⟨hd, hu1, hu2⟩ := hbox c hc
    exact taumCombo_hasDerivAt_y3_alg a y1 y2 c y4 y5 y6 hy1 hy2 (lt_of_lt_of_le hp hc.1) hd hu1 hu2
  refine monotoneOn_of_deriv_nonneg (convex_Icc p q)
    (fun c hc => (hhd c hc).continuousAt.continuousWithinAt)
    (by rw [interior_Icc]; exact fun c hc => (hhd c (Set.Ioo_subset_Icc_self hc)).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; intro c hc; rw [(hhd c (Set.Ioo_subset_Icc_self hc)).deriv]; exact le_of_lt (hpos c (Set.Ioo_subset_Icc_self hc)))

/-- `y1`-slot monotonicity from `0 < dirtyDerivSlot 0`. -/
theorem taumCombo_monoOn_y1_alg (a p q y2 y3 y4 y5 y6 : ℝ)
    (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0 < p)
    (hbox : ∀ c ∈ Set.Icc p q, 0 < deltaY c y2 y3 y4 y5 y6 ∧
      0 < upsX (c * c) (y2 * y2) (y6 * y6) ∧ 0 < upsX (c * c) (y3 * y3) (y5 * y5))
    (hpos : ∀ c ∈ Set.Icc p q, 0 < dirtyDerivSlot 0 a c y2 y3 y4 y5 y6) :
    MonotoneOn (fun c => taum c y2 y3 y4 y5 y6 + a * dihY c y2 y3 y4 y5 y6) (Set.Icc p q) := by
  have hhd : ∀ c ∈ Set.Icc p q, HasDerivAt
      (fun t => taum t y2 y3 y4 y5 y6 + a * dihY t y2 y3 y4 y5 y6)
      (dirtyDerivSlot 0 a c y2 y3 y4 y5 y6) c := fun c hc => by
    obtain ⟨hd, hu1, hu2⟩ := hbox c hc
    exact taumCombo_hasDerivAt_y1_alg a c y2 y3 y4 y5 y6 (lt_of_lt_of_le hp hc.1) hy2 hy3 hd hu1 hu2
  refine monotoneOn_of_deriv_nonneg (convex_Icc p q)
    (fun c hc => (hhd c hc).continuousAt.continuousWithinAt)
    (by rw [interior_Icc]; exact fun c hc => (hhd c (Set.Ioo_subset_Icc_self hc)).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; intro c hc; rw [(hhd c (Set.Ioo_subset_Icc_self hc)).deriv]; exact le_of_lt (hpos c (Set.Ioo_subset_Icc_self hc)))

/-! ## 2. Analytic Bridge 2: Euler-Factored `taumCombo` Identity -/

/-- `2 * eulerA(y)` polynomial in `y1..y6` (matches `mkEulerTaumNodes` node 59). -/
noncomputable def twoEulerAY (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  y1 * (y2 * y3) * 2 +
    (y1 * (y2 * y2 + y3 * y3 - y4 * y4) + y2 * (y1 * y1 + y3 * y3 - y5 * y5) +
      y3 * (y1 * y1 + y2 * y2 - y6 * y6))

theorem twoEulerAY_eq (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3) :
    twoEulerAY y1 y2 y3 y4 y5 y6 =
      2 * ea1_eulerAX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
  unfold twoEulerAY ea1_eulerAX
  rw [Real.sqrt_mul_self hy1, Real.sqrt_mul_self hy2, Real.sqrt_mul_self hy3]
  ring

private theorem lp_atn2_xpos (a b : ℝ) (ha : 0 < a) : atn2 a b = Real.arctan (b / a) := by
  rw [atn2]
  split_ifs with h1 h2 h3
  · rfl
  · have hba : 0 < b / a := div_pos h2 ha
    rw [show a / b = (b / a)⁻¹ from by field_simp, Real.arctan_inv_of_pos hba]; ring
  · have hz : 0 < -(b / a) := by rw [neg_pos]; exact div_neg_of_neg_of_pos h3 ha
    have h1' : a / b = -(-(b / a))⁻¹ := by field_simp
    have h2' : b / a = -(-(b / a)) := by ring
    rw [h1', Real.arctan_neg, Real.arctan_inv_of_pos hz, h2', Real.arctan_neg]; ring
  · have hb0 : b = 0 := by linarith
    rw [hb0] at h1; simp at h1; linarith

theorem solY_eq_two_arctan_eulerA (y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hu1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu2 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hu3 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (he : 0 < twoEulerAY y1 y2 y3 y4 y5 y6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    solY y1 y2 y3 y4 y5 y6 =
      Real.arctan (Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * (twoEulerAY y1 y2 y3 y4 y5 y6)⁻¹) * 2 := by
  have he2 := twoEulerAY_eq y1 y2 y3 y4 y5 y6 (le_of_lt hy1) (le_of_lt hy2) (le_of_lt hy3)
  have heA : 0 < ea1_eulerAX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by linarith
  have hsol : solY y1 y2 y3 y4 y5 y6 =
      solX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := rfl
  rw [hsol, ea4_sol_x_sol_euler_x _ _ _ _ _ _ (mul_pos hy1 hy1) hu1 hu2 hu3 heA hd,
      ← he2, lp_atn2_xpos _ _ he, div_eq_mul_inv]
  unfold deltaY
  ring

theorem taumCombo_eq_eulerTaum (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hu1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu2 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hu3 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (he : 0 < twoEulerAY y1 y2 y3 y4 y5 y6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    taum y1 y2 y3 y4 y5 y6 + a * dihY y1 y2 y3 y4 y5 y6 =
      Real.arctan (Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * (twoEulerAY y1 y2 y3 y4 y5 y6)⁻¹) * 2 +
        (dihY y1 y2 y3 y4 y5 y6 * ((y1 - 2) * ((25 / 13 : ℝ) * const1) + a) +
         dihY y2 y3 y1 y5 y6 y4 * ((y2 - 2) * ((25 / 13 : ℝ) * const1)) +
         dihY y3 y1 y2 y6 y4 y5 * ((y3 - 2) * ((25 / 13 : ℝ) * const1))) - sol0 := by
  have hsol := solY_eq_two_arctan_eulerA y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hu1 hu2 hu3 he hd
  rw [taum_eq_rhoDih, rho_eq y1, rho_eq y2, rho_eq y3]
  have hsol_def : dihY y1 y2 y3 y4 y5 y6 + dihY y2 y3 y1 y5 y6 y4 + dihY y3 y1 y2 y6 y4 y5 - Real.pi =
      solY y1 y2 y3 y4 y5 y6 := rfl
  linarith

/-! ## 3. Analytic Bridge 3: Zero-`atan` Cosine Elimination (`-sin(L - pi/2)`) -/

/-- Exact cosine identity `cos(dihY y1..y6) = deltaX4 / (sqrt(u126) * sqrt(u135))`. -/
theorem cos_dihY_eq_d4_div_sqrt_ups (y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5)) :
    Real.cos (dihY y1 y2 y3 y4 y5 y6) =
      deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) /
        (Real.sqrt (upsX (y1 * y1) (y2 * y2) (y6 * y6)) *
         Real.sqrt (upsX (y1 * y1) (y3 * y3) (y5 * y5))) := by
  rw [Kepler.Text.OxAtanBridge.dihY_eq_atn hy1 hd]
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  set Δ := deltaX x1 x2 x3 x4 x5 x6
  set d4 := deltaX4 x1 x2 x3 x4 x5 x6
  set A := Real.sqrt (4 * x1 * Δ)
  have hApos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hAsq : A ^ 2 = 4 * x1 * Δ := Real.sq_sqrt (by positivity)
  have hcm : 4 * x1 * Δ + d4 ^ 2 = upsX x1 x2 x6 * upsX x1 x3 x5 := by
    unfold Δ d4 deltaX deltaX4 upsX; ring
  have hcos_atn : Real.cos (Real.pi / 2 + Real.arctan (-d4 * A⁻¹)) =
      -Real.sin (Real.arctan (-d4 * A⁻¹)) := by
    rw [add_comm, Real.cos_add_pi_div_two]
  rw [hcos_atn, Real.sin_arctan]
  have h1sq : 1 + (-d4 * A⁻¹) ^ 2 = (upsX x1 x2 x6 * upsX x1 x3 x5) / A ^ 2 := by
    field_simp [ne_of_gt hApos]
    rw [hAsq]; linarith
  rw [h1sq, Real.sqrt_div (mul_nonneg (le_of_lt hu126) (le_of_lt hu135)),
      Real.sqrt_sq (le_of_lt hApos), Real.sqrt_mul (le_of_lt hu126)]
  field_simp [ne_of_gt hApos, ne_of_gt (Real.sqrt_pos.mpr hu126), ne_of_gt (Real.sqrt_pos.mpr hu135)]

/-- Degree-11 odd Horner polynomial approximating `-sin(t)` (matches `mkCosElimNodes` verbatim). -/
noncomputable def negSinPoly11 (t : ℝ) : ℝ :=
  t * (-1 + t * t * (1 / 6 + t * t * (-1 / 120 + t * t *
    (1 / 5040 + t * t * (-1 / 362880 + t * t * (1 / 39916800))))))

private theorem nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hnn : ∀ t, 0 ≤ t → 0 ≤ f' t) :
    ∀ t, 0 ≤ t → 0 ≤ f t := by
  intro t ht
  have hmono : MonotoneOn f (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hd s).deriv]; exact hnn s (le_of_lt (by rw [interior_Icc] at hs; exact hs.1)))
  exact le_trans hf0 (hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)

/-- Exact degree-11 Taylor remainder bound for `sin(t)` on ALL of `ℝ`:
`|(-sin t) - negSinPoly11 t| ≤ |t|^13 / 6227020800`. -/
theorem negSinPoly11_bound (t : ℝ) :
    |-Real.sin t - negSinPoly11 t| ≤ |t| ^ 13 / 6227020800 := by
  -- 13-step elementary derivative chain on `s ≥ 0`
  have h0 : ∀ s : ℝ, 0 ≤ s → 0 ≤ 1 - Real.cos s := fun s _ => by linarith [Real.cos_le_one s]
  have h1 : ∀ s : ℝ, 0 ≤ s → 0 ≤ s - Real.sin s :=
    nonneg_of_deriv_nonneg (by simp)
      (fun s => ((hasDerivAt_id s).sub (Real.hasDerivAt_sin s)).congr_deriv (by ring)) h0
  have h2 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.cos s - (1 - s ^ 2 / 2) :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (Real.hasDerivAt_cos s).sub ((hasDerivAt_const s (1 : ℝ)).sub (((hasDerivAt_pow 2 s).div_const 2)))
        exact this.congr_deriv (by ring)) h1
  have h3 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.sin s - (s - s ^ 3 / 6) :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6))
        exact this.congr_deriv (by ring)) h2
  have h4 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
          ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s)
        exact this.congr_deriv (by ring)) h3
  have h5 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
          ((hasDerivAt_pow 5 s).div_const 120)).sub (Real.hasDerivAt_sin s)
        exact this.congr_deriv (by ring)) h4
  have h6 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720) :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (Real.hasDerivAt_cos s).sub ((((hasDerivAt_const s (1 : ℝ)).sub
          ((hasDerivAt_pow 2 s).div_const 2)).add ((hasDerivAt_pow 4 s).div_const 24)).sub
          ((hasDerivAt_pow 6 s).div_const 720))
        exact this.congr_deriv (by ring)) h5
  have h7 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040) :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (Real.hasDerivAt_sin s).sub ((((hasDerivAt_id s).sub
          ((hasDerivAt_pow 3 s).div_const 6)).add ((hasDerivAt_pow 5 s).div_const 120)).sub
          ((hasDerivAt_pow 7 s).div_const 5040))
        exact this.congr_deriv (by ring)) h6
  have h8 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320) - Real.cos s :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
          ((hasDerivAt_pow 4 s).div_const 24)).sub ((hasDerivAt_pow 6 s).div_const 720)).add
          ((hasDerivAt_pow 8 s).div_const 40320)).sub (Real.hasDerivAt_cos s)
        exact this.congr_deriv (by ring)) h7
  have h9 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880) - Real.sin s :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
          ((hasDerivAt_pow 5 s).div_const 120)).sub ((hasDerivAt_pow 7 s).div_const 5040)).add
          ((hasDerivAt_pow 9 s).div_const 362880)).sub (Real.hasDerivAt_sin s)
        exact this.congr_deriv (by ring)) h8
  have h10 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320 - s ^ 10 / 3628800) :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (Real.hasDerivAt_cos s).sub ((((((hasDerivAt_const s (1 : ℝ)).sub
          ((hasDerivAt_pow 2 s).div_const 2)).add ((hasDerivAt_pow 4 s).div_const 24)).sub
          ((hasDerivAt_pow 6 s).div_const 720)).add ((hasDerivAt_pow 8 s).div_const 40320)).sub
          ((hasDerivAt_pow 10 s).div_const 3628800))
        exact this.congr_deriv (by ring)) h9
  have h11 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880 - s ^ 11 / 39916800) :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (Real.hasDerivAt_sin s).sub ((((((hasDerivAt_id s).sub
          ((hasDerivAt_pow 3 s).div_const 6)).add ((hasDerivAt_pow 5 s).div_const 120)).sub
          ((hasDerivAt_pow 7 s).div_const 5040)).add ((hasDerivAt_pow 9 s).div_const 362880)).sub
          ((hasDerivAt_pow 11 s).div_const 39916800))
        exact this.congr_deriv (by ring)) h10
  have h12 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320 - s ^ 10 / 3628800 + s ^ 12 / 479001600) - Real.cos s :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (((((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
          ((hasDerivAt_pow 4 s).div_const 24)).sub ((hasDerivAt_pow 6 s).div_const 720)).add
          ((hasDerivAt_pow 8 s).div_const 40320)).sub ((hasDerivAt_pow 10 s).div_const 3628800)).add
          ((hasDerivAt_pow 12 s).div_const 479001600)).sub (Real.hasDerivAt_cos s)
        exact this.congr_deriv (by ring)) h11
  have h13 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880 - s ^ 11 / 39916800 + s ^ 13 / 6227020800) - Real.sin s :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun s => by
        have := (((((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
          ((hasDerivAt_pow 5 s).div_const 120)).sub ((hasDerivAt_pow 7 s).div_const 5040)).add
          ((hasDerivAt_pow 9 s).div_const 362880)).sub ((hasDerivAt_pow 11 s).div_const 39916800)).add
          ((hasDerivAt_pow 13 s).div_const 6227020800)).sub (Real.hasDerivAt_sin s)
        exact this.congr_deriv (by ring)) h12
  have hpos_case : ∀ s : ℝ, 0 ≤ s → |-Real.sin s - negSinPoly11 s| ≤ s ^ 13 / 6227020800 := by
    intro s hs
    have ha := h11 s hs
    have hb := h13 s hs
    have heq : negSinPoly11 s = -(s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880 - s ^ 11 / 39916800) := by
      unfold negSinPoly11; ring
    rw [heq, abs_le]
    have hnn : (0 : ℝ) ≤ s ^ 13 / 6227020800 := by positivity
    constructor <;> linarith
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]; exact hpos_case t ht
  · have hnt : 0 ≤ -t := by linarith
    rw [abs_of_neg (lt_of_not_ge ht)]
    have hodd : -Real.sin (-t) - negSinPoly11 (-t) = -(-Real.sin t - negSinPoly11 t) := by
      rw [Real.sin_neg]; unfold negSinPoly11; ring
    have h := hpos_case (-t) hnt
    rwa [hodd, abs_neg] at h

/-- **CosElim positive-dihedral bridge**: proves `L < dihY y1..y6` from the 0-`atan`
`-sin(L - pi/2)` polynomial inequality. -/
theorem dihY_gt_of_cosElim {y1 y2 y3 y4 y5 y6 L rem : ℝ}
    (hy1 : 0 < y1) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hL0 : 0 ≤ L) (hLpi : L ≤ Real.pi)
    (hrem : |L - Real.pi / 2| ^ 13 / 6227020800 ≤ rem)
    (hcert : 0 < (negSinPoly11 (L - Real.pi / 2) - rem) *
      (Real.sqrt (upsX (y1 * y1) (y2 * y2) (y6 * y6)) *
       Real.sqrt (upsX (y1 * y1) (y3 * y3) (y5 * y5))) -
      deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    L < dihY y1 y2 y3 y4 y5 y6 := by
  have hcosL : Real.cos L = -Real.sin (L - Real.pi / 2) := by
    have h := Real.sin_sub_pi_div_two L
    linarith
  have hbd := negSinPoly11_bound (L - Real.pi / 2)
  have hcos_ge : negSinPoly11 (L - Real.pi / 2) - rem ≤ Real.cos L := by
    rw [hcosL]; linarith [(abs_le.mp hbd).1]
  have hsu_pos : 0 < Real.sqrt (upsX (y1 * y1) (y2 * y2) (y6 * y6)) *
      Real.sqrt (upsX (y1 * y1) (y3 * y3) (y5 * y5)) :=
    mul_pos (Real.sqrt_pos.mpr hu126) (Real.sqrt_pos.mpr hu135)
  have hcos_dih_lt : Real.cos (dihY y1 y2 y3 y4 y5 y6) < Real.cos L := by
    rw [cos_dihY_eq_d4_div_sqrt_ups y1 y2 y3 y4 y5 y6 hy1 hd hu126 hu135, div_lt_iff₀ hsu_pos]
    nlinarith
  have hdih_mem : dihY y1 y2 y3 y4 y5 y6 ∈ Set.Icc 0 Real.pi := by
    rw [Kepler.Text.OxAtanBridge.dihY_eq_atn hy1 hd]
    have h1 := Real.neg_pi_div_two_lt_arctan (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
      (Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)))⁻¹)
    have h2 := Real.arctan_lt_pi_div_two (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
      (Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)))⁻¹)
    exact ⟨by linarith, by linarith⟩
  by_contra hle
  push Not at hle
  have := Real.strictAntiOn_cos.antitoneOn hdih_mem ⟨hL0, hLpi⟩ hle
  linarith

/-- **CosElim negative-dihedral bridge**: proves `dihY y1..y6 < L` from the 0-`atan`
`-sin(L - pi/2)` polynomial inequality. -/
theorem dihY_lt_of_cosElim {y1 y2 y3 y4 y5 y6 L rem : ℝ}
    (hy1 : 0 < y1) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hL0 : 0 ≤ L) (hLpi : L ≤ Real.pi)
    (hrem : |L - Real.pi / 2| ^ 13 / 6227020800 ≤ rem)
    (hcert : 0 < deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) -
      (negSinPoly11 (L - Real.pi / 2) + rem) *
      (Real.sqrt (upsX (y1 * y1) (y2 * y2) (y6 * y6)) *
       Real.sqrt (upsX (y1 * y1) (y3 * y3) (y5 * y5)))) :
    dihY y1 y2 y3 y4 y5 y6 < L := by
  have hcosL : Real.cos L = -Real.sin (L - Real.pi / 2) := by
    have h := Real.sin_sub_pi_div_two L; linarith
  have hbd := negSinPoly11_bound (L - Real.pi / 2)
  have hcos_le : Real.cos L ≤ negSinPoly11 (L - Real.pi / 2) + rem := by
    rw [hcosL]; linarith [(abs_le.mp hbd).2]
  have hsu_pos : 0 < Real.sqrt (upsX (y1 * y1) (y2 * y2) (y6 * y6)) *
      Real.sqrt (upsX (y1 * y1) (y3 * y3) (y5 * y5)) :=
    mul_pos (Real.sqrt_pos.mpr hu126) (Real.sqrt_pos.mpr hu135)
  have hcos_lt : Real.cos L < Real.cos (dihY y1 y2 y3 y4 y5 y6) := by
    rw [cos_dihY_eq_d4_div_sqrt_ups y1 y2 y3 y4 y5 y6 hy1 hd hu126 hu135, lt_div_iff₀ hsu_pos]
    nlinarith
  have hdih_mem : dihY y1 y2 y3 y4 y5 y6 ∈ Set.Icc 0 Real.pi := by
    rw [Kepler.Text.OxAtanBridge.dihY_eq_atn hy1 hd]
    have h1 := Real.neg_pi_div_two_lt_arctan (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
      (Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)))⁻¹)
    have h2 := Real.arctan_lt_pi_div_two (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
      (Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)))⁻¹)
    exact ⟨by linarith, by linarith⟩
  by_contra hle
  push Not at hle
  have := Real.strictAntiOn_cos.antitoneOn ⟨hL0, hLpi⟩ hdih_mem hle
  linarith

/-! ## 4. Analytic Bridge 4: Elementary Exp-Concavity Lemma (W1–W3 Ready!) -/

/-- **Exp-Concavity Unimodality Lemma**: if `g''(t) - α * g'(t) ≤ 0` on `(a, b)`,
then `min (g a) (g b) ≤ g t` for all `t ∈ [a, b]`. -/
theorem min_at_endpoints_of_exp_concave {g g' g'' : ℝ → ℝ} {a b α : ℝ}
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc a b, HasDerivAt g' (g'' t) t)
    (hexp : ∀ t ∈ Set.Ioo a b, g'' t - α * g' t ≤ 0)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    min (g a) (g b) ≤ g t := by
  set h : ℝ → ℝ := fun s => Real.exp (-α * s) * g' s
  have hh : ∀ s ∈ Set.Icc a b, HasDerivAt h (Real.exp (-α * s) * (g'' s - α * g' s)) s := by
    intro s hs
    have he : HasDerivAt (fun r => Real.exp (-α * r)) (Real.exp (-α * s) * (-α)) s := by
      have hlin : HasDerivAt (fun r => -α * r) (-α) s := by
        simpa using (hasDerivAt_id s).const_mul (-α)
      exact (Real.hasDerivAt_exp (-α * s)).comp s hlin
    exact (he.mul (hg' s hs)).congr_deriv (by ring)
  have hanti : AntitoneOn h (Set.Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun s hs => (hh s hs).continuousAt.continuousWithinAt)
      (by rw [interior_Icc]; exact fun s hs => (hh s (Set.Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]; intro s hs; rw [(hh s (Set.Ioo_subset_Icc_self hs)).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (hexp s hs))
  by_contra hlt
  push Not at hlt
  have hta : g t < g a := lt_of_lt_of_le hlt (min_le_left _ _)
  have htb : g t < g b := lt_of_lt_of_le hlt (min_le_right _ _)
  have hat : a < t := lt_of_le_of_ne ht.1 (fun he => by subst he; linarith)
  have htb_lt : t < b := lt_of_le_of_ne ht.2 (fun he => by subst he; linarith)
  have hcont : ContinuousOn g (Set.Icc a b) := fun s hs => (hg s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Set.Icc a b) := fun s hs => (hg s hs).differentiableAt.differentiableWithinAt
  obtain ⟨c1, hc1, hs1⟩ := exists_deriv_eq_slope g hat
    (hcont.mono (Set.Icc_subset_Icc_right ht.2))
    (hdiff.mono (Set.Subset.trans Set.Ioo_subset_Icc_self (Set.Icc_subset_Icc_right ht.2)))
  obtain ⟨c2, hc2, hs2⟩ := exists_deriv_eq_slope g htb_lt
    (hcont.mono (Set.Icc_subset_Icc_left ht.1))
    (hdiff.mono (Set.Subset.trans Set.Ioo_subset_Icc_self (Set.Icc_subset_Icc_left ht.1)))
  have hc1m : c1 ∈ Set.Icc a b := ⟨le_of_lt hc1.1, le_trans (le_of_lt hc1.2) ht.2⟩
  have hc2m : c2 ∈ Set.Icc a b := ⟨le_trans ht.1 (le_of_lt hc2.1), le_of_lt hc2.2⟩
  rw [(hg c1 hc1m).deriv] at hs1
  rw [(hg c2 hc2m).deriv] at hs2
  have hg1 : g' c1 < 0 := by rw [hs1]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hg2 : 0 < g' c2 := by rw [hs2]; exact div_pos (by linarith) (by linarith)
  have hh1 : h c1 < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hg1
  have hh2 : 0 < h c2 := mul_pos (Real.exp_pos _) hg2
  have hle := hanti hc1m hc2m (le_of_lt (lt_trans hc1.2 hc2.1))
  linarith

/-! ## 5. Compositional `FoldI evalLpFunI` Invariants & Block Folds -/

structure LpPreludeInv (acc : List ((Fin 6 → ℝ) → ℝ)) : Prop where
  hlen : 24 ≤ acc.length
  hy : ∀ i : Fin 6, idxGetG acc i.val = some (fun x => x i)
  hx : ∀ i : Fin 6, idxGetG acc (6 + i.val) = some (fun x => x i * x i)
  hc0 : idxGetG acc 12 = some (fun _ => (0 : ℝ))
  hc1 : idxGetG acc 13 = some (fun _ => (1 : ℝ))
  hc2 : idxGetG acc 14 = some (fun _ => (2 : ℝ))
  hc3 : idxGetG acc 15 = some (fun _ => (3 : ℝ))
  hc4 : idxGetG acc 16 = some (fun _ => (4 : ℝ))
  hPi2 : idxGetG acc 17 = some (fun _ => Real.pi / 2)
  hPi4 : idxGetG acc 18 = some (fun _ => Real.pi / 4)
  hPi : idxGetG acc 19 = some (fun _ => Real.pi)
  hSol0 : idxGetG acc 20 = some (fun _ => sol0)
  hConst1 : idxGetG acc 21 = some (fun _ => const1)
  hRhoSlope : idxGetG acc 22 = some (fun _ => (25 / 13 : ℝ) * const1)
  hSqrt8 : idxGetG acc 23 = some (fun _ => Real.sqrt 8)

theorem LpPreludeInv.append {acc : List ((Fin 6 → ℝ) → ℝ)} (h : LpPreludeInv acc)
    (more : List ((Fin 6 → ℝ) → ℝ)) : LpPreludeInv (more ++ acc) := by
  have hl : 24 ≤ acc.length := h.hlen
  refine ⟨by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [idxGetG_append more acc i.val (by omega)]; exact h.hy i
  · intro i; rw [idxGetG_append more acc (6 + i.val) (by omega)]; exact h.hx i
  · rw [idxGetG_append more acc 12 (by omega)]; exact h.hc0
  · rw [idxGetG_append more acc 13 (by omega)]; exact h.hc1
  · rw [idxGetG_append more acc 14 (by omega)]; exact h.hc2
  · rw [idxGetG_append more acc 15 (by omega)]; exact h.hc3
  · rw [idxGetG_append more acc 16 (by omega)]; exact h.hc4
  · rw [idxGetG_append more acc 17 (by omega)]; exact h.hPi2
  · rw [idxGetG_append more acc 18 (by omega)]; exact h.hPi4
  · rw [idxGetG_append more acc 19 (by omega)]; exact h.hPi
  · rw [idxGetG_append more acc 20 (by omega)]; exact h.hSol0
  · rw [idxGetG_append more acc 21 (by omega)]; exact h.hConst1
  · rw [idxGetG_append more acc 22 (by omega)]; exact h.hRhoSlope
  · rw [idxGetG_append more acc 23 (by omega)]; exact h.hSqrt8

theorem some_eq_some_of_fun_lp {α β : Type} {f g : α → β} (h : ∀ x, f x = g x) :
    some f = some g := congrArg some (funext h)

theorem fold_lpPreludeNodes :
    ∃ acc0 : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI lpPreludeNodes [] = some acc0 ∧
      acc0.length = 24 ∧ LpPreludeInv acc0 := by
  unfold lpPreludeNodes mk2 mkc mk7
  dsimp only [FoldI, evalLpFunI, evalLpFun, tNNode, tQR, idxGetG, nthOptG, List.length_cons, List.length_nil]
  refine ⟨_, rfl, rfl, ?_⟩
  have hq0 : ((⟨0, 0⟩ : Kepler.Text.TaylorSecond.Wt0Jet.QR).toQ : ℝ) = 0 := by norm_num [Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hq1 : ((⟨1, 0⟩ : Kepler.Text.TaylorSecond.Wt0Jet.QR).toQ : ℝ) = 1 := by norm_num [Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hq2 : ((⟨2, 0⟩ : Kepler.Text.TaylorSecond.Wt0Jet.QR).toQ : ℝ) = 2 := by norm_num [Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hq3 : ((⟨3, 0⟩ : Kepler.Text.TaylorSecond.Wt0Jet.QR).toQ : ℝ) = 3 := by norm_num [Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hq4 : ((⟨4, 0⟩ : Kepler.Text.TaylorSecond.Wt0Jet.QR).toQ : ℝ) = 4 := by norm_num [Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl
  · simp [idxGetG, nthOptG, hq0]
  · simp [idxGetG, nthOptG, hq1]
  · simp [idxGetG, nthOptG, hq2]
  · simp [idxGetG, nthOptG, hq3]
  · simp [idxGetG, nthOptG, hq4]

theorem fin6_0 (h : 0 < 6) : (⟨0, h⟩ : Fin 6) = 0 := rfl
theorem fin6_1 (h : 1 < 6) : (⟨1, h⟩ : Fin 6) = 1 := rfl
theorem fin6_2 (h : 2 < 6) : (⟨2, h⟩ : Fin 6) = 2 := rfl
theorem fin6_3 (h : 3 < 6) : (⟨3, h⟩ : Fin 6) = 3 := rfl
theorem fin6_4 (h : 4 < 6) : (⟨4, h⟩ : Fin 6) = 4 := rfl
theorem fin6_5 (h : 5 < 6) : (⟨5, h⟩ : Fin 6) = 5 := rfl

structure LpDeltaInv (acc : List ((Fin 6 → ℝ) → ℝ)) : Prop extends LpPreludeInv acc where
  hlen51 : 51 ≤ acc.length
  ha1 : idxGetG acc 25 = some (fun x => x 1 * x 1 + x 2 * x 2 - x 3 * x 3)
  ha2 : idxGetG acc 29 = some (fun x => x 0 * x 0 + x 2 * x 2 - x 4 * x 4)
  ha3 : idxGetG acc 33 = some (fun x => x 0 * x 0 + x 1 * x 1 - x 5 * x 5)
  hsqrtD : idxGetG acc 45 = some (fun x => Real.sqrt (deltaXY x))
  hS : idxGetG acc 49 = some sumX
  h2SqrtD : idxGetG acc 50 = some (fun x => Real.sqrt (deltaXY x) * 2)

theorem LpDeltaInv.append {acc : List ((Fin 6 → ℝ) → ℝ)} (h : LpDeltaInv acc)
    (more : List ((Fin 6 → ℝ) → ℝ)) : LpDeltaInv (more ++ acc) := by
  have hl : 51 ≤ acc.length := h.hlen51
  refine ⟨h.toLpPreludeInv.append more, by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [idxGetG_append more acc 25 (by omega)]; exact h.ha1
  · rw [idxGetG_append more acc 29 (by omega)]; exact h.ha2
  · rw [idxGetG_append more acc 33 (by omega)]; exact h.ha3
  · rw [idxGetG_append more acc 45 (by omega)]; exact h.hsqrtD
  · rw [idxGetG_append more acc 49 (by omega)]; exact h.hS
  · rw [idxGetG_append more acc 50 (by omega)]; exact h.h2SqrtD

theorem opaque_fn (f : (Fin 6 → ℝ) → ℝ) : ∃ g : (Fin 6 → ℝ) → ℝ, g = f := ⟨f, rfl⟩

/-- Helper: looking up index `base + q.length` at head of `m ++ acc` where `m = f :: q`. -/
theorem get_head_lp (f : (Fin 6 → ℝ) → ℝ) (q acc : List ((Fin 6 → ℝ) → ℝ))
    {m : List ((Fin 6 → ℝ) → ℝ)} (hm : m = f :: q := by rfl) :
    idxGetG (m ++ acc) (acc.length + q.length) = some f := by
  subst hm
  have heq : acc.length + q.length = (q ++ acc).length := by simp; omega
  rw [List.cons_append, heq]; exact idxGetG_cons_top f (q ++ acc)

theorem get_in_m_lp (p q acc : List ((Fin 6 → ℝ) → ℝ)) (f : (Fin 6 → ℝ) → ℝ)
    {m : List ((Fin 6 → ℝ) → ℝ)} (hm : m = p ++ f :: q := by rfl) :
    idxGetG (m ++ acc) (acc.length + q.length) = some f := by
  subst hm
  rw [List.append_assoc, List.cons_append,
      idxGetG_append p (f :: (q ++ acc)) (acc.length + q.length) (by simp; omega)]
  have heq : acc.length + q.length = (q ++ acc).length := by simp; omega
  rw [heq]; exact idxGetG_cons_top f (q ++ acc)

theorem fold_lpPreludeDelta (q0 q1 q2 q3 : OxI.QR) :
    ∃ acc0 : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI (lpPreludeNodes ++ lpDeltaBlock q0 q1 q2 q3 24) [] = some acc0 ∧
      acc0.length = 51 ∧ LpDeltaInv acc0 := by
  obtain ⟨accP, hfoldP, hlenP, hinvP⟩ := fold_lpPreludeNodes
  have get_x : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Fin 6),
      idxGetG (m ++ accP) (6 + j.val) = some (fun x => x j * x j) := fun m j => by
    rw [idxGetG_append m accP (6 + j.val) (by omega)]; exact hinvP.hx j
  have get_old : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 24 →
      idxGetG (m ++ accP) idx = idxGetG accP idx := fun m idx hi =>
    idxGetG_append m accP idx (by omega)
  set X0 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0
  set X1 : (Fin 6 → ℝ) → ℝ := fun x => x 1 * x 1
  set X2 : (Fin 6 → ℝ) → ℝ := fun x => x 2 * x 2
  set X3 : (Fin 6 → ℝ) → ℝ := fun x => x 3 * x 3
  set X4 : (Fin 6 → ℝ) → ℝ := fun x => x 4 * x 4
  set X5 : (Fin 6 → ℝ) → ℝ := fun x => x 5 * x 5
  obtain ⟨n0, h_n0⟩ := opaque_fn (fun x => X1 x + X2 x)
  obtain ⟨n1, h_n1⟩ := opaque_fn (fun x => n0 x - X3 x)
  obtain ⟨n2, h_n2⟩ := opaque_fn (fun x => n1 x * n1 x)
  obtain ⟨n3, h_n3⟩ := opaque_fn (fun x => X0 x * n2 x)
  obtain ⟨n4, h_n4⟩ := opaque_fn (fun x => X0 x + X2 x)
  obtain ⟨n5, h_n5⟩ := opaque_fn (fun x => n4 x - X4 x)
  obtain ⟨n6, h_n6⟩ := opaque_fn (fun x => n5 x * n5 x)
  obtain ⟨n7, h_n7⟩ := opaque_fn (fun x => X1 x * n6 x)
  obtain ⟨n8, h_n8⟩ := opaque_fn (fun x => X0 x + X1 x)
  obtain ⟨n9, h_n9⟩ := opaque_fn (fun x => n8 x - X5 x)
  obtain ⟨n10, h_n10⟩ := opaque_fn (fun x => n9 x * n9 x)
  obtain ⟨n11, h_n11⟩ := opaque_fn (fun x => X2 x * n10 x)
  obtain ⟨n12, h_n12⟩ := opaque_fn (fun x => X0 x * 4)
  obtain ⟨n13, h_n13⟩ := opaque_fn (fun x => X1 x * X2 x)
  obtain ⟨n14, h_n14⟩ := opaque_fn (fun x => n12 x * n13 x)
  obtain ⟨n15, h_n15⟩ := opaque_fn (fun x => n14 x - n3 x)
  obtain ⟨n16, h_n16⟩ := opaque_fn (fun x => n15 x - n7 x)
  obtain ⟨n17, h_n17⟩ := opaque_fn (fun x => n16 x - n11 x)
  obtain ⟨n18, h_n18⟩ := opaque_fn (fun x => n1 x * n5 x)
  obtain ⟨n19, h_n19⟩ := opaque_fn (fun x => n18 x * n9 x)
  obtain ⟨n20, h_n20⟩ := opaque_fn (fun x => n17 x + n19 x)
  obtain ⟨n21, h_n21⟩ := opaque_fn (fun x => Real.sqrt (n20 x))
  obtain ⟨n22, h_n22⟩ := opaque_fn (fun x => X3 x + X4 x)
  obtain ⟨n23, h_n23⟩ := opaque_fn (fun x => n22 x + X5 x)
  obtain ⟨n24, h_n24⟩ := opaque_fn (fun x => n8 x + X2 x)
  obtain ⟨n25, h_n25⟩ := opaque_fn (fun x => n24 x + n23 x)
  obtain ⟨n26, h_n26⟩ := opaque_fn (fun x => n21 x * 2)
  have hx0 : idxGetG accP 6 = some X0 := hinvP.hx 0
  have hx1 : idxGetG accP 7 = some X1 := hinvP.hx 1
  have hx2 : idxGetG accP 8 = some X2 := hinvP.hx 2
  have hx3 : idxGetG accP 9 = some X3 := hinvP.hx 3
  have hx4 : idxGetG accP 10 = some X4 := hinvP.hx 4
  have hx5 : idxGetG accP 11 = some X5 := hinvP.hx 5
  have get_x0 : ∀ m, idxGetG (m ++ accP) 6 = some X0 := fun m => by rw [get_old m 6 (by omega), hx0]
  have get_x1 : ∀ m, idxGetG (m ++ accP) 7 = some X1 := fun m => by rw [get_old m 7 (by omega), hx1]
  have get_x2 : ∀ m, idxGetG (m ++ accP) 8 = some X2 := fun m => by rw [get_old m 8 (by omega), hx2]
  have get_x3 : ∀ m, idxGetG (m ++ accP) 9 = some X3 := fun m => by rw [get_old m 9 (by omega), hx3]
  have get_x4 : ∀ m, idxGetG (m ++ accP) 10 = some X4 := fun m => by rw [get_old m 10 (by omega), hx4]
  have get_x5 : ∀ m, idxGetG (m ++ accP) 11 = some X5 := fun m => by rw [get_old m 11 (by omega), hx5]
  have s0 : evalLpFunI accP (mk2 2 7 8) = some n0 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [hx1, hx2, h_n0]
  have s1 : evalLpFunI ([n0] ++ accP) (mk2 3 24 9) = some n1 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show 24 = accP.length + [].length from by simp [hlenP], get_head_lp n0 [] accP, get_x3, h_n1]
  have s2 : evalLpFunI ([n1, n0] ++ accP) (mk2 4 25 25) = some n2 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show 25 = accP.length + [n0].length from by simp [hlenP], get_head_lp n1 _ accP, h_n2]
  have s3 : evalLpFunI ([n2, n1, n0] ++ accP) (mk2 4 6 26) = some n3 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [get_x0, show 26 = accP.length + [n1, n0].length from by simp [hlenP], get_head_lp n2 _ accP, h_n3]
  have s4 : evalLpFunI ([n3, n2, n1, n0] ++ accP) (mk2 2 6 8) = some n4 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_x0, get_x2, h_n4]
  have s5 : evalLpFunI ([n4, n3, n2, n1, n0] ++ accP) (mk2 3 28 10) = some n5 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show 28 = accP.length + [n3, n2, n1, n0].length from by simp [hlenP], get_head_lp n4 _ accP, get_x4, h_n5]
  have s6 : evalLpFunI ([n5, n4, n3, n2, n1, n0] ++ accP) (mk2 4 29 29) = some n6 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show 29 = accP.length + [n4, n3, n2, n1, n0].length from by simp [hlenP], get_head_lp n5 _ accP, h_n6]
  have s7 : evalLpFunI ([n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 4 7 30) = some n7 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [get_x1, show 30 = accP.length + [n5, n4, n3, n2, n1, n0].length from by simp [hlenP], get_head_lp n6 _ accP, h_n7]
  have s8 : evalLpFunI ([n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 2 6 7) = some n8 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_x0, get_x1, h_n8]
  have s9 : evalLpFunI ([n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 3 32 11) = some n9 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show 32 = accP.length + [n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP], get_head_lp n8 _ accP, get_x5, h_n9]
  have s10 : evalLpFunI ([n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 4 33 33) = some n10 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show 33 = accP.length + [n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP], get_head_lp n9 _ accP, h_n10]
  have s11 : evalLpFunI ([n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 4 8 34) = some n11 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [get_x2, show 34 = accP.length + [n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP], get_head_lp n10 _ accP, h_n11]
  have s12 : evalLpFunI ([n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 4 6 16) = some n12 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_x0, get_old _ 16 (by omega), hinvP.hc4, h_n12]
  have s13 : evalLpFunI ([n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 4 7 8) = some n13 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_x1, get_x2, h_n13]
  have s14 : evalLpFunI ([n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 4 36 37) = some n14 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show 36 = accP.length + [n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n13] _ accP n12,
        show 37 = accP.length + [n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_head_lp n13 _ accP]; rw [h_n14]
  have s15 : evalLpFunI ([n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 3 38 27) = some n15 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show 38 = accP.length + [n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_head_lp n14 _ accP,
        show 27 = accP.length + [n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4] _ accP n3]; rw [h_n15]
  have s16 : evalLpFunI ([n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 3 39 31) = some n16 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show 39 = accP.length + [n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_head_lp n15 _ accP,
        show 31 = accP.length + [n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n15, n14, n13, n12, n11, n10, n9, n8] _ accP n7]; rw [h_n16]
  have s17 : evalLpFunI ([n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 3 40 35) = some n17 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show 40 = accP.length + [n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_head_lp n16 _ accP,
        show 35 = accP.length + [n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n16, n15, n14, n13, n12] _ accP n11]; rw [h_n17]
  have s18 : evalLpFunI ([n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 4 25 29) = some n18 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show 25 = accP.length + [n0].length from by simp [hlenP],
        get_in_m_lp [n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2] _ accP n1,
        show 29 = accP.length + [n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6] _ accP n5]; rw [h_n18]
  have s19 : evalLpFunI ([n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 4 42 33) = some n19 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show 42 = accP.length + [n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_head_lp n18 _ accP,
        show 33 = accP.length + [n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n18, n17, n16, n15, n14, n13, n12, n11, n10] _ accP n9]; rw [h_n19]
  have s20 : evalLpFunI ([n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 2 41 43) = some n20 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show 41 = accP.length + [n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n19, n18] _ accP n17,
        show 43 = accP.length + [n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_head_lp n19 _ accP]; rw [h_n20]
  have s21 : evalLpFunI ([n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mks 44 q0 q1 q2 q3) = some n21 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mks]
    rw [show 44 = accP.length + [n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_head_lp n20 _ accP]; rw [h_n21]
  have s22 : evalLpFunI ([n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 2 9 10) = some n22 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_x3, get_x4, h_n22]
  have s23 : evalLpFunI ([n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 2 46 11) = some n23 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show 46 = accP.length + [n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_head_lp n22 _ accP, get_x5, h_n23]
  have s24 : evalLpFunI ([n23, n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 2 32 8) = some n24 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show 32 = accP.length + [n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n23, n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9] _ accP n8,
        get_x2, h_n24]
  have s25 : evalLpFunI ([n24, n23, n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 2 48 47) = some n25 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show 48 = accP.length + [n23, n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_head_lp n24 _ accP,
        show 47 = accP.length + [n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n24] _ accP n23]; rw [h_n25]
  have s26 : evalLpFunI ([n25, n24, n23, n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ accP) (mk2 4 45 14) = some n26 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show 45 = accP.length + [n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n25, n24, n23, n22] _ accP n21,
        get_old _ 14 (by omega), hinvP.hc2]; rw [h_n26]
  set mD : List ((Fin 6 → ℝ) → ℝ) :=
    [n26, n25, n24, n23, n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0]
  have hfoldD : FoldI evalLpFunI (lpDeltaBlock q0 q1 q2 q3 24) accP = some (mD ++ accP) := by
    unfold lpDeltaBlock
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3
      (fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7
      (fold_cons_eq s8 (fold_cons_eq s9 (fold_cons_eq s10 (fold_cons_eq s11
      (fold_cons_eq s12 (fold_cons_eq s13 (fold_cons_eq s14 (fold_cons_eq s15
      (fold_cons_eq s16 (fold_cons_eq s17 (fold_cons_eq s18 (fold_cons_eq s19
      (fold_cons_eq s20 (fold_cons_eq s21 (fold_cons_eq s22 (fold_cons_eq s23
      (fold_cons_eq s24 (fold_cons_eq s25 (fold_cons_eq s26 rfl))))))))))))))))))))))))))
  have hn20 : n20 = deltaXY := funext fun x => by
    simp only [h_n20, h_n19, h_n18, h_n17, h_n16, h_n15, h_n14, h_n13, h_n12, h_n11, h_n10, h_n9, h_n8, h_n7, h_n6, h_n5, h_n4, h_n3, h_n2, h_n1, h_n0, X0, X1, X2, X3, X4, X5]
    exact euler_deltaX_eq (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hn25 : n25 = sumX := funext fun x => by unfold sumX; simp only [h_n25, h_n24, h_n23, h_n22, h_n8, X0, X1, X2, X3, X4, X5]; ring
  refine ⟨mD ++ accP, fold_append_chain hfoldP hfoldD, by simp [mD, hlenP], ?_⟩
  refine ⟨hinvP.append mD, by simp [mD, hlenP], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 25 = accP.length + [n0].length from by simp [hlenP],
        get_in_m_lp [n26, n25, n24, n23, n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2] _ accP n1]
    exact some_eq_some_of_fun_lp fun x => by simp only [h_n1, h_n0, X1, X2, X3]
  · rw [show 29 = accP.length + [n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n26, n25, n24, n23, n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6] _ accP n5]
    exact some_eq_some_of_fun_lp fun x => by simp only [h_n5, h_n4, X0, X2, X4]
  · rw [show 33 = accP.length + [n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n26, n25, n24, n23, n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10] _ accP n9]
    exact some_eq_some_of_fun_lp fun x => by simp only [h_n9, h_n8, X0, X1, X5]
  · rw [show 45 = accP.length + [n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n26, n25, n24, n23, n22] _ accP n21]
    exact some_eq_some_of_fun_lp fun x => by simp only [h_n21, hn20]
  · rw [show 49 = accP.length + [n24, n23, n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_in_m_lp [n26] _ accP n25, hn25]
  · rw [show 50 = accP.length + [n25, n24, n23, n22, n21, n20, n19, n18, n17, n16, n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [hlenP],
        get_head_lp n26 _ accP]
    exact some_eq_some_of_fun_lp fun x => by simp only [h_n26, h_n21, hn20]

/-- `shift_hi` identity: `3*pi/4 + atan((t - 1)/(t + 1)) = pi/2 + atan(t)` for `-1 < t`. -/
theorem arctan_shift_hi {t : ℝ} (ht : -1 < t) :
    (Real.pi / 4) * 3 + Real.arctan ((t - 1) * (t + 1)⁻¹) = Real.pi / 2 + Real.arctan t := by
  have h := Real.arctan_add (x := t) (y := -1) (by linarith)
  rw [Real.arctan_neg, Real.arctan_one] at h
  have harg : (t - 1) * (t + 1)⁻¹ = (t + -1) / (1 - t * -1) := by
    rw [div_eq_mul_inv]; congr 1 <;> ring
  rw [harg, ← h]; ring

/-- Analytic conditions on a root box justifying all 3 Möbius dihedral modes (`plain`, `shift_lo`, `shift_hi`). -/
structure LpDeltaCond (root : CBox6) : Prop where
  coord_pos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i
  delta_pos : ∀ x, (tBox root).mem x → 0 < deltaXY x
  shift_lo_ok : ∀ x, (tBox root).mem x → ∀ k : Nat, k < 3 →
    (let (i1, i2, i3, i4, i5, i6) := cycPerm k;
     let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0;
     -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6)) *
       (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1)
  shift_hi_ok : ∀ x, (tBox root).mem x → ∀ k : Nat, k < 3 →
    (let (i1, i2, i3, i4, i5, i6) := cycPerm k;
     let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0;
     -1 < -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6)) *
       (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹)

noncomputable def cycDihY (k : Nat) (x : Fin 6 → ℝ) : ℝ :=
  match k with
  | 0 => dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  | 1 => dihY (x 1) (x 2) (x 0) (x 4) (x 5) (x 3)
  | _ => dihY (x 2) (x 0) (x 1) (x 5) (x 3) (x 4)

private theorem cycPerm_lt (k : Nat) (hk : k < 3) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    i1 < 6 ∧ i2 < 6 ∧ i3 < 6 ∧ i4 < 6 ∧ i5 < 6 ∧ i6 < 6 := by
  match k with | 0 | 1 | 2 => simp [cycPerm] | _ + 3 => omega

private theorem cycPerm_sumX (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    p i1 * p i1 + p i2 * p i2 + p i3 * p i3 + p i4 * p i4 + p i5 * p i5 + p i6 * p i6 = sumX x := by
  match k with
  | 0 | 1 | 2 => dsimp [cycPerm, sumX]; simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; try ring
  | _ + 3 => omega

private theorem cycPerm_deltaX (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    deltaX (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6) = deltaXY x := by
  match k with
  | 0 | 1 | 2 => dsimp [cycPerm, deltaXY]; simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; try (unfold deltaX; ring)
  | _ + 3 => omega

private theorem cycDihY_eq (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    dihY (p i1) (p i2) (p i3) (p i4) (p i5) (p i6) = cycDihY k x := by
  match k with | 0 | 1 | 2 => rfl | _ + 3 => omega

/-- Compositional fold of `lpDihBlock` for ALL 3 cyclic slots and ALL 3 Möbius tags (`0,1,2`). -/
theorem fold_lpDihBlock {root : CBox6} (hcond : LpDeltaCond root)
    (k : Nat) (hk : k < 3) (tag : Nat) (acc : List ((Fin 6 → ℝ) → ℝ))
    (hinv : LpDeltaInv acc) :
    ∃ (f_dih : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (lpDihBlock k tag acc.length) acc = some (f_dih :: more ++ acc) ∧
      (f_dih :: more).length = (lpDihBlock k tag acc.length).length ∧
      (∀ x, (tBox root).mem x → f_dih x = cycDihY k x) := by
  have hlt := cycPerm_lt k hk
  unfold lpDihBlock
  generalize hperm : cycPerm k = tup at hlt ⊢
  rcases tup with ⟨i1, i2, i3, i4, i5, i6⟩
  rcases hlt with ⟨h1, h2, h3, h4, h5, h6⟩
  set base := acc.length
  have hbase : 51 ≤ base := hinv.hlen51
  have get_y : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Nat) (hj : j < 6),
      idxGetG (m ++ acc) j = some (fun x => x ⟨j, hj⟩) := fun m j hj => by
    rw [idxGetG_append m acc j (by omega)]; exact hinv.hy ⟨j, hj⟩
  have get_x : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Nat) (hj : j < 6),
      idxGetG (m ++ acc) (6 + j) = some (fun x => x ⟨j, hj⟩ * x ⟨j, hj⟩) := fun m j hj => by
    rw [idxGetG_append m acc (6 + j) (by omega)]; exact hinv.hx ⟨j, hj⟩
  have get_old : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 51 →
      idxGetG (m ++ acc) idx = idxGetG acc idx := fun m idx hi => idxGetG_append m acc idx (by omega)
  set X1 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i1, h1⟩ * x ⟨i1, h1⟩
  set X2 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i2, h2⟩ * x ⟨i2, h2⟩
  set X3 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i3, h3⟩ * x ⟨i3, h3⟩
  set X4 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i4, h4⟩ * x ⟨i4, h4⟩
  set X5 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i5, h5⟩ * x ⟨i5, h5⟩
  set X6 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i6, h6⟩ * x ⟨i6, h6⟩
  set n0 : (Fin 6 → ℝ) → ℝ := fun x => X5 x - X3 x
  set n1 : (Fin 6 → ℝ) → ℝ := fun x => X2 x - X6 x
  set n2 : (Fin 6 → ℝ) → ℝ := fun x => n0 x * n1 x
  set n3 : (Fin 6 → ℝ) → ℝ := fun x => X4 x * 3
  set n4 : (Fin 6 → ℝ) → ℝ := fun x => X1 x * 2
  set n5 : (Fin 6 → ℝ) → ℝ := fun x => sumX x - n4 x
  set n6 : (Fin 6 → ℝ) → ℝ := fun x => n5 x - n3 x
  set n7 : (Fin 6 → ℝ) → ℝ := fun x => X1 x * n6 x
  set n8 : (Fin 6 → ℝ) → ℝ := fun x => n2 x + n7 x
  set n9 : (Fin 6 → ℝ) → ℝ := fun x => 0 - n8 x
  set n10 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i1, h1⟩ * (Real.sqrt (deltaXY x) * 2)
  set n11 : (Fin 6 → ℝ) → ℝ := fun x => (n10 x)⁻¹
  set n12 : (Fin 6 → ℝ) → ℝ := fun x => n9 x * n11 x
  set coreOut : List ((Fin 6 → ℝ) → ℝ) := [n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0]
  have hcore : FoldI evalLpFunI
      [mk2 3 (6 + i5) (6 + i3), mk2 3 (6 + i2) (6 + i6), mk2 4 base (base + 1),
       mk2 4 (6 + i4) 15, mk2 4 (6 + i1) 14, mk2 3 49 (base + 4), mk2 3 (base + 5) (base + 3),
       mk2 4 (6 + i1) (base + 6), mk2 2 (base + 2) (base + 7), mk2 3 12 (base + 8),
       mk2 4 i1 50, mk2 5 (base + 10) 0, mk2 4 (base + 9) (base + 11)] acc
      = some (coreOut ++ acc) := by
    have s0 : evalLpFunI acc (mk2 3 (6 + i5) (6 + i3)) = some n0 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [hinv.hx ⟨i5, h5⟩, hinv.hx ⟨i3, h3⟩]; try rfl
    have s1 : evalLpFunI ([n0] ++ acc) (mk2 3 (6 + i2) (6 + i6)) = some n1 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_x [n0] i2 h2, get_x [n0] i6 h6]; try rfl
    have s2 : evalLpFunI ([n1, n0] ++ acc) (mk2 4 base (base + 1)) = some n2 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [show base + 1 = acc.length + [n0].length from by simp [base], get_head_lp n1 [n0] acc,
          show base = acc.length + [].length from by simp [base], get_in_m_lp [n1] [] acc n0]; try rfl
    have s3 : evalLpFunI ([n2, n1, n0] ++ acc) (mk2 4 (6 + i4) 15) = some n3 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_x _ i4 h4, get_old _ 15 (by omega), hinv.hc3]; try rfl
    have s4 : evalLpFunI ([n3, n2, n1, n0] ++ acc) (mk2 4 (6 + i1) 14) = some n4 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_x _ i1 h1, get_old _ 14 (by omega), hinv.hc2]; try rfl
    have s5 : evalLpFunI ([n4, n3, n2, n1, n0] ++ acc) (mk2 3 49 (base + 4)) = some n5 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [get_old _ 49 (by omega), hinv.hS, show base + 4 = acc.length + [n3, n2, n1, n0].length from by simp [base],
          get_head_lp n4 [n3, n2, n1, n0] acc]; try rfl
    have s6 : evalLpFunI ([n5, n4, n3, n2, n1, n0] ++ acc) (mk2 3 (base + 5) (base + 3)) = some n6 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [show base + 5 = acc.length + [n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n5 _ acc,
          show base + 3 = acc.length + [n2, n1, n0].length from by simp [base], get_in_m_lp [n5, n4] [n2, n1, n0] acc n3]; try rfl
    have s7 : evalLpFunI ([n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 (6 + i1) (base + 6)) = some n7 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [get_x _ i1 h1, show base + 6 = acc.length + [n5, n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n6 _ acc]; try rfl
    have s8 : evalLpFunI ([n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 2 (base + 2) (base + 7)) = some n8 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [show base + 2 = acc.length + [n1, n0].length from by simp [base], get_in_m_lp [n7, n6, n5, n4, n3] [n1, n0] acc n2,
          show base + 7 = acc.length + [n6, n5, n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n7 _ acc]; try rfl
    have s9 : evalLpFunI ([n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 3 12 (base + 8)) = some n9 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [get_old _ 12 (by omega), hinv.hc0,
          show base + 8 = acc.length + [n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n8 _ acc]; try rfl
    have s10 : evalLpFunI ([n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 i1 50) = some n10 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [get_y _ i1 h1, get_old _ 50 (by omega), hinv.h2SqrtD]; try rfl
    have s11 : evalLpFunI ([n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 5 (base + 10) 0) = some n11 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [show base + 10 = acc.length + [n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n10 _ acc]; try rfl
    have s12 : evalLpFunI ([n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 (base + 9) (base + 11)) = some n12 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [show base + 9 = acc.length + [n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [base],
          get_in_m_lp [n11, n10] [n8, n7, n6, n5, n4, n3, n2, n1, n0] acc n9,
          show base + 11 = acc.length + [n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [base],
          get_head_lp n11 _ acc]; try rfl
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3
      (fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7
      (fold_cons_eq s8 (fold_cons_eq s9 (fold_cons_eq s10 (fold_cons_eq s11
      (fold_cons_eq s12 rfl))))))))))))
  have hn8_eq : ∀ x, n8 x = deltaX4 (X1 x) (X2 x) (X3 x) (X4 x) (X5 x) (X6 x) := by
    intro x
    have hS := cycPerm_sumX k hk x; rw [hperm] at hS; dsimp only at hS
    simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6] at hS
    simp only [n8, n2, n0, n1, n7, n6, n5, n4, n3]; rw [← hS]; exact dX4_S_eq _ _ _ _ _ _
  have hplain_eq : ∀ x, (tBox root).mem x → Real.pi / 2 + Real.arctan (n12 x) = cycDihY k x := by
    intro x hx
    have hDpos := hcond.delta_pos x hx
    have hypos := hcond.coord_pos x hx ⟨i1, h1⟩
    have hsym := cycPerm_deltaX k hk x; rw [hperm] at hsym; dsimp only at hsym
    simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6] at hsym
    have hdy := cycDihY_eq k hk x; rw [hperm] at hdy; dsimp only at hdy
    simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6] at hdy
    rw [← hdy, Kepler.Text.OxAtanBridge.dihY_eq_atn hypos (by rw [hsym]; exact hDpos), hsym]
    have hsq : x ⟨i1, h1⟩ * (Real.sqrt (deltaXY x) * 2) = Real.sqrt (4 * (x ⟨i1, h1⟩ * x ⟨i1, h1⟩) * deltaXY x) := by
      rw [sqrt_4_mul_sq_mul hypos]; ring
    simp only [n12, n9, n11, n10, hn8_eq x, zero_sub, X1, X2, X3, X4, X5, X6]; rw [hsq]
  have get_n12 : idxGetG (coreOut ++ acc) (base + 12) = some n12 := by
    rw [show base + 12 = acc.length + [n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [base]]
    exact get_head_lp n12 _ acc
  by_cases ht0 : (tag == 0) = true
  · simp only [ht0, ↓reduceIte, fold_append, hcore, Option.bind_some]
    set n13 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (n12 x)
    set n14 : (Fin 6 → ℝ) → ℝ := fun x => Real.pi / 2 + n13 x
    have s13 : evalLpFunI (coreOut ++ acc) (mk2 11 (base + 12) 0) = some n13 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_n12]; try rfl
    have s14 : evalLpFunI ((n13 :: coreOut) ++ acc) (mk2 2 17 (base + 13)) = some n14 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [get_old _ 17 (by omega), hinv.hPi2,
          show base + 13 = acc.length + coreOut.length from by simp [base, coreOut], get_head_lp n13 coreOut acc]; try rfl
    exact ⟨n14, n13 :: coreOut, fold_cons_eq s13 (fold_cons_eq s14 rfl), rfl, hplain_eq⟩
  · simp only [ht0, Bool.false_eq_true, ↓reduceIte]
    by_cases ht1 : (tag == 1) = true
    · simp only [ht1, ↓reduceIte, fold_append, hcore, Option.bind_some]
      set n13 : (Fin 6 → ℝ) → ℝ := fun x => n12 x + 1
      set n14 : (Fin 6 → ℝ) → ℝ := fun x => 1 - n12 x
      set n15 : (Fin 6 → ℝ) → ℝ := fun x => (n14 x)⁻¹
      set n16 : (Fin 6 → ℝ) → ℝ := fun x => n13 x * n15 x
      set n17 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (n16 x)
      set n18 : (Fin 6 → ℝ) → ℝ := fun x => Real.pi / 4 + n17 x
      have s13 : evalLpFunI (coreOut ++ acc) (mk2 2 (base + 12) 13) = some n13 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_n12, get_old _ 13 (by omega), hinv.hc1]; try rfl
      have s14 : evalLpFunI ((n13 :: coreOut) ++ acc) (mk2 3 13 (base + 12)) = some n14 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [get_old _ 13 (by omega), hinv.hc1, List.cons_append,
            idxGetG_cons_old _ _ _ (by simp [coreOut, base]), get_n12]; try rfl
      have s15 : evalLpFunI (([n14, n13] ++ coreOut) ++ acc) (mk2 5 (base + 14) 0) = some n15 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [show base + 14 = acc.length + (n13 :: coreOut).length from by simp [base, coreOut],
            get_head_lp n14 (n13 :: coreOut) acc]; try rfl
      have s16 : evalLpFunI (([n15, n14, n13] ++ coreOut) ++ acc) (mk2 4 (base + 13) (base + 15)) = some n16 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [show base + 13 = acc.length + coreOut.length from by simp [base, coreOut],
            get_in_m_lp [n15, n14] coreOut acc n13,
            show base + 15 = acc.length + ([n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n15 ([n14, n13] ++ coreOut) acc]; try rfl
      have s17 : evalLpFunI (([n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 11 (base + 16) 0) = some n17 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [show base + 16 = acc.length + ([n15, n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n16 ([n15, n14, n13] ++ coreOut) acc]; try rfl
      have s18 : evalLpFunI (([n17, n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 2 18 (base + 17)) = some n18 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [get_old _ 18 (by omega), hinv.hPi4,
            show base + 17 = acc.length + ([n16, n15, n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n17 ([n16, n15, n14, n13] ++ coreOut) acc]; try rfl
      refine ⟨n18, [n17, n16, n15, n14, n13] ++ coreOut,
        fold_cons_eq s13 (fold_cons_eq s14 (fold_cons_eq s15 (fold_cons_eq s16 (fold_cons_eq s17 (fold_cons_eq s18 rfl))))),
        rfl, fun x hx => ?_⟩
      have hsh := hcond.shift_lo_ok x hx k hk; rw [hperm] at hsh; dsimp only at hsh
      simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6] at hsh
      have htlt : n12 x < 1 := by simp only [n12, n9, n11, n10, hn8_eq x, zero_sub, X1, X2, X3, X4, X5, X6]; exact hsh
      simp only [n18, n17, n16, n15, n14, n13]
      rw [arctan_shift_lo htlt]; exact hplain_eq x hx
    · simp only [ht1, Bool.false_eq_true, ↓reduceIte, fold_append, hcore, Option.bind_some]
      set n13 : (Fin 6 → ℝ) → ℝ := fun x => n12 x - 1
      set n14 : (Fin 6 → ℝ) → ℝ := fun x => n12 x + 1
      set n15 : (Fin 6 → ℝ) → ℝ := fun x => (n14 x)⁻¹
      set n16 : (Fin 6 → ℝ) → ℝ := fun x => n13 x * n15 x
      set n17 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (n16 x)
      set n18 : (Fin 6 → ℝ) → ℝ := fun _ => (Real.pi / 4) * 3
      set n19 : (Fin 6 → ℝ) → ℝ := fun x => n18 x + n17 x
      have s13 : evalLpFunI (coreOut ++ acc) (mk2 3 (base + 12) 13) = some n13 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_n12, get_old _ 13 (by omega), hinv.hc1]; try rfl
      have s14 : evalLpFunI ((n13 :: coreOut) ++ acc) (mk2 2 (base + 12) 13) = some n14 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [List.cons_append, idxGetG_cons_old _ _ _ (by simp [coreOut, base]), get_n12,
            ← List.cons_append, get_old _ 13 (by omega), hinv.hc1]; try rfl
      have s15 : evalLpFunI (([n14, n13] ++ coreOut) ++ acc) (mk2 5 (base + 14) 0) = some n15 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [show base + 14 = acc.length + (n13 :: coreOut).length from by simp [base, coreOut],
            get_head_lp n14 (n13 :: coreOut) acc]; try rfl
      have s16 : evalLpFunI (([n15, n14, n13] ++ coreOut) ++ acc) (mk2 4 (base + 13) (base + 15)) = some n16 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [show base + 13 = acc.length + coreOut.length from by simp [base, coreOut],
            get_in_m_lp [n15, n14] coreOut acc n13,
            show base + 15 = acc.length + ([n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n15 ([n14, n13] ++ coreOut) acc]; try rfl
      have s17 : evalLpFunI (([n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 11 (base + 16) 0) = some n17 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [show base + 16 = acc.length + ([n15, n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n16 ([n15, n14, n13] ++ coreOut) acc]; try rfl
      have s18 : evalLpFunI (([n17, n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 4 18 15) = some n18 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [get_old _ 18 (by omega), hinv.hPi4, get_old _ 15 (by omega), hinv.hc3]; try rfl
      have s19 : evalLpFunI (([n18, n17, n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 2 (base + 18) (base + 17)) = some n19 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [show base + 18 = acc.length + ([n17, n16, n15, n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n18 ([n17, n16, n15, n14, n13] ++ coreOut) acc,
            show base + 17 = acc.length + ([n16, n15, n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_in_m_lp [n18] ([n16, n15, n14, n13] ++ coreOut) acc n17]; try rfl
      refine ⟨n19, [n18, n17, n16, n15, n14, n13] ++ coreOut,
        fold_cons_eq s13 (fold_cons_eq s14 (fold_cons_eq s15 (fold_cons_eq s16 (fold_cons_eq s17 (fold_cons_eq s18 (fold_cons_eq s19 rfl)))))),
        rfl, fun x hx => ?_⟩
      have hsh := hcond.shift_hi_ok x hx k hk; rw [hperm] at hsh; dsimp only at hsh
      simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6] at hsh
      have htgt : -1 < n12 x := by simp only [n12, n9, n11, n10, hn8_eq x, zero_sub, X1, X2, X3, X4, X5, X6]; exact hsh
      simp only [n19, n18, n17, n16, n15, n14, n13]
      rw [arctan_shift_hi htgt]; exact hplain_eq x hx

/-- Helper: fold of `appendAffineTerms`. -/
theorem fold_appendAffineTerms (cy : Fin 6 → OxI.QR) :
    ∀ (k : Nat) (acc : List ((Fin 6 → ℝ) → ℝ)) (fAcc : (Fin 6 → ℝ) → ℝ),
      LpPreludeInv acc →
      idxGetG acc (acc.length - 1) = some fAcc →
      ∃ (fOut : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
        FoldI evalLpFunI (appendAffineTerms cy k (acc.length - 1) acc.length) acc = some (fOut :: more) ∧
        (fOut :: more).length = acc.length + (appendAffineTerms cy k (acc.length - 1) acc.length).length ∧
        (∀ x, fOut x = fAcc x + ∑ i : Fin 6, if k ≤ i.val then x i * (qrToQ (cy i) : ℝ) else 0) := by
  intro k
  have hrec : ∀ (m : Nat) (k : Nat), 6 - k = m →
      ∀ (acc : List ((Fin 6 → ℝ) → ℝ)) (fAcc : (Fin 6 → ℝ) → ℝ),
        LpPreludeInv acc →
        idxGetG acc (acc.length - 1) = some fAcc →
        ∃ (fOut : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
          FoldI evalLpFunI (appendAffineTerms cy k (acc.length - 1) acc.length) acc = some (fOut :: more) ∧
          (fOut :: more).length = acc.length + (appendAffineTerms cy k (acc.length - 1) acc.length).length ∧
          (∀ x, fOut x = fAcc x + ∑ i : Fin 6, if k ≤ i.val then x i * (qrToQ (cy i) : ℝ) else 0) := by
    intro m
    induction m with
    | zero =>
      intro k hk acc fAcc hinv htop
      have hk0 : 6 - k = 0 := hk
      unfold appendAffineTerms; rw [hk0]; dsimp only [appendAffineAux]
      cases acc with
      | nil => have := hinv.hlen; simp at this
      | cons hd tl =>
        have hhd : hd = fAcc := by
          have : idxGetG (hd :: tl) ((hd :: tl).length - 1) = some hd := by
            simp only [List.length_cons, Nat.add_sub_cancel]; exact idxGetG_cons_top hd tl
          rw [this] at htop; exact Option.some.inj htop
        subst hhd
        refine ⟨hd, tl, rfl, by simp, fun x => ?_⟩
        have hsum0 : (∑ i : Fin 6, if k ≤ i.val then x i * (qrToQ (cy i) : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [if_neg (by omega)]
        rw [hsum0, add_zero]
    | succ m ih =>
      intro k hk acc fAcc hinv htop
      have hlt : k < 6 := by omega
      have hhl : 24 ≤ acc.length := hinv.hlen
      have hk1 : 6 - (k + 1) = m := by omega
      have hdef : ∀ k' a' b', appendAffineAux cy (6 - k') k' a' b' = appendAffineTerms cy k' a' b' := fun _ _ _ => rfl
      unfold appendAffineTerms; rw [hk]; dsimp only [appendAffineAux]; rw [dif_pos hlt]
      simp only [← hk1, hdef]
      by_cases hcz : ((cy ⟨k, hlt⟩).n == 0) = true
      · rw [if_pos hcz]
        have hcq0 : (qrToQ (cy ⟨k, hlt⟩) : ℝ) = 0 := by
          have hn0 : (cy ⟨k, hlt⟩).n = 0 := beq_iff_eq.mp hcz
          simp [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ, tQR, hn0]
        obtain ⟨fOut, more, hfold, hlen, heq⟩ := ih (k + 1) (by omega) acc fAcc hinv htop
        refine ⟨fOut, more, hfold, hlen, fun x => ?_⟩
        rw [heq x]; congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hik : i.val = k
        · have hi_eq : i = ⟨k, hlt⟩ := Fin.ext hik
          subst hi_eq; simp [hcq0]
        · have hiff : (k + 1 ≤ i.val) ↔ (k ≤ i.val) := by omega
          simp [hiff]
      · rw [if_neg hcz]
        set c := cy ⟨k, hlt⟩
        set base := acc.length
        set n0 : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ c : ℝ)
        set n1 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨k, hlt⟩ * n0 x
        set n2 : (Fin 6 → ℝ) → ℝ := fun x => fAcc x + n1 x
        have s0 : evalLpFunI acc (mkc c) = some n0 := rfl
        have s1 : evalLpFunI (n0 :: acc) (mk2 4 k base) = some n1 := by
          simp only [evalLpFunI, evalLpFun, tNNode, mk2]
          rw [idxGetG_cons_old n0 acc k (by omega), hinv.hy ⟨k, hlt⟩, idxGetG_cons_top n0 acc]; try rfl
        have s2 : evalLpFunI (n1 :: n0 :: acc) (mk2 2 (base - 1) (base + 1)) = some n2 := by
          simp only [evalLpFunI, evalLpFun, tNNode, mk2]
          rw [show n1 :: n0 :: acc = [n1, n0] ++ acc from rfl,
              idxGetG_append [n1, n0] acc (base - 1) (by omega), htop,
              show base + 1 = acc.length + [n0].length from by simp [base], get_head_lp n1 [n0] acc]; try rfl
        have hblk : FoldI evalLpFunI [mkc c, mk2 4 k base, mk2 2 (base - 1) (base + 1)] acc =
            some (n2 :: n1 :: n0 :: acc) := fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 rfl))
        have hacc' : (n2 :: n1 :: n0 :: acc).length = base + 3 := by simp [base]
        have htop' : idxGetG (n2 :: n1 :: n0 :: acc) ((n2 :: n1 :: n0 :: acc).length - 1) = some n2 := by
          simp only [List.length_cons, Nat.add_sub_cancel]; exact idxGetG_cons_top n2 _
        have hinv' : LpPreludeInv (n2 :: n1 :: n0 :: acc) := hinv.append [n2, n1, n0]
        obtain ⟨fOut, more, hfold2, hlen2, heq2⟩ := ih (k + 1) (by omega) (n2 :: n1 :: n0 :: acc) n2 hinv' htop'
        rw [hacc', show base + 3 - 1 = base + 2 from by omega] at hfold2 hlen2
        refine ⟨fOut, more, fold_append_chain hblk hfold2, ?_, fun x => ?_⟩
        · rw [hlen2]; simp [base]; omega
        · rw [heq2 x]
          have hsum_split : (∑ i : Fin 6, if k ≤ i.val then x i * (qrToQ (cy i) : ℝ) else 0) =
              x ⟨k, hlt⟩ * (qrToQ c : ℝ) +
              (∑ i : Fin 6, if k + 1 ≤ i.val then x i * (qrToQ (cy i) : ℝ) else 0) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hlt⟩ : Fin 6))]
            simp only [le_refl, ↓reduceIte, c]
            congr 1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hlt⟩ : Fin 6))]
            simp only [show ¬ k + 1 ≤ k from by omega, ↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne : i.val ≠ k := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            have hiff : (k ≤ i.val) ↔ (k + 1 ≤ i.val) := by omega
            simp [hiff]
          rw [hsum_split]; simp only [n2, n1, n0]; ring
  exact fun acc fAcc hinv htop => hrec (6 - k) k rfl acc fAcc hinv htop

/-! ## 6. Vocab + Fold + End-to-End Tree Soundness for ALL 4 DAG Builders -/

theorem vocab_list {l1 l2 : List (OxI.NNode 6)}
    (h1 : ∀ nd ∈ l1, nd.op ≤ 7 ∨ nd.op = 11) (h2 : ∀ nd ∈ l2, nd.op ≤ 7 ∨ nd.op = 11) :
    ∀ nd ∈ l1 ++ l2, nd.op ≤ 7 ∨ nd.op = 11 := fun nd h => by
  rcases List.mem_append.mp h with h | h; exact h1 nd h; exact h2 nd h

theorem vocab_lpPrelude : ∀ nd ∈ lpPreludeNodes, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h; simp only [lpPreludeNodes, mk2, mkc, mk7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem vocab_lpDelta (s0 s1 s2 s3 : OxI.QR) (base : Nat) :
    ∀ nd ∈ lpDeltaBlock s0 s1 s2 s3 base, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h; simp only [lpDeltaBlock, mk2, mks, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem vocab_lpDih (k tag base : Nat) :
    ∀ nd ∈ lpDihBlock k tag base, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold lpDihBlock
  generalize cycPerm k = tup
  rcases tup with ⟨i1, i2, i3, i4, i5, i6⟩
  dsimp only
  intro nd h
  split at h
  · rcases List.mem_append.mp h with h | h
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp
  · split at h
    · rcases List.mem_append.mp h with h | h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · rcases List.mem_append.mp h with h | h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem vocab_xrr (a b c base : Nat) : ∀ nd ∈ xrrBlock a b c base, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h; simp only [xrrBlock, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem vocab_rho (yi base : Nat) : ∀ nd ∈ rhoBlock yi base, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h; simp only [rhoBlock, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp

theorem vocab_ups (a b c base : Nat) : ∀ nd ∈ upsBlock a b c base, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h; simp only [upsBlock, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem vocab_d4 (x1 x2 x3 x4 x5 x6 s base : Nat) :
    ∀ nd ∈ d4Block x1 x2 x3 x4 x5 x6 s base, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h; simp only [d4Block, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem vocab_appendAffine (cy : Fin 6 → OxI.QR) :
    ∀ (m k accIdx base : Nat), 6 - k = m →
      ∀ nd ∈ appendAffineTerms cy k accIdx base, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro m
  induction m with
  | zero => intro k accIdx base hk; unfold appendAffineTerms; rw [hk]; simp [appendAffineAux]
  | succ m ih =>
    intro k accIdx base hk
    have hk1 : 6 - (k + 1) = m := by omega
    have hdef : ∀ k' a' b', appendAffineAux cy (6 - k') k' a' b' = appendAffineTerms cy k' a' b' := fun _ _ _ => rfl
    unfold appendAffineTerms; rw [hk]; dsimp only [appendAffineAux]; rw [dif_pos (by omega)]
    simp only [← hk1, hdef]
    split
    · exact ih (k + 1) accIdx base (by omega)
    · apply vocab_list
      · intro nd h; simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> simp
      · exact ih (k + 1) (base + 2) (base + 3) (by omega)

/-! ### DAG 1: `mkCleanDerivNodes` (`num1` clean-slot derivative) -/

/-- Exact clean-slot `num1` target matching `mkCleanDerivNodes slot negate aDih`. -/
noncomputable def cleanDerivTarget (slot : Fin 3) (negate : Bool) (a : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  let raw := match slot.val with
    | 0 => num1 (rho (x 0) + a) (rho (x 1)) (rho (x 2)) (xrr (x 1) (x 2) (x 3)) (xrr (x 0) (x 2) (x 4)) (xrr (x 0) (x 1) (x 5))
    | 1 => num1 (rho (x 1)) (rho (x 2)) (rho (x 0) + a) (xrr (x 0) (x 2) (x 4)) (xrr (x 0) (x 1) (x 5)) (xrr (x 1) (x 2) (x 3))
    | _ => num1 (rho (x 2)) (rho (x 0) + a) (rho (x 1)) (xrr (x 0) (x 1) (x 5)) (xrr (x 1) (x 2) (x 3)) (xrr (x 0) (x 2) (x 4))
  if negate then -raw else raw

private theorem fold_xrrBlock (a b c : Fin 6) (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : LpPreludeInv acc) :
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI (xrrBlock a.val b.val c.val acc.length) acc =
        some ((fun x => (x c * x c - (x a - x b) * (x a - x b)) * 4 * (x a * x b)⁻¹) :: more ++ acc) ∧
      more.length = 6 := by
  set base := acc.length
  have hbase : 24 ≤ base := hinv.hlen
  have get_y : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Fin 6),
      idxGetG (m ++ acc) j.val = some (fun x => x j) := fun m j => by
    rw [idxGetG_append m acc j.val (by omega)]; exact hinv.hy j
  set n0 : (Fin 6 → ℝ) → ℝ := fun x => x a - x b
  set n1 : (Fin 6 → ℝ) → ℝ := fun x => n0 x * n0 x
  set n2 : (Fin 6 → ℝ) → ℝ := fun x => x c * x c - n1 x
  set n3 : (Fin 6 → ℝ) → ℝ := fun x => n2 x * 4
  set n4 : (Fin 6 → ℝ) → ℝ := fun x => x a * x b
  set n5 : (Fin 6 → ℝ) → ℝ := fun x => (n4 x)⁻¹
  set n6 : (Fin 6 → ℝ) → ℝ := fun x => n3 x * n5 x
  have s0 : evalLpFunI acc (mk2 3 a.val b.val) = some n0 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [hinv.hy a, hinv.hy b]; try rfl
  have s1 : evalLpFunI ([n0] ++ acc) (mk2 4 base base) = some n1 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show base = acc.length + [].length from by simp [base], get_head_lp n0 [] acc]; try rfl
  have s2 : evalLpFunI ([n1, n0] ++ acc) (mk2 3 (6 + c.val) (base + 1)) = some n2 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [idxGetG_append [n1, n0] acc (6 + c.val) (by omega), hinv.hx c,
        show base + 1 = acc.length + [n0].length from by simp [base], get_head_lp n1 _ acc]; try rfl
  have s3 : evalLpFunI ([n2, n1, n0] ++ acc) (mk2 4 (base + 2) 16) = some n3 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show base + 2 = acc.length + [n1, n0].length from by simp [base], get_head_lp n2 _ acc,
        idxGetG_append _ acc 16 (by omega), hinv.hc4]; try rfl
  have s4 : evalLpFunI ([n3, n2, n1, n0] ++ acc) (mk2 4 a.val b.val) = some n4 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_y _ a, get_y _ b]; try rfl
  have s5 : evalLpFunI ([n4, n3, n2, n1, n0] ++ acc) (mk2 5 (base + 4) 0) = some n5 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show base + 4 = acc.length + [n3, n2, n1, n0].length from by simp [base], get_head_lp n4 _ acc]; try rfl
  have s6 : evalLpFunI ([n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 (base + 3) (base + 5)) = some n6 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show base + 3 = acc.length + [n2, n1, n0].length from by simp [base], get_in_m_lp [n5, n4] _ acc n3,
        show base + 5 = acc.length + [n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n5 _ acc]; try rfl
  refine ⟨[n5, n4, n3, n2, n1, n0], ?_, rfl⟩
  unfold xrrBlock
  exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3
    (fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 rfl))))))

theorem fold_rhoBlock_pre (i : Fin 6) (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : LpPreludeInv acc) :
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI (rhoBlock i.val acc.length) acc = some ((fun x => rho (x i)) :: more ++ acc) ∧
      more.length = 2 := by
  set base := acc.length
  have hbase : 24 ≤ base := hinv.hlen
  set n0 : (Fin 6 → ℝ) → ℝ := fun x => x i - 2
  set n1 : (Fin 6 → ℝ) → ℝ := fun x => n0 x * ((25 / 13 : ℝ) * const1)
  set n2 : (Fin 6 → ℝ) → ℝ := fun x => 1 + n1 x
  have hn2 : n2 = (fun x => rho (x i)) := funext fun x => by dsimp only [n2, n1, n0]; rw [rho_eq]; ring
  have s0 : evalLpFunI acc (mk2 3 i.val 14) = some n0 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [hinv.hy i, hinv.hc2]; try rfl
  have s1 : evalLpFunI ([n0] ++ acc) (mk2 4 base 22) = some n1 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show base = acc.length + [].length from by simp [base], get_head_lp n0 [] acc,
        idxGetG_append [n0] acc 22 (by omega), hinv.hRhoSlope]; try rfl
  have s2 : evalLpFunI ([n1, n0] ++ acc) (mk2 2 13 (base + 1)) = some n2 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [idxGetG_append [n1, n0] acc 13 (by omega), hinv.hc1,
        show base + 1 = acc.length + [n0].length from by simp [base], get_head_lp n1 [n0] acc]; try rfl
  refine ⟨[n1, n0], ?_, rfl⟩
  rw [← hn2]; unfold rhoBlock; exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 rfl))

theorem fold_mkCleanDerivNodes (slot : Fin 3) (negate : Bool) (aDih : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkCleanDerivNodes slot negate aDih) [] = some (ff :: fs) ∧
      (∀ x, (∀ i : Fin 6, 0 < x i) → ff x = cleanDerivTarget slot negate (qrToQ aDih : ℝ) x) := by
  have hxrr_eq : ∀ a b c : ℝ, 0 < a → 0 < b →
      (c * c - (a - b) * (a - b)) * 4 * (a * b)⁻¹ = xrr a b c := by
    intro a b c ha hb; unfold xrr
    have hab : a * b ≠ 0 := mul_ne_zero (ne_of_gt ha) (ne_of_gt hb)
    have h2ab : 2 * a * b ≠ 0 := by positivity
    apply mul_right_cancel₀ h2ab
    have hL : (c * c - (a - b) * (a - b)) * 4 * (a * b)⁻¹ * (2 * a * b) =
        8 * (c * c - (a - b) * (a - b)) := by
      have h1 : (a * b)⁻¹ * (a * b) = 1 := inv_mul_cancel₀ hab
      linear_combination (8 * (c * c - (a - b) * (a - b))) * h1
    have hR : 8 * (1 - (a * a + b * b - c * c) / (2 * a * b)) * (2 * a * b) =
        8 * (2 * a * b - (a * a + b * b - c * c)) := by
      have hdiv : (a * a + b * b - c * c) / (2 * a * b) * (2 * a * b) = a * a + b * b - c * c :=
        div_mul_cancel₀ _ h2ab
      linear_combination (-8) * hdiv
    rw [hL, hR]; ring
  have hnum1_eq : ∀ e1 e2 e3 u v w : ℝ,
      (u * ((16 - u) * e1 - (8 - v) * e2 - (8 - w) * e3) - (v - w) * (e2 - e3) * 8) * 4 =
        num1 e1 e2 e3 u v w := by intros; unfold num1; ring
  have hstep : ∀ (i1 i2 i3 i4 i5 i6 : Fin 6)
      (hp0 : (i1.val == 0) = true ∨ (i2.val == 0) = true ∨ (i3.val == 0) = true),
      ∃ ff fs,
        FoldI evalLpFunI
          (lpPreludeNodes ++
           xrrBlock i2.val i3.val i4.val 24 ++
           xrrBlock i1.val i3.val i5.val 31 ++
           xrrBlock i1.val i2.val i6.val 38 ++
           rhoBlock i1.val 45 ++ rhoBlock i2.val 48 ++ rhoBlock i3.val 51 ++
           [mkc aDih, mk2 2 (if i1.val == 0 then 47 else if i2.val == 0 then 50 else 53) 54] ++
           (let e1 := if i1.val == 0 then 55 else 47
            let e2 := if i2.val == 0 then 55 else 50
            let e3 := if i3.val == 0 then 55 else 53
            [mkc ⟨8, 0⟩, mkc ⟨16, 0⟩, mk2 3 57 30, mk2 3 56 37, mk2 3 56 44,
             mk2 4 58 e1, mk2 4 59 e2, mk2 4 60 e3, mk2 3 61 62, mk2 3 64 63,
             mk2 4 30 65, mk2 3 37 44, mk2 3 e2 e3, mk2 4 67 68, mk2 4 69 56,
             mk2 3 66 70, mk2 4 71 16]) ++
           (if negate then [mk2 3 12 72] else [])) [] = some (ff :: fs) ∧
        (∀ x, (∀ i : Fin 6, 0 < x i) →
          let e1v := if i1.val == 0 then rho (x i1) + (qrToQ aDih : ℝ) else rho (x i1)
          let e2v := if i2.val == 0 then rho (x i2) + (qrToQ aDih : ℝ) else rho (x i2)
          let e3v := if i3.val == 0 then rho (x i3) + (qrToQ aDih : ℝ) else rho (x i3)
          let raw := num1 e1v e2v e3v (xrr (x i2) (x i3) (x i4)) (xrr (x i1) (x i3) (x i5)) (xrr (x i1) (x i2) (x i6))
          ff x = if negate then -raw else raw) := by
    intro i1 i2 i3 i4 i5 i6 hp0
    obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeNodes
    obtain ⟨mu, hfu, hlu⟩ := fold_xrrBlock i2 i3 i4 acc0 hinv0
    rw [hlen0] at hfu
    set fu : (Fin 6 → ℝ) → ℝ := fun x => (x i4 * x i4 - (x i2 - x i3) * (x i2 - x i3)) * 4 * (x i2 * x i3)⁻¹
    set acc1 := (fu :: mu) ++ acc0
    have hinv1 : LpPreludeInv acc1 := hinv0.append (fu :: mu)
    have hlen1 : acc1.length = 31 := by simp [acc1, hlu, hlen0]
    obtain ⟨mv, hfv, hlv⟩ := fold_xrrBlock i1 i3 i5 acc1 hinv1
    rw [hlen1] at hfv
    set fv : (Fin 6 → ℝ) → ℝ := fun x => (x i5 * x i5 - (x i1 - x i3) * (x i1 - x i3)) * 4 * (x i1 * x i3)⁻¹
    set acc2 := (fv :: mv) ++ acc1
    have hinv2 : LpPreludeInv acc2 := hinv1.append (fv :: mv)
    have hlen2 : acc2.length = 38 := by simp [acc2, hlv, hlen1]
    obtain ⟨mw, hfw, hlw⟩ := fold_xrrBlock i1 i2 i6 acc2 hinv2
    rw [hlen2] at hfw
    set fw : (Fin 6 → ℝ) → ℝ := fun x => (x i6 * x i6 - (x i1 - x i2) * (x i1 - x i2)) * 4 * (x i1 * x i2)⁻¹
    set acc3 := (fw :: mw) ++ acc2
    have hinv3 : LpPreludeInv acc3 := hinv2.append (fw :: mw)
    have hlen3 : acc3.length = 45 := by simp [acc3, hlw, hlen2]
    obtain ⟨mr1, hfr1, hlr1⟩ := fold_rhoBlock_pre i1 acc3 hinv3
    rw [hlen3] at hfr1
    set fr1 : (Fin 6 → ℝ) → ℝ := fun x => rho (x i1)
    set acc4 := (fr1 :: mr1) ++ acc3
    have hinv4 : LpPreludeInv acc4 := hinv3.append (fr1 :: mr1)
    have hlen4 : acc4.length = 48 := by simp [acc4, hlr1, hlen3]
    obtain ⟨mr2, hfr2, hlr2⟩ := fold_rhoBlock_pre i2 acc4 hinv4
    rw [hlen4] at hfr2
    set fr2 : (Fin 6 → ℝ) → ℝ := fun x => rho (x i2)
    set acc5 := (fr2 :: mr2) ++ acc4
    have hinv5 : LpPreludeInv acc5 := hinv4.append (fr2 :: mr2)
    have hlen5 : acc5.length = 51 := by simp [acc5, hlr2, hlen4]
    obtain ⟨mr3, hfr3, hlr3⟩ := fold_rhoBlock_pre i3 acc5 hinv5
    rw [hlen5] at hfr3
    set fr3 : (Fin 6 → ℝ) → ℝ := fun x => rho (x i3)
    set acc6 := (fr3 :: mr3) ++ acc5
    have hinv6 : LpPreludeInv acc6 := hinv5.append (fr3 :: mr3)
    have hlen6 : acc6.length = 54 := by simp [acc6, hlr3, hlen5]
    have hgu : idxGetG acc6 30 = some fu := by
      rw [show acc6 = ((fr3 :: mr3) ++ (fr2 :: mr2) ++ (fr1 :: mr1) ++ (fw :: mw) ++ (fv :: mv)) ++ (fu :: (mu ++ acc0)) by simp [acc6, acc5, acc4, acc3, acc2, acc1],
          idxGetG_append _ _ 30 (by simp [hlu, hlen0]), show 30 = (mu ++ acc0).length by simp [hlu, hlen0]]
      exact idxGetG_cons_top fu _
    have hgv : idxGetG acc6 37 = some fv := by
      rw [show acc6 = ((fr3 :: mr3) ++ (fr2 :: mr2) ++ (fr1 :: mr1) ++ (fw :: mw)) ++ (fv :: (mv ++ acc1)) by simp [acc6, acc5, acc4, acc3, acc2],
          idxGetG_append _ _ 37 (by simp [hlv, hlen1]), show 37 = (mv ++ acc1).length by simp [hlv, hlen1]]
      exact idxGetG_cons_top fv _
    have hgw : idxGetG acc6 44 = some fw := by
      rw [show acc6 = ((fr3 :: mr3) ++ (fr2 :: mr2) ++ (fr1 :: mr1)) ++ (fw :: (mw ++ acc2)) by simp [acc6, acc5, acc4, acc3],
          idxGetG_append _ _ 44 (by simp [hlw, hlen2]), show 44 = (mw ++ acc2).length by simp [hlw, hlen2]]
      exact idxGetG_cons_top fw _
    have hgr1 : idxGetG acc6 47 = some fr1 := by
      rw [show acc6 = ((fr3 :: mr3) ++ (fr2 :: mr2)) ++ (fr1 :: (mr1 ++ acc3)) by simp [acc6, acc5, acc4],
          idxGetG_append _ _ 47 (by simp [hlr1, hlen3]), show 47 = (mr1 ++ acc3).length by simp [hlr1, hlen3]]
      exact idxGetG_cons_top fr1 _
    have hgr2 : idxGetG acc6 50 = some fr2 := by
      rw [show acc6 = (fr3 :: mr3) ++ (fr2 :: (mr2 ++ acc4)) by simp [acc6, acc5],
          idxGetG_append _ _ 50 (by simp [hlr2, hlen4]), show 50 = (mr2 ++ acc4).length by simp [hlr2, hlen4]]
      exact idxGetG_cons_top fr2 _
    have hgr3 : idxGetG acc6 53 = some fr3 := by
      rw [show acc6 = fr3 :: (mr3 ++ acc5) by simp [acc6], show 53 = (mr3 ++ acc5).length by simp [hlr3, hlen5]]
      exact idxGetG_cons_top fr3 _
    set fa : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ aDih : ℝ)
    set fr0 : (Fin 6 → ℝ) → ℝ := if i1.val == 0 then fr1 else if i2.val == 0 then fr2 else fr3
    set fpa : (Fin 6 → ℝ) → ℝ := fun x => fr0 x + fa x
    have hba0 : evalLpFunI acc6 (mkc aDih) = some fa := rfl
    have hba1 : evalLpFunI ([fa] ++ acc6) (mk2 2 (if i1.val == 0 then 47 else if i2.val == 0 then 50 else 53) 54) = some fpa := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      have hlookup : idxGetG ([fa] ++ acc6) (if i1.val == 0 then 47 else if i2.val == 0 then 50 else 53) = some fr0 := by
        by_cases c1 : (i1.val == 0) = true
        · simp only [c1, ↓reduceIte, fr0]; rw [idxGetG_append [fa] acc6 47 (by omega), hgr1]
        · by_cases c2 : (i2.val == 0) = true
          · simp only [c1, c2, Bool.false_eq_true, ↓reduceIte, fr0]; rw [idxGetG_append [fa] acc6 50 (by omega), hgr2]
          · simp only [c1, c2, Bool.false_eq_true, ↓reduceIte, fr0]; rw [idxGetG_append [fa] acc6 53 (by omega), hgr3]
      rw [hlookup, show 54 = acc6.length + [].length from by simp [hlen6], get_head_lp fa [] acc6]; try rfl
    set acc7 := [fpa, fa] ++ acc6
    have hfoldBa : FoldI evalLpFunI
        [mkc aDih, mk2 2 (if i1.val == 0 then 47 else if i2.val == 0 then 50 else 53) 54] acc6 = some acc7 :=
      fold_cons_eq hba0 (fold_cons_eq hba1 rfl)
    have hinv7 : LpPreludeInv acc7 := hinv6.append [fpa, fa]
    have hlen7 : acc7.length = 56 := by simp [acc7, hlen6]
    have hgu7 : idxGetG acc7 30 = some fu := by rw [idxGetG_append [fpa, fa] acc6 30 (by omega), hgu]
    have hgv7 : idxGetG acc7 37 = some fv := by rw [idxGetG_append [fpa, fa] acc6 37 (by omega), hgv]
    have hgw7 : idxGetG acc7 44 = some fw := by rw [idxGetG_append [fpa, fa] acc6 44 (by omega), hgw]
    have hgpa7 : idxGetG acc7 55 = some fpa := by
      rw [show 55 = acc6.length + [fa].length from by simp [hlen6]]; exact get_head_lp fpa [fa] acc6
    set fe1 : (Fin 6 → ℝ) → ℝ := if i1.val == 0 then fpa else fr1
    set fe2 : (Fin 6 → ℝ) → ℝ := if i2.val == 0 then fpa else fr2
    set fe3 : (Fin 6 → ℝ) → ℝ := if i3.val == 0 then fpa else fr3
    have hge1 : idxGetG acc7 (if i1.val == 0 then 55 else 47) = some fe1 := by
      by_cases c1 : (i1.val == 0) = true
      · simp only [c1, ↓reduceIte, fe1]; exact hgpa7
      · simp only [c1, Bool.false_eq_true, ↓reduceIte, fe1]; rw [idxGetG_append [fpa, fa] acc6 47 (by omega), hgr1]
    have hge2 : idxGetG acc7 (if i2.val == 0 then 55 else 50) = some fe2 := by
      by_cases c2 : (i2.val == 0) = true
      · simp only [c2, ↓reduceIte, fe2]; exact hgpa7
      · simp only [c2, Bool.false_eq_true, ↓reduceIte, fe2]; rw [idxGetG_append [fpa, fa] acc6 50 (by omega), hgr2]
    have hge3 : idxGetG acc7 (if i3.val == 0 then 55 else 53) = some fe3 := by
      by_cases c3 : (i3.val == 0) = true
      · simp only [c3, ↓reduceIte, fe3]; exact hgpa7
      · simp only [c3, Bool.false_eq_true, ↓reduceIte, fe3]; rw [idxGetG_append [fpa, fa] acc6 53 (by omega), hgr3]
    have hq8 : ((⟨8, 0⟩ : Kepler.Text.TaylorSecond.Wt0Jet.QR).toQ : ℝ) = 8 := by norm_num [Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    have hq16 : ((⟨16, 0⟩ : Kepler.Text.TaylorSecond.Wt0Jet.QR).toQ : ℝ) = 16 := by norm_num [Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    obtain ⟨k0, h_k0⟩ := opaque_fn (fun _ => 8)
    obtain ⟨k1, h_k1⟩ := opaque_fn (fun _ => 16)
    obtain ⟨k2, h_k2⟩ := opaque_fn (fun x => 16 - fu x)
    obtain ⟨k3, h_k3⟩ := opaque_fn (fun x => 8 - fv x)
    obtain ⟨k4, h_k4⟩ := opaque_fn (fun x => 8 - fw x)
    obtain ⟨k5, h_k5⟩ := opaque_fn (fun x => k2 x * fe1 x)
    obtain ⟨k6, h_k6⟩ := opaque_fn (fun x => k3 x * fe2 x)
    obtain ⟨k7, h_k7⟩ := opaque_fn (fun x => k4 x * fe3 x)
    obtain ⟨k8, h_k8⟩ := opaque_fn (fun x => k5 x - k6 x)
    obtain ⟨k9, h_k9⟩ := opaque_fn (fun x => k8 x - k7 x)
    obtain ⟨k10, h_k10⟩ := opaque_fn (fun x => fu x * k9 x)
    obtain ⟨k11, h_k11⟩ := opaque_fn (fun x => fv x - fw x)
    obtain ⟨k12, h_k12⟩ := opaque_fn (fun x => fe2 x - fe3 x)
    obtain ⟨k13, h_k13⟩ := opaque_fn (fun x => k11 x * k12 x)
    obtain ⟨k14, h_k14⟩ := opaque_fn (fun x => k13 x * 8)
    obtain ⟨k15, h_k15⟩ := opaque_fn (fun x => k10 x - k14 x)
    obtain ⟨k16, h_k16⟩ := opaque_fn (fun x => k15 x * 4)
    have b0 : evalLpFunI acc7 (mkc ⟨8, 0⟩) = some k0 := by
      simp only [evalLpFunI, evalLpFun, tNNode, tQR, mkc]; rw [h_k0]; exact some_eq_some_of_fun_lp fun _ => hq8
    have b1 : evalLpFunI ([k0] ++ acc7) (mkc ⟨16, 0⟩) = some k1 := by
      simp only [evalLpFunI, evalLpFun, tNNode, tQR, mkc]; rw [h_k1]; exact some_eq_some_of_fun_lp fun _ => hq16
    have b2 : evalLpFunI ([k1, k0] ++ acc7) (mk2 3 57 30) = some k2 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [show 57 = acc7.length + [k0].length from by simp [hlen7], get_head_lp k1 _ acc7,
          idxGetG_append _ acc7 30 (by omega), hgu7, h_k2, h_k1]
    have b3 : evalLpFunI ([k2, k1, k0] ++ acc7) (mk2 3 56 37) = some k3 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [show 56 = acc7.length + [].length from by simp [hlen7], get_in_m_lp [k2, k1] _ acc7 k0,
          idxGetG_append _ acc7 37 (by omega), hgv7, h_k3, h_k0]
    have b4 : evalLpFunI ([k3, k2, k1, k0] ++ acc7) (mk2 3 56 44) = some k4 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [show 56 = acc7.length + [].length from by simp [hlen7], get_in_m_lp [k3, k2, k1] _ acc7 k0,
          idxGetG_append _ acc7 44 (by omega), hgw7, h_k4, h_k0]
    have b5 : evalLpFunI ([k4, k3, k2, k1, k0] ++ acc7) (mk2 4 58 (if i1.val == 0 then 55 else 47)) = some k5 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [show 58 = acc7.length + [k1, k0].length from by simp [hlen7], get_in_m_lp [k4, k3] _ acc7 k2,
          idxGetG_append _ acc7 _ (by split_ifs <;> omega), hge1]; rw [h_k5]
    have b6 : evalLpFunI ([k5, k4, k3, k2, k1, k0] ++ acc7) (mk2 4 59 (if i2.val == 0 then 55 else 50)) = some k6 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [show 59 = acc7.length + [k2, k1, k0].length from by simp [hlen7], get_in_m_lp [k5, k4] _ acc7 k3,
          idxGetG_append _ acc7 _ (by split_ifs <;> omega), hge2]; rw [h_k6]
    have b7 : evalLpFunI ([k6, k5, k4, k3, k2, k1, k0] ++ acc7) (mk2 4 60 (if i3.val == 0 then 55 else 53)) = some k7 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [show 60 = acc7.length + [k3, k2, k1, k0].length from by simp [hlen7], get_in_m_lp [k6, k5] _ acc7 k4,
          idxGetG_append _ acc7 _ (by split_ifs <;> omega), hge3]; rw [h_k7]
    have b8 : evalLpFunI ([k7, k6, k5, k4, k3, k2, k1, k0] ++ acc7) (mk2 3 61 62) = some k8 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [show 61 = acc7.length + [k4, k3, k2, k1, k0].length from by simp [hlen7], get_in_m_lp [k7, k6] _ acc7 k5,
          show 62 = acc7.length + [k5, k4, k3, k2, k1, k0].length from by simp [hlen7], get_in_m_lp [k7] _ acc7 k6]; rw [h_k8]
    have b9 : evalLpFunI ([k8, k7, k6, k5, k4, k3, k2, k1, k0] ++ acc7) (mk2 3 64 63) = some k9 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [show 64 = acc7.length + [k7, k6, k5, k4, k3, k2, k1, k0].length from by simp [hlen7], get_head_lp k8 _ acc7,
          show 63 = acc7.length + [k6, k5, k4, k3, k2, k1, k0].length from by simp [hlen7], get_in_m_lp [k8] _ acc7 k7]; rw [h_k9]
    have b10 : evalLpFunI ([k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] ++ acc7) (mk2 4 30 65) = some k10 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [idxGetG_append _ acc7 30 (by omega), hgu7,
          show 65 = acc7.length + [k8, k7, k6, k5, k4, k3, k2, k1, k0].length from by simp [hlen7], get_head_lp k9 _ acc7]; rw [h_k10]
    have b11 : evalLpFunI ([k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] ++ acc7) (mk2 3 37 44) = some k11 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [idxGetG_append _ acc7 37 (by omega), hgv7, idxGetG_append _ acc7 44 (by omega), hgw7]; rw [h_k11]
    have b12 : evalLpFunI ([k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] ++ acc7)
        (mk2 3 (if i2.val == 0 then 55 else 50) (if i3.val == 0 then 55 else 53)) = some k12 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [idxGetG_append _ acc7 _ (by split_ifs <;> omega), hge2,
          idxGetG_append _ acc7 _ (by split_ifs <;> omega), hge3, h_k12]
    have b13 : evalLpFunI ([k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] ++ acc7) (mk2 4 67 68) = some k13 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [show 67 = acc7.length + [k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0].length from by simp [hlen7], get_in_m_lp [k12] _ acc7 k11,
          show 68 = acc7.length + [k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0].length from by simp [hlen7], get_head_lp k12 _ acc7]; rw [h_k13]
    have b14 : evalLpFunI ([k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] ++ acc7) (mk2 4 69 56) = some k14 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [show 69 = acc7.length + [k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0].length from by simp [hlen7], get_head_lp k13 _ acc7,
          show 56 = acc7.length + [].length from by simp [hlen7], get_in_m_lp [k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1] _ acc7 k0, h_k14, h_k0]
    have b15 : evalLpFunI ([k14, k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] ++ acc7) (mk2 3 66 70) = some k15 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [show 66 = acc7.length + [k9, k8, k7, k6, k5, k4, k3, k2, k1, k0].length from by simp [hlen7], get_in_m_lp [k14, k13, k12, k11] _ acc7 k10,
          show 70 = acc7.length + [k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0].length from by simp [hlen7], get_head_lp k14 _ acc7]; rw [h_k15]
    have b16 : evalLpFunI ([k15, k14, k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] ++ acc7) (mk2 4 71 16) = some k16 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [show 71 = acc7.length + [k14, k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0].length from by simp [hlen7], get_head_lp k15 _ acc7,
          idxGetG_append _ acc7 16 (by omega), hinv7.hc4]; rw [h_k16]
    set mBody : List ((Fin 6 → ℝ) → ℝ) := [k16, k15, k14, k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0]
    have hfoldBody : FoldI evalLpFunI
        (let e1 := if i1.val == 0 then 55 else 47
         let e2 := if i2.val == 0 then 55 else 50
         let e3 := if i3.val == 0 then 55 else 53
         [mkc ⟨8, 0⟩, mkc ⟨16, 0⟩, mk2 3 57 30, mk2 3 56 37, mk2 3 56 44,
          mk2 4 58 e1, mk2 4 59 e2, mk2 4 60 e3, mk2 3 61 62, mk2 3 64 63,
          mk2 4 30 65, mk2 3 37 44, mk2 3 e2 e3, mk2 4 67 68, mk2 4 69 56,
          mk2 3 66 70, mk2 4 71 16]) acc7 = some (mBody ++ acc7) :=
      fold_cons_eq b0 (fold_cons_eq b1 (fold_cons_eq b2 (fold_cons_eq b3
        (fold_cons_eq b4 (fold_cons_eq b5 (fold_cons_eq b6 (fold_cons_eq b7
        (fold_cons_eq b8 (fold_cons_eq b9 (fold_cons_eq b10 (fold_cons_eq b11
        (fold_cons_eq b12 (fold_cons_eq b13 (fold_cons_eq b14 (fold_cons_eq b15
        (fold_cons_eq b16 rfl))))))))))))))))
    have htot := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
        hfold0 hfu) hfv) hfw) hfr1) hfr2) hfr3) hfoldBa) hfoldBody
    have hk16_eq : ∀ x, (∀ i : Fin 6, 0 < x i) →
        k16 x = num1 (if i1.val == 0 then rho (x i1) + (qrToQ aDih : ℝ) else rho (x i1))
          (if i2.val == 0 then rho (x i2) + (qrToQ aDih : ℝ) else rho (x i2))
          (if i3.val == 0 then rho (x i3) + (qrToQ aDih : ℝ) else rho (x i3))
          (xrr (x i2) (x i3) (x i4)) (xrr (x i1) (x i3) (x i5)) (xrr (x i1) (x i2) (x i6)) := by
      intro x hpos
      have he1v : fe1 x = if i1.val == 0 then rho (x i1) + (qrToQ aDih : ℝ) else rho (x i1) := by
        dsimp only [fe1, fpa, fr0, fr1, fa]; by_cases c1 : (i1.val == 0) = true <;> simp [c1]
      have he2v : fe2 x = if i2.val == 0 then rho (x i2) + (qrToQ aDih : ℝ) else rho (x i2) := by
        dsimp only [fe2, fpa, fr0, fr2, fa]
        by_cases c2 : (i2.val == 0) = true
        · rcases hp0 with h1 | h2 | h3
          · have : i1 = i2 := Fin.ext (by simp_all); subst this; simp [c2, fr1]
          · by_cases c1 : (i1.val == 0) = true
            · have : i1 = i2 := Fin.ext (by simp_all); subst this; simp [c2, fr1]
            · simp [c1, c2]
          · by_cases c1 : (i1.val == 0) = true
            · have : i1 = i2 := Fin.ext (by simp_all); subst this; simp [c2, fr1]
            · simp [c1, c2]
        · simp [c2]
      have he3v : fe3 x = if i3.val == 0 then rho (x i3) + (qrToQ aDih : ℝ) else rho (x i3) := by
        dsimp only [fe3, fpa, fr0, fr3, fa]
        by_cases c3 : (i3.val == 0) = true
        · by_cases c1 : (i1.val == 0) = true
          · have : i1 = i3 := Fin.ext (by simp_all); subst this; simp [c3, fr1, fr3]
          · by_cases c2 : (i2.val == 0) = true
            · have : i2 = i3 := Fin.ext (by simp_all); subst this; simp [c1, c3, fr2, fr3]
            · simp [c1, c2, c3]
        · simp [c3]
      have hu : fu x = xrr (x i2) (x i3) (x i4) := hxrr_eq _ _ _ (hpos i2) (hpos i3)
      have hv : fv x = xrr (x i1) (x i3) (x i5) := hxrr_eq _ _ _ (hpos i1) (hpos i3)
      have hw : fw x = xrr (x i1) (x i2) (x i6) := hxrr_eq _ _ _ (hpos i1) (hpos i2)
      simp only [h_k16, h_k15, h_k14, h_k13, h_k12, h_k11, h_k10, h_k9, h_k8, h_k7, h_k6, h_k5, h_k4, h_k3, h_k2]
      rw [he1v, he2v, he3v, hu, hv, hw, hnum1_eq]
    cases negate with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact ⟨k16, _, htot, fun x hpos => hk16_eq x hpos⟩
    | true =>
      simp only [↓reduceIte]
      have sneg : evalLpFunI (mBody ++ acc7) (mk2 3 12 72) = some (fun x => 0 - k16 x) := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [idxGetG_append mBody acc7 12 (by omega), hinv7.hc0,
            show 72 = acc7.length + [k15, k14, k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0].length from by simp [hlen7],
            get_head_lp k16 _ acc7]; try rfl
      refine ⟨fun x => 0 - k16 x, _, fold_append_chain htot (fold_cons_eq sneg rfl), fun x hpos => by
        dsimp only; rw [hk16_eq x hpos]; ring⟩
  fin_cases slot
  · obtain ⟨ff, fs, hf, hfeq⟩ := hstep 0 1 2 3 4 5 (Or.inl rfl)
    refine ⟨ff, fs, ?_, fun x hpos => ?_⟩
    · unfold mkCleanDerivNodes cycPerm; simp only [List.append_assoc] at hf ⊢; exact hf
    · rw [hfeq x hpos]; simp [cleanDerivTarget]
  · obtain ⟨ff, fs, hf, hfeq⟩ := hstep 1 2 0 4 5 3 (Or.inr (Or.inr rfl))
    refine ⟨ff, fs, ?_, fun x hpos => ?_⟩
    · unfold mkCleanDerivNodes cycPerm; simp only [List.append_assoc] at hf ⊢; exact hf
    · rw [hfeq x hpos]; simp only [cleanDerivTarget]
      rw [xrr_sym_p22 (x 2) (x 0) (x 4), xrr_sym_p22 (x 1) (x 0) (x 5), xrr_sym_p22 (x 1) (x 2) (x 3)]; simp
  · obtain ⟨ff, fs, hf, hfeq⟩ := hstep 2 0 1 5 3 4 (Or.inr (Or.inl rfl))
    refine ⟨ff, fs, ?_, fun x hpos => ?_⟩
    · unfold mkCleanDerivNodes cycPerm; simp only [List.append_assoc] at hf ⊢; exact hf
    · rw [hfeq x hpos]; simp only [cleanDerivTarget]
      rw [xrr_sym_p22 (x 2) (x 1) (x 3), xrr_sym_p22 (x 2) (x 0) (x 4)]; simp
theorem cleanDeriv_pos_of_tree (slot : Fin 3) (negate : Bool) (aDih : OxI.QR)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTree)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hchk : checkLpTree (mkCleanDerivAdapter slot negate aDih) symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < cleanDerivTarget slot negate (qrToQ aDih : ℝ) x := by
  have hvoc : ∀ tags sqrts nd, nd ∈ mkCleanDerivAdapter slot negate aDih tags sqrts → nd.op ≤ 7 ∨ nd.op = 11 := by
    intro _ _ nd h
    unfold mkCleanDerivAdapter mkCleanDerivNodes at h
    repeat' (first | rcases List.mem_append.mp h with h | h)
    · exact vocab_lpPrelude nd h
    · exact vocab_xrr _ _ _ _ nd h
    · exact vocab_xrr _ _ _ _ nd h
    · exact vocab_xrr _ _ _ _ nd h
    · exact vocab_rho _ _ nd h
    · exact vocab_rho _ _ nd h
    · exact vocab_rho _ _ nd h
    · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> simp
    · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · cases negate with
      | false => simp at h
      | true => simp only [↓reduceIte, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
  have hev : ∀ tags sqrts, mkCleanDerivAdapter slot negate aDih tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkCleanDerivAdapter slot negate aDih tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = cleanDerivTarget slot negate (qrToQ aDih : ℝ) x) := by
    intro _ _ _
    obtain ⟨ff, fs, hfold, hff⟩ := fold_mkCleanDerivNodes slot negate aDih
    exact ⟨ff, fs, hfold, fun x hx => hff x (hpos x hx)⟩
  exact checkLpTree_sound (mkCleanDerivAdapter slot negate aDih)
    (cleanDerivTarget slot negate (qrToQ aDih : ℝ)) root hvoc hev tree symPairs root (fun _ h => h) hchk


/-- Compositional fold of `upsBlock`. -/
theorem fold_upsBlock (a b c : Fin 6) (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : LpPreludeInv acc) :
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI (upsBlock (6 + a.val) (6 + b.val) (6 + c.val) acc.length) acc =
        some ((fun x => upsX (x a * x a) (x b * x b) (x c * x c)) :: more ++ acc) ∧
      more.length = 5 := by
  set base := acc.length
  have hbase : 24 ≤ base := hinv.hlen
  set Xa : (Fin 6 → ℝ) → ℝ := fun x => x a * x a
  set Xb : (Fin 6 → ℝ) → ℝ := fun x => x b * x b
  set Xc : (Fin 6 → ℝ) → ℝ := fun x => x c * x c
  set n0 : (Fin 6 → ℝ) → ℝ := fun x => Xa x + Xb x
  set n1 : (Fin 6 → ℝ) → ℝ := fun x => n0 x - Xc x
  set n2 : (Fin 6 → ℝ) → ℝ := fun x => n1 x * n1 x
  set n3 : (Fin 6 → ℝ) → ℝ := fun x => Xa x * Xb x
  set n4 : (Fin 6 → ℝ) → ℝ := fun x => n3 x * 4
  set n5 : (Fin 6 → ℝ) → ℝ := fun x => n4 x - n2 x
  have hn5 : n5 = fun x => upsX (x a * x a) (x b * x b) (x c * x c) := by
    funext x; unfold upsX; simp only [n5, n4, n3, n2, n1, n0, Xa, Xb, Xc]; ring
  have s0 : evalLpFunI acc (mk2 2 (6 + a.val) (6 + b.val)) = some n0 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [hinv.hx a, hinv.hx b]; try rfl
  have s1 : evalLpFunI ([n0] ++ acc) (mk2 3 base (6 + c.val)) = some n1 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show base = acc.length + [].length from by simp [base], get_head_lp n0 [] acc,
        idxGetG_append [n0] acc (6 + c.val) (by omega), hinv.hx c]; try rfl
  have s2 : evalLpFunI ([n1, n0] ++ acc) (mk2 4 (base + 1) (base + 1)) = some n2 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show base + 1 = acc.length + [n0].length from by simp [base], get_head_lp n1 [n0] acc]; try rfl
  have s3 : evalLpFunI ([n2, n1, n0] ++ acc) (mk2 4 (6 + a.val) (6 + b.val)) = some n3 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [idxGetG_append [n2, n1, n0] acc (6 + a.val) (by omega), hinv.hx a,
        idxGetG_append [n2, n1, n0] acc (6 + b.val) (by omega), hinv.hx b]; try rfl
  have s4 : evalLpFunI ([n3, n2, n1, n0] ++ acc) (mk2 4 (base + 3) 16) = some n4 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show base + 3 = acc.length + [n2, n1, n0].length from by simp [base], get_head_lp n3 _ acc,
        idxGetG_append [n3, n2, n1, n0] acc 16 (by omega), hinv.hc4]; try rfl
  have s5 : evalLpFunI ([n4, n3, n2, n1, n0] ++ acc) (mk2 3 (base + 4) (base + 2)) = some n5 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show base + 4 = acc.length + [n3, n2, n1, n0].length from by simp [base], get_head_lp n4 _ acc,
        show base + 2 = acc.length + [n1, n0].length from by simp [base], get_in_m_lp [n4, n3] [n1, n0] acc n2]; try rfl
  refine ⟨[n4, n3, n2, n1, n0], ?_, rfl⟩
  rw [← hn5]
  exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4 (fold_cons_eq s5 rfl)))))

/-- Compositional fold of `d4Block` when `idxS` holds `sumX`. -/
theorem fold_d4Block (i1 i2 i3 i4 i5 i6 : Fin 6) (idxS : Nat)
    (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : LpPreludeInv acc)
    (hS : idxGetG acc idxS = some sumX) (hSlt : idxS < acc.length)
    (hpermSum : ∀ x : Fin 6 → ℝ, x i1 * x i1 + x i2 * x i2 + x i3 * x i3 + x i4 * x i4 + x i5 * x i5 + x i6 * x i6 = sumX x) :
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI (d4Block (6 + i1.val) (6 + i2.val) (6 + i3.val) (6 + i4.val) (6 + i5.val) (6 + i6.val) idxS acc.length) acc =
        some ((fun x => deltaX4 (x i1 * x i1) (x i2 * x i2) (x i3 * x i3) (x i4 * x i4) (x i5 * x i5) (x i6 * x i6)) :: more ++ acc) ∧
      more.length = 8 := by
  set base := acc.length
  have hbase : 24 ≤ base := hinv.hlen
  set X1 : (Fin 6 → ℝ) → ℝ := fun x => x i1 * x i1
  set X2 : (Fin 6 → ℝ) → ℝ := fun x => x i2 * x i2
  set X3 : (Fin 6 → ℝ) → ℝ := fun x => x i3 * x i3
  set X4 : (Fin 6 → ℝ) → ℝ := fun x => x i4 * x i4
  set X5 : (Fin 6 → ℝ) → ℝ := fun x => x i5 * x i5
  set X6 : (Fin 6 → ℝ) → ℝ := fun x => x i6 * x i6
  set n0 : (Fin 6 → ℝ) → ℝ := fun x => X5 x - X3 x
  set n1 : (Fin 6 → ℝ) → ℝ := fun x => X2 x - X6 x
  set n2 : (Fin 6 → ℝ) → ℝ := fun x => n0 x * n1 x
  set n3 : (Fin 6 → ℝ) → ℝ := fun x => X4 x * 3
  set n4 : (Fin 6 → ℝ) → ℝ := fun x => X1 x * 2
  set n5 : (Fin 6 → ℝ) → ℝ := fun x => sumX x - n4 x
  set n6 : (Fin 6 → ℝ) → ℝ := fun x => n5 x - n3 x
  set n7 : (Fin 6 → ℝ) → ℝ := fun x => X1 x * n6 x
  set n8 : (Fin 6 → ℝ) → ℝ := fun x => n2 x + n7 x
  have hn8 : n8 = fun x => deltaX4 (x i1 * x i1) (x i2 * x i2) (x i3 * x i3) (x i4 * x i4) (x i5 * x i5) (x i6 * x i6) := by
    funext x; simp only [n8, n2, n0, n1, n7, n6, n5, n4, n3]; rw [← hpermSum x]; exact dX4_S_eq _ _ _ _ _ _
  have s0 : evalLpFunI acc (mk2 3 (6 + i5.val) (6 + i3.val)) = some n0 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [hinv.hx i5, hinv.hx i3]; try rfl
  have s1 : evalLpFunI ([n0] ++ acc) (mk2 3 (6 + i2.val) (6 + i6.val)) = some n1 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [idxGetG_append [n0] acc (6 + i2.val) (by omega), hinv.hx i2,
        idxGetG_append [n0] acc (6 + i6.val) (by omega), hinv.hx i6]; try rfl
  have s2 : evalLpFunI ([n1, n0] ++ acc) (mk2 4 base (base + 1)) = some n2 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show base + 1 = acc.length + [n0].length from by simp [base], get_head_lp n1 [n0] acc,
        show base = acc.length + [].length from by simp [base], get_in_m_lp [n1] [] acc n0]; try rfl
  have s3 : evalLpFunI ([n2, n1, n0] ++ acc) (mk2 4 (6 + i4.val) 15) = some n3 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [idxGetG_append [n2, n1, n0] acc (6 + i4.val) (by omega), hinv.hx i4,
        idxGetG_append [n2, n1, n0] acc 15 (by omega), hinv.hc3]; try rfl
  have s4 : evalLpFunI ([n3, n2, n1, n0] ++ acc) (mk2 4 (6 + i1.val) 14) = some n4 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [idxGetG_append [n3, n2, n1, n0] acc (6 + i1.val) (by omega), hinv.hx i1,
        idxGetG_append [n3, n2, n1, n0] acc 14 (by omega), hinv.hc2]; try rfl
  have s5 : evalLpFunI ([n4, n3, n2, n1, n0] ++ acc) (mk2 3 idxS (base + 4)) = some n5 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [idxGetG_append [n4, n3, n2, n1, n0] acc idxS hSlt, hS,
        show base + 4 = acc.length + [n3, n2, n1, n0].length from by simp [base], get_head_lp n4 _ acc]; try rfl
  have s6 : evalLpFunI ([n5, n4, n3, n2, n1, n0] ++ acc) (mk2 3 (base + 5) (base + 3)) = some n6 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show base + 5 = acc.length + [n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n5 _ acc,
        show base + 3 = acc.length + [n2, n1, n0].length from by simp [base], get_in_m_lp [n5, n4] [n2, n1, n0] acc n3]; try rfl
  have s7 : evalLpFunI ([n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 (6 + i1.val) (base + 6)) = some n7 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [idxGetG_append [n6, n5, n4, n3, n2, n1, n0] acc (6 + i1.val) (by omega), hinv.hx i1,
        show base + 6 = acc.length + [n5, n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n6 _ acc]; try rfl
  have s8 : evalLpFunI ([n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 2 (base + 2) (base + 7)) = some n8 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show base + 2 = acc.length + [n1, n0].length from by simp [base], get_in_m_lp [n7, n6, n5, n4, n3] [n1, n0] acc n2,
        show base + 7 = acc.length + [n6, n5, n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n7 _ acc]; try rfl
  refine ⟨[n7, n6, n5, n4, n3, n2, n1, n0], ?_, rfl⟩
  rw [← hn8]
  exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3
    (fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 rfl))))))))

/-- Compositional fold of `rhoBlock`. -/
theorem fold_rhoBlock (i : Fin 6) (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : LpPreludeInv acc) :
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI (rhoBlock i.val acc.length) acc =
        some ((fun x => rho (x i)) :: more ++ acc) ∧
      more.length = 2 := by
  set base := acc.length
  have hbase : 24 ≤ base := hinv.hlen
  set n0 : (Fin 6 → ℝ) → ℝ := fun x => x i - 2
  set n1 : (Fin 6 → ℝ) → ℝ := fun x => n0 x * ((25 / 13 : ℝ) * const1)
  set n2 : (Fin 6 → ℝ) → ℝ := fun x => 1 + n1 x
  have hn2 : n2 = fun x => rho (x i) := by funext x; rw [rho_eq]; simp only [n2, n1, n0]; ring
  have s0 : evalLpFunI acc (mk2 3 i.val 14) = some n0 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [hinv.hy i, hinv.hc2]; try rfl
  have s1 : evalLpFunI ([n0] ++ acc) (mk2 4 base 22) = some n1 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show base = acc.length + [].length from by simp [base], get_head_lp n0 [] acc,
        idxGetG_append [n0] acc 22 (by omega), hinv.hRhoSlope]; try rfl
  have s2 : evalLpFunI ([n1, n0] ++ acc) (mk2 2 13 (base + 1)) = some n2 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [idxGetG_append [n1, n0] acc 13 (by omega), hinv.hc1,
        show base + 1 = acc.length + [n0].length from by simp [base], get_head_lp n1 [n0] acc]; try rfl
  refine ⟨[n1, n0], ?_, rfl⟩
  rw [← hn2]; exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 rfl))

end Kepler.Nli.Engines.LpCompact
