/-
Kepler.Nli.OxCompact.WaveB.DerivExt — Soundness, `HasDerivAt`, V4 Invariance, B-Monotonicity,
and MVT Pinning Bridge for Linear-Region `d4Lin` (`lmMask 3 = true`) and `d1Lin` (`lmMask 0 = true`).

Extends landed `Kepler.Nli.Engines.OxCompact.Y4Mono` WITHOUT modifying any existing engine file
(100% zero conflict with sibling Wave A lane).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.Engines.OxCompact.Y4Mono
import Kepler.Nli.OxCompact.WaveB.DerivExtCore

namespace Kepler.Nli.OxCompact.WaveB

open Kepler.Nli.Engines.OxCompact
open Kepler.Geom Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero QR.toQ toQ_le)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.QitnpeaTerm (packQRup packQRup_le)
open Kepler.OxIslandBridge

set_option autoImplicit false
set_option maxRecDepth 500000
set_option maxHeartbeats 4000000

/-! ## 1. Universal `dXPartY 4` / `dXPartY 2` Positivity & `cBb`-Only `d2` Dominance -/

/-- On ANY Wave B wing-slab box (`x0 ∈ [2.463, 2.6508]`, `x1 ∈ [2, 2.30]`,
`x2, x4, x5 ∈ [2, 2.464]`, `x3 ∈ [2, 2.6508]`), `0 < dXPartY 4 x` unconditionally. -/
theorem dXPartY4_pos_wingSlab {x : Fin 6 → ℝ}
    (h0l : (2463 : ℝ) / 1000 ≤ x 0) (h0h : x 0 ≤ 26508 / 10000)
    (h1l : (2 : ℝ) ≤ x 1) (h1h : x 1 ≤ 230 / 100)
    (h2l : (2 : ℝ) ≤ x 2) (h2h : x 2 ≤ 2464 / 1000)
    (h3l : (2 : ℝ) ≤ x 3) (h3h : x 3 ≤ 26508 / 10000)
    (h4l : (2 : ℝ) ≤ x 4) (h4h : x 4 ≤ 2464 / 1000)
    (h5l : (2 : ℝ) ≤ x 5) (h5h : x 5 ≤ 2464 / 1000) :
    0 < dXPartY 4 x := by
  rw [← dXPartY_eq_dX4_4]
  have hfac : deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) =
      (x 2 * x 2) * (x 1 * x 1 - x 0 * x 0 + x 5 * x 5) +
      (x 3 * x 3) * (x 1 * x 1 + x 0 * x 0 - x 5 * x 5) +
      (x 1 * x 1) * (x 0 * x 0 + x 5 * x 5 - x 1 * x 1 - 2 * (x 4 * x 4)) := by
    unfold deltaX4; ring
  rw [hfac]
  have hx0l : (6066 / 1000 : ℝ) ≤ x 0 * x 0 := by nlinarith
  have hx0h : x 0 * x 0 ≤ (7027 / 1000 : ℝ) := by nlinarith
  have hx1l : (4 : ℝ) ≤ x 1 * x 1 := by nlinarith
  have hx1h : x 1 * x 1 ≤ (529 / 100 : ℝ) := by nlinarith
  have hx2l : (4 : ℝ) ≤ x 2 * x 2 := by nlinarith
  have hx3l : (4 : ℝ) ≤ x 3 * x 3 := by nlinarith
  have hx4h : x 4 * x 4 ≤ (6072 / 1000 : ℝ) := by nlinarith
  have hx5l : (4 : ℝ) ≤ x 5 * x 5 := by nlinarith
  have hx5h : x 5 * x 5 ≤ (6072 / 1000 : ℝ) := by nlinarith
  have hc2 : (0 : ℝ) < x 1 * x 1 - x 0 * x 0 + x 5 * x 5 := by linarith
  have hc3 : (0 : ℝ) < x 1 * x 1 + x 0 * x 0 - x 5 * x 5 := by linarith
  have ht2 : 4 * (x 1 * x 1 - x 0 * x 0 + x 5 * x 5) ≤ (x 2 * x 2) * (x 1 * x 1 - x 0 * x 0 + x 5 * x 5) := by
    nlinarith
  have ht3 : 4 * (x 1 * x 1 + x 0 * x 0 - x 5 * x 5) ≤ (x 3 * x 3) * (x 1 * x 1 + x 0 * x 0 - x 5 * x 5) := by
    nlinarith
  have hlin : (6 / 10 : ℝ) ≤ 8 + x 0 * x 0 + x 5 * x 5 - x 1 * x 1 - 2 * (x 4 * x 4) := by linarith
  have hsum : 4 * (x 1 * x 1 - x 0 * x 0 + x 5 * x 5) + 4 * (x 1 * x 1 + x 0 * x 0 - x 5 * x 5) +
      (x 1 * x 1) * (x 0 * x 0 + x 5 * x 5 - x 1 * x 1 - 2 * (x 4 * x 4)) =
      (x 1 * x 1) * (8 + x 0 * x 0 + x 5 * x 5 - x 1 * x 1 - 2 * (x 4 * x 4)) := by ring
  nlinarith

/-- On any box with `x0 ∈ [2.52, 2.6508]`, `x3 ∈ [2, 2.6508]`, wings `∈ [2, 2.464]`,
`0 < dXPartY 2 x`. -/
theorem dXPartY2_pos_y1ge252 {x : Fin 6 → ℝ}
    (h0l : (252 : ℝ) / 100 ≤ x 0) (h0h : x 0 ≤ 26508 / 10000)
    (h1l : (2 : ℝ) ≤ x 1) (h1h : x 1 ≤ 2464 / 1000)
    (h2l : (2 : ℝ) ≤ x 2) (h2h : x 2 ≤ 2464 / 1000)
    (h3l : (2 : ℝ) ≤ x 3) (h3h : x 3 ≤ 26508 / 10000)
    (h4l : (2 : ℝ) ≤ x 4) (h4h : x 4 ≤ 2464 / 1000)
    (h5l : (2 : ℝ) ≤ x 5) (h5h : x 5 ≤ 2464 / 1000) :
    0 < dXPartY 2 x := by
  have hfac : dXPartY 2 x =
      (x 4 * x 4) * (x 5 * x 5 - x 0 * x 0 + x 1 * x 1) +
      (x 3 * x 3) * (x 5 * x 5 + x 0 * x 0 - x 1 * x 1) +
      (x 5 * x 5) * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5 - 2 * (x 2 * x 2)) := by
    simp only [dXPartY]; unfold g4dDX3; ring
  rw [hfac]
  have hx0l : (6350 / 1000 : ℝ) ≤ x 0 * x 0 := by nlinarith
  have hx0h : x 0 * x 0 ≤ (7027 / 1000 : ℝ) := by nlinarith
  have hx1l : (4 : ℝ) ≤ x 1 * x 1 := by nlinarith
  have hx1h : x 1 * x 1 ≤ (6072 / 1000 : ℝ) := by nlinarith
  have hx2h : x 2 * x 2 ≤ (6072 / 1000 : ℝ) := by nlinarith
  have hx3l : (4 : ℝ) ≤ x 3 * x 3 := by nlinarith
  have hx4l : (4 : ℝ) ≤ x 4 * x 4 := by nlinarith
  have hx5l : (4 : ℝ) ≤ x 5 * x 5 := by nlinarith
  have hx5h : x 5 * x 5 ≤ (6072 / 1000 : ℝ) := by nlinarith
  have hc4 : (0 : ℝ) < x 5 * x 5 - x 0 * x 0 + x 1 * x 1 := by linarith
  have hc3 : (0 : ℝ) < x 5 * x 5 + x 0 * x 0 - x 1 * x 1 := by linarith
  have ht4 : 4 * (x 5 * x 5 - x 0 * x 0 + x 1 * x 1) ≤ (x 4 * x 4) * (x 5 * x 5 - x 0 * x 0 + x 1 * x 1) := by
    nlinarith
  have ht3 : 4 * (x 5 * x 5 + x 0 * x 0 - x 1 * x 1) ≤ (x 3 * x 3) * (x 5 * x 5 + x 0 * x 0 - x 1 * x 1) := by
    nlinarith
  have hlin : (1 / 10 : ℝ) ≤ 8 + x 0 * x 0 + x 1 * x 1 - x 5 * x 5 - 2 * (x 2 * x 2) := by linarith
  have hsum : 4 * (x 5 * x 5 - x 0 * x 0 + x 1 * x 1) + 4 * (x 5 * x 5 + x 0 * x 0 - x 1 * x 1) +
      (x 5 * x 5) * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5 - 2 * (x 2 * x 2)) =
      (x 5 * x 5) * (8 + x 0 * x 0 + x 1 * x 1 - x 5 * x 5 - 2 * (x 2 * x 2)) := by ring
  nlinarith

/-- On any box with `x0 ∈ [2.463, 2.6508]`, `x3 ∈ [2.23, 2.6508]`, wings `∈ [2, 2.464]`,
`0 < dXPartY 2 x`. -/
theorem dXPartY2_pos_y4ge223 {x : Fin 6 → ℝ}
    (h0l : (2463 : ℝ) / 1000 ≤ x 0) (h0h : x 0 ≤ 26508 / 10000)
    (h1l : (2 : ℝ) ≤ x 1) (h1h : x 1 ≤ 2464 / 1000)
    (h2l : (2 : ℝ) ≤ x 2) (h2h : x 2 ≤ 2464 / 1000)
    (h3l : (223 : ℝ) / 100 ≤ x 3) (h3h : x 3 ≤ 26508 / 10000)
    (h4l : (2 : ℝ) ≤ x 4) (h4h : x 4 ≤ 2464 / 1000)
    (h5l : (2 : ℝ) ≤ x 5) (h5h : x 5 ≤ 2464 / 1000) :
    0 < dXPartY 2 x := by
  have hfac : dXPartY 2 x =
      (x 4 * x 4) * (x 5 * x 5 - x 0 * x 0 + x 1 * x 1) +
      (x 3 * x 3) * (x 5 * x 5 + x 0 * x 0 - x 1 * x 1) +
      (x 5 * x 5) * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5 - 2 * (x 2 * x 2)) := by
    simp only [dXPartY]; unfold g4dDX3; ring
  rw [hfac]
  have hx0l : (6066 / 1000 : ℝ) ≤ x 0 * x 0 := by nlinarith
  have hx0h : x 0 * x 0 ≤ (7027 / 1000 : ℝ) := by nlinarith
  have hx1l : (4 : ℝ) ≤ x 1 * x 1 := by nlinarith
  have hx1h : x 1 * x 1 ≤ (6072 / 1000 : ℝ) := by nlinarith
  have hx2h : x 2 * x 2 ≤ (6072 / 1000 : ℝ) := by nlinarith
  have hx3l : (497 / 100 : ℝ) ≤ x 3 * x 3 := by nlinarith
  have hx4l : (4 : ℝ) ≤ x 4 * x 4 := by nlinarith
  have hx5l : (4 : ℝ) ≤ x 5 * x 5 := by nlinarith
  have hx5h : x 5 * x 5 ≤ (6072 / 1000 : ℝ) := by nlinarith
  have hc4 : (0 : ℝ) < x 5 * x 5 - x 0 * x 0 + x 1 * x 1 := by linarith
  have hc3 : (399 / 100 : ℝ) ≤ x 5 * x 5 + x 0 * x 0 - x 1 * x 1 := by linarith
  have ht4 : 4 * (x 5 * x 5 - x 0 * x 0 + x 1 * x 1) ≤ (x 4 * x 4) * (x 5 * x 5 - x 0 * x 0 + x 1 * x 1) := by
    nlinarith
  have ht3 : (4 + 97 / 100) * (x 5 * x 5 + x 0 * x 0 - x 1 * x 1) ≤ (x 3 * x 3) * (x 5 * x 5 + x 0 * x 0 - x 1 * x 1) := by
    nlinarith
  have hbase : 4 * (x 5 * x 5 - x 0 * x 0 + x 1 * x 1) + 4 * (x 5 * x 5 + x 0 * x 0 - x 1 * x 1) +
      (x 5 * x 5) * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5 - 2 * (x 2 * x 2)) =
      (x 5 * x 5) * (8 + x 0 * x 0 + x 1 * x 1 - x 5 * x 5 - 2 * (x 2 * x 2)) := by ring
  have hlin : (-16 / 100 : ℝ) ≤ 8 + x 0 * x 0 + x 1 * x 1 - x 5 * x 5 - 2 * (x 2 * x 2) := by linarith
  have hneg : (-1 : ℝ) ≤ (x 5 * x 5) * (8 + x 0 * x 0 + x 1 * x 1 - x 5 * x 5 - 2 * (x 2 * x 2)) := by
    nlinarith
  have hpos : (3 : ℝ) ≤ (97 / 100) * (x 5 * x 5 + x 0 * x 0 - x 1 * x 1) := by linarith
  linarith

/-- Same-`cB` `cBb`-monotonicity of `oxDerivTarget .d2` (needs ZERO `dXPartY 2` assumption!). -/
theorem oxDeriv2_mono_Bb {cfgRef cfg : OxDebtCfg} {x : Fin 6 → ℝ}
    (hg : cfgRef.gHalf = cfg.gHalf) (hlm : cfgRef.lmMask = cfg.lmMask)
    (hB : cfgRef.cB = cfg.cB)
    (hBb : (qrToQ cfgRef.cBb : ℝ) ≤ (qrToQ cfg.cBb : ℝ))
    (href : 0 < oxDerivTarget .d2 cfgRef x) :
    0 < oxDerivTarget .d2 cfg x := by
  have hcoef : ∀ k : Fin 6, oxDerivCoef cfgRef k x = oxDerivCoef cfg k x := by
    intro k; unfold oxDerivCoef; simp [hg, hlm, hB]
  have halg : oxDerivAlg2 cfg x = oxDerivAlg2 cfgRef x := by
    unfold oxDerivAlg2; simp [hg, hcoef]
  unfold oxDerivTarget at href ⊢
  rw [halg, ← hg]
  have hsq : 0 ≤ Real.sqrt (deltaXY x) := Real.sqrt_nonneg _
  have hdiff : ((qrToQ cfg.cBb : ℝ) - dihYPerm 1 x * (gchi1R * (if cfgRef.gHalf then (1 : ℝ) / 2 else 1))) *
      Real.sqrt (deltaXY x) -
      ((qrToQ cfgRef.cBb : ℝ) - dihYPerm 1 x * (gchi1R * (if cfgRef.gHalf then (1 : ℝ) / 2 else 1))) *
      Real.sqrt (deltaXY x) =
      ((qrToQ cfg.cBb : ℝ) - (qrToQ cfgRef.cBb : ℝ)) * Real.sqrt (deltaXY x) := by ring
  have hnn : 0 ≤ ((qrToQ cfg.cBb : ℝ) - (qrToQ cfgRef.cBb : ℝ)) * Real.sqrt (deltaXY x) :=
    mul_nonneg (by linarith) hsq
  linarith

/-! ## 2. Target Functions, V4 Invariance, and B-Monotonicity for `d4Lin` / `d1Lin` -/

/-- Full scaled derivative `sqrt(Delta) * ∂F/∂y_j` for linear-`lmfun` modes `d4Lin` and `d1Lin`. -/
noncomputable def oxDerivExtTarget (mode : OxDerivExtMode) (cfg : OxDebtCfg) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  match mode with
  | .d4Lin => oxDerivTarget .d4Full cfg x - (dihYPerm 3 x * (gchi1R * gR)) * Real.sqrt (deltaXY x)
  | .d1Lin => oxDerivTarget .d1 cfg x - (dihYPerm 0 x * (gchi1R * gR)) * Real.sqrt (deltaXY x)

/-- V4 invariance of `dihYPerm 3` (`dihY y4 y3 y5 y1 y6 y2`). -/
theorem dihYPerm_3_perm (p : Fin 3) (x : Fin 6 → ℝ) :
    dihYPerm 3 (fun i => x (oxIdxOf p i)) = dihYPerm 3 x := by
  unfold dihYPerm dihY dihXf
  match p with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
    dsimp only [oxIdxOf, cOxIdx1, cOxIdx2, cOxIdx3, vec6]
    have h1 : deltaX4 (x 3 * x 3) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) =
        deltaX4 (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) := by
      unfold deltaX4; ring
    have h2 : deltaX (x 3 * x 3) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) =
        deltaX (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) := by
      unfold deltaX; ring
    have h3 : deltaX4 (x 3 * x 3) (x 5 * x 5) (x 1 * x 1) (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) =
        deltaX4 (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) := by
      unfold deltaX4; ring
    have h4 : deltaX (x 3 * x 3) (x 5 * x 5) (x 1 * x 1) (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) =
        deltaX (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) := by
      unfold deltaX; ring
    have h5 : deltaX4 (x 3 * x 3) (x 4 * x 4) (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) =
        deltaX4 (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) := by
      unfold deltaX4; ring
    have h6 : deltaX (x 3 * x 3) (x 4 * x 4) (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) =
        deltaX (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) := by
      unfold deltaX; ring
    simp only [h1, h2, h3, h4, h5, h6]

/-- V4 invariance of `dihYPerm 0` (`dihY y1 y2 y3 y4 y5 y6`). -/
theorem dihYPerm_0_perm (p : Fin 3) (x : Fin 6 → ℝ) :
    dihYPerm 0 (fun i => x (oxIdxOf p i)) = dihYPerm 0 x := by
  unfold dihYPerm dihY dihXf
  match p with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
    dsimp only [oxIdxOf, cOxIdx1, cOxIdx2, cOxIdx3, vec6]
    have h1 : deltaX4 (x 0 * x 0) (x 2 * x 2) (x 1 * x 1) (x 3 * x 3) (x 5 * x 5) (x 4 * x 4) =
        deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by
      unfold deltaX4; ring
    have h2 : deltaX (x 0 * x 0) (x 2 * x 2) (x 1 * x 1) (x 3 * x 3) (x 5 * x 5) (x 4 * x 4) =
        deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by
      unfold deltaX; ring
    have h3 : deltaX4 (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) =
        deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by
      unfold deltaX4; ring
    have h4 : deltaX (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) =
        deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by
      unfold deltaX; ring
    have h5 : deltaX4 (x 0 * x 0) (x 5 * x 5) (x 4 * x 4) (x 3 * x 3) (x 2 * x 2) (x 1 * x 1) =
        deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by
      unfold deltaX4; ring
    have h6 : deltaX (x 0 * x 0) (x 5 * x 5) (x 4 * x 4) (x 3 * x 3) (x 2 * x 2) (x 1 * x 1) =
        deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by
      unfold deltaX; ring
    simp only [h1, h2, h3, h4, h5, h6]

/-- Both `.d4Lin` and `.d1Lin` are V4-invariant! -/
theorem oxDerivExtTarget_perm (mode : OxDerivExtMode) (cfg : OxDebtCfg)
    (hlm_w : cfg.lmMask 1 = cfg.lmMask 2 ∧ cfg.lmMask 1 = cfg.lmMask 4 ∧ cfg.lmMask 1 = cfg.lmMask 5)
    (p : Fin 3) (x : Fin 6 → ℝ) :
    oxDerivExtTarget mode cfg (fun i => x (oxIdxOf p i)) = oxDerivExtTarget mode cfg x := by
  have hD : deltaXY (fun i => x (oxIdxOf p i)) = deltaXY x := by
    match p with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
      unfold deltaXY deltaX; dsimp only [oxIdxOf, cOxIdx1, cOxIdx2, cOxIdx3, vec6]; ring
  cases mode
  · unfold oxDerivExtTarget
    rw [oxDerivTarget_d4_perm .d4Full (Or.inr rfl) cfg hlm_w p x, dihYPerm_3_perm p x, hD]
  · unfold oxDerivExtTarget
    rw [oxDerivTarget_d1_perm cfg hlm_w p x, dihYPerm_0_perm p x, hD]

/-- B-monotonicity of `oxDerivExtTarget .d4Lin`: increasing `cB` increases `∂F/∂y4`
(since `cB`'s coefficient is `2 * x 3 * x 0 > 0` and neither `bump` nor `dih_3` depends on `cB`). -/
theorem oxDerivD4Lin_mono_B {cfg1 cfg2 : OxDebtCfg} {x : Fin 6 → ℝ}
    (hg : cfg1.gHalf = cfg2.gHalf) (hbm : cfg1.hasBump = cfg2.hasBump)
    (hlm : cfg1.lmMask = cfg2.lmMask)
    (hB : (qrToQ cfg1.cB : ℝ) ≤ (qrToQ cfg2.cB : ℝ))
    (hx0 : 0 < x 0) (hx3 : 0 < x 3)
    (h1 : 0 < oxDerivExtTarget .d4Lin cfg1 x) :
    0 < oxDerivExtTarget .d4Lin cfg2 x := by
  have hc_other : ∀ k : Fin 6, k ≠ 0 → oxDerivCoef cfg1 k x = oxDerivCoef cfg2 k x := by
    intro k hk; unfold oxDerivCoef; simp [hg, hlm, hk]
  have hc0 : oxDerivCoef cfg2 0 x - oxDerivCoef cfg1 0 x = (qrToQ cfg2.cB : ℝ) - (qrToQ cfg1.cB : ℝ) := by
    unfold oxDerivCoef; simp [hg, hlm]
  have halg : oxDerivAlg4 cfg2 x - oxDerivAlg4 cfg1 x =
      2 * x 3 * x 0 * ((qrToQ cfg2.cB : ℝ) - (qrToQ cfg1.cB : ℝ)) := by
    unfold oxDerivAlg4
    rw [← hg, ← hc_other 1 (by decide), ← hc_other 2 (by decide),
        ← hc_other 3 (by decide), ← hc_other 4 (by decide), ← hc_other 5 (by decide)]
    have h0' : oxDerivCoef cfg2 0 x = oxDerivCoef cfg1 0 x + ((qrToQ cfg2.cB : ℝ) - (qrToQ cfg1.cB : ℝ)) := by
      linarith [hc0]
    rw [h0']; ring
  have hdiff : oxDerivExtTarget .d4Lin cfg2 x - oxDerivExtTarget .d4Lin cfg1 x =
      2 * x 3 * x 0 * ((qrToQ cfg2.cB : ℝ) - (qrToQ cfg1.cB : ℝ)) := by
    unfold oxDerivExtTarget oxDerivTarget
    rw [← hg, ← hbm]
    cases cfg1.hasBump <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> linarith [halg]
  have hnn : 0 ≤ 2 * x 3 * x 0 * ((qrToQ cfg2.cB : ℝ) - (qrToQ cfg1.cB : ℝ)) := by
    have : 0 ≤ (qrToQ cfg2.cB : ℝ) - (qrToQ cfg1.cB : ℝ) := by linarith
    positivity
  linarith

/-! ## 3. Exact `HasDerivAt` for `y4 < 2*h0` (`d4Lin`) and `y1 < 2*h0` (`d1Lin`) -/

private theorem sqrt_4_sq_mul_ext {y d : ℝ} (hy : 0 < y) :
    Real.sqrt (4 * (y * y) * d) = 2 * y * Real.sqrt d := by
  have h4y : (0 : ℝ) ≤ 4 * (y * y) := by positivity
  rw [Real.sqrt_mul h4y d, show (4 : ℝ) * (y * y) = (2 * y) ^ 2 by ring, Real.sqrt_sq (by linarith)]

private theorem oxGenFCfg_eq_sum_ext (cfg : OxDebtCfg) (x : Fin 6 → ℝ) :
    oxGenFCfg cfg x =
      let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
      gR * volY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      + (8 * mm1) * gR
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 0 / 2)) + (qrToQ cfg.cB : ℝ)) * dihYPerm 0 x
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 1 / 2))) * dihYPerm 1 x
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 2 / 2))) * dihYPerm 2 x
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 3 / 2))) * dihYPerm 3 x
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 4 / 2))) * dihYPerm 4 x
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 5 / 2))) * dihYPerm 5 x
      + (if cfg.hasBump then bump (x 0 / 2) - bump (x 3 / 2) else 0)
      + ((qrToQ cfg.cA : ℝ) * x 0 + (qrToQ cfg.cBb : ℝ) * (x 1 + x 2 + x 4 + x 5) + (qrToQ cfg.cC : ℝ)) := by
  unfold oxGenFCfg oxGenF gamma4fgcy dihYPerm
  rw [vol4f_eq]
  cases cfg.gHalf <;> cases cfg.hasBump <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> ring

private theorem oxDerivCoef_eq_lm_ext (cfg : OxDebtCfg) (x : Fin 6 → ℝ) (k : Fin 6)
    (hlm : if cfg.lmMask k then x k ≤ 2 * h0 else 2 * h0 ≤ x k) :
    oxDerivCoef cfg k x =
      let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
      (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x k / 2))) +
        if k = 0 then (qrToQ cfg.cB : ℝ) else 0 := by
  unfold oxDerivCoef
  cases hm : cfg.lmMask k
  · simp only [hm, Bool.false_eq_true, ite_false] at hlm ⊢
    rw [lmfun_eq_zero' (by linarith)]
    split_ifs <;> ring
  · simp only [hm, ite_true] at hlm ⊢
    have hg := gchi_eq_lin (y := x k) (by linarith)
    rw [← hg]; unfold gchi gchi0R gchi1R
    split_ifs <;> ring

private theorem continuousAt_oxGenFCfg_coord_ext (cfg : OxDebtCfg) (x : Fin 6 → ℝ) (j : Fin 6)
    (hpos : ∀ i : Fin 6, 0 < x i) (hd : 0 < deltaXY x) :
    ContinuousAt (fun t => oxGenFCfg cfg (Function.update x j t)) (x j) := by
  have heq : (fun t => oxGenFCfg cfg (Function.update x j t)) =
      fun t =>
        let y := Function.update x j t
        let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
        gR * volY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
        + (8 * mm1) * gR
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y 0 / 2)) + (qrToQ cfg.cB : ℝ)) * dihYPerm 0 y
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y 1 / 2))) * dihYPerm 1 y
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y 2 / 2))) * dihYPerm 2 y
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y 3 / 2))) * dihYPerm 3 y
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y 4 / 2))) * dihYPerm 4 y
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y 5 / 2))) * dihYPerm 5 y
        + (if cfg.hasBump then bump (y 0 / 2) - bump (y 3 / 2) else 0)
        + ((qrToQ cfg.cA : ℝ) * y 0 + (qrToQ cfg.cBb : ℝ) * (y 1 + y 2 + y 4 + y 5) + (qrToQ cfg.cC : ℝ)) := by
    funext t; exact oxGenFCfg_eq_sum_ext cfg (Function.update x j t)
  rw [heq]
  have hc : ∀ i : Fin 6, ContinuousAt (fun t => Function.update x j t i) (x j) := by
    intro i; by_cases hij : i = j
    · subst hij; simp only [Function.update_self]; exact continuousAt_id
    · simp only [Function.update_of_ne hij]; exact continuousAt_const
  have hdY : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := hd
  have hvol : ContinuousAt (fun t => volY (Function.update x j t 0) (Function.update x j t 1)
      (Function.update x j t 2) (Function.update x j t 3) (Function.update x j t 4)
      (Function.update x j t 5)) (x j) := by
    fin_cases j
    · simpa [Function.update] using (volY_hasDerivAt_y1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hdY).continuousAt
    · simpa [Function.update] using (volY_hasDerivAt_y2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hdY).continuousAt
    · simpa [Function.update] using (volY_hasDerivAt_y3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hdY).continuousAt
    · simpa [Function.update] using (volY_hasDerivAt_y4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hdY).continuousAt
    · simpa [Function.update] using (volY_hasDerivAt_y5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hdY).continuousAt
    · simpa [Function.update] using (volY_hasDerivAt_y6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hdY).continuousAt
  have hd_perm : ∀ k : Fin 6, ContinuousAt (fun t => dihYPerm k.val (Function.update x j t)) (x j) := by
    intro k
    fin_cases k <;> fin_cases j <;> dsimp only [dihYPerm] <;> simp only [Function.update]
    · exact (dihY_hasDerivAt_y1 _ _ _ _ _ _ (hpos 0) hdY).continuousAt
    · exact (dihY_hasDerivAt_y2 _ _ _ _ _ _ (hpos 0) hdY).continuousAt
    · exact (dihY_hasDerivAt_y3 _ _ _ _ _ _ (hpos 0) hdY).continuousAt
    · exact (dihY_hasDerivAt_y4 _ _ _ _ _ _ (hpos 0) hdY).continuousAt
    · exact (dihY_hasDerivAt_y5 _ _ _ _ _ _ (hpos 0) hdY).continuousAt
    · exact (dihY_hasDerivAt_y6 _ _ _ _ _ _ (hpos 0) hdY).continuousAt
    · exact (dihY_hasDerivAt_y3 _ _ _ _ _ _ (hpos 1) (by rw [g4d_deltaY_p231564]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y1 _ _ _ _ _ _ (hpos 1) (by rw [g4d_deltaY_p231564]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y2 _ _ _ _ _ _ (hpos 1) (by rw [g4d_deltaY_p231564]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y6 _ _ _ _ _ _ (hpos 1) (by rw [g4d_deltaY_p231564]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y4 _ _ _ _ _ _ (hpos 1) (by rw [g4d_deltaY_p231564]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y5 _ _ _ _ _ _ (hpos 1) (by rw [g4d_deltaY_p231564]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y2 _ _ _ _ _ _ (hpos 2) (by rw [g4d_deltaY_p312645]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y3 _ _ _ _ _ _ (hpos 2) (by rw [g4d_deltaY_p312645]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y1 _ _ _ _ _ _ (hpos 2) (by rw [g4d_deltaY_p312645]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y5 _ _ _ _ _ _ (hpos 2) (by rw [g4d_deltaY_p312645]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y6 _ _ _ _ _ _ (hpos 2) (by rw [g4d_deltaY_p312645]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y4 _ _ _ _ _ _ (hpos 2) (by rw [g4d_deltaY_p312645]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y4 _ _ _ _ _ _ (hpos 3) (by rw [g4d_deltaY_p435162]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y6 _ _ _ _ _ _ (hpos 3) (by rw [g4d_deltaY_p435162]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y2 _ _ _ _ _ _ (hpos 3) (by rw [g4d_deltaY_p435162]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y1 _ _ _ _ _ _ (hpos 3) (by rw [g4d_deltaY_p435162]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y3 _ _ _ _ _ _ (hpos 3) (by rw [g4d_deltaY_p435162]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y5 _ _ _ _ _ _ (hpos 3) (by rw [g4d_deltaY_p435162]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y2 _ _ _ _ _ _ (hpos 4) (by rw [g4d_deltaY_p516243]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y4 _ _ _ _ _ _ (hpos 4) (by rw [g4d_deltaY_p516243]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y6 _ _ _ _ _ _ (hpos 4) (by rw [g4d_deltaY_p516243]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y5 _ _ _ _ _ _ (hpos 4) (by rw [g4d_deltaY_p516243]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y1 _ _ _ _ _ _ (hpos 4) (by rw [g4d_deltaY_p516243]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y3 _ _ _ _ _ _ (hpos 4) (by rw [g4d_deltaY_p516243]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y2 _ _ _ _ _ _ (hpos 5) (by rw [g4d_deltaY_p615342]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y6 _ _ _ _ _ _ (hpos 5) (by rw [g4d_deltaY_p615342]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y4 _ _ _ _ _ _ (hpos 5) (by rw [g4d_deltaY_p615342]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y5 _ _ _ _ _ _ (hpos 5) (by rw [g4d_deltaY_p615342]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y3 _ _ _ _ _ _ (hpos 5) (by rw [g4d_deltaY_p615342]; exact hdY)).continuousAt
    · exact (dihY_hasDerivAt_y1 _ _ _ _ _ _ (hpos 5) (by rw [g4d_deltaY_p615342]; exact hdY)).continuousAt
  have hlmc : ∀ i : Fin 6, ContinuousAt (fun t => lmfun (Function.update x j t i / 2)) (x j) :=
    fun i => lmfun_continuous.continuousAt.comp ((hc i).div_const 2)
  have hbmp : ContinuousAt (fun t => if cfg.hasBump then
      bump (Function.update x j t 0 / 2) - bump (Function.update x j t 3 / 2) else 0) (x j) := by
    cases cfg.hasBump
    · simp only [Bool.false_eq_true, ite_false]; exact continuousAt_const
    · simp only [ite_true]; unfold bump
      exact (continuousAt_const.mul (continuousAt_const.sub ((((hc 0).div_const 2).sub continuousAt_const).pow 2 |>.div_const _))).sub
        (continuousAt_const.mul (continuousAt_const.sub ((((hc 3).div_const 2).sub continuousAt_const).pow 2 |>.div_const _)))
  set gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  have hlin : ContinuousAt (fun t => (qrToQ cfg.cA : ℝ) * Function.update x j t 0 +
      (qrToQ cfg.cBb : ℝ) * (Function.update x j t 1 + Function.update x j t 2 + Function.update x j t 4 + Function.update x j t 5) +
      (qrToQ cfg.cC : ℝ)) (x j) :=
    ((continuousAt_const.mul (hc 0)).add (continuousAt_const.mul ((((hc 1).add (hc 2)).add (hc 4)).add (hc 5)))).add continuousAt_const
  have hw : ∀ k : Fin 6, ContinuousAt (fun t => -gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (Function.update x j t k / 2))) (x j) :=
    fun k => continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul (hlmc k)))
  exact (((((((((continuousAt_const.mul hvol).add continuousAt_const).add
    (((hw 0).add continuousAt_const).mul (hd_perm 0))).add
    ((hw 1).mul (hd_perm 1))).add
    ((hw 2).mul (hd_perm 2))).add
    ((hw 3).mul (hd_perm 3))).add
    ((hw 4).mul (hd_perm 4))).add
    ((hw 5).mul (hd_perm 5))).add hbmp).add hlin

private theorem ox_mvt_coord_le_ext (cfg : OxDebtCfg) (x : Fin 6 → ℝ) (j : Fin 6) {a b : ℝ} (hab : a ≤ b)
    (hcont : ∀ t ∈ Set.Icc a b, ContinuousAt (fun s => oxGenFCfg cfg (Function.update x j s)) t)
    (hderiv : ∀ t ∈ Set.Ioo a b, ∃ d : ℝ,
      HasDerivAt (fun s => oxGenFCfg cfg (Function.update x j s)) d t ∧ 0 ≤ d) :
    oxGenFCfg cfg (Function.update x j a) ≤ oxGenFCfg cfg (Function.update x j b) := by
  have hmono : MonotoneOn (fun s => oxGenFCfg cfg (Function.update x j s)) (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · exact fun t ht => (hcont t ht).continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, hd, _⟩ := hderiv t ht
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, hd, hd0⟩ := hderiv t ht
      rw [hd.deriv]; exact hd0
  exact hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

/-- Exact `HasDerivAt` of `oxGenFCfg cfg` in `y4` (`j = 3`) when `x 3 < 2 * h0` (`lmMask 3 = true`). -/
theorem oxGenFCfg_hasDerivAt_y4_lin (cfg : OxDebtCfg) (x : Fin 6 → ℝ)
    (hmask3 : cfg.lmMask 3 = true)
    (hpos : ∀ i : Fin 6, 0 < x i) (hd : 0 < deltaXY x)
    (hlm : ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (h3lt : x 3 < 2 * h0) :
    HasDerivAt (fun t => oxGenFCfg cfg (Function.update x 3 t))
      (oxDerivExtTarget .d4Lin cfg x / Real.sqrt (deltaXY x)) (x 3) := by
  have heq : (fun t => oxGenFCfg cfg (Function.update x 3 t)) =
      fun t =>
        let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
        gR * volY (x 0) (x 1) (x 2) t (x 4) (x 5)
        + (8 * mm1) * gR
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 0 / 2)) + (qrToQ cfg.cB : ℝ)) * dihY (x 0) (x 1) (x 2) t (x 4) (x 5)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 1 / 2))) * dihY (x 1) (x 2) (x 0) (x 4) (x 5) t
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 2 / 2))) * dihY (x 2) (x 0) (x 1) (x 5) t (x 4)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (t / 2))) * dihY t (x 2) (x 4) (x 0) (x 5) (x 1)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 4 / 2))) * dihY (x 4) (x 0) (x 5) (x 1) t (x 2)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 5 / 2))) * dihY (x 5) (x 0) (x 4) (x 2) t (x 1)
        + (if cfg.hasBump then bump (x 0 / 2) - bump (t / 2) else 0)
        + ((qrToQ cfg.cA : ℝ) * x 0 + (qrToQ cfg.cBb : ℝ) * (x 1 + x 2 + x 4 + x 5) + (qrToQ cfg.cC : ℝ)) := by
    funext t
    rw [oxGenFCfg_eq_sum_ext cfg (Function.update x 3 t)]
    unfold dihYPerm
    simp [Function.update]
  rw [heq]
  have hdY : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := hd
  set gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  have hv := (volY_hasDerivAt_y4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hdY).const_mul gR
  have hd0 := (dihY_hasDerivAt_y4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (hpos 0) hdY).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 0 / 2)) + (qrToQ cfg.cB : ℝ))
  have hd1 := (dihY_hasDerivAt_y6 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) (hpos 1) (by rw [g4d_deltaY_p231564]; exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 1 / 2)))
  have hd2 := (dihY_hasDerivAt_y5 (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) (hpos 2) (by rw [g4d_deltaY_p312645]; exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 2 / 2)))
  have hlm3 : HasDerivAt (fun t => lmfun (t / 2)) ((-1 / (h0 - 1)) * (1 / 2)) (x 3) :=
    g4d_hasDerivAt_lmfun_div2 (x := x 3) (g4d_lmfun_hasDerivAt_of_lt (x := x 3 / 2) (by linarith))
  have hw3 : HasDerivAt (fun t => -gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (t / 2)))
      (-(gchi1R * gR)) (x 3) := by
    have h := ((hasDerivAt_const (x 3) (4 * mm1 / Real.pi)).sub (hlm3.const_mul (8 * mm2 / Real.pi))).const_mul (-gR)
    refine h.congr_deriv ?_
    unfold gchi1R h0; ring
  have hd3 := hw3.mul (dihY_hasDerivAt_y1 (x 3) (x 2) (x 4) (x 0) (x 5) (x 1) (hpos 3) (by rw [g4d_deltaY_p435162]; exact hdY))
  have hd4 := (dihY_hasDerivAt_y5 (x 4) (x 0) (x 5) (x 1) (x 3) (x 2) (hpos 4) (by rw [g4d_deltaY_p516243]; exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 4 / 2)))
  have hd5 := (dihY_hasDerivAt_y5 (x 5) (x 0) (x 4) (x 2) (x 3) (x 1) (hpos 5) (by rw [g4d_deltaY_p615342]; exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 5 / 2)))
  have hbmp : HasDerivAt (fun t => if cfg.hasBump then bump (x 0 / 2) - bump (t / 2) else 0)
      (if cfg.hasBump then (x 3 * (1 / 2) - 63 / 50) * (125000 / 106929 : ℝ) else 0) (x 3) := by
    cases cfg.hasBump
    · exact hasDerivAt_const (x 3) 0
    · simp only [ite_true]
      have hbe : (fun t : ℝ => bump (x 0 / 2) - bump (t / 2)) =
          fun t => ((t * (1 / 2) - 63 / 50) * (t * (1 / 2) - 63 / 50) -
                    (x 0 * (1 / 2) - 63 / 50) * (x 0 * (1 / 2) - 63 / 50)) * (125000 / 106929 : ℝ) := by
        funext t; unfold bump h0 hplus; ring
      rw [hbe]
      have hlin : HasDerivAt (fun t : ℝ => t * (1 / 2) - 63 / 50) (1 / 2) (x 3) := by
        simpa using ((hasDerivAt_id (x 3)).mul_const (1 / 2 : ℝ)).sub_const (63 / 50 : ℝ)
      have hsq := ((hlin.mul hlin).sub_const ((x 0 * (1 / 2) - 63 / 50) * (x 0 * (1 / 2) - 63 / 50))).mul_const (125000 / 106929 : ℝ)
      exact hsq.congr_deriv (by ring)
  have htot := (((((((((hv.add_const ((8 * mm1) * gR)).add hd0).add hd1).add hd2).add hd3).add hd4).add hd5).add hbmp).add_const ((qrToQ cfg.cA : ℝ) * x 0 + (qrToQ cfg.cBb : ℝ) * (x 1 + x 2 + x 4 + x 5) + (qrToQ cfg.cC : ℝ)))
  refine htot.congr_deriv ?_
  have hsD_ne : Real.sqrt (deltaXY x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hc0 := oxDerivCoef_eq_lm_ext cfg x 0 (hlm 0)
  have hc1 := oxDerivCoef_eq_lm_ext cfg x 1 (hlm 1)
  have hc2 := oxDerivCoef_eq_lm_ext cfg x 2 (hlm 2)
  have hc3 := oxDerivCoef_eq_lm_ext cfg x 3 (hlm 3)
  have hc4 := oxDerivCoef_eq_lm_ext cfg x 4 (hlm 4)
  have hc5 := oxDerivCoef_eq_lm_ext cfg x 5 (hlm 5)
  simp only [show (0 : Fin 6) = 0 from rfl, show (1 : Fin 6) ≠ 0 by decide,
    show (2 : Fin 6) ≠ 0 by decide, show (3 : Fin 6) ≠ 0 by decide,
    show (4 : Fin 6) ≠ 0 by decide, show (5 : Fin 6) ≠ 0 by decide,
    ite_true, ite_false, add_zero] at hc0 hc1 hc2 hc3 hc4 hc5
  rw [← hc0, ← hc1, ← hc2, ← hc3, ← hc4, ← hc5]
  unfold oxDerivExtTarget oxDerivTarget oxDerivAlg4 dihYPerm
  unfold g4dDDihY1 g4dDDihY4 g4dDDihY5 g4dDDihY6 g4dDihX1 g4dDihX4 g4dDihX5 g4dDihX6
  rw [g4d_deltaX_p231564, g4d_deltaX_p312645, g4d_deltaX_p435162, g4d_deltaX_p516243, g4d_deltaX_p615342]
  rw [sqrt_4_sq_mul_ext (hpos 0), sqrt_4_sq_mul_ext (hpos 1), sqrt_4_sq_mul_ext (hpos 2),
      sqrt_4_sq_mul_ext (hpos 3), sqrt_4_sq_mul_ext (hpos 4), sqrt_4_sq_mul_ext (hpos 5)]
  have hdx1_p : deltaX5 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = dXPartY 5 x := by
    simp only [dXPartY]; unfold deltaX5 g4dDX6; ring
  have hdx2_p : g4dDX6 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) = dXPartY 4 x := by
    simp only [dXPartY]; unfold deltaX5 g4dDX6; ring
  have hdx4_p : g4dDX6 (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2) = dXPartY 2 x := by
    simp only [dXPartY]; unfold g4dDX3 g4dDX6; ring
  have hdx5_p : g4dDX6 (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) = dXPartY 1 x := by
    simp only [dXPartY]; unfold g4dDX2 g4dDX6; ring
  have hdx3_d4 : deltaX4 (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) = dXPartY 0 x :=
    dXPartY_eq_dX4_0 x
  have hdx3_d1 : g4dDX1 (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) = dXPartY 3 x := by
    simp only [dXPartY]; unfold g4dDX1 deltaX4; ring
  have hu1 : upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) = upsX (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) := by unfold upsX; ring
  have hu2 : upsX (x 2 * x 2) (x 1 * x 1) (x 3 * x 3) = upsX (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) := by unfold upsX; ring
  have hu3a : upsX (x 3 * x 3) (x 2 * x 2) (x 1 * x 1) = upsX (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) := by unfold upsX; ring
  have hu4 : upsX (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by unfold upsX; ring
  have hu5 : upsX (x 5 * x 5) (x 4 * x 4) (x 3 * x 3) = upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by unfold upsX; ring
  have hschlafli4 :
      dXPartY 0 x * deltaXY x + x 3 * x 3 * dXPartY 0 x * dXPartY 3 x -
        2 * (x 3 * x 3) * deltaXY x * (-2 * (x 3 * x 3) + x 2 * x 2 + x 4 * x 4 - 2 * (x 0 * x 0) + x 5 * x 5 + x 1 * x 1) =
      -((x 0 * x 0) * (upsX (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) * upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5))
        - (x 1 * x 1 * dXPartY 5 x + x 2 * x 2 * dXPartY 4 x) * upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
        - (x 4 * x 4 * dXPartY 2 x + x 5 * x 5 * dXPartY 1 x) * upsX (x 3 * x 3) (x 1 * x 1) (x 2 * x 2)) := by
    simp only [dXPartY]; unfold deltaXY upsX deltaX deltaX4 deltaX5 g4dDX1 g4dDX2 g4dDX3 g4dDX6; ring
  rw [hdx1_p, hdx2_p, hdx4_p, hdx5_p, hdx3_d4, hdx3_d1, hu1, hu2, hu3a, hu4, hu5]
  have hy0_ne : x 0 ≠ 0 := ne_of_gt (hpos 0)
  have hy1_ne : x 1 ≠ 0 := ne_of_gt (hpos 1)
  have hy2_ne : x 2 ≠ 0 := ne_of_gt (hpos 2)
  have hy3_ne : x 3 ≠ 0 := ne_of_gt (hpos 3)
  have hy4_ne : x 4 ≠ 0 := ne_of_gt (hpos 4)
  have hy5_ne : x 5 ≠ 0 := ne_of_gt (hpos 5)
  have hE := g4d_ups_delta (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1)
  have hEpos : 0 < upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) * upsX (x 3 * x 3) (x 2 * x 2) (x 1 * x 1) := by
    have hd3p : 0 < deltaX (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) := by
      rw [g4d_deltaX_p435162]; exact hd
    have hsq := sq_nonneg (deltaX4 (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1))
    have hx3sq : 0 < x 3 * x 3 := mul_pos (hpos 3) (hpos 3)
    nlinarith
  have hUb_ne : upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt hEpos)).1
  have hUa_ne : upsX (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) ≠ 0 := by
    rw [← hu3a]; exact (mul_ne_zero_iff.mp (ne_of_gt hEpos)).2
  have hDp1 : deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = deltaXY x :=
    g4d_deltaX_p231564 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hDp2 : deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) = deltaXY x :=
    g4d_deltaX_p312645 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hDp3 : deltaX (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) = deltaXY x :=
    g4d_deltaX_p435162 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hDp4 : deltaX (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2) = deltaXY x :=
    g4d_deltaX_p516243 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hDp5 : deltaX (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) = deltaXY x :=
    g4d_deltaX_p615342 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  simp only [deltaY, dXPartY_eq_dX4_3, zero_mul, add_zero, hDp1, hDp2, hDp3, hDp4, hDp5]
  rw [show deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) = deltaXY x from rfl]
  rw [hschlafli4]
  cases cfg.hasBump <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
    (field_simp [hsD_ne, hy0_ne, hy1_ne, hy2_ne, hy3_ne, hy4_ne, hy5_ne, hUa_ne, hUb_ne]
     try (simp only [← sq] at hUa_ne hUb_ne; field_simp [hUa_ne, hUb_ne])
     ring)

/-- Exact `HasDerivAt` of `oxGenFCfg cfg` in `y1` (`j = 0`) when `x 0 < 2 * h0` (`lmMask 0 = true`). -/
theorem oxGenFCfg_hasDerivAt_y1_lin (cfg : OxDebtCfg) (x : Fin 6 → ℝ)
    (hmask0 : cfg.lmMask 0 = true)
    (hpos : ∀ i : Fin 6, 0 < x i) (hd : 0 < deltaXY x)
    (hlm : ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (h0lt : x 0 < 2 * h0) :
    HasDerivAt (fun t => oxGenFCfg cfg (Function.update x 0 t))
      (oxDerivExtTarget .d1Lin cfg x / Real.sqrt (deltaXY x)) (x 0) := by
  have heq : (fun t => oxGenFCfg cfg (Function.update x 0 t)) =
      fun t =>
        let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
        gR * volY t (x 1) (x 2) (x 3) (x 4) (x 5)
        + (8 * mm1) * gR
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (t / 2)) + (qrToQ cfg.cB : ℝ)) * dihY t (x 1) (x 2) (x 3) (x 4) (x 5)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 1 / 2))) * dihY (x 1) (x 2) t (x 4) (x 5) (x 3)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 2 / 2))) * dihY (x 2) t (x 1) (x 5) (x 3) (x 4)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 3 / 2))) * dihY (x 3) (x 2) (x 4) t (x 5) (x 1)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 4 / 2))) * dihY (x 4) t (x 5) (x 1) (x 3) (x 2)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 5 / 2))) * dihY (x 5) t (x 4) (x 2) (x 3) (x 1)
        + (if cfg.hasBump then bump (t / 2) - bump (x 3 / 2) else 0)
        + ((qrToQ cfg.cA : ℝ) * t + (qrToQ cfg.cBb : ℝ) * (x 1 + x 2 + x 4 + x 5) + (qrToQ cfg.cC : ℝ)) := by
    funext t
    rw [oxGenFCfg_eq_sum_ext cfg (Function.update x 0 t)]
    unfold dihYPerm
    simp [Function.update]
  rw [heq]
  have hdY : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := hd
  set gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  have hv := (volY_hasDerivAt_y1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hdY).const_mul gR
  have hlm0 : HasDerivAt (fun t => lmfun (t / 2)) ((-1 / (h0 - 1)) * (1 / 2)) (x 0) :=
    g4d_hasDerivAt_lmfun_div2 (x := x 0) (g4d_lmfun_hasDerivAt_of_lt (x := x 0 / 2) (by linarith))
  have hw0 : HasDerivAt (fun t => -gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (t / 2)) + (qrToQ cfg.cB : ℝ))
      (-(gchi1R * gR)) (x 0) := by
    have h := (((hasDerivAt_const (x 0) (4 * mm1 / Real.pi)).sub (hlm0.const_mul (8 * mm2 / Real.pi))).const_mul (-gR)).add_const (qrToQ cfg.cB : ℝ)
    refine h.congr_deriv ?_
    unfold gchi1R h0; ring
  have hd0 := hw0.mul (dihY_hasDerivAt_y1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (hpos 0) hdY)
  have hd1 := (dihY_hasDerivAt_y3 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) (hpos 1) (by rw [g4d_deltaY_p231564]; exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 1 / 2)))
  have hd2 := (dihY_hasDerivAt_y2 (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) (hpos 2) (by rw [g4d_deltaY_p312645]; exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 2 / 2)))
  have hd3 := (dihY_hasDerivAt_y4 (x 3) (x 2) (x 4) (x 0) (x 5) (x 1) (hpos 3) (by rw [g4d_deltaY_p435162]; exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 3 / 2)))
  have hd4 := (dihY_hasDerivAt_y2 (x 4) (x 0) (x 5) (x 1) (x 3) (x 2) (hpos 4) (by rw [g4d_deltaY_p516243]; exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 4 / 2)))
  have hd5 := (dihY_hasDerivAt_y2 (x 5) (x 0) (x 4) (x 2) (x 3) (x 1) (hpos 5) (by rw [g4d_deltaY_p615342]; exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 5 / 2)))
  have hbmp : HasDerivAt (fun t => if cfg.hasBump then bump (t / 2) - bump (x 3 / 2) else 0)
      (if cfg.hasBump then -((x 0 * (1 / 2) - 63 / 50) * (125000 / 106929 : ℝ)) else 0) (x 0) := by
    cases cfg.hasBump
    · exact hasDerivAt_const (x 0) 0
    · simp only [ite_true]
      have hbe : (fun t : ℝ => bump (t / 2) - bump (x 3 / 2)) =
          fun t => ((x 3 * (1 / 2) - 63 / 50) * (x 3 * (1 / 2) - 63 / 50) -
                    (t * (1 / 2) - 63 / 50) * (t * (1 / 2) - 63 / 50)) * (125000 / 106929 : ℝ) := by
        funext t; unfold bump h0 hplus; ring
      rw [hbe]
      have hlin : HasDerivAt (fun t : ℝ => t * (1 / 2) - 63 / 50) (1 / 2) (x 0) := by
        simpa using ((hasDerivAt_id (x 0)).mul_const (1 / 2 : ℝ)).sub_const (63 / 50 : ℝ)
      have hsq := ((hasDerivAt_const (x 0) ((x 3 * (1 / 2) - 63 / 50) * (x 3 * (1 / 2) - 63 / 50))).sub (hlin.mul hlin)).mul_const (125000 / 106929 : ℝ)
      exact hsq.congr_deriv (by ring)
  have hlinA : HasDerivAt (fun t => (qrToQ cfg.cA : ℝ) * t + (qrToQ cfg.cBb : ℝ) * (x 1 + x 2 + x 4 + x 5) + (qrToQ cfg.cC : ℝ))
      (qrToQ cfg.cA : ℝ) (x 0) := by
    simpa using (((hasDerivAt_id (x 0)).const_mul (qrToQ cfg.cA : ℝ)).add_const ((qrToQ cfg.cBb : ℝ) * (x 1 + x 2 + x 4 + x 5))).add_const (qrToQ cfg.cC : ℝ)
  have htot := (((((((((hv.add_const ((8 * mm1) * gR)).add hd0).add hd1).add hd2).add hd3).add hd4).add hd5).add hbmp).add hlinA)
  refine htot.congr_deriv ?_
  have hsD_ne : Real.sqrt (deltaXY x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hc0 := oxDerivCoef_eq_lm_ext cfg x 0 (hlm 0)
  have hc1 := oxDerivCoef_eq_lm_ext cfg x 1 (hlm 1)
  have hc2 := oxDerivCoef_eq_lm_ext cfg x 2 (hlm 2)
  have hc3 := oxDerivCoef_eq_lm_ext cfg x 3 (hlm 3)
  have hc4 := oxDerivCoef_eq_lm_ext cfg x 4 (hlm 4)
  have hc5 := oxDerivCoef_eq_lm_ext cfg x 5 (hlm 5)
  simp only [show (0 : Fin 6) = 0 from rfl, show (1 : Fin 6) ≠ 0 by decide,
    show (2 : Fin 6) ≠ 0 by decide, show (3 : Fin 6) ≠ 0 by decide,
    show (4 : Fin 6) ≠ 0 by decide, show (5 : Fin 6) ≠ 0 by decide,
    ite_true, ite_false, add_zero] at hc0 hc1 hc2 hc3 hc4 hc5
  rw [← hc0, ← hc1, ← hc2, ← hc3, ← hc4, ← hc5]
  unfold oxDerivExtTarget oxDerivTarget oxDerivAlg1 dihYPerm
  unfold g4dDDihY1 g4dDDihY2 g4dDDihY3 g4dDDihY4 g4dDihX1 g4dDihX2 g4dDihX3 g4dDihX4
  rw [g4d_deltaX_p231564, g4d_deltaX_p312645, g4d_deltaX_p435162, g4d_deltaX_p516243, g4d_deltaX_p615342]
  rw [sqrt_4_sq_mul_ext (hpos 0), sqrt_4_sq_mul_ext (hpos 1), sqrt_4_sq_mul_ext (hpos 2),
      sqrt_4_sq_mul_ext (hpos 3), sqrt_4_sq_mul_ext (hpos 4), sqrt_4_sq_mul_ext (hpos 5)]
  have hdx1_p : g4dDX2 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = dXPartY 2 x := by
    simp only [dXPartY]; unfold g4dDX2 g4dDX3; ring
  have hdx2_p : g4dDX3 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) = dXPartY 1 x := by
    simp only [dXPartY]; unfold g4dDX2 g4dDX3; ring
  have hdx4_p : g4dDX3 (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2) = dXPartY 5 x := by
    simp only [dXPartY]; unfold g4dDX3 g4dDX6; ring
  have hdx5_p : g4dDX3 (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) = dXPartY 4 x := by
    simp only [dXPartY]; unfold g4dDX3 deltaX5; ring
  have hu1 : upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) = upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) := by unfold upsX; ring
  have hu2 : upsX (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) = upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) := by unfold upsX; ring
  have hu4 : upsX (x 4 * x 4) (x 0 * x 0) (x 2 * x 2) = upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) := by unfold upsX; ring
  have hu5 : upsX (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) = upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) := by unfold upsX; ring
  have hschlafli1 :
      dXPartY 3 x * deltaXY x + x 0 * x 0 * dXPartY 3 x * dXPartY 0 x -
        2 * (x 0 * x 0) * deltaXY x * (-2 * (x 0 * x 0) + x 1 * x 1 + x 2 * x 2 - 2 * (x 3 * x 3) + x 4 * x 4 + x 5 * x 5) =
      -((x 3 * x 3) * (upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) * upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
        - (x 1 * x 1 * dXPartY 2 x + x 5 * x 5 * dXPartY 4 x) * upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)
        - (x 2 * x 2 * dXPartY 1 x + x 4 * x 4 * dXPartY 5 x) * upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) := by
    simp only [dXPartY]; unfold deltaXY upsX deltaX deltaX4 deltaX5 g4dDX1 g4dDX2 g4dDX3 g4dDX6; ring
  rw [hdx1_p, hdx2_p, hdx4_p, hdx5_p, hu1, hu2, hu4, hu5]
  have hy0_ne : x 0 ≠ 0 := ne_of_gt (hpos 0)
  have hy1_ne : x 1 ≠ 0 := ne_of_gt (hpos 1)
  have hy2_ne : x 2 ≠ 0 := ne_of_gt (hpos 2)
  have hy3_ne : x 3 ≠ 0 := ne_of_gt (hpos 3)
  have hy4_ne : x 4 ≠ 0 := ne_of_gt (hpos 4)
  have hy5_ne : x 5 ≠ 0 := ne_of_gt (hpos 5)
  have hE := g4d_ups_delta (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hEpos : 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) * upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) := by
    have hsq := sq_nonneg (deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5))
    have hx0sq : 0 < x 0 * x 0 := mul_pos (hpos 0) (hpos 0)
    have hd0p : 0 < deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := hd
    nlinarith
  have hUb_ne : upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt hEpos)).1
  have hUa_ne : upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt hEpos)).2
  have hd0_eq : g4dDX1 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) = dXPartY 0 x := rfl
  have hDp1 : deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = deltaXY x :=
    g4d_deltaX_p231564 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hDp2 : deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) = deltaXY x :=
    g4d_deltaX_p312645 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hDp3 : deltaX (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) = deltaXY x :=
    g4d_deltaX_p435162 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hDp4 : deltaX (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2) = deltaXY x :=
    g4d_deltaX_p516243 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  have hDp5 : deltaX (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) = deltaXY x :=
    g4d_deltaX_p615342 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  simp only [deltaY, dXPartY_eq_dX4_3, hd0_eq, zero_mul, add_zero, hDp1, hDp2, hDp3, hDp4, hDp5]
  rw [show deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) = deltaXY x from rfl]
  rw [hschlafli1]
  cases cfg.hasBump <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
    (field_simp [hsD_ne, hy0_ne, hy1_ne, hy2_ne, hy3_ne, hy4_ne, hy5_ne, hUa_ne, hUb_ne]
     try (simp only [← sq] at hUa_ne hUb_ne; field_simp [hUa_ne, hUb_ne])
     ring)

/-! ## 4. Compositional `FoldI` Evaluation & Vocabulary for `mkOxDerivExtNodes` -/

private theorem idxGetG_of_prefix_ext {β : Type} (m acc : List β) (k : Nat) (hk : k < m.length) :
    idxGetG (m ++ acc) (acc.length + k) = nthOptG m (m.length - 1 - k) := by
  unfold idxGetG
  have h1 : (m ++ acc).length - 1 - (acc.length + k) = m.length - 1 - k := by
    simp only [List.length_append]; omega
  rw [h1]
  have hlt : m.length - 1 - k < m.length := by omega
  clear hk h1
  revert hlt
  generalize m.length - 1 - k = idx
  induction m generalizing idx with
  | nil => intro hlt; cases hlt
  | cons a t ih =>
    intro hlt
    cases idx with
    | zero => rfl
    | succ j =>
      simp only [List.cons_append, nthOptG]
      exact ih j (by simpa using hlt)

private theorem foldI_suffix {n : Nat} {β : Type} {step : List β → OxI.NNode n → Option β}
    (l : List (OxI.NNode n)) :
    ∀ (acc acc' : List β), FoldI step l acc = some acc' →
      ∃ more : List β, acc' = more ++ acc ∧ more.length = l.length := by
  induction l with
  | nil =>
      intro acc acc' h
      simp only [FoldI, Option.some.injEq] at h
      exact ⟨[], by simpa using h.symm, rfl⟩
  | cons nd rest ih =>
      intro acc acc' h
      unfold FoldI at h
      cases hst : step acc nd with
      | none => simp [hst] at h
      | some v =>
          simp only [hst] at h
          obtain ⟨more, hm, hlen⟩ := ih (v :: acc) acc' h
          refine ⟨more ++ [v], ?_, by simp [hlen]⟩
          rw [hm]; simp [List.append_assoc]

private theorem foldI_split {n : Nat} {β : Type} {step : List β → OxI.NNode n → Option β}
    (l1 l2 : List (OxI.NNode n)) :
    ∀ (acc acc2 : List β), FoldI step (l1 ++ l2) acc = some acc2 →
      ∃ acc1, FoldI step l1 acc = some acc1 ∧ FoldI step l2 acc1 = some acc2 := by
  induction l1 with
  | nil =>
      intro acc acc2 h
      exact ⟨acc, rfl, h⟩
  | cons nd rest ih =>
      intro acc acc2 h
      simp only [List.cons_append] at h
      unfold FoldI at h
      cases hst : step acc nd with
      | none => simp [hst] at h
      | some v =>
          simp only [hst] at h
          obtain ⟨acc1, h1, h2⟩ := ih (v :: acc) acc2 h
          exact ⟨acc1, by unfold FoldI; simp [hst, h1], h2⟩

/-- Extra prelude slots (`12 = 0`, `43 = pi/2`) not projected by `DerivPreludeInv`. -/
private theorem fold_derivPrelude_extra (s0 s1 s2 s3 : OxI.QR) :
    ∃ acc0 : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalOxFunI (derivPreludeNodes true s0 s1 s2 s3) [] = some acc0 ∧
      acc0.length = 49 ∧
      idxGetG acc0 12 = some (fun _ => (0 : ℝ)) ∧
      idxGetG acc0 43 = some (fun _ => Real.pi / 2) := by
  unfold derivPreludeNodes mk2 mkc mks mk7
  dsimp only [ite_true, FoldI, evalOxFunI, evalOxFun, tNNode, tQR,
    idxGetG, nthOptG, List.length_cons, List.length_nil]
  refine ⟨_, rfl, rfl, ?_, ?_⟩
  · exact congrArg some (funext fun _ => by norm_num [QR.toQ])
  · rfl

/-- Extract `DxAllInv true`, exact length, and prelude slots `12` (`0`) & `43` (`pi/2`)
from `FoldI evalOxFunI (mkOxDerivNodes mode cfg ...)` for `mode = .d4Full` or `mode = .d1`. -/
private theorem mkOxDerivNodes_inv {mode : OxDerivMode} (hns : (mode != .d4Alg) = true)
    (cfg : OxDebtCfg) (s0 s1 s2 s3 : OxI.QR) (acc : List ((Fin 6 → ℝ) → ℝ))
    (hfold : FoldI evalOxFunI (mkOxDerivNodes mode cfg s0 s1 s2 s3) [] = some acc) :
    DxAllInv true acc ∧ acc.length = (mkOxDerivNodes mode cfg s0 s1 s2 s3).length ∧
    idxGetG acc 12 = some (fun _ => (0 : ℝ)) ∧ idxGetG acc 43 = some (fun _ => Real.pi / 2) := by
  obtain ⟨acc0, hf0, hl0, hp0⟩ := fold_derivPrelude true s0 s1 s2 s3
  obtain ⟨acc0', hf0', _, hc0', hpi2'⟩ := fold_derivPrelude_extra s0 s1 s2 s3
  have heq0 : acc0' = acc0 := Option.some.inj (hf0'.symm.trans hf0)
  subst heq0
  obtain ⟨acc1, hf1, hl1, hdx1⟩ := fold_dxAll hp0 hl0
  obtain ⟨more1, hm1, _⟩ := foldI_suffix dxAllNodes acc0' acc1 hf1
  have hpre01 : FoldI evalOxFunI (derivPreludeNodes true s0 s1 s2 s3 ++ dxAllNodes) [] = some acc1 :=
    fold_append_chain hf0 hf1
  obtain ⟨moreAll, hmAll, hlAll⟩ := foldI_suffix (mkOxDerivNodes mode cfg s0 s1 s2 s3) [] acc hfold
  have hlen : acc.length = (mkOxDerivNodes mode cfg s0 s1 s2 s3).length := by
    rw [hmAll]; simp [hlAll]
  have hpre_split : ∃ tail, mkOxDerivNodes mode cfg s0 s1 s2 s3 =
      (derivPreludeNodes true s0 s1 s2 s3 ++ dxAllNodes) ++ tail := by
    cases mode with
    | d4Alg => simp at hns
    | d4Full | d1 | d2 =>
        unfold mkOxDerivNodes
        simp only [List.append_assoc]
        exact ⟨_, rfl⟩
  obtain ⟨tail, htail_eq⟩ := hpre_split
  rw [htail_eq] at hfold
  obtain ⟨acc1', hf1', hftail⟩ := foldI_split (derivPreludeNodes true s0 s1 s2 s3 ++ dxAllNodes) tail [] acc hfold
  have heq1 : acc1' = acc1 := Option.some.inj (hf1'.symm.trans hpre01)
  subst heq1
  obtain ⟨moreT, hmT, _⟩ := foldI_suffix tail acc1' acc hftail
  rw [hmT]
  refine ⟨hdx1.append moreT, by rw [← hmT]; exact hlen, ?_, ?_⟩
  · rw [idxGetG_append moreT acc1' 12 (by omega), hm1, idxGetG_append more1 acc0' 12 (by omega)]; exact hc0'
  · rw [idxGetG_append moreT acc1' 43 (by omega), hm1, idxGetG_append more1 acc0' 43 (by omega)]; exact hpi2'

/-- Master evaluation theorem for `mkOxDerivExtNodes` (both `.d4Lin` and `.d1Lin`)! -/
theorem mkOxDerivExtNodes_eval {cfg : OxDebtCfg} {root : CBox6} (hroot : DerivRootCond cfg root)
    (mode : OxDerivExtMode) (s0 s1 s2 s3 : OxI.QR) :
    ∃ (f : (Fin 6 → ℝ) → ℝ) (rest : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI (mkOxDerivExtNodes mode cfg s0 s1 s2 s3) [] = some (f :: rest) ∧
      (∀ x, (tBox root).mem x → f x = oxDerivExtTarget mode cfg x) := by
  set gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  have hqG : ((tQR (if cfg.gHalf then (⟨1, 1⟩ : OxI.QR) else ⟨1, 0⟩)).toQ : ℝ) = gR := by
    cases hg : cfg.gHalf <;> (dsimp only [gR]; simp only [hg, Bool.false_eq_true, ite_false, ite_true]; rw [tQR_mk]; norm_num [QR.toQ])
  cases mode with
  | d4Lin =>
    obtain ⟨fBase, restBase, hfBase, heqBase⟩ := mkOxDerivNodes_eval hroot .d4Full (fun hm => by cases hm) s0 s1 s2 s3
    set accA := fBase :: restBase
    obtain ⟨hdxA, hlA, hc0A, hpi2A⟩ := mkOxDerivNodes_inv (mode := .d4Full) rfl cfg s0 s1 s2 s3 accA hfBase
    set t := (mkOxDerivNodes .d4Full cfg s0 s1 s2 s3).length
    have ht : t = accA.length := hlA.symm
    have ht_pos : 1 ≤ accA.length := by simp [accA]
    have hidxBase : idxGetG accA (t - 1) = some fBase := by
      have h : t - 1 = restBase.length := by simp [accA] at ht; omega
      rw [h]; exact idxGetG_cons_top fBase restBase
    let q0 : (Fin 6 → ℝ) → ℝ := fun _ => gR
    let q1 : (Fin 6 → ℝ) → ℝ := fun _ => gchi1R * gR
    let q2 : (Fin 6 → ℝ) → ℝ := fun x => 0 - dXPartY 0 x
    let q3 : (Fin 6 → ℝ) → ℝ := fun x => x 3 * (Real.sqrt (deltaXY x) * 2)
    let q4 : (Fin 6 → ℝ) → ℝ := fun x => (q3 x)⁻¹
    let q5 : (Fin 6 → ℝ) → ℝ := fun x => q2 x * q4 x
    let q6 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (q5 x)
    let q7 : (Fin 6 → ℝ) → ℝ := fun x => Real.pi / 2 + q6 x
    let q8 : (Fin 6 → ℝ) → ℝ := fun x => q7 x * q1 x
    let q9 : (Fin 6 → ℝ) → ℝ := fun x => q8 x * Real.sqrt (deltaXY x)
    let q10 : (Fin 6 → ℝ) → ℝ := fun x => fBase x - q9 x
    have s0' : evalOxFunI accA (mkc (if cfg.gHalf then ⟨1, 1⟩ else ⟨1, 0⟩)) = some q0 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mkc]; rw [hqG]; rfl
    have s1' : evalOxFunI ([q0] ++ accA) (mk2 4 47 t) = some q1 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_append _ accA 47 (by have := hdxA.hlen; omega), hdxA.pre.hGchi1,
          ht, show accA.length = accA.length + 0 from rfl, idxGetG_of_prefix_ext _ accA 0 (by simp)]; rfl
    have s2' : evalOxFunI ([q1, q0] ++ accA) (mk2 3 12 57) = some q2 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_append _ accA 12 (by have := hdxA.hlen; omega), hc0A,
          idxGetG_append _ accA 57 (by have := hdxA.hlen; omega), hdxA.hdx0]; rfl
    have s3' : evalOxFunI ([q2, q1, q0] ++ accA) (mk2 4 3 48) = some q3 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_append _ accA 3 (by have := hdxA.hlen; omega),
          show idxGetG accA 3 = some (fun x => x 3) from hdxA.pre.hy 3,
          idxGetG_append _ accA 48 (by have := hdxA.hlen; omega), hdxA.pre.h2SqrtD]; rfl
    have s4' : evalOxFunI ([q3, q2, q1, q0] ++ accA) (mk2 5 (t + 3) 0) = some q4 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [ht, idxGetG_of_prefix_ext _ accA 3 (by simp)]; rfl
    have s5' : evalOxFunI ([q4, q3, q2, q1, q0] ++ accA) (mk2 4 (t + 2) (t + 4)) = some q5 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [ht, idxGetG_of_prefix_ext _ accA 2 (by simp), idxGetG_of_prefix_ext _ accA 4 (by simp)]; rfl
    have s6' : evalOxFunI ([q5, q4, q3, q2, q1, q0] ++ accA) (mk2 11 (t + 5) 0) = some q6 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [ht, idxGetG_of_prefix_ext _ accA 5 (by simp)]; rfl
    have s7' : evalOxFunI ([q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 2 43 (t + 6)) = some q7 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_append _ accA 43 (by have := hdxA.hlen; omega), hpi2A,
          ht, idxGetG_of_prefix_ext _ accA 6 (by simp)]; rfl
    have s8' : evalOxFunI ([q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 4 (t + 7) (t + 1)) = some q8 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [ht, idxGetG_of_prefix_ext _ accA 7 (by simp), idxGetG_of_prefix_ext _ accA 1 (by simp)]; rfl
    have s9' : evalOxFunI ([q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 4 (t + 8) 38) = some q9 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [ht, idxGetG_of_prefix_ext _ accA 8 (by simp),
          idxGetG_append _ accA 38 (by have := hdxA.hlen; omega), hdxA.pre.hsqrtD]; rfl
    have s10' : evalOxFunI ([q9, q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 3 (t - 1) (t + 9)) = some q10 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_append _ accA (t - 1) (by omega), hidxBase,
          ht, idxGetG_of_prefix_ext _ accA 9 (by simp)]; rfl
    refine ⟨q10, [q9, q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA, ?_, ?_⟩
    · unfold mkOxDerivExtNodes; dsimp only
      exact fold_append_chain hfBase
        (fold_cons_eq s0' (fold_cons_eq s1' (fold_cons_eq s2' (fold_cons_eq s3'
          (fold_cons_eq s4' (fold_cons_eq s5' (fold_cons_eq s6' (fold_cons_eq s7'
            (fold_cons_eq s8' (fold_cons_eq s9' (fold_cons_eq s10' rfl)))))))))))
    · intro x hx
      have hD : 0 < deltaXY x := by unfold deltaXY; linarith [hroot.delta_ge50 x hx]
      have hy3 : 0 < x 3 := hroot.coord_pos x hx 3
      have hq7 : q7 x = dihYPerm 3 x := by
        dsimp only [q7, q6, q5, q4, q3, q2]
        unfold dihYPerm
        rw [Kepler.Text.OxAtanBridge.dihY_eq_atn hy3 (by rw [g4d_deltaX_p435162]; exact hD),
            g4d_deltaX_p435162, dXPartY_eq_dX4_0, sqrt_4_sq_mul_ext hy3]
        have harg : (0 - dXPartY 0 x) * (x 3 * (Real.sqrt (deltaXY x) * 2))⁻¹ =
            -(dXPartY 0 x) / (2 * x 3 * Real.sqrt (deltaXY x)) := by
          rw [div_eq_mul_inv]; ring_nf
        rw [harg]; rfl
      unfold oxDerivExtTarget
      dsimp only [q10, q9, q8, q1]
      rw [heqBase x hx, hq7]
  | d1Lin =>
    obtain ⟨fBase, restBase, hfBase, heqBase⟩ := mkOxDerivNodes_eval hroot .d1 (fun hm => by cases hm) s0 s1 s2 s3
    set accA := fBase :: restBase
    obtain ⟨hdxA, hlA, hc0A, hpi2A⟩ := mkOxDerivNodes_inv (mode := .d1) rfl cfg s0 s1 s2 s3 accA hfBase
    set t := (mkOxDerivNodes .d1 cfg s0 s1 s2 s3).length
    have ht : t = accA.length := hlA.symm
    have ht_pos : 1 ≤ accA.length := by simp [accA]
    have hidxBase : idxGetG accA (t - 1) = some fBase := by
      have h : t - 1 = restBase.length := by simp [accA] at ht; omega
      rw [h]; exact idxGetG_cons_top fBase restBase
    let q0 : (Fin 6 → ℝ) → ℝ := fun _ => gR
    let q1 : (Fin 6 → ℝ) → ℝ := fun _ => gchi1R * gR
    let q2 : (Fin 6 → ℝ) → ℝ := fun x => 0 - dXPartY 3 x
    let q3 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * (Real.sqrt (deltaXY x) * 2)
    let q4 : (Fin 6 → ℝ) → ℝ := fun x => (q3 x)⁻¹
    let q5 : (Fin 6 → ℝ) → ℝ := fun x => q2 x * q4 x
    let q6 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (q5 x)
    let q7 : (Fin 6 → ℝ) → ℝ := fun x => Real.pi / 2 + q6 x
    let q8 : (Fin 6 → ℝ) → ℝ := fun x => q7 x * q1 x
    let q9 : (Fin 6 → ℝ) → ℝ := fun x => q8 x * Real.sqrt (deltaXY x)
    let q10 : (Fin 6 → ℝ) → ℝ := fun x => fBase x - q9 x
    have s0' : evalOxFunI accA (mkc (if cfg.gHalf then ⟨1, 1⟩ else ⟨1, 0⟩)) = some q0 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mkc]; rw [hqG]; rfl
    have s1' : evalOxFunI ([q0] ++ accA) (mk2 4 47 t) = some q1 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_append _ accA 47 (by have := hdxA.hlen; omega), hdxA.pre.hGchi1,
          ht, show accA.length = accA.length + 0 from rfl, idxGetG_of_prefix_ext _ accA 0 (by simp)]; rfl
    have s2' : evalOxFunI ([q1, q0] ++ accA) (mk2 3 12 84) = some q2 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_append _ accA 12 (by have := hdxA.hlen; omega), hc0A,
          idxGetG_append _ accA 84 (by have := hdxA.hlen; omega), hdxA.hdx3]; rfl
    have s3' : evalOxFunI ([q2, q1, q0] ++ accA) (mk2 4 0 48) = some q3 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_append _ accA 0 (by have := hdxA.hlen; omega),
          show idxGetG accA 0 = some (fun x => x 0) from hdxA.pre.hy 0,
          idxGetG_append _ accA 48 (by have := hdxA.hlen; omega), hdxA.pre.h2SqrtD]; rfl
    have s4' : evalOxFunI ([q3, q2, q1, q0] ++ accA) (mk2 5 (t + 3) 0) = some q4 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [ht, idxGetG_of_prefix_ext _ accA 3 (by simp)]; rfl
    have s5' : evalOxFunI ([q4, q3, q2, q1, q0] ++ accA) (mk2 4 (t + 2) (t + 4)) = some q5 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [ht, idxGetG_of_prefix_ext _ accA 2 (by simp), idxGetG_of_prefix_ext _ accA 4 (by simp)]; rfl
    have s6' : evalOxFunI ([q5, q4, q3, q2, q1, q0] ++ accA) (mk2 11 (t + 5) 0) = some q6 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [ht, idxGetG_of_prefix_ext _ accA 5 (by simp)]; rfl
    have s7' : evalOxFunI ([q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 2 43 (t + 6)) = some q7 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_append _ accA 43 (by have := hdxA.hlen; omega), hpi2A,
          ht, idxGetG_of_prefix_ext _ accA 6 (by simp)]; rfl
    have s8' : evalOxFunI ([q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 4 (t + 7) (t + 1)) = some q8 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [ht, idxGetG_of_prefix_ext _ accA 7 (by simp), idxGetG_of_prefix_ext _ accA 1 (by simp)]; rfl
    have s9' : evalOxFunI ([q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 4 (t + 8) 38) = some q9 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [ht, idxGetG_of_prefix_ext _ accA 8 (by simp),
          idxGetG_append _ accA 38 (by have := hdxA.hlen; omega), hdxA.pre.hsqrtD]; rfl
    have s10' : evalOxFunI ([q9, q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 3 (t - 1) (t + 9)) = some q10 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_append _ accA (t - 1) (by omega), hidxBase,
          ht, idxGetG_of_prefix_ext _ accA 9 (by simp)]; rfl
    refine ⟨q10, [q9, q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA, ?_, ?_⟩
    · unfold mkOxDerivExtNodes; dsimp only
      exact fold_append_chain hfBase
        (fold_cons_eq s0' (fold_cons_eq s1' (fold_cons_eq s2' (fold_cons_eq s3'
          (fold_cons_eq s4' (fold_cons_eq s5' (fold_cons_eq s6' (fold_cons_eq s7'
            (fold_cons_eq s8' (fold_cons_eq s9' (fold_cons_eq s10' rfl)))))))))))
    · intro x hx
      have hD : 0 < deltaXY x := by unfold deltaXY; linarith [hroot.delta_ge50 x hx]
      have hy0 : 0 < x 0 := hroot.coord_pos x hx 0
      have hq7 : q7 x = dihYPerm 0 x := by
        dsimp only [q7, q6, q5, q4, q3, q2]
        unfold dihYPerm
        rw [Kepler.Text.OxAtanBridge.dihY_eq_atn hy0 hD, dXPartY_eq_dX4_3, sqrt_4_sq_mul_ext hy0]
        have harg : (0 - dXPartY 3 x) * (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹ =
            -(dXPartY 3 x) / (2 * x 0 * Real.sqrt (deltaXY x)) := by
          rw [div_eq_mul_inv]; ring_nf
        rw [harg]; rfl
      unfold oxDerivExtTarget
      dsimp only [q10, q9, q8, q1]
      rw [heqBase x hx, hq7]

theorem mkOxDerivExtNodes_vocab (mode : OxDerivExtMode) (cfg : OxDebtCfg) (s0 s1 s2 s3 : OxI.QR) :
    ∀ nd ∈ mkOxDerivExtNodes mode cfg s0 s1 s2 s3, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd hnd
  cases mode <;> (
    unfold mkOxDerivExtNodes at hnd; dsimp only at hnd; simp only [List.mem_append] at hnd
    rcases hnd with hbase | htail
    · exact mkOxDerivNodes_vocab _ cfg s0 s1 s2 s3 nd hbase
    · simp [mk2, mkc] at htail
      rcases htail with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide))

/-! ## 5. Soundness of `checkDerivExtBatch` & One-Shot V4 Positivity + MVT Pinning -/

private noncomputable def mkDerivExtCtx (mode : OxDerivExtMode) (cfg : OxDebtCfg) (lf : CompactLeaf)
    (hv : boxValidB lf.lo lf.hi = true) : NLCtx (tNLICert (mkOxDerivExtCert mode cfg lf)) := by
  have hle : ∀ i : Fin 6, qrToQ (lf.lo i) ≤ qrToQ (lf.hi i) := fun i =>
    (toQ_le _ _).mp (by simpa only [c_QR_le] using List.all_eq_true.mp hv i (List.mem_finRange i))
  refine Kepler.Text.TaylorCert.NliKit.mkCtx (tNLICert (mkOxDerivExtCert mode cfg lf)) ?_ ?_ ?_ ?_
  · intro i; simp only [tNLICert_lo, tNLICert_cq, mkOxDerivExtCert]
    rw [show (tQR (qrMid (lf.lo i) (lf.hi i))).toQ = qrToQ (qrMid (lf.lo i) (lf.hi i)) from rfl, qrMid_toQ]
    have := hle i; exact_mod_cast (show qrToQ (lf.lo i) ≤ (qrToQ (lf.lo i) + qrToQ (lf.hi i)) / 2 by linarith)
  · intro i; simp only [tNLICert_hi, tNLICert_cq, mkOxDerivExtCert]
    rw [show (tQR (qrMid (lf.lo i) (lf.hi i))).toQ = qrToQ (qrMid (lf.lo i) (lf.hi i)) from rfl, qrMid_toQ]
    have := hle i; exact_mod_cast (show (qrToQ (lf.lo i) + qrToQ (lf.hi i)) / 2 ≤ qrToQ (lf.hi i) by linarith)
  · intro i; simp only [tNLICert_lo, tNLICert_cq, tNLICert_wq, mkOxDerivExtCert]
    rw [show (tQR (qrMid (lf.lo i) (lf.hi i))).toQ = qrToQ (qrMid (lf.lo i) (lf.hi i)) from rfl,
        show (tQR (qrRad (lf.lo i) (lf.hi i))).toQ = qrToQ (qrRad (lf.lo i) (lf.hi i)) from rfl,
        qrMid_toQ, qrRad_toQ]
    push_cast; linarith
  · intro i; simp only [tNLICert_hi, tNLICert_cq, tNLICert_wq, mkOxDerivExtCert]
    rw [show (tQR (qrMid (lf.lo i) (lf.hi i))).toQ = qrToQ (qrMid (lf.lo i) (lf.hi i)) from rfl,
        show (tQR (qrRad (lf.lo i) (lf.hi i))).toQ = qrToQ (qrRad (lf.lo i) (lf.hi i)) from rfl,
        qrMid_toQ, qrRad_toQ]
    push_cast; linarith

private theorem derivExt_wq_nonneg (mode : OxDerivExtMode) (cfg : OxDebtCfg) (lf : CompactLeaf)
    (hv : boxValidB lf.lo lf.hi = true) (i : Fin 6) :
    0 ≤ ((tNLICert (mkOxDerivExtCert mode cfg lf)).wq i).toQ := by
  have hle : qrToQ (lf.lo i) ≤ qrToQ (lf.hi i) :=
    (toQ_le _ _).mp (by simpa only [c_QR_le] using List.all_eq_true.mp hv i (List.mem_finRange i))
  simp only [tNLICert_wq, mkOxDerivExtCert]
  rw [show (tQR (qrRad (lf.lo i) (lf.hi i))).toQ = qrToQ (qrRad (lf.lo i) (lf.hi i)) from rfl, qrRad_toQ]
  linarith

private theorem derivExt_wp_le (mode : OxDerivExtMode) (cfg : OxDebtCfg) (lf : CompactLeaf) (i : Fin 6) :
    ((tNLICert (mkOxDerivExtCert mode cfg lf)).wq i).toQ ≤ (tWP (wpOfLeaf lf) i).toQ := by
  simp only [tNLICert_wq, mkOxDerivExtCert, tWP, wpOfLeaf, Kepler.Nli.Engines.OxCompact.c_packQRup]
  exact packQRup_le _

theorem checkDerivExtLeaf_sound {mode : OxDerivExtMode} {cfg : OxDebtCfg} {root : CBox6}
    (hroot : DerivRootCond cfg root)
    {lf : CompactLeaf} (hchk : checkDerivExtLeaf mode cfg root lf = true) :
    ∀ x, (tBox (CBox6.mk lf.lo lf.hi)).mem x → 0 < oxDerivExtTarget mode cfg x := by
  unfold checkDerivExtLeaf at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hsub, hval⟩, hpack⟩ := hchk
  obtain ⟨ff, fs, hfoldF, heqF⟩ := mkOxDerivExtNodes_eval hroot mode lf.s0 lf.s1 lf.s2 lf.s3
  have hpos := pCheckFuseSymK2S_pos
    (cert := mkOxDerivExtCert mode cfg lf) (ctx := mkDerivExtCtx mode cfg lf hval) (wp := wpOfLeaf lf)
    (derivExt_wp_le mode cfg lf) (derivExt_wq_nonneg mode cfg lf hval)
    (mkOxDerivExtNodes_vocab mode cfg lf.s0 lf.s1 lf.s2 lf.s3) hfoldF hpack
  intro x hx
  have hxr : (tBox root).mem x := boxSubB_mem hsub hx
  rw [← heqF x hxr]
  exact hpos x hx

theorem checkDerivExtBatch_sound {mode : OxDerivExtMode} {cfg : OxDebtCfg} {root : CBox6}
    (hroot : DerivRootCond cfg root)
    {leaves : List CompactLeaf} (hbatch : checkDerivExtBatch mode cfg root leaves = true) :
    ∀ lf ∈ leaves, ∀ x, (tBox (CBox6.mk lf.lo lf.hi)).mem x → 0 < oxDerivExtTarget mode cfg x :=
  fun lf hlf => checkDerivExtLeaf_sound hroot (List.all_eq_true.mp hbatch lf hlf)

/-- One-shot V4-symmetric positivity for `.d4Lin` and `.d1Lin`! -/
theorem oxDerivExtV4_pos_of_compact (mode : OxDerivExtMode)
    (cfg : OxDebtCfg) (root : CBox6)
    (hlm_w : cfg.lmMask 1 = cfg.lmMask 2 ∧ cfg.lmMask 1 = cfg.lmMask 4 ∧ cfg.lmMask 1 = cfg.lmMask 5)
    (batches : List (List CompactLeaf)) (tree : CompactTree)
    (hrootB : checkDerivRootB cfg root = true)
    (hbatches : ∀ b ∈ batches, checkDerivExtBatch mode cfg root b = true)
    (htree : checkCompactTree ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) root tree = true) :
    ∀ x, (tBox root).mem x → 0 < oxDerivExtTarget mode cfg x := by
  have hroot := derivRootCond_of_checkDerivRootB cfg root hrootB
  have hperm := oxDerivExtTarget_perm mode cfg hlm_w
  have hcert : ∀ idx (h : idx < ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray).size),
      ∀ x, (tBox (((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray)[idx])).mem x →
        0 < oxDerivExtTarget mode cfg x := by
    intro idx hlt x hx
    have hmem : ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray)[idx] ∈
        batches.flatten.map (fun lf => CBox6.mk lf.lo lf.hi) := by simp
    obtain ⟨lf, hlf_flat, hbox_eq⟩ := List.mem_map.mp hmem
    obtain ⟨b, hb_mem, hlf_b⟩ := List.mem_flatten.mp hlf_flat
    rw [← hbox_eq] at hx
    exact checkDerivExtBatch_sound hroot (hbatches b hb_mem) lf hlf_b x hx
  exact checkCompactTree_sound_gen _ hperm _ hcert tree root htree

/-- **PIN `y4` (`j = 3`) TO `root.lo 3` IN LINEAR `lmfun` REGION (`lmMask 3 = true`)**! -/
theorem oxDebt_pin_y4_lin (cfg : OxDebtCfg) (root : CBox6)
    (hroot : DerivRootCond cfg root) (hmask3 : cfg.lmMask 3 = true)
    (hd4 : ∀ x, (tBox root).mem x → 0 < oxDerivExtTarget .d4Lin cfg x)
    (hface : ∀ x, (tBox (pinLoBox root 3)).mem x → 0 < oxGenFCfg cfg x) :
    ∀ x, (tBox root).mem x → 0 < oxGenFCfg cfg x := by
  intro x hx
  set a : ℝ := (qrToQ (root.lo 3) : ℝ)
  have hax : a ≤ x 3 := (hx 3).1
  have hmem_t : ∀ t ∈ Set.Icc a (x 3), (tBox root).mem (Function.update x 3 t) := by
    intro t ht i
    by_cases hi : i = 3
    · subst hi; simp only [Function.update_self, tBox]
      exact ⟨ht.1, le_trans ht.2 (hx 3).2⟩
    · simp only [Function.update_of_ne hi]; exact hx i
  have hle : oxGenFCfg cfg (Function.update x 3 a) ≤ oxGenFCfg cfg (Function.update x 3 (x 3)) := by
    refine ox_mvt_coord_le_ext cfg x 3 hax ?_ ?_
    · intro t ht
      have hmt := hmem_t t ht
      have hupd : (fun s => oxGenFCfg cfg (Function.update x 3 s)) =
          (fun s => oxGenFCfg cfg (Function.update (Function.update x 3 t) 3 s)) := by
        funext s; simp [Function.update_idem]
      rw [hupd]
      have hD : 0 < deltaXY (Function.update x 3 t) := by
        unfold deltaXY; linarith [hroot.delta_ge50 _ hmt]
      simpa only [Function.update_self] using
        continuousAt_oxGenFCfg_coord_ext cfg (Function.update x 3 t) 3 (hroot.coord_pos _ hmt) hD
    · intro t ht
      have hmt := hmem_t t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hupd : (fun s => oxGenFCfg cfg (Function.update x 3 s)) =
          (fun s => oxGenFCfg cfg (Function.update (Function.update x 3 t) 3 s)) := by
        funext s; simp [Function.update_idem]
      rw [hupd]
      have hD : 0 < deltaXY (Function.update x 3 t) := by
        unfold deltaXY; linarith [hroot.delta_ge50 _ hmt]
      have hx3_le : x 3 ≤ 2 * h0 := by
        have hlm3 := hroot.lm_ok x hx 3
        simp only [hmask3, ite_true] at hlm3
        exact hlm3
      have h3lt : Function.update x 3 t 3 < 2 * h0 := by
        simp only [Function.update_self]; linarith [ht.2, hx3_le]
      have hdv := oxGenFCfg_hasDerivAt_y4_lin cfg (Function.update x 3 t) hmask3
        (hroot.coord_pos _ hmt) hD (hroot.lm_ok _ hmt) h3lt
      refine ⟨_, by simpa only [Function.update_self] using hdv, ?_⟩
      exact div_nonneg (le_of_lt (hd4 _ hmt)) (Real.sqrt_nonneg _)
  rw [Function.update_eq_self] at hle
  have hface_mem : (tBox (pinLoBox root 3)).mem (Function.update x 3 a) := by
    intro i; by_cases hi : i = 3
    · subst hi; simp [tBox, pinLoBox, a]
    · simp [tBox, pinLoBox, hi, Function.update_of_ne hi]; exact hx i
  exact lt_of_lt_of_le (hface _ hface_mem) hle

/-- **PIN `y1` (`j = 0`) TO `root.lo 0` IN LINEAR `lmfun` REGION (`lmMask 0 = true`)**! -/
theorem oxDebt_pin_y1_lin (cfg : OxDebtCfg) (root : CBox6)
    (hroot : DerivRootCond cfg root) (hmask0 : cfg.lmMask 0 = true)
    (hd1 : ∀ x, (tBox root).mem x → 0 < oxDerivExtTarget .d1Lin cfg x)
    (hface : ∀ x, (tBox (pinLoBox root 0)).mem x → 0 < oxGenFCfg cfg x) :
    ∀ x, (tBox root).mem x → 0 < oxGenFCfg cfg x := by
  intro x hx
  set a : ℝ := (qrToQ (root.lo 0) : ℝ)
  have hax : a ≤ x 0 := (hx 0).1
  have hmem_t : ∀ t ∈ Set.Icc a (x 0), (tBox root).mem (Function.update x 0 t) := by
    intro t ht i
    by_cases hi : i = 0
    · subst hi; simp only [Function.update_self, tBox]
      exact ⟨ht.1, le_trans ht.2 (hx 0).2⟩
    · simp only [Function.update_of_ne hi]; exact hx i
  have hle : oxGenFCfg cfg (Function.update x 0 a) ≤ oxGenFCfg cfg (Function.update x 0 (x 0)) := by
    refine ox_mvt_coord_le_ext cfg x 0 hax ?_ ?_
    · intro t ht
      have hmt := hmem_t t ht
      have hupd : (fun s => oxGenFCfg cfg (Function.update x 0 s)) =
          (fun s => oxGenFCfg cfg (Function.update (Function.update x 0 t) 0 s)) := by
        funext s; simp [Function.update_idem]
      rw [hupd]
      have hD : 0 < deltaXY (Function.update x 0 t) := by
        unfold deltaXY; linarith [hroot.delta_ge50 _ hmt]
      simpa only [Function.update_self] using
        continuousAt_oxGenFCfg_coord_ext cfg (Function.update x 0 t) 0 (hroot.coord_pos _ hmt) hD
    · intro t ht
      have hmt := hmem_t t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hupd : (fun s => oxGenFCfg cfg (Function.update x 0 s)) =
          (fun s => oxGenFCfg cfg (Function.update (Function.update x 0 t) 0 s)) := by
        funext s; simp [Function.update_idem]
      rw [hupd]
      have hD : 0 < deltaXY (Function.update x 0 t) := by
        unfold deltaXY; linarith [hroot.delta_ge50 _ hmt]
      have hx0_le : x 0 ≤ 2 * h0 := by
        have hlm0 := hroot.lm_ok x hx 0
        simp only [hmask0, ite_true] at hlm0
        exact hlm0
      have h0lt : Function.update x 0 t 0 < 2 * h0 := by
        simp only [Function.update_self]; linarith [ht.2, hx0_le]
      have hdv := oxGenFCfg_hasDerivAt_y1_lin cfg (Function.update x 0 t) hmask0
        (hroot.coord_pos _ hmt) hD (hroot.lm_ok _ hmt) h0lt
      refine ⟨_, by simpa only [Function.update_self] using hdv, ?_⟩
      exact div_nonneg (le_of_lt (hd1 _ hmt)) (Real.sqrt_nonneg _)
  rw [Function.update_eq_self] at hle
  have hface_mem : (tBox (pinLoBox root 0)).mem (Function.update x 0 a) := by
    intro i; by_cases hi : i = 0
    · subst hi; simp [tBox, pinLoBox, a]
    · simp [tBox, pinLoBox, hi, Function.update_of_ne hi]; exact hx i
  exact lt_of_lt_of_le (hface _ hface_mem) hle

/-! ## 6. Genuine Kernel Negative Controls (`by decide`) -/

private def negExtRootBox : CBox6 :=
  ⟨vec6 ⟨252, 99⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
   vec6 ⟨26508, 9999⟩ ⟨246352, 99999⟩ ⟨246352, 99999⟩ ⟨246352, 99999⟩ ⟨246352, 99999⟩ ⟨246352, 99999⟩⟩

private def negExtCfg0L : OxDebtCfg :=
  ⟨false, false, vec6 false true true true true true, ⟨129913, 999999⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

private def negExtCfg6L : OxDebtCfg :=
  ⟨false, false, vec6 true true true true true true, ⟨65103, 999999⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- Negative control 1: unsplit 6D root box is strictly rejected by `checkDerivExtLeaf .d4Lin`. -/
theorem neg_d4Lin_unsplit_root_rejected :
    checkDerivExtLeaf .d4Lin negExtCfg0L negExtRootBox
      ⟨negExtRootBox.lo, negExtRootBox.hi, 0, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩ = false := by decide

/-- Negative control 2: corrupted `sqrt(Delta)` witness is strictly rejected by `checkDerivExtLeaf .d4Lin`. -/
theorem neg_d4Lin_bad_sqrt_rejected :
    checkDerivExtLeaf .d4Lin negExtCfg0L negExtRootBox
      ⟨negExtRootBox.lo, negExtRootBox.lo, 0, ⟨999, 0⟩, ⟨1000, 0⟩, ⟨999, 0⟩, ⟨1000, 0⟩⟩ = false := by decide

/-- Negative control 3: unsplit root box is strictly rejected by `checkDerivExtLeaf .d1Lin`. -/
theorem neg_d1Lin_unsplit_root_rejected :
    checkDerivExtLeaf .d1Lin negExtCfg6L negExtRootBox
      ⟨negExtRootBox.lo, negExtRootBox.hi, 0, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩ = false := by decide

/-- Negative control 4: out-of-root leaf is strictly rejected by `checkDerivExtLeaf .d1Lin`. -/
theorem neg_d1Lin_oob_leaf_rejected :
    checkDerivExtLeaf .d1Lin negExtCfg6L (pinLoBox negExtRootBox 3)
      ⟨negExtRootBox.lo, negExtRootBox.hi, 0, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩ = false := by decide

end Kepler.Nli.OxCompact.WaveB
