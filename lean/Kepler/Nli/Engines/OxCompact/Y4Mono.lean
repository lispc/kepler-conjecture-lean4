/-
Kepler.Nli.Engines.OxCompact.Y4Mono — Analytic `y4`/`y1`/`y2` Derivative Soundness, MVT Pinning,
Parameter Dominance (`B`, `cBb`), and 7-Orbit V4 Wing-Slab Reduction Bridge on `OxCompact`.

Built directly on top of `OxCompact.ShapeBank` + zero-Mathlib `OxCompact.Y4MonoCore` +
`Gamma4Deriv6` (`volY_hasDerivAt_y*`, `dihY_hasDerivAt_y*`, `g4d_lmfun_hasDerivAt_*`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
import Kepler.Nli.Engines.OxCompact.ShapeBank
import Kepler.Nli.Engines.OxCompact.Y4MonoCore
import Kepler.Text.Gamma4Deriv6

namespace Kepler.Nli.Engines.OxCompact

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero QR.toQ toQ_le)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.QitnpeaTerm (packQRup packQRup_le)
open Kepler.OxIslandBridge

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 8000000

/-! ## 1. Pure algebraic helpers, `upsX`/`deltaX4` positivity, and V4 symmetry -/

private theorem fin6_mk0 (h : 0 < 6) : (⟨0, h⟩ : Fin 6) = 0 := rfl
private theorem fin6_mk1 (h : 1 < 6) : (⟨1, h⟩ : Fin 6) = 1 := rfl
private theorem fin6_mk2 (h : 2 < 6) : (⟨2, h⟩ : Fin 6) = 2 := rfl
private theorem fin6_mk3 (h : 3 < 6) : (⟨3, h⟩ : Fin 6) = 3 := rfl
private theorem fin6_mk4 (h : 4 < 6) : (⟨4, h⟩ : Fin 6) = 4 := rfl
private theorem fin6_mk5 (h : 5 < 6) : (⟨5, h⟩ : Fin 6) = 5 := rfl

private theorem some_eq_some_of_fun {α β : Type} {f g : α → β} (h : ∀ x, f x = g x) :
    some f = some g := congrArg some (funext h)

/-- Heron identity for `upsX` at squared edge lengths. -/
theorem upsX_sq_heron (a b c : ℝ) :
    ((a + b + c) * (a + b - c)) * ((a + c - b) * (b + c - a)) =
      upsX (a * a) (b * b) (c * c) := by
  unfold upsX; ring

/-- `upsX` is strictly positive on any triple in `[2, 2.8284]`. -/
theorem upsX_pos_of_bounds {a b c : ℝ}
    (ha1 : (2 : ℝ) ≤ a) (ha2 : a ≤ 28284 / 10000)
    (hb1 : (2 : ℝ) ≤ b) (hb2 : b ≤ 28284 / 10000)
    (hc1 : (2 : ℝ) ≤ c) (hc2 : c ≤ 28284 / 10000) :
    0 < upsX (a * a) (b * b) (c * c) := by
  rw [← upsX_sq_heron]
  have h1 : 0 < a + b + c := by linarith
  have h2 : 0 < a + b - c := by linarith
  have h3 : 0 < a + c - b := by linarith
  have h4 : 0 < b + c - a := by linarith
  positivity

/-- All 6 `deltaX` partial derivatives at `(x 0^2, ..., x 5^2)` expressed as permuted `deltaX4`. -/
noncomputable def dXPartY : Nat → (Fin 6 → ℝ) → ℝ
  | 0, x => g4dDX1 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  | 1, x => g4dDX2 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  | 2, x => g4dDX3 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  | 3, x => deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  | 4, x => deltaX5 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  | _, x => g4dDX6 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)

theorem dXPartY_eq_dX4_0 (x : Fin 6 → ℝ) :
    deltaX4 (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) =
      dXPartY 0 x := by
  simp only [dXPartY]; unfold deltaX4 g4dDX1; ring

theorem dXPartY_eq_dX4_1 (x : Fin 6 → ℝ) :
    deltaX4 (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2) =
      dXPartY 1 x := by
  simp only [dXPartY]; unfold deltaX4 g4dDX2; ring

theorem dXPartY_eq_dX4_2 (x : Fin 6 → ℝ) :
    deltaX4 (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) =
      dXPartY 2 x := by
  simp only [dXPartY]; unfold deltaX4 g4dDX3; ring

theorem dXPartY_eq_dX4_3 (x : Fin 6 → ℝ) :
    deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
      dXPartY 3 x := rfl

theorem dXPartY_eq_dX4_4 (x : Fin 6 → ℝ) :
    deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) =
      dXPartY 4 x := by
  simp only [dXPartY]; unfold deltaX4 deltaX5; ring

theorem dXPartY_eq_dX4_5 (x : Fin 6 → ℝ) :
    deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) =
      dXPartY 5 x := by
  simp only [dXPartY]; unfold deltaX4 g4dDX6; ring

/-- On any Ox box with `y0 ∈ [2.463, 2.6508]`, `y3 ∈ [2.52, 2.6508]`, wings `∈ [2, 2.464]`,
`dXPartY 4 x = deltaX4(perm 1) > 0` and `dXPartY 2 x = deltaX4(perm 2) > 0`. -/
theorem dXPartY4_pos {x : Fin 6 → ℝ}
    (h0l : (2463 : ℝ) / 1000 ≤ x 0) (h0h : x 0 ≤ 26508 / 10000)
    (h1l : (2 : ℝ) ≤ x 1) (h1h : x 1 ≤ 2464 / 1000)
    (h2l : (2 : ℝ) ≤ x 2) (h2h : x 2 ≤ 2464 / 1000)
    (h3l : (252 : ℝ) / 100 ≤ x 3) (h3h : x 3 ≤ 26508 / 10000)
    (h4l : (2 : ℝ) ≤ x 4) (h4h : x 4 ≤ 2464 / 1000)
    (h5l : (2 : ℝ) ≤ x 5) (h5h : x 5 ≤ 2464 / 1000) :
    0 < dXPartY 4 x := by
  rw [← dXPartY_eq_dX4_4]
  have hfac : deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) =
      (x 0 * x 0 - x 5 * x 5) * (x 3 * x 3 - x 2 * x 2) +
      (x 1 * x 1) * (x 2 * x 2 + x 0 * x 0 + x 5 * x 5 + x 3 * x 3 - x 1 * x 1 - 2 * (x 4 * x 4)) := by
    unfold deltaX4; ring
  rw [hfac]
  have hx0l : (6066 / 1000 : ℝ) ≤ x 0 * x 0 := by nlinarith
  have hx0h : x 0 * x 0 ≤ (7027 / 1000 : ℝ) := by nlinarith
  have hx1l : (4 : ℝ) ≤ x 1 * x 1 := by nlinarith
  have hx1h : x 1 * x 1 ≤ (6072 / 1000 : ℝ) := by nlinarith
  have hx2l : (4 : ℝ) ≤ x 2 * x 2 := by nlinarith
  have hx2h : x 2 * x 2 ≤ (6072 / 1000 : ℝ) := by nlinarith
  have hx3l : (6350 / 1000 : ℝ) ≤ x 3 * x 3 := by nlinarith
  have hx3h : x 3 * x 3 ≤ (7027 / 1000 : ℝ) := by nlinarith
  have hx4h : x 4 * x 4 ≤ (6072 / 1000 : ℝ) := by nlinarith
  have hx5l : (4 : ℝ) ≤ x 5 * x 5 := by nlinarith
  have hx5h : x 5 * x 5 ≤ (6072 / 1000 : ℝ) := by nlinarith
  have hp1 : (-1 / 100 : ℝ) ≤ x 0 * x 0 - x 5 * x 5 := by linarith
  have hp2 : (0 : ℝ) ≤ x 3 * x 3 - x 2 * x 2 := by linarith
  have hp3 : x 3 * x 3 - x 2 * x 2 ≤ (31 / 10 : ℝ) := by linarith
  have hprod : (-4 / 100 : ℝ) ≤ (x 0 * x 0 - x 5 * x 5) * (x 3 * x 3 - x 2 * x 2) := by nlinarith
  have hlin : (21 / 10 : ℝ) ≤ x 2 * x 2 + x 0 * x 0 + x 5 * x 5 + x 3 * x 3 - x 1 * x 1 - 2 * (x 4 * x 4) := by linarith
  nlinarith

theorem dXPartY2_pos {x : Fin 6 → ℝ}
    (h0l : (2463 : ℝ) / 1000 ≤ x 0) (h0h : x 0 ≤ 26508 / 10000)
    (h1l : (2 : ℝ) ≤ x 1) (h1h : x 1 ≤ 2464 / 1000)
    (h2l : (2 : ℝ) ≤ x 2) (h2h : x 2 ≤ 2464 / 1000)
    (h3l : (252 : ℝ) / 100 ≤ x 3) (h3h : x 3 ≤ 26508 / 10000)
    (h4l : (2 : ℝ) ≤ x 4) (h4h : x 4 ≤ 2464 / 1000)
    (h5l : (2 : ℝ) ≤ x 5) (h5h : x 5 ≤ 2464 / 1000) :
    0 < dXPartY 2 x := by
  -- Identical by swapping (x 1 ↔ x 2, x 4 ↔ x 5)!
  let x' : Fin 6 → ℝ := fun i => match i with
    | 0 => x 0 | 1 => x 5 | 2 => x 4 | 3 => x 3 | 4 => x 2 | 5 => x 1
  have hpos := dXPartY4_pos (x := x') h0l h0h h5l h5h h4l h4h h3l h3h h2l h2h h1l h1h
  have heq : dXPartY 4 x' = dXPartY 2 x := by
    simp only [dXPartY, x']; unfold deltaX5 g4dDX3; ring
  linarith

/-- V4 invariance of `oxGenFCfg` (public re-export via `oxGenF_perm1/2/3`). -/
theorem oxGenFCfg_perm_pub (cfg : OxDebtCfg) (p : Fin 3) (x : Fin 6 → ℝ) :
    oxGenFCfg cfg (fun i => x (oxIdxOf p i)) = oxGenFCfg cfg x := by
  unfold oxGenFCfg
  match p with
  | ⟨0, _⟩ =>
    have h : (fun i => x (oxIdxOf ⟨0, by decide⟩ i)) = oxPerm1 x := by
      rw [show oxIdxOf ⟨0, by decide⟩ = oxIdx1 from cOxIdx1_eq]; exact (oxPerm1_eq x).symm
    rw [h]; exact oxGenF_perm1 _ _ _ _ _ _ x
  | ⟨1, _⟩ =>
    have h : (fun i => x (oxIdxOf ⟨1, by decide⟩ i)) = oxPerm2 x := by
      rw [show oxIdxOf ⟨1, by decide⟩ = oxIdx2 from cOxIdx2_eq]; exact (oxPerm2_eq x).symm
    rw [h]; exact oxGenF_perm2 _ _ _ _ _ _ x
  | ⟨2, _⟩ =>
    have h : (fun i => x (oxIdxOf ⟨2, by decide⟩ i)) = oxPerm3 x := by
      rw [show oxIdxOf ⟨2, by decide⟩ = oxIdx3 from cOxIdx3_eq]; exact (oxPerm3_eq x).symm
    rw [h]; exact oxGenF_perm3 _ _ _ _ _ _ x

/-- Weight coefficient `c_k(x) = -g * w_k(x k) + [B if k=0]` matching `mkOxDerivNodes`. -/
noncomputable def oxDerivCoef (cfg : OxDebtCfg) (k : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  let wk : ℝ :=
    if cfg.lmMask k then (gchi0R + x k * gchi1R) * (-gR)
    else (4 * mm1 / Real.pi) * (-gR)
  if k = 0 then wk + (qrToQ cfg.cB : ℝ) else wk

/-- Euclidean Schläfli algebraic part `sqrt(Delta) * ∂(γ4*g + B*dihY)/∂y_j` (0 `inv(y_j)`, 0 `inv(Ua*Ub)`). -/
noncomputable def oxDerivAlg4 (cfg : OxDebtCfg) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  let Ua := upsX (x 3 * x 3) (x 1 * x 1) (x 2 * x 2)
  let Ub := upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  let c0 := oxDerivCoef cfg 0 x; let c1 := oxDerivCoef cfg 1 x; let c2 := oxDerivCoef cfg 2 x
  let c3 := oxDerivCoef cfg 3 x; let c4 := oxDerivCoef cfg 4 x; let c5 := oxDerivCoef cfg 5 x
  let dsum :=
    (c0 * x 3 - c3 * x 0) * x 0
    - ((c1 * x 3 - c3 * x 1) * x 1 * dXPartY 5 x + (c2 * x 3 - c3 * x 2) * x 2 * dXPartY 4 x) * Ua⁻¹
    - ((c4 * x 3 - c3 * x 4) * x 4 * dXPartY 2 x + (c5 * x 3 - c3 * x 5) * x 5 * dXPartY 1 x) * Ub⁻¹
  (x 3 * dXPartY 3 x) * (gR / 12) + dsum * 2

noncomputable def oxDerivAlg1 (cfg : OxDebtCfg) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  let Ua := upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
  let Ub := upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)
  let c0 := oxDerivCoef cfg 0 x; let c1 := oxDerivCoef cfg 1 x; let c2 := oxDerivCoef cfg 2 x
  let c3 := oxDerivCoef cfg 3 x; let c4 := oxDerivCoef cfg 4 x; let c5 := oxDerivCoef cfg 5 x
  let dsum :=
    (c3 * x 0 - c0 * x 3) * x 3
    - ((c1 * x 0 - c0 * x 1) * x 1 * dXPartY 2 x + (c5 * x 0 - c0 * x 5) * x 5 * dXPartY 4 x) * Ua⁻¹
    - ((c2 * x 0 - c0 * x 2) * x 2 * dXPartY 1 x + (c4 * x 0 - c0 * x 4) * x 4 * dXPartY 5 x) * Ub⁻¹
  (x 0 * dXPartY 0 x) * (gR / 12) + dsum * 2

noncomputable def oxDerivAlg2 (cfg : OxDebtCfg) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  let Ua := upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5)
  let Ub := upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
  let c0 := oxDerivCoef cfg 0 x; let c1 := oxDerivCoef cfg 1 x; let c2 := oxDerivCoef cfg 2 x
  let c3 := oxDerivCoef cfg 3 x; let c4 := oxDerivCoef cfg 4 x; let c5 := oxDerivCoef cfg 5 x
  let dsum :=
    (c4 * x 1 - c1 * x 4) * x 4
    - ((c0 * x 1 - c1 * x 0) * x 0 * dXPartY 2 x + (c5 * x 1 - c1 * x 5) * x 5 * dXPartY 3 x) * Ua⁻¹
    - ((c2 * x 1 - c1 * x 2) * x 2 * dXPartY 0 x + (c3 * x 1 - c1 * x 3) * x 3 * dXPartY 5 x) * Ub⁻¹
  (x 1 * dXPartY 1 x) * (gR / 12) + dsum * 2

/-- Full scaled derivatives `sqrt(Delta) * ∂F/∂y_j` for all 4 `OxDerivMode`s. -/
noncomputable def oxDerivTarget (mode : OxDerivMode) (cfg : OxDebtCfg) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  match mode with
  | .d4Alg => oxDerivAlg4 cfg x
  | .d4Full =>
      if cfg.hasBump then
        oxDerivAlg4 cfg x + ((x 3 * (1 / 2) - 63 / 50) * (125000 / 106929 : ℝ)) * Real.sqrt (deltaXY x)
      else oxDerivAlg4 cfg x
  | .d1 =>
      if cfg.hasBump then
        oxDerivAlg1 cfg x + ((qrToQ cfg.cA : ℝ) - (x 0 * (1 / 2) - 63 / 50) * (125000 / 106929 : ℝ)) * Real.sqrt (deltaXY x)
      else oxDerivAlg1 cfg x + (qrToQ cfg.cA : ℝ) * Real.sqrt (deltaXY x)
  | .d2 =>
      oxDerivAlg2 cfg x + ((qrToQ cfg.cBb : ℝ) - dihYPerm 1 x * (gchi1R * gR)) * Real.sqrt (deltaXY x)

/-- `oxDerivAlg4` is V4-invariant (all 3 non-trivial V4 permutations fix `x 0` and `x 3`). -/
theorem oxDerivAlg4_perm (cfg : OxDebtCfg)
    (hlm_w : cfg.lmMask 1 = cfg.lmMask 2 ∧ cfg.lmMask 1 = cfg.lmMask 4 ∧ cfg.lmMask 1 = cfg.lmMask 5)
    (p : Fin 3) (x : Fin 6 → ℝ) :
    oxDerivAlg4 cfg (fun i => x (oxIdxOf p i)) = oxDerivAlg4 cfg x := by
  have h12 : cfg.lmMask 2 = cfg.lmMask 1 := hlm_w.1.symm
  have h14 : cfg.lmMask 4 = cfg.lmMask 1 := hlm_w.2.1.symm
  have h15 : cfg.lmMask 5 = cfg.lmMask 1 := hlm_w.2.2.symm
  have hup_s : ∀ a b c : ℝ, upsX a c b = upsX a b c := fun a b c => by unfold upsX; ring
  have hf0 : ∀ (k : Fin 6), k = 0 ↔ k.val = 0 := fun k => by cases k; simp
  match p with
  | ⟨0, _⟩ =>
    unfold oxDerivAlg4 oxDerivCoef
    dsimp only [oxIdxOf, cOxIdx1, vec6]
    simp only [dXPartY, h12, h14, h15, hup_s, show (0 : Fin 6) = 0 from rfl,
      show (1 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 0 by decide,
      show (3 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 0 by decide,
      show (5 : Fin 6) ≠ 0 by decide, ite_true, ite_false]
    unfold deltaX4 deltaX5 g4dDX2 g4dDX3 g4dDX6
    ring
  | ⟨1, _⟩ =>
    unfold oxDerivAlg4 oxDerivCoef
    dsimp only [oxIdxOf, cOxIdx2, vec6]
    simp only [dXPartY, h12, h14, h15, hup_s, show (0 : Fin 6) = 0 from rfl,
      show (1 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 0 by decide,
      show (3 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 0 by decide,
      show (5 : Fin 6) ≠ 0 by decide, ite_true, ite_false]
    unfold deltaX4 deltaX5 g4dDX2 g4dDX3 g4dDX6
    ring
  | ⟨2, _⟩ =>
    unfold oxDerivAlg4 oxDerivCoef
    dsimp only [oxIdxOf, cOxIdx3, vec6]
    simp only [dXPartY, h12, h14, h15, hup_s, show (0 : Fin 6) = 0 from rfl,
      show (1 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 0 by decide,
      show (3 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 0 by decide,
      show (5 : Fin 6) ≠ 0 by decide, ite_true, ite_false]
    unfold deltaX4 deltaX5 g4dDX2 g4dDX3 g4dDX6
    ring

theorem oxDerivTarget_d4_perm (mode : OxDerivMode) (hmode : mode = .d4Alg ∨ mode = .d4Full)
    (cfg : OxDebtCfg)
    (hlm_w : cfg.lmMask 1 = cfg.lmMask 2 ∧ cfg.lmMask 1 = cfg.lmMask 4 ∧ cfg.lmMask 1 = cfg.lmMask 5)
    (p : Fin 3) (x : Fin 6 → ℝ) :
    oxDerivTarget mode cfg (fun i => x (oxIdxOf p i)) = oxDerivTarget mode cfg x := by
  have hD : deltaXY (fun i => x (oxIdxOf p i)) = deltaXY x := by
    match p with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
      unfold deltaXY deltaX; dsimp only [oxIdxOf, cOxIdx1, cOxIdx2, cOxIdx3, vec6]; ring
  have h3 : (fun i => x (oxIdxOf p i)) 3 = x 3 := by
    match p with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  rcases hmode with rfl | rfl
  · exact oxDerivAlg4_perm cfg hlm_w p x
  · unfold oxDerivTarget
    rw [oxDerivAlg4_perm cfg hlm_w p x, hD, h3]

theorem oxDerivAlg1_perm (cfg : OxDebtCfg)
    (hlm_w : cfg.lmMask 1 = cfg.lmMask 2 ∧ cfg.lmMask 1 = cfg.lmMask 4 ∧ cfg.lmMask 1 = cfg.lmMask 5)
    (p : Fin 3) (x : Fin 6 → ℝ) :
    oxDerivAlg1 cfg (fun i => x (oxIdxOf p i)) = oxDerivAlg1 cfg x := by
  have h12 : cfg.lmMask 2 = cfg.lmMask 1 := hlm_w.1.symm
  have h14 : cfg.lmMask 4 = cfg.lmMask 1 := hlm_w.2.1.symm
  have h15 : cfg.lmMask 5 = cfg.lmMask 1 := hlm_w.2.2.symm
  have hup_s : ∀ a b c : ℝ, upsX a c b = upsX a b c := fun a b c => by unfold upsX; ring
  match p with
  | ⟨0, _⟩ =>
    unfold oxDerivAlg1 oxDerivCoef
    dsimp only [oxIdxOf, cOxIdx1, vec6]
    simp only [dXPartY, h12, h14, h15, hup_s, show (0 : Fin 6) = 0 from rfl,
      show (1 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 0 by decide,
      show (3 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 0 by decide,
      show (5 : Fin 6) ≠ 0 by decide, ite_true, ite_false]
    unfold deltaX5 g4dDX1 g4dDX2 g4dDX3 g4dDX6
    ring
  | ⟨1, _⟩ =>
    unfold oxDerivAlg1 oxDerivCoef
    dsimp only [oxIdxOf, cOxIdx2, vec6]
    simp only [dXPartY, h12, h14, h15, hup_s, show (0 : Fin 6) = 0 from rfl,
      show (1 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 0 by decide,
      show (3 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 0 by decide,
      show (5 : Fin 6) ≠ 0 by decide, ite_true, ite_false]
    unfold deltaX5 g4dDX1 g4dDX2 g4dDX3 g4dDX6
    ring
  | ⟨2, _⟩ =>
    unfold oxDerivAlg1 oxDerivCoef
    dsimp only [oxIdxOf, cOxIdx3, vec6]
    simp only [dXPartY, h12, h14, h15, hup_s, show (0 : Fin 6) = 0 from rfl,
      show (1 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 0 by decide,
      show (3 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 0 by decide,
      show (5 : Fin 6) ≠ 0 by decide, ite_true, ite_false]
    unfold deltaX5 g4dDX1 g4dDX2 g4dDX3 g4dDX6
    ring

theorem oxDerivTarget_d1_perm (cfg : OxDebtCfg)
    (hlm_w : cfg.lmMask 1 = cfg.lmMask 2 ∧ cfg.lmMask 1 = cfg.lmMask 4 ∧ cfg.lmMask 1 = cfg.lmMask 5)
    (p : Fin 3) (x : Fin 6 → ℝ) :
    oxDerivTarget .d1 cfg (fun i => x (oxIdxOf p i)) = oxDerivTarget .d1 cfg x := by
  have hD : deltaXY (fun i => x (oxIdxOf p i)) = deltaXY x := by
    match p with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
      unfold deltaXY deltaX; dsimp only [oxIdxOf, cOxIdx1, cOxIdx2, cOxIdx3, vec6]; ring
  have h0 : (fun i => x (oxIdxOf p i)) 0 = x 0 := by
    match p with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  unfold oxDerivTarget
  rw [oxDerivAlg1_perm cfg hlm_w p x, hD, h0]

/-! ## 2. Exact `HasDerivAt` & `ContinuousOn` for `oxGenFCfg` along `y4`, `y1`, `y2` -/

private theorem sqrt_4_sq_mul {y d : ℝ} (hy : 0 < y) :
    Real.sqrt (4 * (y * y) * d) = 2 * y * Real.sqrt d := by
  have h4y : (0 : ℝ) ≤ 4 * (y * y) := by positivity
  rw [Real.sqrt_mul h4y d, show (4 : ℝ) * (y * y) = (2 * y) ^ 2 by ring, Real.sqrt_sq (by linarith)]

private theorem oxGenFCfg_eq_sum (cfg : OxDebtCfg) (x : Fin 6 → ℝ) :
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

private theorem oxDerivCoef_eq_lm (cfg : OxDebtCfg) (x : Fin 6 → ℝ) (k : Fin 6)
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

/-- Continuity of `lmfun` on `ℝ`. -/
theorem lmfun_continuous : Continuous lmfun := by
  unfold lmfun
  refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
  intro x hx; rw [hx]; simp

private theorem continuousAt_oxGenFCfg_coord (cfg : OxDebtCfg) (x : Fin 6 → ℝ) (j : Fin 6)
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
    funext t; exact oxGenFCfg_eq_sum cfg (Function.update x j t)
  rw [heq]
  have hc : ∀ i : Fin 6, ContinuousAt (fun t => Function.update x j t i) (x j) := by
    intro i; by_cases hij : i = j
    · subst hij; simp only [Function.update_self]; exact continuousAt_id
    · simp only [Function.update_of_ne hij]; exact continuousAt_const
  have hvol : ContinuousAt (fun t => volY (Function.update x j t 0) (Function.update x j t 1)
      (Function.update x j t 2) (Function.update x j t 3) (Function.update x j t 4)
      (Function.update x j t 5)) (x j) := by
    have hdY : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := hd
    fin_cases j
    · simpa [Function.update] using (volY_hasDerivAt_y1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hdY).continuousAt
    · simpa [Function.update] using (volY_hasDerivAt_y2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hdY).continuousAt
    · simpa [Function.update] using (volY_hasDerivAt_y3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hdY).continuousAt
    · simpa [Function.update] using (volY_hasDerivAt_y4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hdY).continuousAt
    · simpa [Function.update] using (volY_hasDerivAt_y5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hdY).continuousAt
    · simpa [Function.update] using (volY_hasDerivAt_y6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hdY).continuousAt
  have hdY : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := hd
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

/-- Exact `HasDerivAt` of `oxGenFCfg cfg` in `y4` (`j = 3`) when `2 * h0 < x 3` (`lmMask 3 = false`). -/
theorem oxGenFCfg_hasDerivAt_y4 (cfg : OxDebtCfg) (x : Fin 6 → ℝ)
    (hmask3 : cfg.lmMask 3 = false)
    (hpos : ∀ i : Fin 6, 0 < x i) (hd : 0 < deltaXY x)
    (hlm : ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (h3gt : 2 * h0 < x 3) :
    HasDerivAt (fun t => oxGenFCfg cfg (Function.update x 3 t))
      (oxDerivTarget .d4Full cfg x / Real.sqrt (deltaXY x)) (x 3) := by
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
    rw [oxGenFCfg_eq_sum cfg (Function.update x 3 t)]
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
  have hlm3 : HasDerivAt (fun t => lmfun (t / 2)) 0 (x 3) := by
    have h := g4d_hasDerivAt_lmfun_div2 (x := x 3) (g4d_lmfun_hasDerivAt_of_gt (x := x 3 / 2) (by linarith))
    simpa using h
  have hw3 : HasDerivAt (fun t => -gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (t / 2))) 0 (x 3) := by
    have h := ((hasDerivAt_const (x 3) (4 * mm1 / Real.pi)).sub (hlm3.const_mul (8 * mm2 / Real.pi))).const_mul (-gR)
    simpa using h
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
  have hsD_pos : 0 < Real.sqrt (deltaXY x) := Real.sqrt_pos.mpr hd
  have hsD_ne : Real.sqrt (deltaXY x) ≠ 0 := ne_of_gt hsD_pos
  have hc0 := oxDerivCoef_eq_lm cfg x 0 (hlm 0)
  have hc1 := oxDerivCoef_eq_lm cfg x 1 (hlm 1)
  have hc2 := oxDerivCoef_eq_lm cfg x 2 (hlm 2)
  have hc3 := oxDerivCoef_eq_lm cfg x 3 (hlm 3)
  have hc4 := oxDerivCoef_eq_lm cfg x 4 (hlm 4)
  have hc5 := oxDerivCoef_eq_lm cfg x 5 (hlm 5)
  simp only [show (0 : Fin 6) = 0 from rfl, show (1 : Fin 6) ≠ 0 by decide,
    show (2 : Fin 6) ≠ 0 by decide, show (3 : Fin 6) ≠ 0 by decide,
    show (4 : Fin 6) ≠ 0 by decide, show (5 : Fin 6) ≠ 0 by decide,
    ite_true, ite_false, add_zero] at hc0 hc1 hc2 hc3 hc4 hc5
  rw [← hc0, ← hc1, ← hc2, ← hc3, ← hc4, ← hc5]
  unfold oxDerivTarget oxDerivAlg4
  unfold g4dDDihY1 g4dDDihY4 g4dDDihY5 g4dDDihY6 g4dDihX1 g4dDihX4 g4dDihX5 g4dDihX6
  rw [g4d_deltaX_p231564, g4d_deltaX_p312645, g4d_deltaX_p435162, g4d_deltaX_p516243, g4d_deltaX_p615342]
  rw [sqrt_4_sq_mul (hpos 0), sqrt_4_sq_mul (hpos 1), sqrt_4_sq_mul (hpos 2),
      sqrt_4_sq_mul (hpos 3), sqrt_4_sq_mul (hpos 4), sqrt_4_sq_mul (hpos 5)]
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
  have hu1 : upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) = upsX (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) := by
    unfold upsX; ring
  have hu2 : upsX (x 2 * x 2) (x 1 * x 1) (x 3 * x 3) = upsX (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) := by
    unfold upsX; ring
  have hu3a : upsX (x 3 * x 3) (x 2 * x 2) (x 1 * x 1) = upsX (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) := by
    unfold upsX; ring
  have hu4 : upsX (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by
    unfold upsX; ring
  have hu5 : upsX (x 5 * x 5) (x 4 * x 4) (x 3 * x 3) = upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by
    unfold upsX; ring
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

/-- Exact `HasDerivAt` of `oxGenFCfg cfg` in `y1` (`j = 0`) when `2 * h0 < x 0` (`lmMask 0 = false`). -/
theorem oxGenFCfg_hasDerivAt_y1 (cfg : OxDebtCfg) (x : Fin 6 → ℝ)
    (hmask0 : cfg.lmMask 0 = false)
    (hpos : ∀ i : Fin 6, 0 < x i) (hd : 0 < deltaXY x)
    (hlm : ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (h0gt : 2 * h0 < x 0) :
    HasDerivAt (fun t => oxGenFCfg cfg (Function.update x 0 t))
      (oxDerivTarget .d1 cfg x / Real.sqrt (deltaXY x)) (x 0) := by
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
    rw [oxGenFCfg_eq_sum cfg (Function.update x 0 t)]
    unfold dihYPerm
    simp [Function.update]
  rw [heq]
  have hdY : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := hd
  set gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  have hv := (volY_hasDerivAt_y1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hdY).const_mul gR
  have hlm0 : HasDerivAt (fun t => lmfun (t / 2)) 0 (x 0) := by
    have h := g4d_hasDerivAt_lmfun_div2 (x := x 0) (g4d_lmfun_hasDerivAt_of_gt (x := x 0 / 2) (by linarith))
    simpa using h
  have hw0 : HasDerivAt (fun t => -gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (t / 2)) + (qrToQ cfg.cB : ℝ)) 0 (x 0) := by
    have h := (((hasDerivAt_const (x 0) (4 * mm1 / Real.pi)).sub (hlm0.const_mul (8 * mm2 / Real.pi))).const_mul (-gR)).add_const (qrToQ cfg.cB : ℝ)
    simpa using h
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
  have hc0 := oxDerivCoef_eq_lm cfg x 0 (hlm 0)
  have hc1 := oxDerivCoef_eq_lm cfg x 1 (hlm 1)
  have hc2 := oxDerivCoef_eq_lm cfg x 2 (hlm 2)
  have hc3 := oxDerivCoef_eq_lm cfg x 3 (hlm 3)
  have hc4 := oxDerivCoef_eq_lm cfg x 4 (hlm 4)
  have hc5 := oxDerivCoef_eq_lm cfg x 5 (hlm 5)
  simp only [show (0 : Fin 6) = 0 from rfl, show (1 : Fin 6) ≠ 0 by decide,
    show (2 : Fin 6) ≠ 0 by decide, show (3 : Fin 6) ≠ 0 by decide,
    show (4 : Fin 6) ≠ 0 by decide, show (5 : Fin 6) ≠ 0 by decide,
    ite_true, ite_false, add_zero] at hc0 hc1 hc2 hc3 hc4 hc5
  rw [← hc0, ← hc1, ← hc2, ← hc3, ← hc4, ← hc5]
  unfold oxDerivTarget oxDerivAlg1
  unfold g4dDDihY1 g4dDDihY2 g4dDDihY3 g4dDDihY4 g4dDihX1 g4dDihX2 g4dDihX3 g4dDihX4
  rw [g4d_deltaX_p231564, g4d_deltaX_p312645, g4d_deltaX_p435162, g4d_deltaX_p516243, g4d_deltaX_p615342]
  rw [sqrt_4_sq_mul (hpos 0), sqrt_4_sq_mul (hpos 1), sqrt_4_sq_mul (hpos 2),
      sqrt_4_sq_mul (hpos 3), sqrt_4_sq_mul (hpos 4), sqrt_4_sq_mul (hpos 5)]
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

/-- Exact `HasDerivAt` of `oxGenFCfg cfg` in `y2` (`j = 1`) when `x 1 < 2 * h0` (`lmMask 1 = true`). -/
theorem oxGenFCfg_hasDerivAt_y2 (cfg : OxDebtCfg) (x : Fin 6 → ℝ)
    (hmask1 : cfg.lmMask 1 = true)
    (hpos : ∀ i : Fin 6, 0 < x i) (hd : 0 < deltaXY x)
    (hlm : ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (h1lt : x 1 < 2 * h0) :
    HasDerivAt (fun t => oxGenFCfg cfg (Function.update x 1 t))
      (oxDerivTarget .d2 cfg x / Real.sqrt (deltaXY x)) (x 1) := by
  have heq : (fun t => oxGenFCfg cfg (Function.update x 1 t)) =
      fun t =>
        let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
        gR * volY (x 0) t (x 2) (x 3) (x 4) (x 5)
        + (8 * mm1) * gR
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 0 / 2)) + (qrToQ cfg.cB : ℝ)) * dihY (x 0) t (x 2) (x 3) (x 4) (x 5)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (t / 2))) * dihY t (x 2) (x 0) (x 4) (x 5) (x 3)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 2 / 2))) * dihY (x 2) (x 0) t (x 5) (x 3) (x 4)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 3 / 2))) * dihY (x 3) (x 2) (x 4) (x 0) (x 5) t
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 4 / 2))) * dihY (x 4) (x 0) (x 5) t (x 3) (x 2)
        + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 5 / 2))) * dihY (x 5) (x 0) (x 4) (x 2) (x 3) t
        + (if cfg.hasBump then bump (x 0 / 2) - bump (x 3 / 2) else 0)
        + ((qrToQ cfg.cA : ℝ) * x 0 + (qrToQ cfg.cBb : ℝ) * (t + x 2 + x 4 + x 5) + (qrToQ cfg.cC : ℝ)) := by
    funext t
    rw [oxGenFCfg_eq_sum cfg (Function.update x 1 t)]
    unfold dihYPerm
    simp [Function.update]
  rw [heq]
  have hdY : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := hd
  set gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  have hv := (volY_hasDerivAt_y2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hdY).const_mul gR
  have hd0 := (dihY_hasDerivAt_y2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (hpos 0) hdY).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 0 / 2)) + (qrToQ cfg.cB : ℝ))
  have hlm1 : HasDerivAt (fun t => lmfun (t / 2)) ((-1 / (h0 - 1)) * (1 / 2)) (x 1) :=
    g4d_hasDerivAt_lmfun_div2 (x := x 1) (g4d_lmfun_hasDerivAt_of_lt (x := x 1 / 2) (by linarith))
  have hw1 : HasDerivAt (fun t => -gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (t / 2)))
      (-(gchi1R * gR)) (x 1) := by
    have h := ((hasDerivAt_const (x 1) (4 * mm1 / Real.pi)).sub (hlm1.const_mul (8 * mm2 / Real.pi))).const_mul (-gR)
    refine h.congr_deriv ?_
    unfold gchi1R h0; ring
  have hd1 := hw1.mul (dihY_hasDerivAt_y1 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) (hpos 1) (by rw [g4d_deltaY_p231564]; exact hdY))
  have hd2 := (dihY_hasDerivAt_y3 (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) (hpos 2) (by rw [g4d_deltaY_p312645]; exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 2 / 2)))
  have hd3 := (dihY_hasDerivAt_y6 (x 3) (x 2) (x 4) (x 0) (x 5) (x 1) (hpos 3) (by rw [g4d_deltaY_p435162]; exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 3 / 2)))
  have hd4 := (dihY_hasDerivAt_y4 (x 4) (x 0) (x 5) (x 1) (x 3) (x 2) (hpos 4) (by rw [g4d_deltaY_p516243]; exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 4 / 2)))
  have hd5 := (dihY_hasDerivAt_y6 (x 5) (x 0) (x 4) (x 2) (x 3) (x 1) (hpos 5) (by rw [g4d_deltaY_p615342]; exact hdY)).const_mul
    (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 5 / 2)))
  have hlinB : HasDerivAt (fun t => (qrToQ cfg.cA : ℝ) * x 0 + (qrToQ cfg.cBb : ℝ) * (t + x 2 + x 4 + x 5) + (qrToQ cfg.cC : ℝ))
      (qrToQ cfg.cBb : ℝ) (x 1) := by
    have hsum : HasDerivAt (fun t : ℝ => t + x 2 + x 4 + x 5) 1 (x 1) := by
      simpa using (((hasDerivAt_id (x 1)).add_const (x 2)).add_const (x 4)).add_const (x 5)
    have hm := (hasDerivAt_const (x 1) ((qrToQ cfg.cA : ℝ) * x 0)).add (hsum.const_mul (qrToQ cfg.cBb : ℝ))
    simpa using hm.add_const (qrToQ cfg.cC : ℝ)
  have htot := (((((((((hv.add_const ((8 * mm1) * gR)).add hd0).add hd1).add hd2).add hd3).add hd4).add hd5).add_const (if cfg.hasBump then bump (x 0 / 2) - bump (x 3 / 2) else 0)).add hlinB)
  refine htot.congr_deriv ?_
  have hsD_ne : Real.sqrt (deltaXY x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hc0 := oxDerivCoef_eq_lm cfg x 0 (hlm 0)
  have hc1 := oxDerivCoef_eq_lm cfg x 1 (hlm 1)
  have hc2 := oxDerivCoef_eq_lm cfg x 2 (hlm 2)
  have hc3 := oxDerivCoef_eq_lm cfg x 3 (hlm 3)
  have hc4 := oxDerivCoef_eq_lm cfg x 4 (hlm 4)
  have hc5 := oxDerivCoef_eq_lm cfg x 5 (hlm 5)
  simp only [show (0 : Fin 6) = 0 from rfl, show (1 : Fin 6) ≠ 0 by decide,
    show (2 : Fin 6) ≠ 0 by decide, show (3 : Fin 6) ≠ 0 by decide,
    show (4 : Fin 6) ≠ 0 by decide, show (5 : Fin 6) ≠ 0 by decide,
    ite_true, ite_false, add_zero] at hc0 hc1 hc2 hc3 hc4 hc5
  rw [← hc0, ← hc1, ← hc2, ← hc3, ← hc4, ← hc5]
  unfold oxDerivTarget oxDerivAlg2 dihYPerm
  unfold g4dDDihY1 g4dDDihY2 g4dDDihY3 g4dDDihY4 g4dDDihY6 g4dDihX1 g4dDihX2 g4dDihX3 g4dDihX4 g4dDihX6
  rw [g4d_deltaX_p231564, g4d_deltaX_p312645, g4d_deltaX_p435162, g4d_deltaX_p516243, g4d_deltaX_p615342]
  rw [sqrt_4_sq_mul (hpos 0), sqrt_4_sq_mul (hpos 1), sqrt_4_sq_mul (hpos 2),
      sqrt_4_sq_mul (hpos 3), sqrt_4_sq_mul (hpos 4), sqrt_4_sq_mul (hpos 5)]
  have hdx1_d4 : deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = dXPartY 4 x :=
    dXPartY_eq_dX4_4 x
  have hdx1_d1 : g4dDX1 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = dXPartY 1 x := by
    simp only [dXPartY]; unfold g4dDX1 g4dDX2; ring
  have hdx2_p : g4dDX2 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) = dXPartY 0 x := by
    simp only [dXPartY]; unfold g4dDX1 g4dDX2; ring
  have hdx3_p : deltaX5 (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) = dXPartY 5 x := by
    simp only [dXPartY]; unfold deltaX5 g4dDX6; ring
  have hdx5_p : deltaX5 (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) = dXPartY 3 x := by
    simp only [dXPartY]; unfold deltaX5 deltaX4; ring
  have hu0 : upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) = upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) := by unfold upsX; ring
  have hu2 : upsX (x 2 * x 2) (x 1 * x 1) (x 3 * x 3) = upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) := by unfold upsX; ring
  have hu3 : upsX (x 3 * x 3) (x 2 * x 2) (x 1 * x 1) = upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) := by unfold upsX; ring
  have hu5 : upsX (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) = upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) := by unfold upsX; ring
  have hschlafli2 :
      dXPartY 4 x * deltaXY x + x 1 * x 1 * dXPartY 4 x * dXPartY 1 x -
        2 * (x 1 * x 1) * deltaXY x * (-2 * (x 1 * x 1) + x 2 * x 2 + x 0 * x 0 - 2 * (x 4 * x 4) + x 5 * x 5 + x 3 * x 3) =
      -((x 4 * x 4) * (upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) * upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
        - (x 0 * x 0 * dXPartY 2 x + x 5 * x 5 * dXPartY 3 x) * upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
        - (x 2 * x 2 * dXPartY 0 x + x 3 * x 3 * dXPartY 5 x) * upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5)) := by
    simp only [dXPartY]; unfold deltaXY upsX deltaX deltaX4 deltaX5 g4dDX1 g4dDX2 g4dDX3 g4dDX6; ring
  rw [hdx1_d4, hdx1_d1, hdx2_p, hdx3_p, hdx5_p, hu0, hu2, hu3, hu5]
  have hy0_ne : x 0 ≠ 0 := ne_of_gt (hpos 0)
  have hy1_ne : x 1 ≠ 0 := ne_of_gt (hpos 1)
  have hy2_ne : x 2 ≠ 0 := ne_of_gt (hpos 2)
  have hy3_ne : x 3 ≠ 0 := ne_of_gt (hpos 3)
  have hy4_ne : x 4 ≠ 0 := ne_of_gt (hpos 4)
  have hy5_ne : x 5 ≠ 0 := ne_of_gt (hpos 5)
  have hE := g4d_ups_delta (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3)
  have hEpos : 0 < upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) * upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) := by
    have hd1p : 0 < deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) := by
      rw [g4d_deltaX_p231564]; exact hd
    have hsq := sq_nonneg (deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3))
    have hx1sq : 0 < x 1 * x 1 := mul_pos (hpos 1) (hpos 1)
    nlinarith
  have hUa_ne : upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt hEpos)).1
  have hUb_ne : upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt hEpos)).2
  have hd1_eq : g4dDX2 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) = dXPartY 1 x := rfl
  have hd2_eq : g4dDX3 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) = dXPartY 2 x := rfl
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
  simp only [deltaY, hd1_eq, hd2_eq, hDp1, hDp2, hDp3, hDp4, hDp5]
  rw [show deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) = deltaXY x from rfl]
  rw [hschlafli2]
  field_simp [hsD_ne, hy0_ne, hy1_ne, hy2_ne, hy3_ne, hy4_ne, hy5_ne, hUa_ne, hUb_ne]
  try (simp only [← sq] at hUa_ne hUb_ne; field_simp [hUa_ne, hUb_ne])
  ring

/-! ## 3. Compositional `FoldI evalOxFunI` soundness for `mkOxDerivNodes` -/

structure DerivPreludeInv (needSqrt : Bool) (acc : List ((Fin 6 → ℝ) → ℝ)) : Prop where
  hlen : 49 ≤ acc.length
  hy : ∀ i : Fin 6, idxGetG acc i.val = some (fun x => x i)
  hx : ∀ i : Fin 6, idxGetG acc (6 + i.val) = some (fun x => x i * x i)
  hc2 : idxGetG acc 14 = some (fun _ => (2 : ℝ))
  hc3 : idxGetG acc 15 = some (fun _ => (3 : ℝ))
  hD : idxGetG acc 37 = some deltaXY
  hsqrtD : idxGetG acc 38 = some (if needSqrt then (fun x => Real.sqrt (deltaXY x)) else (fun _ => (0 : ℝ)))
  hS : idxGetG acc 42 = some sumX
  hPi4 : idxGetG acc 44 = some (fun _ => Real.pi / 4)
  h4Mm1Pi : idxGetG acc 45 = some (fun _ => 4 * mm1 / Real.pi)
  hGchi0 : idxGetG acc 46 = some (fun _ => gchi0R)
  hGchi1 : idxGetG acc 47 = some (fun _ => gchi1R)
  h2SqrtD : idxGetG acc 48 = some (if needSqrt then (fun x => Real.sqrt (deltaXY x) * 2) else (fun _ => (0 : ℝ)))

theorem DerivPreludeInv.append {ns : Bool} {acc : List ((Fin 6 → ℝ) → ℝ)}
    (h : DerivPreludeInv ns acc) (more : List ((Fin 6 → ℝ) → ℝ)) :
    DerivPreludeInv ns (more ++ acc) := by
  have hl := h.hlen
  refine ⟨by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [idxGetG_append more acc i.val (by omega)]; exact h.hy i
  · intro i; rw [idxGetG_append more acc (6 + i.val) (by omega)]; exact h.hx i
  · rw [idxGetG_append more acc 14 (by omega)]; exact h.hc2
  · rw [idxGetG_append more acc 15 (by omega)]; exact h.hc3
  · rw [idxGetG_append more acc 37 (by omega)]; exact h.hD
  · rw [idxGetG_append more acc 38 (by omega)]; exact h.hsqrtD
  · rw [idxGetG_append more acc 42 (by omega)]; exact h.hS
  · rw [idxGetG_append more acc 44 (by omega)]; exact h.hPi4
  · rw [idxGetG_append more acc 45 (by omega)]; exact h.h4Mm1Pi
  · rw [idxGetG_append more acc 46 (by omega)]; exact h.hGchi0
  · rw [idxGetG_append more acc 47 (by omega)]; exact h.hGchi1
  · rw [idxGetG_append more acc 48 (by omega)]; exact h.h2SqrtD

theorem fold_derivPrelude (needSqrt : Bool) (s0 s1 s2 s3 : OxI.QR) :
    ∃ acc0 : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalOxFunI (derivPreludeNodes needSqrt s0 s1 s2 s3) [] = some acc0 ∧
      acc0.length = 49 ∧ DerivPreludeInv needSqrt acc0 := by
  cases needSqrt
  · unfold derivPreludeNodes mk2 mkc mks mk7
    dsimp only [ite_false, Bool.false_eq_true, FoldI, evalOxFunI, evalOxFun, tNNode, tQR,
      idxGetG, nthOptG, List.length_cons, List.length_nil]
    refine ⟨_, rfl, rfl, ?_⟩
    have hq0 : ((⟨0, 0⟩ : QR).toQ : ℝ) = 0 := by norm_num [QR.toQ]
    have hq2 : ((⟨2, 0⟩ : QR).toQ : ℝ) = 2 := by norm_num [QR.toQ]
    have hq3 : ((⟨3, 0⟩ : QR).toQ : ℝ) = 3 := by norm_num [QR.toQ]
    have hq4 : ((⟨4, 0⟩ : QR).toQ : ℝ) = 4 := by norm_num [QR.toQ]
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl
    · simp [idxGetG, nthOptG, hq2]
    · simp [idxGetG, nthOptG, hq3]
    · refine some_eq_some_of_fun fun x => ?_; simp only [hq4]; exact euler_deltaX_eq _ _ _ _ _ _
    · refine some_eq_some_of_fun fun _ => ?_; simp only [Bool.false_eq_true, ite_false, hq0]
    · refine some_eq_some_of_fun fun x => ?_; unfold sumX
      simp only [fin6_mk0, fin6_mk1, fin6_mk2, fin6_mk3, fin6_mk4, fin6_mk5]; ring
    · rfl
    · rfl
    · rfl
    · rfl
    · refine some_eq_some_of_fun fun _ => ?_; simp only [Bool.false_eq_true, ite_false, hq0, hq2]; ring
  · unfold derivPreludeNodes mk2 mkc mks mk7
    dsimp only [ite_true, FoldI, evalOxFunI, evalOxFun, tNNode, tQR,
      idxGetG, nthOptG, List.length_cons, List.length_nil]
    refine ⟨_, rfl, rfl, ?_⟩
    have hq2 : ((⟨2, 0⟩ : QR).toQ : ℝ) = 2 := by norm_num [QR.toQ]
    have hq3 : ((⟨3, 0⟩ : QR).toQ : ℝ) = 3 := by norm_num [QR.toQ]
    have hq4 : ((⟨4, 0⟩ : QR).toQ : ℝ) = 4 := by norm_num [QR.toQ]
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl
    · simp [idxGetG, nthOptG, hq2]
    · simp [idxGetG, nthOptG, hq3]
    · refine some_eq_some_of_fun fun x => ?_; simp only [hq4]; exact euler_deltaX_eq _ _ _ _ _ _
    · refine some_eq_some_of_fun fun x => ?_; simp only [hq4]; congr 1; exact euler_deltaX_eq _ _ _ _ _ _
    · refine some_eq_some_of_fun fun x => ?_; unfold sumX
      simp only [fin6_mk0, fin6_mk1, fin6_mk2, fin6_mk3, fin6_mk4, fin6_mk5]; ring
    · rfl
    · rfl
    · rfl
    · rfl
    · refine some_eq_some_of_fun fun x => ?_; simp only [hq2, hq4]; congr 2; exact euler_deltaX_eq _ _ _ _ _ _

/-- Generic lookup inside a pushed prefix `m ++ acc`: if `m` has length `L` and `k < L`,
then `idxGetG (m ++ acc) (acc.length + k) = nthOptG m (L - 1 - k)`. -/
private theorem idxGetG_of_prefix {β : Type} (m acc : List β) (k : Nat) (hk : k < m.length) :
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

/-- Compositional fold of `dxOneNodes`. -/
private theorem fold_dxOne {ns : Bool} {acc : List ((Fin 6 → ℝ) → ℝ)} (hpre : DerivPreludeInv ns acc)
    (i1 i2 i3 i4 i5 i6 : Fin 6)
    (hsum : ∀ x, sumX x = x i1 * x i1 + x i2 * x i2 + x i3 * x i3 + x i4 * x i4 + x i5 * x i5 + x i6 * x i6) :
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalOxFunI (dxOneNodes i1.val i2.val i3.val i4.val i5.val i6.val acc.length) acc = some (more ++ acc) ∧
      more.length = 9 ∧
      idxGetG (more ++ acc) (acc.length + 8) =
        some (fun x => deltaX4 (x i1 * x i1) (x i2 * x i2) (x i3 * x i3) (x i4 * x i4) (x i5 * x i5) (x i6 * x i6)) := by
  have hl := hpre.hlen
  set b := acc.length
  have get_x : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Fin 6),
      idxGetG (m ++ acc) (6 + j.val) = some (fun x => x j * x j) := fun m j => by
    rw [idxGetG_append m acc (6 + j.val) (by have := j.isLt; omega)]; exact hpre.hx j
  have get_old : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 49 →
      idxGetG (m ++ acc) idx = idxGetG acc idx := fun m idx hi =>
    idxGetG_append m acc idx (by omega)
  let f0 : (Fin 6 → ℝ) → ℝ := fun x => x i5 * x i5 - x i3 * x i3
  let f1 : (Fin 6 → ℝ) → ℝ := fun x => x i2 * x i2 - x i6 * x i6
  let f2 : (Fin 6 → ℝ) → ℝ := fun x => f0 x * f1 x
  let f3 : (Fin 6 → ℝ) → ℝ := fun x => (x i4 * x i4) * 3
  let f4 : (Fin 6 → ℝ) → ℝ := fun x => (x i1 * x i1) * 2
  let f5 : (Fin 6 → ℝ) → ℝ := fun x => sumX x - f4 x
  let f6 : (Fin 6 → ℝ) → ℝ := fun x => f5 x - f3 x
  let f7 : (Fin 6 → ℝ) → ℝ := fun x => (x i1 * x i1) * f6 x
  let f8 : (Fin 6 → ℝ) → ℝ := fun x => f2 x + f7 x
  have s0 : evalOxFunI acc (mk2 3 (6 + i5.val) (6 + i3.val)) = some f0 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hpre.hx i5, hpre.hx i3]; rfl
  have s1 : evalOxFunI ([f0] ++ acc) (mk2 3 (6 + i2.val) (6 + i6.val)) = some f1 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_x [f0] i2, get_x [f0] i6]; rfl
  have s2 : evalOxFunI ([f1, f0] ++ acc) (mk2 4 b (b + 1)) = some f2 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [show b = b + 0 from rfl, idxGetG_of_prefix [f1, f0] acc 0 (by simp),
        idxGetG_of_prefix [f1, f0] acc 1 (by simp)]; rfl
  have s3 : evalOxFunI ([f2, f1, f0] ++ acc) (mk2 4 (6 + i4.val) 15) = some f3 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [get_x _ i4, get_old _ 15 (by decide), hpre.hc3]; rfl
  have s4 : evalOxFunI ([f3, f2, f1, f0] ++ acc) (mk2 4 (6 + i1.val) 14) = some f4 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [get_x _ i1, get_old _ 14 (by decide), hpre.hc2]; rfl
  have s5 : evalOxFunI ([f4, f3, f2, f1, f0] ++ acc) (mk2 3 42 (b + 4)) = some f5 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [get_old _ 42 (by decide), hpre.hS, idxGetG_of_prefix _ acc 4 (by simp)]; rfl
  have s6 : evalOxFunI ([f5, f4, f3, f2, f1, f0] ++ acc) (mk2 3 (b + 5) (b + 3)) = some f6 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [idxGetG_of_prefix _ acc 5 (by simp), idxGetG_of_prefix _ acc 3 (by simp)]; rfl
  have s7 : evalOxFunI ([f6, f5, f4, f3, f2, f1, f0] ++ acc) (mk2 4 (6 + i1.val) (b + 6)) = some f7 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [get_x _ i1, idxGetG_of_prefix _ acc 6 (by simp)]; rfl
  have s8 : evalOxFunI ([f7, f6, f5, f4, f3, f2, f1, f0] ++ acc) (mk2 2 (b + 2) (b + 7)) = some f8 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [idxGetG_of_prefix _ acc 2 (by simp), idxGetG_of_prefix _ acc 7 (by simp)]; rfl
  refine ⟨[f8, f7, f6, f5, f4, f3, f2, f1, f0], ?_, rfl, ?_⟩
  · unfold dxOneNodes
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3
      (fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 rfl))))))))
  · rw [idxGetG_of_prefix _ acc 8 (by simp)]
    refine some_eq_some_of_fun fun x => ?_
    dsimp only [f8, f7, f6, f5, f4, f3, f2, f1, f0]
    rw [hsum x]; exact dX4_S_eq _ _ _ _ _ _

/-- Compositional fold of `dxAllNodes` on top of `derivPreludeNodes`: exposes all 6 `dXPartY`
at exact fixed indices `57, 66, 75, 84, 93, 102`. -/
structure DxAllInv (ns : Bool) (acc : List ((Fin 6 → ℝ) → ℝ)) : Prop where
  pre : DerivPreludeInv ns acc
  hlen : 103 ≤ acc.length
  hdx0 : idxGetG acc 57 = some (dXPartY 0)
  hdx1 : idxGetG acc 66 = some (dXPartY 1)
  hdx2 : idxGetG acc 75 = some (dXPartY 2)
  hdx3 : idxGetG acc 84 = some (dXPartY 3)
  hdx4 : idxGetG acc 93 = some (dXPartY 4)
  hdx5 : idxGetG acc 102 = some (dXPartY 5)

theorem DxAllInv.append {ns : Bool} {acc : List ((Fin 6 → ℝ) → ℝ)}
    (h : DxAllInv ns acc) (more : List ((Fin 6 → ℝ) → ℝ)) : DxAllInv ns (more ++ acc) := by
  have hl := h.hlen
  refine ⟨h.pre.append more, by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [idxGetG_append more acc 57 (by omega)]; exact h.hdx0
  · rw [idxGetG_append more acc 66 (by omega)]; exact h.hdx1
  · rw [idxGetG_append more acc 75 (by omega)]; exact h.hdx2
  · rw [idxGetG_append more acc 84 (by omega)]; exact h.hdx3
  · rw [idxGetG_append more acc 93 (by omega)]; exact h.hdx4
  · rw [idxGetG_append more acc 102 (by omega)]; exact h.hdx5

theorem fold_dxAll {ns : Bool} {acc0 : List ((Fin 6 → ℝ) → ℝ)}
    (hpre : DerivPreludeInv ns acc0) (hlen0 : acc0.length = 49) :
    ∃ acc1 : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalOxFunI dxAllNodes acc0 = some acc1 ∧
      acc1.length = 103 ∧ DxAllInv ns acc1 := by
  obtain ⟨m0, hf0, hl0, hg0⟩ := fold_dxOne hpre 3 2 4 0 5 1 (fun x => by unfold sumX; ring)
  have hp1 : DerivPreludeInv ns (m0 ++ acc0) := hpre.append m0
  have hlen1 : (m0 ++ acc0).length = 58 := by simp [hl0, hlen0]
  obtain ⟨m1, hf1, hl1, hg1⟩ := fold_dxOne hp1 4 0 5 1 3 2 (fun x => by unfold sumX; ring)
  have hp2 : DerivPreludeInv ns (m1 ++ (m0 ++ acc0)) := hp1.append m1
  have hlen2 : (m1 ++ (m0 ++ acc0)).length = 67 := by simp [hl1, hlen1]
  obtain ⟨m2, hf2, hl2, hg2⟩ := fold_dxOne hp2 5 0 4 2 3 1 (fun x => by unfold sumX; ring)
  have hp3 : DerivPreludeInv ns (m2 ++ (m1 ++ (m0 ++ acc0))) := hp2.append m2
  have hlen3 : (m2 ++ (m1 ++ (m0 ++ acc0))).length = 76 := by simp [hl2, hlen2]
  obtain ⟨m3, hf3, hl3, hg3⟩ := fold_dxOne hp3 0 1 2 3 4 5 (fun x => by unfold sumX; ring)
  have hp4 : DerivPreludeInv ns (m3 ++ (m2 ++ (m1 ++ (m0 ++ acc0)))) := hp3.append m3
  have hlen4 : (m3 ++ (m2 ++ (m1 ++ (m0 ++ acc0)))).length = 85 := by simp [hl3, hlen3]
  obtain ⟨m4, hf4, hl4, hg4⟩ := fold_dxOne hp4 1 2 0 4 5 3 (fun x => by unfold sumX; ring)
  have hp5 : DerivPreludeInv ns (m4 ++ (m3 ++ (m2 ++ (m1 ++ (m0 ++ acc0))))) := hp4.append m4
  have hlen5 : (m4 ++ (m3 ++ (m2 ++ (m1 ++ (m0 ++ acc0))))).length = 94 := by simp [hl4, hlen4]
  obtain ⟨m5, hf5, hl5, hg5⟩ := fold_dxOne hp5 2 0 1 5 3 4 (fun x => by unfold sumX; ring)
  have hlen6 : (m5 ++ (m4 ++ (m3 ++ (m2 ++ (m1 ++ (m0 ++ acc0)))))).length = 103 := by simp [hl5, hlen5]
  rw [hlen0] at hf0 hg0; rw [hlen1] at hf1 hg1; rw [hlen2] at hf2 hg2
  rw [hlen3] at hf3 hg3; rw [hlen4] at hf4 hg4; rw [hlen5] at hf5 hg5
  have hfold : FoldI evalOxFunI dxAllNodes acc0 = some (m5 ++ (m4 ++ (m3 ++ (m2 ++ (m1 ++ (m0 ++ acc0)))))) := by
    unfold dxAllNodes
    exact fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain hf0 hf1) hf2) hf3) hf4) hf5
  refine ⟨_, hfold, hlen6, ⟨hp5.append m5, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [idxGetG_append m5 _ 57 (by omega), idxGetG_append m4 _ 57 (by omega),
        idxGetG_append m3 _ 57 (by omega), idxGetG_append m2 _ 57 (by omega),
        idxGetG_append m1 _ 57 (by omega), hg0]
    exact some_eq_some_of_fun dXPartY_eq_dX4_0
  · rw [idxGetG_append m5 _ 66 (by omega), idxGetG_append m4 _ 66 (by omega),
        idxGetG_append m3 _ 66 (by omega), idxGetG_append m2 _ 66 (by omega), hg1]
    exact some_eq_some_of_fun dXPartY_eq_dX4_1
  · rw [idxGetG_append m5 _ 75 (by omega), idxGetG_append m4 _ 75 (by omega),
        idxGetG_append m3 _ 75 (by omega), hg2]
    exact some_eq_some_of_fun dXPartY_eq_dX4_2
  · rw [idxGetG_append m5 _ 84 (by omega), idxGetG_append m4 _ 84 (by omega), hg3]
    exact some_eq_some_of_fun dXPartY_eq_dX4_3
  · rw [idxGetG_append m5 _ 93 (by omega), hg4]
    exact some_eq_some_of_fun dXPartY_eq_dX4_4
  · rw [hg5]
    exact some_eq_some_of_fun dXPartY_eq_dX4_5

/-- Compositional fold of `heronUpsNodes`. -/
private theorem fold_heronUps {ns : Bool} {acc : List ((Fin 6 → ℝ) → ℝ)} (hpre : DerivPreludeInv ns acc)
    (a b c : Fin 6) :
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalOxFunI (heronUpsNodes a.val b.val c.val acc.length) acc = some (more ++ acc) ∧
      more.length = 10 ∧
      idxGetG (more ++ acc) (acc.length + 9) = some (fun x => upsX (x a * x a) (x b * x b) (x c * x c)) := by
  have hl := hpre.hlen
  set base := acc.length
  have get_y : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Fin 6),
      idxGetG (m ++ acc) j.val = some (fun x => x j) := fun m j => by
    rw [idxGetG_append m acc j.val (by have := j.isLt; omega)]; exact hpre.hy j
  let u0 : (Fin 6 → ℝ) → ℝ := fun x => x a + x b
  let u1 : (Fin 6 → ℝ) → ℝ := fun x => u0 x + x c
  let u2 : (Fin 6 → ℝ) → ℝ := fun x => u0 x - x c
  let u3 : (Fin 6 → ℝ) → ℝ := fun x => x a + x c
  let u4 : (Fin 6 → ℝ) → ℝ := fun x => u3 x - x b
  let u5 : (Fin 6 → ℝ) → ℝ := fun x => x b + x c
  let u6 : (Fin 6 → ℝ) → ℝ := fun x => u5 x - x a
  let u7 : (Fin 6 → ℝ) → ℝ := fun x => u1 x * u2 x
  let u8 : (Fin 6 → ℝ) → ℝ := fun x => u4 x * u6 x
  let u9 : (Fin 6 → ℝ) → ℝ := fun x => u7 x * u8 x
  have s0 : evalOxFunI acc (mk2 2 a.val b.val) = some u0 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hpre.hy a, hpre.hy b]; rfl
  have s1 : evalOxFunI ([u0] ++ acc) (mk2 2 base c.val) = some u1 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [show base = base + 0 from rfl, idxGetG_of_prefix _ acc 0 (by simp), get_y _ c]; rfl
  have s2 : evalOxFunI ([u1, u0] ++ acc) (mk2 3 base c.val) = some u2 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [show base = base + 0 from rfl, idxGetG_of_prefix _ acc 0 (by simp), get_y _ c]; rfl
  have s3 : evalOxFunI ([u2, u1, u0] ++ acc) (mk2 2 a.val c.val) = some u3 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_y _ a, get_y _ c]; rfl
  have s4 : evalOxFunI ([u3, u2, u1, u0] ++ acc) (mk2 3 (base + 3) b.val) = some u4 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [idxGetG_of_prefix _ acc 3 (by simp), get_y _ b]; rfl
  have s5 : evalOxFunI ([u4, u3, u2, u1, u0] ++ acc) (mk2 2 b.val c.val) = some u5 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_y _ b, get_y _ c]; rfl
  have s6 : evalOxFunI ([u5, u4, u3, u2, u1, u0] ++ acc) (mk2 3 (base + 5) a.val) = some u6 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [idxGetG_of_prefix _ acc 5 (by simp), get_y _ a]; rfl
  have s7 : evalOxFunI ([u6, u5, u4, u3, u2, u1, u0] ++ acc) (mk2 4 (base + 1) (base + 2)) = some u7 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [idxGetG_of_prefix _ acc 1 (by simp), idxGetG_of_prefix _ acc 2 (by simp)]; rfl
  have s8 : evalOxFunI ([u7, u6, u5, u4, u3, u2, u1, u0] ++ acc) (mk2 4 (base + 4) (base + 6)) = some u8 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [idxGetG_of_prefix _ acc 4 (by simp), idxGetG_of_prefix _ acc 6 (by simp)]; rfl
  have s9 : evalOxFunI ([u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ acc) (mk2 4 (base + 7) (base + 8)) = some u9 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [idxGetG_of_prefix _ acc 7 (by simp), idxGetG_of_prefix _ acc 8 (by simp)]; rfl
  refine ⟨[u9, u8, u7, u6, u5, u4, u3, u2, u1, u0], ?_, rfl, ?_⟩
  · unfold heronUpsNodes
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
      (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9 rfl)))))))))
  · rw [idxGetG_of_prefix _ acc 9 (by simp)]
    exact some_eq_some_of_fun fun x => upsX_sq_heron (x a) (x b) (x c)

/-- Compositional fold of `derivCoefBlock`. -/
private theorem fold_derivCoefBlock {ns : Bool} {acc : List ((Fin 6 → ℝ) → ℝ)}
    (hpre : DerivPreludeInv ns acc) (cfg : OxDebtCfg) (k : Fin 6)
    (negGIdx bIdx : Nat)
    (hng : negGIdx < acc.length) (hb : bIdx < acc.length)
    (hfng : idxGetG acc negGIdx = some (fun _ => -(if cfg.gHalf then (1 : ℝ) / 2 else 1)))
    (hfb : idxGetG acc bIdx = some (fun _ => (qrToQ cfg.cB : ℝ))) :
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalOxFunI (derivCoefBlock (cfg.lmMask k) (k == 0) k.val negGIdx bIdx acc.length) acc = some (more ++ acc) ∧
      more.length = (derivCoefBlock (cfg.lmMask k) (k == 0) k.val negGIdx bIdx acc.length).length ∧
      idxGetG (more ++ acc) (acc.length + more.length - 1) = some (oxDerivCoef cfg k) := by
  have hl := hpre.hlen
  set base := acc.length
  set gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  cases hm : cfg.lmMask k
  · -- !isLin
    let w0 : (Fin 6 → ℝ) → ℝ := fun _ => (4 * mm1 / Real.pi) * (-gR)
    have sw0 : evalOxFunI acc (mk2 4 45 negGIdx) = some w0 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hpre.h4Mm1Pi, hfng]; rfl
    by_cases hk0 : k = 0
    · subst hk0
      let w1 : (Fin 6 → ℝ) → ℝ := fun x => w0 x + (qrToQ cfg.cB : ℝ)
      have sw1 : evalOxFunI ([w0] ++ acc) (mk2 2 base bIdx) = some w1 := by
        dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [show base = base + 0 from rfl, idxGetG_of_prefix _ acc 0 (by simp),
            idxGetG_append [w0] acc bIdx hb, hfb]; rfl
      refine ⟨[w1, w0], ?_, rfl, ?_⟩
      · unfold derivCoefBlock; simp only [Bool.not_false, beq_self_eq_true, ite_true, List.length_singleton]
        simpa [base] using fold_cons_eq sw0 (fold_cons_eq sw1 rfl)
      · simp only [List.length_cons, List.length_nil]
        rw [show base + 2 - 1 = base + 1 by omega, idxGetG_of_prefix _ acc 1 (by simp)]
        refine some_eq_some_of_fun fun x => ?_
        unfold oxDerivCoef; simp [hm, w1, w0, gR]
    · have hbeq : (k == 0) = false := beq_false_of_ne hk0
      refine ⟨[w0], ?_, by unfold derivCoefBlock; simp [hbeq], ?_⟩
      · unfold derivCoefBlock; simp only [Bool.not_false, hbeq, ite_false, ite_true, List.length_singleton]
        exact fold_cons_eq sw0 rfl
      · simp only [List.length_cons, List.length_nil]
        rw [show base + 1 - 1 = base + 0 by omega, idxGetG_of_prefix _ acc 0 (by simp)]
        refine some_eq_some_of_fun fun x => ?_
        unfold oxDerivCoef; simp [hm, hk0, w0, gR]
  · -- isLin
    let t0 : (Fin 6 → ℝ) → ℝ := fun x => x k * gchi1R
    let t1 : (Fin 6 → ℝ) → ℝ := fun x => gchi0R + t0 x
    let w0 : (Fin 6 → ℝ) → ℝ := fun x => t1 x * (-gR)
    have st0 : evalOxFunI acc (mk2 4 k.val 47) = some t0 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hpre.hy k, hpre.hGchi1]; rfl
    have st1 : evalOxFunI ([t0] ++ acc) (mk2 2 46 base) = some t1 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_append [t0] acc 46 (by omega), hpre.hGchi0,
          show base = base + 0 from rfl, idxGetG_of_prefix _ acc 0 (by simp)]; rfl
    have sw0 : evalOxFunI ([t1, t0] ++ acc) (mk2 4 (base + 1) negGIdx) = some w0 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_of_prefix _ acc 1 (by simp), idxGetG_append [t1, t0] acc negGIdx hng, hfng]; rfl
    by_cases hk0 : k = 0
    · subst hk0
      let w1 : (Fin 6 → ℝ) → ℝ := fun x => w0 x + (qrToQ cfg.cB : ℝ)
      have sw1 : evalOxFunI ([w0, t1, t0] ++ acc) (mk2 2 (base + 2) bIdx) = some w1 := by
        dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [idxGetG_of_prefix _ acc 2 (by simp), idxGetG_append _ acc bIdx hb, hfb]; rfl
      refine ⟨[w1, w0, t1, t0], ?_, rfl, ?_⟩
      · unfold derivCoefBlock; simp only [Bool.not_true, beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false, List.length_cons, List.length_nil]
        simpa [base] using fold_cons_eq st0 (fold_cons_eq st1 (fold_cons_eq sw0 (fold_cons_eq sw1 rfl)))
      · simp only [List.length_cons, List.length_nil]
        rw [show base + 4 - 1 = base + 3 by omega, idxGetG_of_prefix _ acc 3 (by simp)]
        refine some_eq_some_of_fun fun x => ?_
        unfold oxDerivCoef; simp [hm, w1, w0, t1, t0, gR]
    · have hbeq : (k == 0) = false := beq_false_of_ne hk0
      refine ⟨[w0, t1, t0], ?_, by unfold derivCoefBlock; simp [hbeq], ?_⟩
      · unfold derivCoefBlock; simp only [Bool.not_true, hbeq, ite_false, Bool.false_eq_true, List.length_cons, List.length_nil]
        exact fold_cons_eq st0 (fold_cons_eq st1 (fold_cons_eq sw0 rfl))
      · simp only [List.length_cons, List.length_nil]
        rw [show base + 3 - 1 = base + 2 by omega, idxGetG_of_prefix _ acc 2 (by simp)]
        refine some_eq_some_of_fun fun x => ?_
        unfold oxDerivCoef; simp [hm, hk0, w0, t1, t0, gR]

/-- Generic compositional fold of Euclidean Schläfli `derivAlgBody`: proves ONE theorem
covering ALL THREE algebraic cores (`oxDerivAlg4`, `oxDerivAlg1`, `oxDerivAlg2`)! -/
private theorem fold_derivAlgBody {ns : Bool} {acc : List ((Fin 6 → ℝ) → ℝ)}
    (hpre : DerivPreludeInv ns acc) (cfg : OxDebtCfg)
    (j opp a1 a2 b1 b2 : Fin 6)
    (dxJ da1 da2 db1 db2 cOpp cA1 cA2 cB1 cB2 cJ : Nat)
    (fDxJ fDa1 fDa2 fDb1 fDb2 fCOpp fCA1 fCA2 fCB1 fCB2 fCJ : (Fin 6 → ℝ) → ℝ)
    (hDxJ : dxJ < acc.length ∧ idxGetG acc dxJ = some fDxJ)
    (hDa1 : da1 < acc.length ∧ idxGetG acc da1 = some fDa1)
    (hDa2 : da2 < acc.length ∧ idxGetG acc da2 = some fDa2)
    (hDb1 : db1 < acc.length ∧ idxGetG acc db1 = some fDb1)
    (hDb2 : db2 < acc.length ∧ idxGetG acc db2 = some fDb2)
    (hCOpp : cOpp < acc.length ∧ idxGetG acc cOpp = some fCOpp)
    (hCA1 : cA1 < acc.length ∧ idxGetG acc cA1 = some fCA1)
    (hCA2 : cA2 < acc.length ∧ idxGetG acc cA2 = some fCA2)
    (hCB1 : cB1 < acc.length ∧ idxGetG acc cB1 = some fCB1)
    (hCB2 : cB2 < acc.length ∧ idxGetG acc cB2 = some fCB2)
    (hCJ : cJ < acc.length ∧ idxGetG acc cJ = some fCJ) :
    let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
    let res : (Fin 6 → ℝ) → ℝ := fun x =>
      let Ua := upsX (x j * x j) (x a1 * x a1) (x a2 * x a2)
      let Ub := upsX (x j * x j) (x b1 * x b1) (x b2 * x b2)
      let dsum :=
        (fCOpp x * x j - fCJ x * x opp) * x opp
        - ((fCA1 x * x j - fCJ x * x a1) * x a1 * fDa1 x + (fCA2 x * x j - fCJ x * x a2) * x a2 * fDa2 x) * Ua⁻¹
        - ((fCB1 x * x j - fCJ x * x b1) * x b1 * fDb1 x + (fCB2 x * x j - fCJ x * x b2) * x b2 * fDb2 x) * Ub⁻¹
      (x j * fDxJ x) * (gR / 12) + dsum * 2
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalOxFunI (derivAlgBody cfg j.val opp.val dxJ a1.val a2.val da1 da2 b1.val b2.val db1 db2
        cOpp cA1 cA2 cB1 cB2 cJ acc.length) acc = some (res :: more ++ acc) ∧
      (res :: more).length = 57 := by
  have hl := hpre.hlen
  obtain ⟨mUa, hfUa, hlUa, hgUa⟩ := fold_heronUps hpre j a1 a2
  have hp1 := hpre.append mUa
  have hl1 : (mUa ++ acc).length = acc.length + 10 := by simp [hlUa]; omega
  obtain ⟨mUb, hfUb, hlUb, hgUb⟩ := fold_heronUps hp1 j b1 b2
  set acc2 := mUb ++ (mUa ++ acc)
  have hp2 : DerivPreludeInv ns acc2 := hp1.append mUb
  have hl2 : acc2.length = acc.length + 20 := by simp [acc2, hlUb, hl1]; omega
  rw [hl1] at hfUb hgUb
  have hgetUa : idxGetG acc2 (acc.length + 9) = some (fun x => upsX (x j * x j) (x a1 * x a1) (x a2 * x a2)) := by
    rw [show acc2 = mUb ++ (mUa ++ acc) from rfl, idxGetG_append mUb _ _ (by omega), hgUa]
  have hgetUb : idxGetG acc2 (acc.length + 19) = some (fun x => upsX (x j * x j) (x b1 * x b1) (x b2 * x b2)) := by
    simpa [acc2, Nat.add_assoc] using hgUb
  have get_acc : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat) (f : (Fin 6 → ℝ) → ℝ),
      idx < acc.length ∧ idxGetG acc idx = some f → idxGetG (m ++ acc2) idx = some f := by
    intro m idx f ⟨hlt, hf⟩
    rw [idxGetG_append m acc2 idx (by omega), show acc2 = (mUb ++ mUa) ++ acc by simp [acc2, List.append_assoc],
        idxGetG_append (mUb ++ mUa) acc idx hlt, hf]
  have get_y : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (i : Fin 6), idxGetG (m ++ acc2) i.val = some (fun x => x i) := fun m i => by
    rw [idxGetG_append m acc2 i.val (by have := i.isLt; omega)]; exact hp2.hy i
  have get_pre : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 49 → idxGetG (m ++ acc2) idx = idxGetG acc2 idx := fun m idx hi =>
    idxGetG_append m acc2 idx (by omega)
  set r := acc.length + 20
  have hr : r = acc2.length := hl2.symm
  let Ua : (Fin 6 → ℝ) → ℝ := fun x => upsX (x j * x j) (x a1 * x a1) (x a2 * x a2)
  let Ub : (Fin 6 → ℝ) → ℝ := fun x => upsX (x j * x j) (x b1 * x b1) (x b2 * x b2)
  let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  have hcVol : ((tQR (if cfg.gHalf then (⟨1, 23⟩ : OxI.QR) else ⟨1, 11⟩)).toQ : ℝ) = gR / 12 := by
    cases hg : cfg.gHalf <;> (dsimp only [gR]; simp only [hg, Bool.false_eq_true, ite_false, ite_true]; rw [tQR_mk]; norm_num [QR.toQ])
  let t0 : (Fin 6 → ℝ) → ℝ := fun x => (Ua x)⁻¹
  let t1 : (Fin 6 → ℝ) → ℝ := fun x => (Ub x)⁻¹
  let t2 : (Fin 6 → ℝ) → ℝ := fun x => fCOpp x * x j
  let t3 : (Fin 6 → ℝ) → ℝ := fun x => fCJ x * x opp
  let t4 : (Fin 6 → ℝ) → ℝ := fun x => t2 x - t3 x
  let t5 : (Fin 6 → ℝ) → ℝ := fun x => t4 x * x opp
  let t6 : (Fin 6 → ℝ) → ℝ := fun x => fCA1 x * x j
  let t7 : (Fin 6 → ℝ) → ℝ := fun x => fCJ x * x a1
  let t8 : (Fin 6 → ℝ) → ℝ := fun x => t6 x - t7 x
  let t9 : (Fin 6 → ℝ) → ℝ := fun x => t8 x * x a1
  let t10 : (Fin 6 → ℝ) → ℝ := fun x => t9 x * fDa1 x
  let t11 : (Fin 6 → ℝ) → ℝ := fun x => fCA2 x * x j
  let t12 : (Fin 6 → ℝ) → ℝ := fun x => fCJ x * x a2
  let t13 : (Fin 6 → ℝ) → ℝ := fun x => t11 x - t12 x
  let t14 : (Fin 6 → ℝ) → ℝ := fun x => t13 x * x a2
  let t15 : (Fin 6 → ℝ) → ℝ := fun x => t14 x * fDa2 x
  let t16 : (Fin 6 → ℝ) → ℝ := fun x => t10 x + t15 x
  let t17 : (Fin 6 → ℝ) → ℝ := fun x => t16 x * t0 x
  let t18 : (Fin 6 → ℝ) → ℝ := fun x => t5 x - t17 x
  let t19 : (Fin 6 → ℝ) → ℝ := fun x => fCB1 x * x j
  let t20 : (Fin 6 → ℝ) → ℝ := fun x => fCJ x * x b1
  let t21 : (Fin 6 → ℝ) → ℝ := fun x => t19 x - t20 x
  let t22 : (Fin 6 → ℝ) → ℝ := fun x => t21 x * x b1
  let t23 : (Fin 6 → ℝ) → ℝ := fun x => t22 x * fDb1 x
  let t24 : (Fin 6 → ℝ) → ℝ := fun x => fCB2 x * x j
  let t25 : (Fin 6 → ℝ) → ℝ := fun x => fCJ x * x b2
  let t26 : (Fin 6 → ℝ) → ℝ := fun x => t24 x - t25 x
  let t27 : (Fin 6 → ℝ) → ℝ := fun x => t26 x * x b2
  let t28 : (Fin 6 → ℝ) → ℝ := fun x => t27 x * fDb2 x
  let t29 : (Fin 6 → ℝ) → ℝ := fun x => t23 x + t28 x
  let t30 : (Fin 6 → ℝ) → ℝ := fun x => t29 x * t1 x
  let t31 : (Fin 6 → ℝ) → ℝ := fun x => t18 x - t30 x
  let t32 : (Fin 6 → ℝ) → ℝ := fun x => t31 x * 2
  let t33 : (Fin 6 → ℝ) → ℝ := fun _ => gR / 12
  let t34 : (Fin 6 → ℝ) → ℝ := fun x => x j * fDxJ x
  let t35 : (Fin 6 → ℝ) → ℝ := fun x => t34 x * t33 x
  let t36 : (Fin 6 → ℝ) → ℝ := fun x => t35 x + t32 x
  have s0 : evalOxFunI acc2 (mk2 5 (acc.length + 9) 0) = some t0 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hgetUa]; rfl
  have s1 : evalOxFunI ([t0] ++ acc2) (mk2 5 (acc.length + 19) 0) = some t1 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [idxGetG_append [t0] acc2 (acc.length + 19) (by omega), hgetUb]; rfl
  have s2 : evalOxFunI ([t1, t0] ++ acc2) (mk2 4 cOpp j.val) = some t2 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_acc _ cOpp fCOpp hCOpp, get_y _ j]; rfl
  have s3 : evalOxFunI ([t2, t1, t0] ++ acc2) (mk2 4 cJ opp.val) = some t3 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_acc _ cJ fCJ hCJ, get_y _ opp]; rfl
  have s4 : evalOxFunI ([t3, t2, t1, t0] ++ acc2) (mk2 3 (r + 2) (r + 3)) = some t4 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 2 (by simp), idxGetG_of_prefix _ acc2 3 (by simp)]; rfl
  have s5 : evalOxFunI ([t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 4) opp.val) = some t5 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 4 (by simp), get_y _ opp]; rfl
  have s6 : evalOxFunI ([t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 cA1 j.val) = some t6 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_acc _ cA1 fCA1 hCA1, get_y _ j]; rfl
  have s7 : evalOxFunI ([t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 cJ a1.val) = some t7 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_acc _ cJ fCJ hCJ, get_y _ a1]; rfl
  have s8 : evalOxFunI ([t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 3 (r + 6) (r + 7)) = some t8 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 6 (by simp), idxGetG_of_prefix _ acc2 7 (by simp)]; rfl
  have s9 : evalOxFunI ([t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 8) a1.val) = some t9 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 8 (by simp), get_y _ a1]; rfl
  have s10 : evalOxFunI ([t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 9) da1) = some t10 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 9 (by simp), get_acc _ da1 fDa1 hDa1]; rfl
  have s11 : evalOxFunI ([t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 cA2 j.val) = some t11 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_acc _ cA2 fCA2 hCA2, get_y _ j]; rfl
  have s12 : evalOxFunI ([t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 cJ a2.val) = some t12 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_acc _ cJ fCJ hCJ, get_y _ a2]; rfl
  have s13 : evalOxFunI ([t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 3 (r + 11) (r + 12)) = some t13 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 11 (by simp), idxGetG_of_prefix _ acc2 12 (by simp)]; rfl
  have s14 : evalOxFunI ([t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 13) a2.val) = some t14 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 13 (by simp), get_y _ a2]; rfl
  have s15 : evalOxFunI ([t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 14) da2) = some t15 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 14 (by simp), get_acc _ da2 fDa2 hDa2]; rfl
  have s16 : evalOxFunI ([t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 2 (r + 10) (r + 15)) = some t16 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 10 (by simp), idxGetG_of_prefix _ acc2 15 (by simp)]; rfl
  have s17 : evalOxFunI ([t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 16) r) = some t17 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 16 (by simp), show acc2.length = acc2.length + 0 from rfl,
        idxGetG_of_prefix _ acc2 0 (by simp)]; rfl
  have s18 : evalOxFunI ([t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 3 (r + 5) (r + 17)) = some t18 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 5 (by simp), idxGetG_of_prefix _ acc2 17 (by simp)]; rfl
  have s19 : evalOxFunI ([t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 cB1 j.val) = some t19 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_acc _ cB1 fCB1 hCB1, get_y _ j]; rfl
  have s20 : evalOxFunI ([t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 cJ b1.val) = some t20 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_acc _ cJ fCJ hCJ, get_y _ b1]; rfl
  have s21 : evalOxFunI ([t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 3 (r + 19) (r + 20)) = some t21 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 19 (by simp), idxGetG_of_prefix _ acc2 20 (by simp)]; rfl
  have s22 : evalOxFunI ([t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 21) b1.val) = some t22 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 21 (by simp), get_y _ b1]; rfl
  have s23 : evalOxFunI ([t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 22) db1) = some t23 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 22 (by simp), get_acc _ db1 fDb1 hDb1]; rfl
  have s24 : evalOxFunI ([t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 cB2 j.val) = some t24 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_acc _ cB2 fCB2 hCB2, get_y _ j]; rfl
  have s25 : evalOxFunI ([t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 cJ b2.val) = some t25 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_acc _ cJ fCJ hCJ, get_y _ b2]; rfl
  have s26 : evalOxFunI ([t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 3 (r + 24) (r + 25)) = some t26 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 24 (by simp), idxGetG_of_prefix _ acc2 25 (by simp)]; rfl
  have s27 : evalOxFunI ([t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 26) b2.val) = some t27 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 26 (by simp), get_y _ b2]; rfl
  have s28 : evalOxFunI ([t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 27) db2) = some t28 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 27 (by simp), get_acc _ db2 fDb2 hDb2]; rfl
  have s29 : evalOxFunI ([t28, t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 2 (r + 23) (r + 28)) = some t29 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 23 (by simp), idxGetG_of_prefix _ acc2 28 (by simp)]; rfl
  have s30 : evalOxFunI ([t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 29) (r + 1)) = some t30 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 29 (by simp), idxGetG_of_prefix _ acc2 1 (by simp)]; rfl
  have s31 : evalOxFunI ([t30, t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 3 (r + 18) (r + 30)) = some t31 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 18 (by simp), idxGetG_of_prefix _ acc2 30 (by simp)]; rfl
  have s32 : evalOxFunI ([t31, t30, t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 31) 14) = some t32 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 31 (by simp), get_pre _ 14 (by decide), hp2.hc2]; rfl
  have s33 : evalOxFunI ([t32, t31, t30, t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2)
      (mkc (if cfg.gHalf then ⟨1, 23⟩ else ⟨1, 11⟩)) = some t33 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mkc]; rw [hcVol]; rfl
  have s34 : evalOxFunI ([t33, t32, t31, t30, t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 j.val dxJ) = some t34 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_y _ j, get_acc _ dxJ fDxJ hDxJ]; rfl
  have s35 : evalOxFunI ([t34, t33, t32, t31, t30, t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 34) (r + 33)) = some t35 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 34 (by simp), idxGetG_of_prefix _ acc2 33 (by simp)]; rfl
  have s36 : evalOxFunI ([t35, t34, t33, t32, t31, t30, t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 2 (r + 35) (r + 32)) = some t36 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 35 (by simp), idxGetG_of_prefix _ acc2 32 (by simp)]; rfl
  let tailList : List ((Fin 6 → ℝ) → ℝ) :=
    [t35, t34, t33, t32, t31, t30, t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19,
     t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0]
  have htail : FoldI evalOxFunI (derivAlgBody cfg j.val opp.val dxJ a1.val a2.val da1 da2 b1.val b2.val db1 db2
      cOpp cA1 cA2 cB1 cB2 cJ acc.length) acc = some (t36 :: (tailList ++ mUb ++ mUa) ++ acc) := by
    unfold derivAlgBody
    have h12 : FoldI evalOxFunI (heronUpsNodes j.val a1.val a2.val acc.length ++
        heronUpsNodes j.val b1.val b2.val (acc.length + 10)) acc = some acc2 :=
      fold_append_chain hfUa hfUb
    have ht : FoldI evalOxFunI [
        mk2 5 (acc.length + 9) 0, mk2 5 (acc.length + 19) 0,
        mk2 4 cOpp j.val, mk2 4 cJ opp.val, mk2 3 (r+2) (r+3), mk2 4 (r+4) opp.val,
        mk2 4 cA1 j.val, mk2 4 cJ a1.val, mk2 3 (r+6) (r+7), mk2 4 (r+8) a1.val, mk2 4 (r+9) da1,
        mk2 4 cA2 j.val, mk2 4 cJ a2.val, mk2 3 (r+11) (r+12), mk2 4 (r+13) a2.val, mk2 4 (r+14) da2,
        mk2 2 (r+10) (r+15), mk2 4 (r+16) r, mk2 3 (r+5) (r+17),
        mk2 4 cB1 j.val, mk2 4 cJ b1.val, mk2 3 (r+19) (r+20), mk2 4 (r+21) b1.val, mk2 4 (r+22) db1,
        mk2 4 cB2 j.val, mk2 4 cJ b2.val, mk2 3 (r+24) (r+25), mk2 4 (r+26) b2.val, mk2 4 (r+27) db2,
        mk2 2 (r+23) (r+28), mk2 4 (r+29) (r+1), mk2 3 (r+18) (r+30),
        mk2 4 (r+31) 14, mkc (if cfg.gHalf then ⟨1, 23⟩ else ⟨1, 11⟩),
        mk2 4 j.val dxJ, mk2 4 (r+34) (r+33), mk2 2 (r+35) (r+32)] acc2 =
        some (t36 :: tailList ++ acc2) :=
      fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
      (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9
      (fold_cons_eq s10 (fold_cons_eq s11 (fold_cons_eq s12 (fold_cons_eq s13 (fold_cons_eq s14
      (fold_cons_eq s15 (fold_cons_eq s16 (fold_cons_eq s17 (fold_cons_eq s18 (fold_cons_eq s19
      (fold_cons_eq s20 (fold_cons_eq s21 (fold_cons_eq s22 (fold_cons_eq s23 (fold_cons_eq s24
      (fold_cons_eq s25 (fold_cons_eq s26 (fold_cons_eq s27 (fold_cons_eq s28 (fold_cons_eq s29
      (fold_cons_eq s30 (fold_cons_eq s31 (fold_cons_eq s32 (fold_cons_eq s33 (fold_cons_eq s34
      (fold_cons_eq s35 (fold_cons_eq s36 rfl))))))))))))))))))))))))))))))))))))
    have hc := fold_append_chain h12 ht
    simpa only [List.append_assoc, List.cons_append, acc2, r] using hc
  refine ⟨tailList ++ mUb ++ mUa, ?_, by simp [tailList, hlUa, hlUb]⟩
  exact htail

/-- Root-box checker for derivative / MVT pinning boxes (same as `checkOxRootB` without the
6-dihedral `shift_lo` guard, which is only needed by 6-dih `mkOxNodes` and never by `Y4Mono`). -/
def checkDerivRootB (cfg : OxDebtCfg) (root : CBox6) : Bool :=
  boxValidB root.lo root.hi &&
  ((⟨2463, 999⟩ : OxI.QR).le (root.lo 0)) && ((root.hi 0).le ⟨26508, 9999⟩) &&
  ((List.finRange 6).all fun i =>
    (⟨2, 0⟩ : OxI.QR).le (root.lo i) &&
    (root.hi i).le ⟨28284, 9999⟩ &&
    (if cfg.lmMask i then (root.hi i).le ⟨63, 24⟩ else (⟨63, 24⟩ : OxI.QR).le (root.lo i)))

/-- Root-box invariants needed by `Y4Mono` (`delta >= 50`, `x_i >= 2 > 0`, `lmMask` consistency). -/
structure DerivRootCond (cfg : OxDebtCfg) (root : CBox6) : Prop where
  delta_ge50 : ∀ x, (tBox root).mem x → (50 : ℝ) ≤ deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  coord_pos  : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i
  coord_ge2  : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 2 ≤ x i
  lm_ok      : ∀ x, (tBox root).mem x → ∀ i : Fin 6,
    if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i

theorem derivRootCond_of_checkDerivRootB (cfg : OxDebtCfg) (root : CBox6)
    (h : checkDerivRootB cfg root = true) : DerivRootCond cfg root := by
  unfold checkDerivRootB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hval, h0lo⟩, h0hi⟩, hcoords⟩ := h
  have hlo2 : ∀ i : Fin 6, (2 : ℚ) ≤ qrToQ (root.lo i) := by
    intro i
    have hi := (hcoords i (List.mem_finRange i)).1.1
    simp only [c_QR_le, tQR_mk] at hi
    have hq := (toQ_le _ _).mp hi
    rwa [show (⟨2, 0⟩ : QR).toQ = 2 by norm_num [QR.toQ]] at hq
  have hhiU : ∀ i : Fin 6, qrToQ (root.hi i) ≤ (28284 : ℚ) / 10000 := by
    intro i
    have hi := (hcoords i (List.mem_finRange i)).1.2
    simp only [c_QR_le, tQR_mk] at hi
    have hq := (toQ_le _ _).mp hi
    rwa [show (⟨28284, 9999⟩ : QR).toQ = (28284 : ℚ) / 10000 by norm_num [QR.toQ]] at hq
  have hdelta : ∀ x, (tBox root).mem x → (50 : ℝ) ≤ deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by
    intro x hx
    have h0l : (2463 / 1000 : ℝ) ≤ x 0 := by
      simp only [c_QR_le, tQR_mk] at h0lo
      have hq := (toQ_le _ _).mp h0lo
      rw [show (⟨2463, 999⟩ : QR).toQ = (2463 : ℚ) / 1000 by norm_num [QR.toQ]] at hq
      have hq' : (((2463 : ℚ) / 1000 : ℚ) : ℝ) ≤ ((tQR (root.lo 0)).toQ : ℝ) := by exact_mod_cast hq
      push_cast at hq'; exact le_trans hq' (hx 0).1
    have h0h : x 0 ≤ (26508 / 10000 : ℝ) := by
      simp only [c_QR_le, tQR_mk] at h0hi
      have hq := (toQ_le _ _).mp h0hi
      rw [show (⟨26508, 9999⟩ : QR).toQ = (26508 : ℚ) / 10000 by norm_num [QR.toQ]] at hq
      have hq' : ((tQR (root.hi 0)).toQ : ℝ) ≤ (((26508 : ℚ) / 10000 : ℚ) : ℝ) := by exact_mod_cast hq
      push_cast at hq'; exact le_trans (hx 0).2 hq'
    have hsq_b : ∀ i : Fin 6, (4 : ℝ) ≤ x i * x i ∧ x i * x i ≤ (8 : ℝ) := by
      intro i
      have hl : (2 : ℝ) ≤ x i := le_trans (by exact_mod_cast hlo2 i) (hx i).1
      have hhi' : ((tQR (root.hi i)).toQ : ℝ) ≤ (((28284 : ℚ) / 10000 : ℚ) : ℝ) := by exact_mod_cast hhiU i
      push_cast at hhi'
      have hh : x i ≤ (28284 / 10000 : ℝ) := le_trans (hx i).2 hhi'
      exact ⟨by nlinarith, by nlinarith⟩
    exact Kepler.NliBanks5.dX_box_ge_wide _ _ _ _ _ _
      (by nlinarith) (by nlinarith)
      (hsq_b 1).1 (hsq_b 1).2 (hsq_b 2).1 (hsq_b 2).2
      (hsq_b 3).1 (hsq_b 3).2 (hsq_b 4).1 (hsq_b 4).2
      (hsq_b 5).1 (hsq_b 5).2
  refine ⟨hdelta, ?_, ?_, ?_⟩
  · intro x hx i
    have hl : (2 : ℝ) ≤ x i := le_trans (by exact_mod_cast hlo2 i) (hx i).1
    linarith
  · intro x hx i
    exact le_trans (by exact_mod_cast hlo2 i) (hx i).1
  · intro x hx i
    have hlm := (hcoords i (List.mem_finRange i)).2
    have h2h0 : (2 * h0 : ℝ) = ((⟨63, 24⟩ : QR).toQ : ℝ) := by
      rw [show (⟨63, 24⟩ : QR).toQ = (63 : ℚ) / 25 by norm_num [QR.toQ]]
      unfold h0; norm_num
    rw [h2h0]
    by_cases hm : cfg.lmMask i = true
    · simp only [hm, ite_true, c_QR_le, tQR_mk] at hlm ⊢
      exact le_trans (hx i).2 (by exact_mod_cast (toQ_le _ _).mp hlm)
    · simp only [hm, Bool.false_eq_true, ite_false, c_QR_le, tQR_mk] at hlm ⊢
      exact le_trans (by exact_mod_cast (toQ_le _ _).mp hlm) (hx i).1

/-- Extra side-condition for `d2` evaluation (`0 < dXPartY 4 x`, so `den + dX_4 > 0` and `shift_lo` holds). -/
def DerivD2Cond (mode : OxDerivMode) (root : CBox6) : Prop :=
  mode = .d2 → ∀ x, (tBox root).mem x → 0 < dXPartY 4 x

/-- Master evaluation theorem for `mkOxDerivNodes` across ALL 4 modes (`d4Alg`, `d4Full`, `d1`, `d2`)! -/
theorem mkOxDerivNodes_eval {cfg : OxDebtCfg} {root : CBox6} (hroot : DerivRootCond cfg root)
    (mode : OxDerivMode) (hd2 : DerivD2Cond mode root) (s0 s1 s2 s3 : OxI.QR) :
    ∃ (f : (Fin 6 → ℝ) → ℝ) (rest : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI (mkOxDerivNodes mode cfg s0 s1 s2 s3) [] = some (f :: rest) ∧
      (∀ x, (tBox root).mem x → f x = oxDerivTarget mode cfg x) := by
  set ns : Bool := mode != .d4Alg
  obtain ⟨acc0, hf0, hl0, hp0⟩ := fold_derivPrelude ns s0 s1 s2 s3
  obtain ⟨acc1, hf1, hl1, hdx1⟩ := fold_dxAll hp0 hl0
  -- Fold head = [mkc cNegG, mkc cfg.cB]
  set gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  have hnegG_q : ((tQR (if cfg.gHalf then (⟨-1, 1⟩ : OxI.QR) else ⟨-1, 0⟩)).toQ : ℝ) = -gR := by
    cases hg : cfg.gHalf <;> (dsimp only [gR]; simp only [hg, Bool.false_eq_true, ite_false, ite_true]; rw [tQR_mk]; norm_num [QR.toQ])
  let fNegG : (Fin 6 → ℝ) → ℝ := fun _ => -gR
  let fB : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ cfg.cB : ℝ)
  have hfHead : FoldI evalOxFunI [mkc (if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩), mkc cfg.cB] acc1 =
      some ([fB, fNegG] ++ acc1) := by
    have s0' : evalOxFunI acc1 (mkc (if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩)) = some fNegG := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mkc]; rw [hnegG_q]; rfl
    have s1' : evalOxFunI (fNegG :: acc1) (mkc cfg.cB) = some fB := rfl
    exact fold_cons_eq s0' (fold_cons_eq s1' rfl)
  set accH := [fB, fNegG] ++ acc1
  have hlH : accH.length = 105 := by simp [accH, hl1]
  have hdxH : DxAllInv ns accH := hdx1.append [fB, fNegG]
  have hngH : idxGetG accH 103 = some fNegG := by
    rw [show accH = [fB, fNegG] ++ acc1 from rfl, show 103 = acc1.length + 0 by omega,
        idxGetG_of_prefix _ acc1 0 (by simp)]; rfl
  have hbH : idxGetG accH 104 = some fB := by
    rw [show accH = [fB, fNegG] ++ acc1 from rfl, show 104 = acc1.length + 1 by omega,
        idxGetG_of_prefix _ acc1 1 (by simp)]; rfl
  -- Fold the 6 coefficient blocks k0..k5
  obtain ⟨cm0, hfk0, hlk0, hgk0⟩ := fold_derivCoefBlock hdxH.pre cfg 0 103 104 (by omega) (by omega) hngH hbH
  set accK0 := cm0 ++ accH
  have hdxK0 := hdxH.append cm0
  have hngK0 : idxGetG accK0 103 = some fNegG := by rw [idxGetG_append cm0 accH 103 (by omega)]; exact hngH
  have hbK0 : idxGetG accK0 104 = some fB := by rw [idxGetG_append cm0 accH 104 (by omega)]; exact hbH
  obtain ⟨cm1, hfk1, hlk1, hgk1⟩ := fold_derivCoefBlock hdxK0.pre cfg 1 103 104 (by simp [accK0]; omega) (by simp [accK0]; omega) hngK0 hbK0
  set accK1 := cm1 ++ accK0
  have hdxK1 := hdxK0.append cm1
  have hngK1 : idxGetG accK1 103 = some fNegG := by rw [idxGetG_append cm1 accK0 103 (by simp [accK0]; omega)]; exact hngK0
  have hbK1 : idxGetG accK1 104 = some fB := by rw [idxGetG_append cm1 accK0 104 (by simp [accK0]; omega)]; exact hbK0
  obtain ⟨cm2, hfk2, hlk2, hgk2⟩ := fold_derivCoefBlock hdxK1.pre cfg 2 103 104 (by simp [accK1, accK0]; omega) (by simp [accK1, accK0]; omega) hngK1 hbK1
  set accK2 := cm2 ++ accK1
  have hdxK2 := hdxK1.append cm2
  have hngK2 : idxGetG accK2 103 = some fNegG := by rw [idxGetG_append cm2 accK1 103 (by simp [accK1, accK0]; omega)]; exact hngK1
  have hbK2 : idxGetG accK2 104 = some fB := by rw [idxGetG_append cm2 accK1 104 (by simp [accK1, accK0]; omega)]; exact hbK1
  obtain ⟨cm3, hfk3, hlk3, hgk3⟩ := fold_derivCoefBlock hdxK2.pre cfg 3 103 104 (by simp [accK2, accK1, accK0]; omega) (by simp [accK2, accK1, accK0]; omega) hngK2 hbK2
  set accK3 := cm3 ++ accK2
  have hdxK3 := hdxK2.append cm3
  have hngK3 : idxGetG accK3 103 = some fNegG := by rw [idxGetG_append cm3 accK2 103 (by simp [accK2, accK1, accK0]; omega)]; exact hngK2
  have hbK3 : idxGetG accK3 104 = some fB := by rw [idxGetG_append cm3 accK2 104 (by simp [accK2, accK1, accK0]; omega)]; exact hbK2
  obtain ⟨cm4, hfk4, hlk4, hgk4⟩ := fold_derivCoefBlock hdxK3.pre cfg 4 103 104 (by simp [accK3, accK2, accK1, accK0]; omega) (by simp [accK3, accK2, accK1, accK0]; omega) hngK3 hbK3
  set accK4 := cm4 ++ accK3
  have hdxK4 := hdxK3.append cm4
  have hngK4 : idxGetG accK4 103 = some fNegG := by rw [idxGetG_append cm4 accK3 103 (by simp [accK3, accK2, accK1, accK0]; omega)]; exact hngK3
  have hbK4 : idxGetG accK4 104 = some fB := by rw [idxGetG_append cm4 accK3 104 (by simp [accK3, accK2, accK1, accK0]; omega)]; exact hbK3
  obtain ⟨cm5, hfk5, hlk5, hgk5⟩ := fold_derivCoefBlock hdxK4.pre cfg 5 103 104 (by simp [accK4, accK3, accK2, accK1, accK0]; omega) (by simp [accK4, accK3, accK2, accK1, accK0]; omega) hngK4 hbK4
  set accP := cm5 ++ accK4
  have hdxP := hdxK4.append cm5
  -- Track exact indices c0..c5 and bAlg = accP.length
  have hcm_pos : ∀ (il iz : Bool) (k n b base : Nat), 1 ≤ (derivCoefBlock il iz k n b base).length := by
    intro il iz k n b base; unfold derivCoefBlock; cases il <;> cases iz <;> simp
  have hl0_pos : 1 ≤ cm0.length := by rw [hlk0]; exact hcm_pos _ _ _ _ _ _
  have hl1_pos : 1 ≤ cm1.length := by rw [hlk1]; exact hcm_pos _ _ _ _ _ _
  have hl2_pos : 1 ≤ cm2.length := by rw [hlk2]; exact hcm_pos _ _ _ _ _ _
  have hl3_pos : 1 ≤ cm3.length := by rw [hlk3]; exact hcm_pos _ _ _ _ _ _
  have hl4_pos : 1 ≤ cm4.length := by rw [hlk4]; exact hcm_pos _ _ _ _ _ _
  have hl5_pos : 1 ≤ cm5.length := by rw [hlk5]; exact hcm_pos _ _ _ _ _ _
  set c0 := accH.length + cm0.length - 1
  set c1 := accK0.length + cm1.length - 1
  set c2 := accK1.length + cm2.length - 1
  set c3 := accK2.length + cm3.length - 1
  set c4 := accK3.length + cm4.length - 1
  set c5 := accK4.length + cm5.length - 1
  have hc0 : c0 < accP.length ∧ idxGetG accP c0 = some (oxDerivCoef cfg 0) := by
    have hlt0 : c0 < accK0.length := by simp [accK0, c0]; omega
    refine ⟨by simp [accP, accK4, accK3, accK2, accK1]; omega, ?_⟩
    rw [show accP = (cm5 ++ cm4 ++ cm3 ++ cm2 ++ cm1) ++ accK0 by simp [accP, accK4, accK3, accK2, accK1, List.append_assoc],
        idxGetG_append _ accK0 c0 hlt0]; exact hgk0
  have hc1 : c1 < accP.length ∧ idxGetG accP c1 = some (oxDerivCoef cfg 1) := by
    have hlt1 : c1 < accK1.length := by simp [accK1, c1]; omega
    refine ⟨by simp [accP, accK4, accK3, accK2]; omega, ?_⟩
    rw [show accP = (cm5 ++ cm4 ++ cm3 ++ cm2) ++ accK1 by simp [accP, accK4, accK3, accK2, List.append_assoc],
        idxGetG_append _ accK1 c1 hlt1]; exact hgk1
  have hc2 : c2 < accP.length ∧ idxGetG accP c2 = some (oxDerivCoef cfg 2) := by
    have hlt2 : c2 < accK2.length := by simp [accK2, c2]; omega
    refine ⟨by simp [accP, accK4, accK3]; omega, ?_⟩
    rw [show accP = (cm5 ++ cm4 ++ cm3) ++ accK2 by simp [accP, accK4, accK3, List.append_assoc],
        idxGetG_append _ accK2 c2 hlt2]; exact hgk2
  have hc3 : c3 < accP.length ∧ idxGetG accP c3 = some (oxDerivCoef cfg 3) := by
    have hlt3 : c3 < accK3.length := by simp [accK3, c3]; omega
    refine ⟨by simp [accP, accK4]; omega, ?_⟩
    rw [show accP = (cm5 ++ cm4) ++ accK3 by simp [accP, accK4, List.append_assoc],
        idxGetG_append _ accK3 c3 hlt3]; exact hgk3
  have hc4 : c4 < accP.length ∧ idxGetG accP c4 = some (oxDerivCoef cfg 4) := by
    have hlt4 : c4 < accK4.length := by simp [accK4, c4]; omega
    refine ⟨by simp [accP]; omega, ?_⟩
    rw [idxGetG_append cm5 accK4 c4 hlt4]; exact hgk4
  have hc5 : c5 < accP.length ∧ idxGetG accP c5 = some (oxDerivCoef cfg 5) :=
    ⟨by simp [accP, c5]; omega, hgk5⟩
  have hdxP0 : 57 < accP.length ∧ idxGetG accP 57 = some (dXPartY 0) := ⟨by have := hdxP.hlen; omega, hdxP.hdx0⟩
  have hdxP1 : 66 < accP.length ∧ idxGetG accP 66 = some (dXPartY 1) := ⟨by have := hdxP.hlen; omega, hdxP.hdx1⟩
  have hdxP2 : 75 < accP.length ∧ idxGetG accP 75 = some (dXPartY 2) := ⟨by have := hdxP.hlen; omega, hdxP.hdx2⟩
  have hdxP3 : 84 < accP.length ∧ idxGetG accP 84 = some (dXPartY 3) := ⟨by have := hdxP.hlen; omega, hdxP.hdx3⟩
  have hdxP4 : 93 < accP.length ∧ idxGetG accP 93 = some (dXPartY 4) := ⟨by have := hdxP.hlen; omega, hdxP.hdx4⟩
  have hdxP5 : 102 < accP.length ∧ idxGetG accP 102 = some (dXPartY 5) := ⟨by have := hdxP.hlen; omega, hdxP.hdx5⟩
  -- Chain prefix fold cleanly matching `mkOxDerivNodes` let-bindings!
  have hPrefixFold :
      let pre := derivPreludeNodes ns s0 s1 s2 s3 ++ dxAllNodes
      let cNegG : OxI.QR := if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩
      let head : List (OxI.NNode 6) := [mkc cNegG, mkc cfg.cB]
      let b0 := 105
      let k0 := derivCoefBlock (cfg.lmMask 0) true  0 103 104 b0
      let b1 := b0 + k0.length
      let k1 := derivCoefBlock (cfg.lmMask 1) false 1 103 104 b1
      let b2 := b1 + k1.length
      let k2 := derivCoefBlock (cfg.lmMask 2) false 2 103 104 b2
      let b3 := b2 + k2.length
      let k3 := derivCoefBlock (cfg.lmMask 3) false 3 103 104 b3
      let b4 := b3 + k3.length
      let k4 := derivCoefBlock (cfg.lmMask 4) false 4 103 104 b4
      let b5 := b4 + k4.length
      let k5 := derivCoefBlock (cfg.lmMask 5) false 5 103 104 b5
      FoldI evalOxFunI (pre ++ head ++ k0 ++ k1 ++ k2 ++ k3 ++ k4 ++ k5) [] = some accP ∧
      b0 + k0.length - 1 = c0 ∧ b1 + k1.length - 1 = c1 ∧ b2 + k2.length - 1 = c2 ∧
      b3 + k3.length - 1 = c3 ∧ b4 + k4.length - 1 = c4 ∧ b5 + k5.length - 1 = c5 ∧
      b5 + k5.length = accP.length := by
    have eb0 : accH.length = 105 := hlH
    have hlk0' : cm0.length = (derivCoefBlock (cfg.lmMask 0) true 0 103 104 105).length := by
      rw [← eb0]; exact hlk0
    have eb1 : accK0.length = 105 + (derivCoefBlock (cfg.lmMask 0) true 0 103 104 105).length := by
      simp only [accK0, List.length_append, hlk0', eb0]; omega
    have hlk1' : cm1.length = (derivCoefBlock (cfg.lmMask 1) false 1 103 104 accK0.length).length := hlk1
    have eb2 : accK1.length = accK0.length + (derivCoefBlock (cfg.lmMask 1) false 1 103 104 accK0.length).length := by
      simp only [accK1, List.length_append, hlk1']; omega
    have hlk2' : cm2.length = (derivCoefBlock (cfg.lmMask 2) false 2 103 104 accK1.length).length := hlk2
    have eb3 : accK2.length = accK1.length + (derivCoefBlock (cfg.lmMask 2) false 2 103 104 accK1.length).length := by
      simp only [accK2, List.length_append, hlk2']; omega
    have hlk3' : cm3.length = (derivCoefBlock (cfg.lmMask 3) false 3 103 104 accK2.length).length := hlk3
    have eb4 : accK3.length = accK2.length + (derivCoefBlock (cfg.lmMask 3) false 3 103 104 accK2.length).length := by
      simp only [accK3, List.length_append, hlk3']; omega
    have hlk4' : cm4.length = (derivCoefBlock (cfg.lmMask 4) false 4 103 104 accK3.length).length := hlk4
    have eb5 : accK4.length = accK3.length + (derivCoefBlock (cfg.lmMask 4) false 4 103 104 accK3.length).length := by
      simp only [accK4, List.length_append, hlk4']; omega
    have hlk5' : cm5.length = (derivCoefBlock (cfg.lmMask 5) false 5 103 104 accK4.length).length := hlk5
    have eb6 : accP.length = accK4.length + (derivCoefBlock (cfg.lmMask 5) false 5 103 104 accK4.length).length := by
      simp only [accP, List.length_append, hlk5']; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fold_append_chain (a1 := accK4)
        (fold_append_chain (a1 := accK3)
          (fold_append_chain (a1 := accK2)
            (fold_append_chain (a1 := accK1)
              (fold_append_chain (a1 := accK0)
                (fold_append_chain (a1 := accH)
                  (fold_append_chain (fold_append_chain hf0 hf1) hfHead)
                  (by rw [← eb0]; exact hfk0))
                (by rw [← eb1]; exact hfk1))
              (by rw [← eb1, ← eb2]; exact hfk2))
            (by rw [← eb1, ← eb2, ← eb3]; exact hfk3))
          (by rw [← eb1, ← eb2, ← eb3, ← eb4]; exact hfk4))
        (by rw [← eb1, ← eb2, ← eb3, ← eb4, ← eb5]; exact hfk5)
    · dsimp only [c0]; rw [eb0, hlk0']
    · dsimp only [c1]; rw [← eb1, hlk1']
    · dsimp only [c2]; rw [← eb1, ← eb2, hlk2']
    · dsimp only [c3]; rw [← eb1, ← eb2, ← eb3, hlk3']
    · dsimp only [c4]; rw [← eb1, ← eb2, ← eb3, ← eb4, hlk4']
    · dsimp only [c5]; rw [← eb1, ← eb2, ← eb3, ← eb4, ← eb5, hlk5']
    · rw [← eb1, ← eb2, ← eb3, ← eb4, ← eb5, ← eb6]
  obtain ⟨hfPre, ec0, ec1, ec2, ec3, ec4, ec5, ebAlg⟩ := hPrefixFold
  -- Dispatch by the 4 modes!
  cases mode with
  | d4Alg =>
    obtain ⟨mAlg, hfAlg, _⟩ := fold_derivAlgBody hdxP.pre cfg 3 0 1 2 4 5
      84 102 93 75 66 c0 c1 c2 c4 c5 c3 _ _ _ _ _ _ _ _ _ _ _
      hdxP3 hdxP5 hdxP4 hdxP2 hdxP1 hc0 hc1 hc2 hc4 hc5 hc3
    refine ⟨oxDerivAlg4 cfg, mAlg ++ accP, ?_, fun _ _ => rfl⟩
    unfold mkOxDerivNodes
    dsimp only
    rw [ec0, ec1, ec2, ec3, ec4, ec5, ebAlg]
    exact fold_append_chain hfPre hfAlg
  | d4Full =>
    obtain ⟨mAlg, hfAlg, hlAlg⟩ := fold_derivAlgBody hdxP.pre cfg 3 0 1 2 4 5
      84 102 93 75 66 c0 c1 c2 c4 c5 c3 _ _ _ _ _ _ _ _ _ _ _
      hdxP3 hdxP5 hdxP4 hdxP2 hdxP1 hc0 hc1 hc2 hc4 hc5 hc3
    set accA := oxDerivAlg4 cfg :: mAlg ++ accP
    have hdxA : DxAllInv true accA := hdxP.append (oxDerivAlg4 cfg :: mAlg)
    have hlA : accA.length = accP.length + 57 := by
      simp only [List.length_cons] at hlAlg; simp [accA]; omega
    have hidxAlg : idxGetG accA (accP.length + 56) = some (oxDerivAlg4 cfg) := by
      have h : accP.length + 56 = (mAlg ++ accP).length := by simp [accA] at hlA ⊢; omega
      rw [h]; exact idxGetG_cons_top _ _
    cases hbm : cfg.hasBump
    · refine ⟨oxDerivAlg4 cfg, mAlg ++ accP, ?_, fun x _ => by unfold oxDerivTarget; simp [hbm]⟩
      unfold mkOxDerivNodes; dsimp only; simp only [hbm, Bool.not_false, ite_true, List.append_nil]
      rw [ec0, ec1, ec2, ec3, ec4, ec5, ebAlg]
      exact fold_append_chain hfPre hfAlg
    · have hqHalf : ((tQR ⟨1, 1⟩).toQ : ℝ) = 1 / 2 := by rw [tQR_mk]; norm_num [QR.toQ]
      have hqH0 : ((tQR ⟨63, 49⟩).toQ : ℝ) = 63 / 50 := by rw [tQR_mk]; norm_num [QR.toQ]
      have hqKB : ((tQR ⟨125000, 106928⟩).toQ : ℝ) = 125000 / 106929 := by rw [tQR_mk]; norm_num [QR.toQ]
      set t := accA.length
      let q0 : (Fin 6 → ℝ) → ℝ := fun _ => 1 / 2
      let q1 : (Fin 6 → ℝ) → ℝ := fun _ => 63 / 50
      let q2 : (Fin 6 → ℝ) → ℝ := fun _ => 125000 / 106929
      let q3 : (Fin 6 → ℝ) → ℝ := fun x => x 3 * (1 / 2)
      let q4 : (Fin 6 → ℝ) → ℝ := fun x => q3 x - 63 / 50
      let q5 : (Fin 6 → ℝ) → ℝ := fun x => q4 x * (125000 / 106929)
      let q6 : (Fin 6 → ℝ) → ℝ := fun x => q5 x * Real.sqrt (deltaXY x)
      let q7 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivAlg4 cfg x + q6 x
      have s0' : evalOxFunI accA (mkc ⟨1, 1⟩) = some q0 := by dsimp only [evalOxFunI, evalOxFun, tNNode, mkc]; rw [hqHalf]; rfl
      have s1' : evalOxFunI ([q0] ++ accA) (mkc ⟨63, 49⟩) = some q1 := by dsimp only [evalOxFunI, evalOxFun, tNNode, mkc]; rw [hqH0]; rfl
      have s2' : evalOxFunI ([q1, q0] ++ accA) (mkc ⟨125000, 106928⟩) = some q2 := by dsimp only [evalOxFunI, evalOxFun, tNNode, mkc]; rw [hqKB]; rfl
      have s3' : evalOxFunI ([q2, q1, q0] ++ accA) (mk2 4 3 t) = some q3 := by
        dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [idxGetG_append _ accA 3 (by have := hdxA.hlen; omega),
            show idxGetG accA 3 = some (fun x => x 3) from hdxA.pre.hy 3,
            show t = accA.length + 0 from rfl, idxGetG_of_prefix _ accA 0 (by simp)]; rfl
      have s4' : evalOxFunI ([q3, q2, q1, q0] ++ accA) (mk2 3 (t + 3) (t + 1)) = some q4 := by
        dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [idxGetG_of_prefix _ accA 3 (by simp), idxGetG_of_prefix _ accA 1 (by simp)]; rfl
      have s5' : evalOxFunI ([q4, q3, q2, q1, q0] ++ accA) (mk2 4 (t + 4) (t + 2)) = some q5 := by
        dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [idxGetG_of_prefix _ accA 4 (by simp), idxGetG_of_prefix _ accA 2 (by simp)]; rfl
      have s6' : evalOxFunI ([q5, q4, q3, q2, q1, q0] ++ accA) (mk2 4 (t + 5) 38) = some q6 := by
        dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [idxGetG_of_prefix _ accA 5 (by simp), idxGetG_append _ accA 38 (by have := hdxA.hlen; omega), hdxA.pre.hsqrtD]; rfl
      have s7' : evalOxFunI ([q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 2 (accP.length + 56) (t + 6)) = some q7 := by
        dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [idxGetG_append _ accA (accP.length + 56) (by omega), hidxAlg, idxGetG_of_prefix _ accA 6 (by simp)]; rfl
      have htail : FoldI evalOxFunI [mkc ⟨1, 1⟩, mkc ⟨63, 49⟩, mkc ⟨125000, 106928⟩,
          mk2 4 3 t, mk2 3 (t+3) (t+1), mk2 4 (t+4) (t+2), mk2 4 (t+5) 38, mk2 2 (accP.length + 56) (t+6)] accA =
          some (q7 :: [q6, q5, q4, q3, q2, q1, q0] ++ accA) :=
        fold_cons_eq s0' (fold_cons_eq s1' (fold_cons_eq s2' (fold_cons_eq s3'
          (fold_cons_eq s4' (fold_cons_eq s5' (fold_cons_eq s6' (fold_cons_eq s7' rfl)))))))
      refine ⟨q7, [q6, q5, q4, q3, q2, q1, q0] ++ accA, ?_, fun x _ => by unfold oxDerivTarget; simp [hbm, q7, q6, q5, q4, q3]⟩
      unfold mkOxDerivNodes; dsimp only; simp only [hbm, Bool.not_true, ite_false]
      rw [ec0, ec1, ec2, ec3, ec4, ec5, ebAlg]
      have hlenAlg : (derivAlgBody cfg 3 0 84 1 2 102 93 4 5 75 66 c0 c1 c2 c4 c5 c3 accP.length).length = 57 := by
        unfold derivAlgBody heronUpsNodes; simp
      rw [hlenAlg, show accP.length + 57 - 1 = accP.length + 56 by omega, ← hlA]
      exact fold_append_chain (fold_append_chain hfPre hfAlg) htail
  | d1 =>
    obtain ⟨mAlg, hfAlg, hlAlg⟩ := fold_derivAlgBody hdxP.pre cfg 0 3 1 5 2 4
      57 75 93 66 102 c3 c1 c5 c2 c4 c0 _ _ _ _ _ _ _ _ _ _ _
      hdxP0 hdxP2 hdxP4 hdxP1 hdxP5 hc3 hc1 hc5 hc2 hc4 hc0
    set accA := oxDerivAlg1 cfg :: mAlg ++ accP
    have hdxA : DxAllInv true accA := hdxP.append (oxDerivAlg1 cfg :: mAlg)
    have hlA : accA.length = accP.length + 57 := by
      simp only [List.length_cons] at hlAlg; simp [accA]; omega
    have hidxAlg : idxGetG accA (accP.length + 56) = some (oxDerivAlg1 cfg) := by
      have h : accP.length + 56 = (mAlg ++ accP).length := by simp [accA] at hlA ⊢; omega
      rw [h]; exact idxGetG_cons_top _ _
    set t := accA.length
    cases hbm : cfg.hasBump
    · let q0 : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ cfg.cA : ℝ)
      let q1 : (Fin 6 → ℝ) → ℝ := fun x => q0 x * Real.sqrt (deltaXY x)
      let q2 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivAlg1 cfg x + q1 x
      have s0' : evalOxFunI accA (mkc cfg.cA) = some q0 := rfl
      have s1' : evalOxFunI ([q0] ++ accA) (mk2 4 t 38) = some q1 := by
        dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [show t = accA.length + 0 from rfl, idxGetG_of_prefix _ accA 0 (by simp),
            idxGetG_append _ accA 38 (by have := hdxA.hlen; omega), hdxA.pre.hsqrtD]; rfl
      have s2' : evalOxFunI ([q1, q0] ++ accA) (mk2 2 (accP.length + 56) (t + 1)) = some q2 := by
        dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [idxGetG_append _ accA (accP.length + 56) (by omega), hidxAlg, idxGetG_of_prefix _ accA 1 (by simp)]; rfl
      refine ⟨q2, [q1, q0] ++ accA, ?_, fun x _ => by unfold oxDerivTarget; simp [hbm, q2, q1, q0]⟩
      unfold mkOxDerivNodes; dsimp only; simp only [hbm, Bool.not_false, ite_true]
      rw [ec0, ec1, ec2, ec3, ec4, ec5, ebAlg]
      have hlenAlg : (derivAlgBody cfg 0 3 57 1 5 75 93 2 4 66 102 c3 c1 c5 c2 c4 c0 accP.length).length = 57 := by
        unfold derivAlgBody heronUpsNodes; simp
      rw [hlenAlg, show accP.length + 57 - 1 = accP.length + 56 by omega, ← hlA]
      exact fold_append_chain (fold_append_chain hfPre hfAlg) (fold_cons_eq s0' (fold_cons_eq s1' (fold_cons_eq s2' rfl)))
    · have hqHalf : ((tQR ⟨1, 1⟩).toQ : ℝ) = 1 / 2 := by rw [tQR_mk]; norm_num [QR.toQ]
      have hqH0 : ((tQR ⟨63, 49⟩).toQ : ℝ) = 63 / 50 := by rw [tQR_mk]; norm_num [QR.toQ]
      have hqKB : ((tQR ⟨125000, 106928⟩).toQ : ℝ) = 125000 / 106929 := by rw [tQR_mk]; norm_num [QR.toQ]
      let q0 : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ cfg.cA : ℝ)
      let q1 : (Fin 6 → ℝ) → ℝ := fun _ => 1 / 2
      let q2 : (Fin 6 → ℝ) → ℝ := fun _ => 63 / 50
      let q3 : (Fin 6 → ℝ) → ℝ := fun _ => 125000 / 106929
      let q4 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * (1 / 2)
      let q5 : (Fin 6 → ℝ) → ℝ := fun x => q4 x - 63 / 50
      let q6 : (Fin 6 → ℝ) → ℝ := fun x => q5 x * (125000 / 106929)
      let q7 : (Fin 6 → ℝ) → ℝ := fun x => q0 x - q6 x
      let q8 : (Fin 6 → ℝ) → ℝ := fun x => q7 x * Real.sqrt (deltaXY x)
      let q9 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivAlg1 cfg x + q8 x
      have s0' : evalOxFunI accA (mkc cfg.cA) = some q0 := rfl
      have s1' : evalOxFunI ([q0] ++ accA) (mkc ⟨1, 1⟩) = some q1 := by dsimp only [evalOxFunI, evalOxFun, tNNode, mkc]; rw [hqHalf]; rfl
      have s2' : evalOxFunI ([q1, q0] ++ accA) (mkc ⟨63, 49⟩) = some q2 := by dsimp only [evalOxFunI, evalOxFun, tNNode, mkc]; rw [hqH0]; rfl
      have s3' : evalOxFunI ([q2, q1, q0] ++ accA) (mkc ⟨125000, 106928⟩) = some q3 := by dsimp only [evalOxFunI, evalOxFun, tNNode, mkc]; rw [hqKB]; rfl
      have s4' : evalOxFunI ([q3, q2, q1, q0] ++ accA) (mk2 4 0 (t + 1)) = some q4 := by
        dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [idxGetG_append _ accA 0 (by have := hdxA.hlen; omega),
            show idxGetG accA 0 = some (fun x => x 0) from hdxA.pre.hy 0,
            idxGetG_of_prefix _ accA 1 (by simp)]; rfl
      have s5' : evalOxFunI ([q4, q3, q2, q1, q0] ++ accA) (mk2 3 (t + 4) (t + 2)) = some q5 := by
        dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [idxGetG_of_prefix _ accA 4 (by simp), idxGetG_of_prefix _ accA 2 (by simp)]; rfl
      have s6' : evalOxFunI ([q5, q4, q3, q2, q1, q0] ++ accA) (mk2 4 (t + 5) (t + 3)) = some q6 := by
        dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [idxGetG_of_prefix _ accA 5 (by simp), idxGetG_of_prefix _ accA 3 (by simp)]; rfl
      have s7' : evalOxFunI ([q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 3 t (t + 6)) = some q7 := by
        dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [show t = accA.length + 0 from rfl, idxGetG_of_prefix _ accA 0 (by simp), idxGetG_of_prefix _ accA 6 (by simp)]; rfl
      have s8' : evalOxFunI ([q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 4 (t + 7) 38) = some q8 := by
        dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [idxGetG_of_prefix _ accA 7 (by simp), idxGetG_append _ accA 38 (by have := hdxA.hlen; omega), hdxA.pre.hsqrtD]; rfl
      have s9' : evalOxFunI ([q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 2 (accP.length + 56) (t + 8)) = some q9 := by
        dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
        rw [idxGetG_append _ accA (accP.length + 56) (by omega), hidxAlg, idxGetG_of_prefix _ accA 8 (by simp)]; rfl
      refine ⟨q9, [q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA, ?_, fun x _ => by unfold oxDerivTarget; simp [hbm, q9, q8, q7, q6, q5, q4, q0]⟩
      unfold mkOxDerivNodes; dsimp only; simp only [hbm, Bool.not_true, ite_false]
      rw [ec0, ec1, ec2, ec3, ec4, ec5, ebAlg]
      have hlenAlg : (derivAlgBody cfg 0 3 57 1 5 75 93 2 4 66 102 c3 c1 c5 c2 c4 c0 accP.length).length = 57 := by
        unfold derivAlgBody heronUpsNodes; simp
      rw [hlenAlg, show accP.length + 57 - 1 = accP.length + 56 by omega, ← hlA]
      exact fold_append_chain (fold_append_chain hfPre hfAlg)
        (fold_cons_eq s0' (fold_cons_eq s1' (fold_cons_eq s2' (fold_cons_eq s3'
          (fold_cons_eq s4' (fold_cons_eq s5' (fold_cons_eq s6' (fold_cons_eq s7' (fold_cons_eq s8' (fold_cons_eq s9' rfl))))))))))
  | d2 =>
    obtain ⟨mAlg, hfAlg, hlAlg⟩ := fold_derivAlgBody hdxP.pre cfg 1 4 0 5 2 3
      66 75 84 57 102 c4 c0 c5 c2 c3 c1 _ _ _ _ _ _ _ _ _ _ _
      hdxP1 hdxP2 hdxP3 hdxP0 hdxP5 hc4 hc0 hc5 hc2 hc3 hc1
    set accA := oxDerivAlg2 cfg :: mAlg ++ accP
    have hdxA : DxAllInv true accA := hdxP.append (oxDerivAlg2 cfg :: mAlg)
    have hlA : accA.length = accP.length + 57 := by
      simp only [List.length_cons] at hlAlg; simp [accA]; omega
    have hidxAlg : idxGetG accA (accP.length + 56) = some (oxDerivAlg2 cfg) := by
      have h : accP.length + 56 = (mAlg ++ accP).length := by simp [accA] at hlA ⊢; omega
      rw [h]; exact idxGetG_cons_top _ _
    have hqG : ((tQR (if cfg.gHalf then (⟨1, 1⟩ : OxI.QR) else ⟨1, 0⟩)).toQ : ℝ) = gR := by
      cases hg : cfg.gHalf <;> (dsimp only [gR]; simp only [hg, Bool.false_eq_true, ite_false, ite_true]; rw [tQR_mk]; norm_num [QR.toQ])
    set t := accA.length
    let q0 : (Fin 6 → ℝ) → ℝ := fun _ => gR
    let q1 : (Fin 6 → ℝ) → ℝ := fun _ => gchi1R * gR
    let q2 : (Fin 6 → ℝ) → ℝ := fun x => x 1 * (Real.sqrt (deltaXY x) * 2)
    let q3 : (Fin 6 → ℝ) → ℝ := fun x => q2 x - dXPartY 4 x
    let q4 : (Fin 6 → ℝ) → ℝ := fun x => q2 x + dXPartY 4 x
    let q5 : (Fin 6 → ℝ) → ℝ := fun x => (q4 x)⁻¹
    let q6 : (Fin 6 → ℝ) → ℝ := fun x => q3 x * q5 x
    let q7 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (q6 x)
    let q8 : (Fin 6 → ℝ) → ℝ := fun x => Real.pi / 4 + q7 x
    let q9 : (Fin 6 → ℝ) → ℝ := fun x => q8 x * q1 x
    let q10 : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ cfg.cBb : ℝ)
    let q11 : (Fin 6 → ℝ) → ℝ := fun x => q10 x - q9 x
    let q12 : (Fin 6 → ℝ) → ℝ := fun x => q11 x * Real.sqrt (deltaXY x)
    let q13 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivAlg2 cfg x + q12 x
    have s0' : evalOxFunI accA (mkc (if cfg.gHalf then ⟨1, 1⟩ else ⟨1, 0⟩)) = some q0 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mkc]; rw [hqG]; rfl
    have s1' : evalOxFunI ([q0] ++ accA) (mk2 4 47 t) = some q1 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_append _ accA 47 (by have := hdxA.hlen; omega), hdxA.pre.hGchi1,
          show t = accA.length + 0 from rfl, idxGetG_of_prefix _ accA 0 (by simp)]; rfl
    have s2' : evalOxFunI ([q1, q0] ++ accA) (mk2 4 1 48) = some q2 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_append _ accA 1 (by have := hdxA.hlen; omega),
          show idxGetG accA 1 = some (fun x => x 1) from hdxA.pre.hy 1,
          idxGetG_append _ accA 48 (by have := hdxA.hlen; omega), hdxA.pre.h2SqrtD]; rfl
    have s3' : evalOxFunI ([q2, q1, q0] ++ accA) (mk2 3 (t + 2) 93) = some q3 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_of_prefix _ accA 2 (by simp), idxGetG_append _ accA 93 (by have := hdxA.hlen; omega), hdxA.hdx4]; rfl
    have s4' : evalOxFunI ([q3, q2, q1, q0] ++ accA) (mk2 2 (t + 2) 93) = some q4 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_of_prefix _ accA 2 (by simp), idxGetG_append _ accA 93 (by have := hdxA.hlen; omega), hdxA.hdx4]; rfl
    have s5' : evalOxFunI ([q4, q3, q2, q1, q0] ++ accA) (mk2 5 (t + 4) 0) = some q5 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [idxGetG_of_prefix _ accA 4 (by simp)]; rfl
    have s6' : evalOxFunI ([q5, q4, q3, q2, q1, q0] ++ accA) (mk2 4 (t + 3) (t + 5)) = some q6 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_of_prefix _ accA 3 (by simp), idxGetG_of_prefix _ accA 5 (by simp)]; rfl
    have s7' : evalOxFunI ([q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 11 (t + 6) 0) = some q7 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [idxGetG_of_prefix _ accA 6 (by simp)]; rfl
    have s8' : evalOxFunI ([q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 2 44 (t + 7)) = some q8 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_append _ accA 44 (by have := hdxA.hlen; omega), hdxA.pre.hPi4, idxGetG_of_prefix _ accA 7 (by simp)]; rfl
    have s9' : evalOxFunI ([q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 4 (t + 8) (t + 1)) = some q9 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_of_prefix _ accA 8 (by simp), idxGetG_of_prefix _ accA 1 (by simp)]; rfl
    have s10' : evalOxFunI ([q9, q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mkc cfg.cBb) = some q10 := rfl
    have s11' : evalOxFunI ([q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 3 (t + 10) (t + 9)) = some q11 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_of_prefix _ accA 10 (by simp), idxGetG_of_prefix _ accA 9 (by simp)]; rfl
    have s12' : evalOxFunI ([q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 4 (t + 11) 38) = some q12 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_of_prefix _ accA 11 (by simp), idxGetG_append _ accA 38 (by have := hdxA.hlen; omega), hdxA.pre.hsqrtD]; rfl
    have s13' : evalOxFunI ([q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 2 (accP.length + 56) (t + 12)) = some q13 := by
      dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
      rw [idxGetG_append _ accA (accP.length + 56) (by omega), hidxAlg, idxGetG_of_prefix _ accA 12 (by simp)]; rfl
    refine ⟨q13, [q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA, ?_, ?_⟩
    · unfold mkOxDerivNodes; dsimp only
      rw [ec0, ec1, ec2, ec3, ec4, ec5, ebAlg]
      have hlenAlg : (derivAlgBody cfg 1 4 66 0 5 75 84 2 3 57 102 c4 c0 c5 c2 c3 c1 accP.length).length = 57 := by
        unfold derivAlgBody heronUpsNodes; simp
      rw [hlenAlg, show accP.length + 57 - 1 = accP.length + 56 by omega, ← hlA]
      exact fold_append_chain (fold_append_chain hfPre hfAlg)
        (fold_cons_eq s0' (fold_cons_eq s1' (fold_cons_eq s2' (fold_cons_eq s3'
          (fold_cons_eq s4' (fold_cons_eq s5' (fold_cons_eq s6' (fold_cons_eq s7'
            (fold_cons_eq s8' (fold_cons_eq s9' (fold_cons_eq s10' (fold_cons_eq s11'
              (fold_cons_eq s12' (fold_cons_eq s13' rfl))))))))))))))
    · intro x hx
      unfold oxDerivTarget
      -- Only need `q8 x = dihYPerm 1 x`, i.e., `pi/4 + arctan((den - dX4)/(den + dX4)) = pi/2 + arctan(-dX4 / den)`!
      have hD50 := hroot.delta_ge50 x hx
      have hDpos : 0 < deltaXY x := by unfold deltaXY; linarith
      have hy1 : 0 < x 1 := hroot.coord_pos x hx 1
      have hden_pos : 0 < q2 x := by dsimp only [q2]; exact mul_pos hy1 (mul_pos (Real.sqrt_pos.mpr hDpos) (by norm_num))
      have hd4_pos : 0 < dXPartY 4 x := hd2 rfl x hx
      set tt : ℝ := -(dXPartY 4 x) / q2 x
      have htt_lt : tt < 1 := by
        have : tt < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hd4_pos) hden_pos
        linarith
      have hv_eq : q6 x = (tt + 1) * (1 - tt)⁻¹ := by
        dsimp only [q6, q5, q4, q3, tt]
        have hden_ne : q2 x ≠ 0 := ne_of_gt hden_pos
        have hsum_ne : q2 x + dXPartY 4 x ≠ 0 := ne_of_gt (by linarith)
        field_simp [hden_ne, hsum_ne]; ring
      have hq8 : q8 x = dihYPerm 1 x := by
        dsimp only [q8, q7]
        rw [hv_eq, arctan_shift_lo htt_lt]
        unfold dihYPerm
        rw [Kepler.Text.OxAtanBridge.dihY_eq_atn hy1 (by rw [g4d_deltaX_p231564]; exact hDpos),
            g4d_deltaX_p231564, dXPartY_eq_dX4_4, sqrt_4_sq_mul hy1]
        have : q2 x = 2 * x 1 * Real.sqrt (deltaXY x) := by dsimp only [q2]; ring
        simp only [tt, this, deltaXY, div_eq_mul_inv]
      dsimp only [q13, q12, q11, q10, q9, q1]
      rw [hq8]

theorem mkOxDerivNodes_vocab (mode : OxDerivMode) (cfg : OxDebtCfg) (s0 s1 s2 s3 : OxI.QR) :
    ∀ nd ∈ mkOxDerivNodes mode cfg s0 s1 s2 s3, nd.op ≤ 7 ∨ nd.op = 11 := by
  have hdx1 : ∀ i1 i2 i3 i4 i5 i6 b, ∀ nd ∈ dxOneNodes i1 i2 i3 i4 i5 i6 b, nd.op ≤ 7 ∨ nd.op = 11 := by
    intro i1 i2 i3 i4 i5 i6 b nd hnd; unfold dxOneNodes at hnd
    simp [mk2] at hnd; rcases hnd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  have hhu : ∀ a b c base, ∀ nd ∈ heronUpsNodes a b c base, nd.op ≤ 7 ∨ nd.op = 11 := by
    intro a b c base nd hnd; unfold heronUpsNodes at hnd
    simp [mk2] at hnd; rcases hnd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  have hcb : ∀ il iz k n b base, ∀ nd ∈ derivCoefBlock il iz k n b base, nd.op ≤ 7 ∨ nd.op = 11 := by
    intro il iz k n b base nd hnd; unfold derivCoefBlock at hnd
    cases il <;> cases iz <;> simp [mk2] at hnd <;> rcases hnd with rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  have halg : ∀ j opp dxJ a1 a2 da1 da2 b1 b2 db1 db2 cOpp cA1 cA2 cB1 cB2 cJ base,
      ∀ nd ∈ derivAlgBody cfg j opp dxJ a1 a2 da1 da2 b1 b2 db1 db2 cOpp cA1 cA2 cB1 cB2 cJ base,
      nd.op ≤ 7 ∨ nd.op = 11 := by
    intro j opp dxJ a1 a2 da1 da2 b1 b2 db1 db2 cOpp cA1 cA2 cB1 cB2 cJ base nd hnd
    unfold derivAlgBody at hnd; simp only [List.mem_append] at hnd
    rcases hnd with (h | h) | h
    · exact hhu _ _ _ _ nd h
    · exact hhu _ _ _ _ nd h
    · simp [mk2, mkc] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  have hpre : ∀ ns, ∀ nd ∈ derivPreludeNodes ns s0 s1 s2 s3, nd.op ≤ 7 ∨ nd.op = 11 := by
    intro ns nd hnd; unfold derivPreludeNodes at hnd
    cases ns <;> simp [mk2, mkc, mks, mk7] at hnd <;>
      rcases hnd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  have hdx : ∀ nd ∈ dxAllNodes, nd.op ≤ 7 ∨ nd.op = 11 := by
    intro nd hnd; unfold dxAllNodes at hnd; simp only [List.mem_append] at hnd
    rcases hnd with (((((h | h) | h) | h) | h) | h) <;> exact hdx1 _ _ _ _ _ _ _ nd h
  intro nd hnd
  cases mode
  · unfold mkOxDerivNodes at hnd; dsimp only at hnd; simp only [List.mem_append] at hnd
    rcases hnd with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact hpre _ nd h
    · exact hdx nd h
    · simp [mkc] at h; rcases h with rfl | rfl <;> (dsimp only; decide)
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact halg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd h
  · unfold mkOxDerivNodes at hnd; dsimp only at hnd; simp only [List.mem_append] at hnd
    rcases hnd with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact hpre _ nd h
    · exact hdx nd h
    · simp [mkc] at h; rcases h with rfl | rfl <;> (dsimp only; decide)
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact halg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd h
    · cases hbm : cfg.hasBump
      · simp [hbm] at h
      · simp [hbm, mk2, mkc] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  · unfold mkOxDerivNodes at hnd; dsimp only at hnd; simp only [List.mem_append] at hnd
    rcases hnd with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact hpre _ nd h
    · exact hdx nd h
    · simp [mkc] at h; rcases h with rfl | rfl <;> (dsimp only; decide)
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact halg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd h
    · cases hbm : cfg.hasBump
      · simp [hbm, mk2, mkc] at h
        rcases h with rfl | rfl | rfl <;> (dsimp only; decide)
      · simp [hbm, mk2, mkc] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  · unfold mkOxDerivNodes at hnd; dsimp only at hnd; simp only [List.mem_append] at hnd
    rcases hnd with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact hpre _ nd h
    · exact hdx nd h
    · simp [mkc] at h; rcases h with rfl | rfl <;> (dsimp only; decide)
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact halg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd h
    · simp [mk2, mkc] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)

/-! ## 4. Soundness of `checkDerivBatch`, `checkCompactTree` (V4), and `checkPlainTree` -/

private noncomputable def mkDerivCtx (mode : OxDerivMode) (cfg : OxDebtCfg) (lf : CompactLeaf)
    (hv : boxValidB lf.lo lf.hi = true) : NLCtx (tNLICert (mkOxDerivCert mode cfg lf)) := by
  have hle : ∀ i : Fin 6, qrToQ (lf.lo i) ≤ qrToQ (lf.hi i) := fun i =>
    (toQ_le _ _).mp (by simpa only [c_QR_le] using List.all_eq_true.mp hv i (List.mem_finRange i))
  refine Kepler.Text.TaylorCert.NliKit.mkCtx (tNLICert (mkOxDerivCert mode cfg lf)) ?_ ?_ ?_ ?_
  · intro i; simp only [tNLICert_lo, tNLICert_cq, mkOxDerivCert]
    rw [show (tQR (qrMid (lf.lo i) (lf.hi i))).toQ = qrToQ (qrMid (lf.lo i) (lf.hi i)) from rfl, qrMid_toQ]
    have := hle i; exact_mod_cast (show qrToQ (lf.lo i) ≤ (qrToQ (lf.lo i) + qrToQ (lf.hi i)) / 2 by linarith)
  · intro i; simp only [tNLICert_hi, tNLICert_cq, mkOxDerivCert]
    rw [show (tQR (qrMid (lf.lo i) (lf.hi i))).toQ = qrToQ (qrMid (lf.lo i) (lf.hi i)) from rfl, qrMid_toQ]
    have := hle i; exact_mod_cast (show (qrToQ (lf.lo i) + qrToQ (lf.hi i)) / 2 ≤ qrToQ (lf.hi i) by linarith)
  · intro i; simp only [tNLICert_lo, tNLICert_cq, tNLICert_wq, mkOxDerivCert]
    rw [show (tQR (qrMid (lf.lo i) (lf.hi i))).toQ = qrToQ (qrMid (lf.lo i) (lf.hi i)) from rfl,
        show (tQR (qrRad (lf.lo i) (lf.hi i))).toQ = qrToQ (qrRad (lf.lo i) (lf.hi i)) from rfl,
        qrMid_toQ, qrRad_toQ]
    push_cast; linarith
  · intro i; simp only [tNLICert_hi, tNLICert_cq, tNLICert_wq, mkOxDerivCert]
    rw [show (tQR (qrMid (lf.lo i) (lf.hi i))).toQ = qrToQ (qrMid (lf.lo i) (lf.hi i)) from rfl,
        show (tQR (qrRad (lf.lo i) (lf.hi i))).toQ = qrToQ (qrRad (lf.lo i) (lf.hi i)) from rfl,
        qrMid_toQ, qrRad_toQ]
    push_cast; linarith

private theorem deriv_wq_nonneg (mode : OxDerivMode) (cfg : OxDebtCfg) (lf : CompactLeaf)
    (hv : boxValidB lf.lo lf.hi = true) (i : Fin 6) :
    0 ≤ ((tNLICert (mkOxDerivCert mode cfg lf)).wq i).toQ := by
  have hle : qrToQ (lf.lo i) ≤ qrToQ (lf.hi i) :=
    (toQ_le _ _).mp (by simpa only [c_QR_le] using List.all_eq_true.mp hv i (List.mem_finRange i))
  simp only [tNLICert_wq, mkOxDerivCert]
  rw [show (tQR (qrRad (lf.lo i) (lf.hi i))).toQ = qrToQ (qrRad (lf.lo i) (lf.hi i)) from rfl, qrRad_toQ]
  linarith

private theorem deriv_wp_le (mode : OxDerivMode) (cfg : OxDebtCfg) (lf : CompactLeaf) (i : Fin 6) :
    ((tNLICert (mkOxDerivCert mode cfg lf)).wq i).toQ ≤ (tWP (wpOfLeaf lf) i).toQ := by
  simp only [tNLICert_wq, mkOxDerivCert, tWP, wpOfLeaf, c_packQRup]
  exact packQRup_le _

theorem checkDerivLeaf_sound {mode : OxDerivMode} {cfg : OxDebtCfg} {root : CBox6}
    (hroot : DerivRootCond cfg root) (hd2 : DerivD2Cond mode root)
    {lf : CompactLeaf} (hchk : checkDerivLeaf mode cfg root lf = true) :
    ∀ x, (tBox (CBox6.mk lf.lo lf.hi)).mem x → 0 < oxDerivTarget mode cfg x := by
  unfold checkDerivLeaf at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hsub, hval⟩, hpack⟩ := hchk
  obtain ⟨ff, fs, hfoldF, heqF⟩ := mkOxDerivNodes_eval hroot mode hd2 lf.s0 lf.s1 lf.s2 lf.s3
  have hpos := pCheckFuseSymK2S_pos
    (cert := mkOxDerivCert mode cfg lf) (ctx := mkDerivCtx mode cfg lf hval) (wp := wpOfLeaf lf)
    (deriv_wp_le mode cfg lf) (deriv_wq_nonneg mode cfg lf hval)
    (mkOxDerivNodes_vocab mode cfg lf.s0 lf.s1 lf.s2 lf.s3) hfoldF hpack
  intro x hx
  have hxr : (tBox root).mem x := boxSubB_mem hsub hx
  rw [← heqF x hxr]
  exact hpos x hx

theorem checkDerivBatch_sound {mode : OxDerivMode} {cfg : OxDebtCfg} {root : CBox6}
    (hroot : DerivRootCond cfg root) (hd2 : DerivD2Cond mode root)
    {leaves : List CompactLeaf} (hbatch : checkDerivBatch mode cfg root leaves = true) :
    ∀ lf ∈ leaves, ∀ x, (tBox (CBox6.mk lf.lo lf.hi)).mem x → 0 < oxDerivTarget mode cfg x :=
  fun lf hmem => checkDerivLeaf_sound hroot hd2 (List.all_eq_true.mp hbatch lf hmem)

/-- Generic soundness of `checkCompactTree` for ANY V4-invariant function `F`. -/
theorem checkCompactTree_sound_gen (F : (Fin 6 → ℝ) → ℝ)
    (hperm : ∀ (p : Fin 3) (x : Fin 6 → ℝ), F (fun i => x (oxIdxOf p i)) = F x)
    (certBoxes : Array CBox6)
    (hcert : ∀ idx (h : idx < certBoxes.size), ∀ x, (tBox (certBoxes[idx])).mem x → 0 < F x) :
    ∀ (t : CompactTree) (cur : CBox6),
      checkCompactTree certBoxes cur t = true →
      ∀ x, (tBox cur).mem x → 0 < F x
  | .cert idx, cur, hchk, x, hx => by
      simp only [checkCompactTree] at hchk
      cases hget : certBoxes[idx]? with
      | none => rw [hget] at hchk; cases hchk
      | some cb =>
        rw [hget] at hchk
        have hlt : idx < certBoxes.size := by
          cases Decidable.em (idx < certBoxes.size) with
          | inl h => exact h
          | inr h => simp [Array.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
        have hcb : certBoxes[idx] = cb := by
          rw [Array.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
        rw [← hcb] at hchk
        exact hcert idx hlt x (boxSubB_mem hchk hx)
  | .mirror p idx, cur, hchk, x, hx => by
      simp only [checkCompactTree] at hchk
      cases hget : certBoxes[idx]? with
      | none => rw [hget] at hchk; cases hchk
      | some cb =>
        rw [hget] at hchk
        have hlt : idx < certBoxes.size := by
          cases Decidable.em (idx < certBoxes.size) with
          | inl h => exact h
          | inr h => simp [Array.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
        have hcb : certBoxes[idx] = cb := by
          rw [Array.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
        rw [← hcb] at hchk
        exact ox_perm_subbox_pos (oxIdxOf p) (hperm p) (by rwa [← cBoxPermSubB_eq]) (hcert idx hlt) x hx
  | .node d c l r, cur, hchk, x, hx => by
      simp only [checkCompactTree, Bool.and_eq_true] at hchk
      rcases le_total (x d) (qrToQ c : ℝ) with hle | hge
      · refine checkCompactTree_sound_gen F hperm certBoxes hcert l (boxSplitLeft cur d c) hchk.1 x (fun i => ?_)
        by_cases hid : i = d
        · subst hid; simp [tBox, boxSplitLeft]; exact ⟨(hx i).1, hle⟩
        · simp [tBox, boxSplitLeft, hid]; exact hx i
      · refine checkCompactTree_sound_gen F hperm certBoxes hcert r (boxSplitRight cur d c) hchk.2 x (fun i => ?_)
        by_cases hid : i = d
        · subst hid; simp [tBox, boxSplitRight]; exact ⟨hge, (hx i).2⟩
        · simp [tBox, boxSplitRight, hid]; exact hx i

/-- Generic soundness of `checkPlainTree` for ANY function `F` (no symmetry needed). -/
theorem checkPlainTree_sound_gen (F : (Fin 6 → ℝ) → ℝ) (certBoxes : Array CBox6)
    (hcert : ∀ idx (h : idx < certBoxes.size), ∀ x, (tBox (certBoxes[idx])).mem x → 0 < F x) :
    ∀ (t : CompactTree) (cur : CBox6),
      checkPlainTree certBoxes cur t = true →
      ∀ x, (tBox cur).mem x → 0 < F x
  | .cert idx, cur, hchk, x, hx => by
      simp only [checkPlainTree] at hchk
      cases hget : certBoxes[idx]? with
      | none => rw [hget] at hchk; cases hchk
      | some cb =>
        rw [hget] at hchk
        have hlt : idx < certBoxes.size := by
          cases Decidable.em (idx < certBoxes.size) with
          | inl h => exact h
          | inr h => simp [Array.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
        have hcb : certBoxes[idx] = cb := by
          rw [Array.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
        rw [← hcb] at hchk
        exact hcert idx hlt x (boxSubB_mem hchk hx)
  | .mirror _ _, _, hchk, _, _ => by simp [checkPlainTree] at hchk
  | .node d c l r, cur, hchk, x, hx => by
      simp only [checkPlainTree, Bool.and_eq_true] at hchk
      rcases le_total (x d) (qrToQ c : ℝ) with hle | hge
      · refine checkPlainTree_sound_gen F certBoxes hcert l (boxSplitLeft cur d c) hchk.1 x (fun i => ?_)
        by_cases hid : i = d
        · subst hid; simp [tBox, boxSplitLeft]; exact ⟨(hx i).1, hle⟩
        · simp [tBox, boxSplitLeft, hid]; exact hx i
      · refine checkPlainTree_sound_gen F certBoxes hcert r (boxSplitRight cur d c) hchk.2 x (fun i => ?_)
        by_cases hid : i = d
        · subst hid; simp [tBox, boxSplitRight]; exact ⟨hge, (hx i).2⟩
        · simp [tBox, boxSplitRight, hid]; exact hx i

/-- One-shot V4-symmetric derivative positivity (`d4Alg`, `d4Full`, `d1`). -/
theorem oxDerivV4_pos_of_compact (mode : OxDerivMode)
    (hmode : mode = .d4Alg ∨ mode = .d4Full ∨ mode = .d1)
    (cfg : OxDebtCfg) (root : CBox6)
    (hlm_w : cfg.lmMask 1 = cfg.lmMask 2 ∧ cfg.lmMask 1 = cfg.lmMask 4 ∧ cfg.lmMask 1 = cfg.lmMask 5)
    (batches : List (List CompactLeaf)) (tree : CompactTree)
    (hrootB : checkDerivRootB cfg root = true)
    (hbatches : ∀ b ∈ batches, checkDerivBatch mode cfg root b = true)
    (htree : checkCompactTree ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) root tree = true) :
    ∀ x, (tBox root).mem x → 0 < oxDerivTarget mode cfg x := by
  have hroot := derivRootCond_of_checkDerivRootB cfg root hrootB
  have hd2 : DerivD2Cond mode root := by
    intro hm; rcases hmode with rfl | rfl | rfl <;> cases hm
  have hperm : ∀ (p : Fin 3) (x : Fin 6 → ℝ),
      oxDerivTarget mode cfg (fun i => x (oxIdxOf p i)) = oxDerivTarget mode cfg x := by
    rcases hmode with rfl | rfl | rfl
    · exact oxDerivTarget_d4_perm .d4Alg (Or.inl rfl) cfg hlm_w
    · exact oxDerivTarget_d4_perm .d4Full (Or.inr rfl) cfg hlm_w
    · exact oxDerivTarget_d1_perm cfg hlm_w
  have hcert : ∀ idx (h : idx < ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray).size),
      ∀ x, (tBox (((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray)[idx])).mem x →
        0 < oxDerivTarget mode cfg x := by
    intro idx hlt x hx
    have hmem : ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray)[idx] ∈
        batches.flatten.map (fun lf => CBox6.mk lf.lo lf.hi) := by simp
    obtain ⟨lf, hlf_flat, hbox_eq⟩ := List.mem_map.mp hmem
    obtain ⟨b, hb_mem, hlf_b⟩ := List.mem_flatten.mp hlf_flat
    rw [← hbox_eq] at hx
    exact checkDerivBatch_sound hroot hd2 (hbatches b hb_mem) lf hlf_b x hx
  exact checkCompactTree_sound_gen _ hperm _ hcert tree root htree

/-- One-shot `d2` derivative positivity (plain non-V4 tree). -/
theorem oxDeriv2_pos_of_compact (cfg : OxDebtCfg) (root : CBox6)
    (hd2 : ∀ x, (tBox root).mem x → 0 < dXPartY 4 x)
    (batches : List (List CompactLeaf)) (tree : CompactTree)
    (hrootB : checkDerivRootB cfg root = true)
    (hbatches : ∀ b ∈ batches, checkDerivBatch .d2 cfg root b = true)
    (htree : checkPlainTree ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) root tree = true) :
    ∀ x, (tBox root).mem x → 0 < oxDerivTarget .d2 cfg x := by
  have hroot := derivRootCond_of_checkDerivRootB cfg root hrootB
  have hcert : ∀ idx (h : idx < ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray).size),
      ∀ x, (tBox (((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray)[idx])).mem x →
        0 < oxDerivTarget .d2 cfg x := by
    intro idx hlt x hx
    have hmem : ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray)[idx] ∈
        batches.flatten.map (fun lf => CBox6.mk lf.lo lf.hi) := by simp
    obtain ⟨lf, hlf_flat, hbox_eq⟩ := List.mem_map.mp hmem
    obtain ⟨b, hb_mem, hlf_b⟩ := List.mem_flatten.mp hlf_flat
    rw [← hbox_eq] at hx
    exact checkDerivBatch_sound hroot (fun _ => hd2) (hbatches b hb_mem) lf hlf_b x hx
  exact checkPlainTree_sound_gen _ _ hcert tree root htree

/-! ## 5. Parameter dominance (`B`, `cBb`), MVT pinning (`y4`, `y1`), & 7-Orbit Wing-Slab Reduction -/

/-- `d4Alg > 0` implies `d4Full > 0` on `y4 >= 2*h0` (since `KB*(y4/2 - h0)*sqrt(Delta) >= 0`). -/
theorem oxDeriv4_full_of_alg {cfg : OxDebtCfg} {x : Fin 6 → ℝ}
    (h3 : 2 * h0 ≤ x 3) (hd : 0 < deltaXY x)
    (halg : 0 < oxDerivTarget .d4Alg cfg x) :
    0 < oxDerivTarget .d4Full cfg x := by
  unfold oxDerivTarget at halg ⊢
  cases cfg.hasBump
  · simpa using halg
  · simp only [ite_true]
    have hterm : 0 ≤ ((x 3 * (1 / 2) - 63 / 50) * (125000 / 106929 : ℝ)) * Real.sqrt (deltaXY x) := by
      have h1 : (0 : ℝ) ≤ x 3 * (1 / 2) - 63 / 50 := by unfold h0 at h3; linarith
      have h2 : (0 : ℝ) ≤ Real.sqrt (deltaXY x) := Real.sqrt_nonneg _
      positivity
    linarith

/-- B-monotonicity of `oxDerivAlg4`: increasing `cB` strictly increases `oxDerivAlg4`
(since its coefficient is `2 * x 3 * x 0 > 0`). One shared `d4Alg` cert covers 7 debts! -/
theorem oxDerivAlg4_mono_B {cfg1 cfg2 : OxDebtCfg} {x : Fin 6 → ℝ}
    (hg : cfg1.gHalf = cfg2.gHalf) (hlm : cfg1.lmMask = cfg2.lmMask)
    (hB : (qrToQ cfg1.cB : ℝ) ≤ (qrToQ cfg2.cB : ℝ))
    (hx0 : 0 < x 0) (hx3 : 0 < x 3)
    (h1 : 0 < oxDerivTarget .d4Alg cfg1 x) :
    0 < oxDerivTarget .d4Alg cfg2 x := by
  have hc_other : ∀ k : Fin 6, k ≠ 0 → oxDerivCoef cfg1 k x = oxDerivCoef cfg2 k x := by
    intro k hk; unfold oxDerivCoef; simp [hg, hlm, hk]
  have hc0 : oxDerivCoef cfg2 0 x - oxDerivCoef cfg1 0 x = (qrToQ cfg2.cB : ℝ) - (qrToQ cfg1.cB : ℝ) := by
    unfold oxDerivCoef; simp [hg, hlm]
  have hdiff : oxDerivTarget .d4Alg cfg2 x - oxDerivTarget .d4Alg cfg1 x =
      2 * x 3 * x 0 * ((qrToQ cfg2.cB : ℝ) - (qrToQ cfg1.cB : ℝ)) := by
    unfold oxDerivTarget oxDerivAlg4
    rw [← hg, ← hc_other 1 (by decide), ← hc_other 2 (by decide),
        ← hc_other 3 (by decide), ← hc_other 4 (by decide), ← hc_other 5 (by decide)]
    have h0' : oxDerivCoef cfg2 0 x = oxDerivCoef cfg1 0 x + ((qrToQ cfg2.cB : ℝ) - (qrToQ cfg1.cB : ℝ)) := by
      linarith [hc0]
    rw [h0']; ring
  have hnn : 0 ≤ 2 * x 3 * x 0 * ((qrToQ cfg2.cB : ℝ) - (qrToQ cfg1.cB : ℝ)) := by
    have : 0 ≤ (qrToQ cfg2.cB : ℝ) - (qrToQ cfg1.cB : ℝ) := by linarith
    positivity
  linarith

/-- `(cB, cBb)`-monotonicity of `oxDerivTarget .d2`: DECREASING `cB` and INCREASING `cBb`
increases `∂F/∂y2` (since `cB`'s coefficient in `alg2` is `-2 * x 1 * x 0 * dX_2 / U015 < 0`!).
One shared `d2` cert covers 6 debts (`i9,10,11,12,13,15`) and one covers `i0,i1`! -/
theorem oxDeriv2_mono_B_Bb {cfgRef cfg : OxDebtCfg} {x : Fin 6 → ℝ}
    (hg : cfgRef.gHalf = cfg.gHalf) (hlm : cfgRef.lmMask = cfg.lmMask)
    (hB : (qrToQ cfg.cB : ℝ) ≤ (qrToQ cfgRef.cB : ℝ))
    (hBb : (qrToQ cfgRef.cBb : ℝ) ≤ (qrToQ cfg.cBb : ℝ))
    (hx0 : 0 < x 0) (hx1 : 0 < x 1)
    (hU : 0 < upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5))
    (hdX2 : 0 < dXPartY 2 x) (hD : 0 < deltaXY x)
    (href : 0 < oxDerivTarget .d2 cfgRef x) :
    0 < oxDerivTarget .d2 cfg x := by
  have hc_other : ∀ k : Fin 6, k ≠ 0 → oxDerivCoef cfgRef k x = oxDerivCoef cfg k x := by
    intro k hk; unfold oxDerivCoef; simp [hg, hlm, hk]
  have hc0 : oxDerivCoef cfg 0 x - oxDerivCoef cfgRef 0 x = (qrToQ cfg.cB : ℝ) - (qrToQ cfgRef.cB : ℝ) := by
    unfold oxDerivCoef; simp [hg, hlm]
  have hdiff : oxDerivTarget .d2 cfg x - oxDerivTarget .d2 cfgRef x =
      2 * x 1 * x 0 * dXPartY 2 x * (upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5))⁻¹ *
        ((qrToQ cfgRef.cB : ℝ) - (qrToQ cfg.cB : ℝ))
      + ((qrToQ cfg.cBb : ℝ) - (qrToQ cfgRef.cBb : ℝ)) * Real.sqrt (deltaXY x) := by
    unfold oxDerivTarget oxDerivAlg2
    rw [← hg, ← hc_other 1 (by decide), ← hc_other 2 (by decide),
        ← hc_other 3 (by decide), ← hc_other 4 (by decide), ← hc_other 5 (by decide)]
    have h0' : oxDerivCoef cfg 0 x = oxDerivCoef cfgRef 0 x + ((qrToQ cfg.cB : ℝ) - (qrToQ cfgRef.cB : ℝ)) := by
      linarith [hc0]
    rw [h0']; ring
  have h1 : 0 ≤ 2 * x 1 * x 0 * dXPartY 2 x * (upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5))⁻¹ *
      ((qrToQ cfgRef.cB : ℝ) - (qrToQ cfg.cB : ℝ)) := by
    have : 0 ≤ (qrToQ cfgRef.cB : ℝ) - (qrToQ cfg.cB : ℝ) := by linarith
    positivity
  have h2 : 0 ≤ ((qrToQ cfg.cBb : ℝ) - (qrToQ cfgRef.cBb : ℝ)) * Real.sqrt (deltaXY x) := by
    have : 0 ≤ (qrToQ cfg.cBb : ℝ) - (qrToQ cfgRef.cBb : ℝ) := by linarith
    have : 0 ≤ Real.sqrt (deltaXY x) := Real.sqrt_nonneg _
    positivity
  linarith

/-- MVT monotonicity along coordinate `j`: if `f(t) = oxGenFCfg cfg (update x j t)` is continuous
on `[a, b]` and has nonnegative derivative on `(a, b)`, then `f a ≤ f b`. -/
private theorem ox_mvt_coord_le (cfg : OxDebtCfg) (x : Fin 6 → ℝ) (j : Fin 6) {a b : ℝ} (hab : a ≤ b)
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

/-- **PIN `y4` (`j = 3`) TO `root.lo 3`** (collapses 6D → 5D)! -/
theorem oxDebt_pin_y4 (cfg : OxDebtCfg) (root : CBox6)
    (hroot : DerivRootCond cfg root) (hmask3 : cfg.lmMask 3 = false)
    (hd4 : ∀ x, (tBox root).mem x → 0 < oxDerivTarget .d4Full cfg x)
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
    refine ox_mvt_coord_le cfg x 3 hax ?_ ?_
    · intro t ht
      have hmt := hmem_t t ht
      have hupd : (fun s => oxGenFCfg cfg (Function.update x 3 s)) =
          (fun s => oxGenFCfg cfg (Function.update (Function.update x 3 t) 3 s)) := by
        funext s; simp [Function.update_idem]
      rw [hupd]
      have hD : 0 < deltaXY (Function.update x 3 t) := by
        unfold deltaXY; linarith [hroot.delta_ge50 _ hmt]
      simpa only [Function.update_self] using
        continuousAt_oxGenFCfg_coord cfg (Function.update x 3 t) 3 (hroot.coord_pos _ hmt) hD
    · intro t ht
      have hmt := hmem_t t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hupd : (fun s => oxGenFCfg cfg (Function.update x 3 s)) =
          (fun s => oxGenFCfg cfg (Function.update (Function.update x 3 t) 3 s)) := by
        funext s; simp [Function.update_idem]
      rw [hupd]
      have hD : 0 < deltaXY (Function.update x 3 t) := by
        unfold deltaXY; linarith [hroot.delta_ge50 _ hmt]
      have h2h0_a : 2 * h0 ≤ a := by
        have hma := hmem_t a ⟨le_rfl, hax⟩
        have hlm3 := hroot.lm_ok _ hma 3
        simp only [hmask3, Bool.false_eq_true, ite_false, Function.update_self] at hlm3
        exact hlm3
      have h3gt : 2 * h0 < Function.update x 3 t 3 := by simp only [Function.update_self]; linarith [ht.1]
      have hdv := oxGenFCfg_hasDerivAt_y4 cfg (Function.update x 3 t) hmask3
        (hroot.coord_pos _ hmt) hD (hroot.lm_ok _ hmt) h3gt
      refine ⟨_, by simpa only [Function.update_self] using hdv, ?_⟩
      exact div_nonneg (le_of_lt (hd4 _ hmt)) (Real.sqrt_nonneg _)
  rw [Function.update_eq_self] at hle
  have hface_mem : (tBox (pinLoBox root 3)).mem (Function.update x 3 a) := by
    intro i; by_cases hi : i = 3
    · subst hi; simp [tBox, pinLoBox, a]
    · simp [tBox, pinLoBox, hi, Function.update_of_ne hi]; exact hx i
  exact lt_of_lt_of_le (hface _ hface_mem) hle

/-- **PIN `y1` (`j = 0`) TO `root.lo 0`** (collapses 5D → 4D)! -/
theorem oxDebt_pin_y1 (cfg : OxDebtCfg) (root : CBox6)
    (hroot : DerivRootCond cfg root) (hmask0 : cfg.lmMask 0 = false)
    (hd1 : ∀ x, (tBox root).mem x → 0 < oxDerivTarget .d1 cfg x)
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
    refine ox_mvt_coord_le cfg x 0 hax ?_ ?_
    · intro t ht
      have hmt := hmem_t t ht
      have hupd : (fun s => oxGenFCfg cfg (Function.update x 0 s)) =
          (fun s => oxGenFCfg cfg (Function.update (Function.update x 0 t) 0 s)) := by
        funext s; simp [Function.update_idem]
      rw [hupd]
      have hD : 0 < deltaXY (Function.update x 0 t) := by
        unfold deltaXY; linarith [hroot.delta_ge50 _ hmt]
      simpa only [Function.update_self] using
        continuousAt_oxGenFCfg_coord cfg (Function.update x 0 t) 0 (hroot.coord_pos _ hmt) hD
    · intro t ht
      have hmt := hmem_t t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hupd : (fun s => oxGenFCfg cfg (Function.update x 0 s)) =
          (fun s => oxGenFCfg cfg (Function.update (Function.update x 0 t) 0 s)) := by
        funext s; simp [Function.update_idem]
      rw [hupd]
      have hD : 0 < deltaXY (Function.update x 0 t) := by
        unfold deltaXY; linarith [hroot.delta_ge50 _ hmt]
      have h2h0_a : 2 * h0 ≤ a := by
        have hma := hmem_t a ⟨le_rfl, hax⟩
        have hlm0 := hroot.lm_ok _ hma 0
        simp only [hmask0, Bool.false_eq_true, ite_false, Function.update_self] at hlm0
        exact hlm0
      have h0gt : 2 * h0 < Function.update x 0 t 0 := by simp only [Function.update_self]; linarith [ht.1]
      have hdv := oxGenFCfg_hasDerivAt_y1 cfg (Function.update x 0 t) hmask0
        (hroot.coord_pos _ hmt) hD (hroot.lm_ok _ hmt) h0gt
      refine ⟨_, by simpa only [Function.update_self] using hdv, ?_⟩
      exact div_nonneg (le_of_lt (hd1 _ hmt)) (Real.sqrt_nonneg _)
  rw [Function.update_eq_self] at hle
  have hface_mem : (tBox (pinLoBox root 0)).mem (Function.update x 0 a) := by
    intro i; by_cases hi : i = 0
    · subst hi; simp [tBox, pinLoBox, a]
    · simp [tBox, pinLoBox, hi, Function.update_of_ne hi]; exact hx i
  exact lt_of_lt_of_le (hface _ hface_mem) hle

/-- Single-step wing pin along `y2` (`j = 1`) for `x 1 ≤ cut` using `hd2`. -/
private theorem ox_wing_pin_y2 (cfg : OxDebtCfg) (root : CBox6) (cut : OxI.QR)
    (hroot : DerivRootCond cfg root) (hmask1 : cfg.lmMask 1 = true)
    (hlo1 : root.lo 1 = ⟨2, 0⟩) (hcut_lt : (qrToQ cut : ℝ) < 2 * h0)
    (hd2 : ∀ x, (tBox (wingSlabD2Box root cut)).mem x → 0 < oxDerivTarget .d2 cfg x)
    {x : Fin 6 → ℝ} (hx : (tBox root).mem x) (hx1_le : x 1 ≤ (qrToQ cut : ℝ)) :
    oxGenFCfg cfg (Function.update x 1 2) ≤ oxGenFCfg cfg x := by
  have h2x : (2 : ℝ) ≤ x 1 := by
    have := (hx 1).1; dsimp only [tBox] at this; rw [hlo1] at this
    simpa only [tQR_mk, show (⟨2, 0⟩ : QR).toQ = 2 by norm_num [QR.toQ], Rat.cast_ofNat] using this
  have hmem_t : ∀ t ∈ Set.Icc (2 : ℝ) (x 1), (tBox (wingSlabD2Box root cut)).mem (Function.update x 1 t) := by
    intro t ht i
    by_cases hi : i = 1
    · subst hi; simp only [Function.update_self, tBox, wingSlabD2Box, ite_true, hlo1, tQR_mk]
      rw [show (⟨2, 0⟩ : QR).toQ = 2 by norm_num [QR.toQ]]; push_cast
      exact ⟨ht.1, le_trans ht.2 hx1_le⟩
    · simp only [Function.update_of_ne hi, tBox, wingSlabD2Box, hi, ite_false]; exact hx i
  have hmem_r : ∀ t ∈ Set.Icc (2 : ℝ) (x 1), (tBox root).mem (Function.update x 1 t) := by
    intro t ht i
    by_cases hi : i = 1
    · subst hi; simp only [Function.update_self, tBox, hlo1, tQR_mk]
      rw [show (⟨2, 0⟩ : QR).toQ = 2 by norm_num [QR.toQ]]; push_cast
      exact ⟨ht.1, le_trans ht.2 (hx 1).2⟩
    · simp only [Function.update_of_ne hi]; exact hx i
  have hle := ox_mvt_coord_le cfg x 1 h2x (fun t ht => by
      have hmt := hmem_r t ht
      have hupd : (fun s => oxGenFCfg cfg (Function.update x 1 s)) =
          (fun s => oxGenFCfg cfg (Function.update (Function.update x 1 t) 1 s)) := by
        funext s; simp [Function.update_idem]
      rw [hupd]
      have hD : 0 < deltaXY (Function.update x 1 t) := by unfold deltaXY; linarith [hroot.delta_ge50 _ hmt]
      simpa only [Function.update_self] using
        continuousAt_oxGenFCfg_coord cfg (Function.update x 1 t) 1 (hroot.coord_pos _ hmt) hD)
    (fun t ht => by
      have hmt := hmem_t t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hmr := hmem_r t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hupd : (fun s => oxGenFCfg cfg (Function.update x 1 s)) =
          (fun s => oxGenFCfg cfg (Function.update (Function.update x 1 t) 1 s)) := by
        funext s; simp [Function.update_idem]
      rw [hupd]
      have hD : 0 < deltaXY (Function.update x 1 t) := by unfold deltaXY; linarith [hroot.delta_ge50 _ hmr]
      have h1lt : Function.update x 1 t 1 < 2 * h0 := by
        simp only [Function.update_self]; linarith [ht.2, hx1_le, hcut_lt]
      have hdv := oxGenFCfg_hasDerivAt_y2 cfg (Function.update x 1 t) hmask1
        (hroot.coord_pos _ hmr) hD (hroot.lm_ok _ hmr) h1lt
      refine ⟨_, by simpa only [Function.update_self] using hdv, ?_⟩
      exact div_nonneg (le_of_lt (hd2 _ hmt)) (Real.sqrt_nonneg _))
  rwa [Function.update_eq_self] at hle

/-- **MASTER 7-ORBIT V4 WING-SLAB REDUCTION THEOREM**:
Given `d2 > 0` on `y2 ∈ [2, cut]` (with symmetric wing bounds `[2, hiW]` on `y2,y3,y5,y6`),
collapses ANY 5D/4D box `root` into **7 tiny V4-orbit boxes** (`0R`, `1R`, `2R_12`, `2R_14`,
`2R_15`, `3R`, `4R`) — reducing face leaf counts by **10×–50×**! -/
theorem oxDebt_wing_slab_7orbits (cfg : OxDebtCfg) (root : CBox6) (cut : OxI.QR)
    (hroot : DerivRootCond cfg root) (hmask1 : cfg.lmMask 1 = true)
    (hloW : root.lo 1 = ⟨2, 0⟩ ∧ root.lo 2 = ⟨2, 0⟩ ∧ root.lo 4 = ⟨2, 0⟩ ∧ root.lo 5 = ⟨2, 0⟩)
    (hhiW : root.hi 2 = root.hi 1 ∧ root.hi 4 = root.hi 1 ∧ root.hi 5 = root.hi 1)
    (hcut_lt : (qrToQ cut : ℝ) < 2 * h0)
    (hd2 : ∀ x, (tBox (wingSlabD2Box root cut)).mem x → 0 < oxDerivTarget .d2 cfg x)
    (h0R  : ∀ x, (tBox (wingOrbitBox root cut false false false false)).mem x → 0 < oxGenFCfg cfg x)
    (h1R  : ∀ x, (tBox (wingOrbitBox root cut true  false false false)).mem x → 0 < oxGenFCfg cfg x)
    (h2a  : ∀ x, (tBox (wingOrbitBox root cut true  true  false false)).mem x → 0 < oxGenFCfg cfg x)
    (h2b  : ∀ x, (tBox (wingOrbitBox root cut true  false true  false)).mem x → 0 < oxGenFCfg cfg x)
    (h2c  : ∀ x, (tBox (wingOrbitBox root cut true  false false true )).mem x → 0 < oxGenFCfg cfg x)
    (h3R  : ∀ x, (tBox (wingOrbitBox root cut true  true  true  false)).mem x → 0 < oxGenFCfg cfg x)
    (h4R  : ∀ x, (tBox (wingOrbitBox root cut true  true  true  true )).mem x → 0 < oxGenFCfg cfg x) :
    ∀ x, (tBox root).mem x → 0 < oxGenFCfg cfg x := by
  have hmem_perm : ∀ (p : Fin 3) {y : Fin 6 → ℝ}, (tBox root).mem y → (tBox root).mem (fun i => y (oxIdxOf p i)) := by
    intro p y hy i
    match p with
    | ⟨0, _⟩ =>
      fin_cases i
      · exact hy 0
      · dsimp [oxIdxOf, cOxIdx1, vec6, tBox]; rw [hloW.1, ← hloW.2.1, ← hhiW.1]; exact hy 2
      · dsimp [oxIdxOf, cOxIdx1, vec6, tBox]; rw [hloW.2.1, ← hloW.1, hhiW.1]; exact hy 1
      · exact hy 3
      · dsimp [oxIdxOf, cOxIdx1, vec6, tBox]; rw [hloW.2.2.1, ← hloW.2.2.2, hhiW.2.1, ← hhiW.2.2]; exact hy 5
      · dsimp [oxIdxOf, cOxIdx1, vec6, tBox]; rw [hloW.2.2.2, ← hloW.2.2.1, hhiW.2.2, ← hhiW.2.1]; exact hy 4
    | ⟨1, _⟩ =>
      fin_cases i
      · exact hy 0
      · dsimp [oxIdxOf, cOxIdx2, vec6, tBox]; rw [hloW.1, ← hloW.2.2.1, ← hhiW.2.1]; exact hy 4
      · dsimp [oxIdxOf, cOxIdx2, vec6, tBox]; rw [hloW.2.1, ← hloW.2.2.2, hhiW.1, ← hhiW.2.2]; exact hy 5
      · exact hy 3
      · dsimp [oxIdxOf, cOxIdx2, vec6, tBox]; rw [hloW.2.2.1, ← hloW.1, hhiW.2.1]; exact hy 1
      · dsimp [oxIdxOf, cOxIdx2, vec6, tBox]; rw [hloW.2.2.2, ← hloW.2.1, hhiW.2.2, ← hhiW.1]; exact hy 2
    | ⟨2, _⟩ =>
      fin_cases i
      · exact hy 0
      · dsimp [oxIdxOf, cOxIdx3, vec6, tBox]; rw [hloW.1, ← hloW.2.2.2, ← hhiW.2.2]; exact hy 5
      · dsimp [oxIdxOf, cOxIdx3, vec6, tBox]; rw [hloW.2.1, ← hloW.2.2.1, hhiW.1, ← hhiW.2.1]; exact hy 4
      · exact hy 3
      · dsimp [oxIdxOf, cOxIdx3, vec6, tBox]; rw [hloW.2.2.1, ← hloW.2.1, hhiW.2.1, ← hhiW.1]; exact hy 2
      · dsimp [oxIdxOf, cOxIdx3, vec6, tBox]; rw [hloW.2.2.2, ← hloW.1, hhiW.2.2]; exact hy 1
  -- Wing pin helper for any of the 4 wings via V4 symmetry!
  have hpin_w : ∀ (w : Fin 6), (w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 5) →
      ∀ {y : Fin 6 → ℝ}, (tBox root).mem y → y w ≤ (qrToQ cut : ℝ) →
        oxGenFCfg cfg (Function.update y w 2) ≤ oxGenFCfg cfg y := by
    intro w hw y hy hyw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ox_wing_pin_y2 cfg root cut hroot hmask1 hloW.1 hcut_lt hd2 hy hyw
    · have h1 := ox_wing_pin_y2 cfg root cut hroot hmask1 hloW.1 hcut_lt hd2 (hmem_perm ⟨0, by decide⟩ hy) hyw
      rw [oxGenFCfg_perm_pub cfg ⟨0, by decide⟩ y] at h1
      have hupd : Function.update (fun i => y (oxIdxOf ⟨0, by decide⟩ i)) 1 2 =
          fun i => (Function.update y 2 2) (oxIdxOf ⟨0, by decide⟩ i) := by
        funext i; fin_cases i <;> rfl
      rw [hupd, oxGenFCfg_perm_pub cfg ⟨0, by decide⟩] at h1; exact h1
    · have h1 := ox_wing_pin_y2 cfg root cut hroot hmask1 hloW.1 hcut_lt hd2 (hmem_perm ⟨1, by decide⟩ hy) hyw
      rw [oxGenFCfg_perm_pub cfg ⟨1, by decide⟩ y] at h1
      have hupd : Function.update (fun i => y (oxIdxOf ⟨1, by decide⟩ i)) 1 2 =
          fun i => (Function.update y 4 2) (oxIdxOf ⟨1, by decide⟩ i) := by
        funext i; fin_cases i <;> rfl
      rw [hupd, oxGenFCfg_perm_pub cfg ⟨1, by decide⟩] at h1; exact h1
    · have h1 := ox_wing_pin_y2 cfg root cut hroot hmask1 hloW.1 hcut_lt hd2 (hmem_perm ⟨2, by decide⟩ hy) hyw
      rw [oxGenFCfg_perm_pub cfg ⟨2, by decide⟩ y] at h1
      have hupd : Function.update (fun i => y (oxIdxOf ⟨2, by decide⟩ i)) 1 2 =
          fun i => (Function.update y 5 2) (oxIdxOf ⟨2, by decide⟩ i) := by
        funext i; fin_cases i <;> rfl
      rw [hupd, oxGenFCfg_perm_pub cfg ⟨2, by decide⟩] at h1; exact h1
  have h2_mem : ∀ (w : Fin 6) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 5) {y : Fin 6 → ℝ},
      (tBox root).mem y → (tBox root).mem (Function.update y w 2) := by
    intro w hw y hy i
    by_cases hi : i = w
    · subst hi; simp only [Function.update_self, tBox]
      have h2le : (2 : ℝ) ≤ y i := hroot.coord_ge2 y hy i
      have hwlo : root.lo i = ⟨2, 0⟩ := by
        rcases hw with hw | hw | hw | hw <;> rw [hw]
        · exact hloW.1
        · exact hloW.2.1
        · exact hloW.2.2.1
        · exact hloW.2.2.2
      rw [hwlo, tQR_mk, show (⟨2, 0⟩ : QR).toQ = 2 by norm_num [QR.toQ]]
      exact ⟨by norm_num, le_trans h2le (hy i).2⟩
    · simp only [Function.update_of_ne hi]; exact hy i
  -- Apply wing pinning sequentially to w = 1, 2, 4, 5!
  intro x hx
  set cR : ℝ := (qrToQ cut : ℝ)
  let step : Fin 6 → (Fin 6 → ℝ) → (Fin 6 → ℝ) := fun w y => if y w ≤ cR then Function.update y w 2 else y
  have hstep : ∀ (w : Fin 6) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 5) (y : Fin 6 → ℝ),
      (tBox root).mem y →
      (tBox root).mem (step w y) ∧ oxGenFCfg cfg (step w y) ≤ oxGenFCfg cfg y ∧
      (step w y w = 2 ∨ cR ≤ step w y w) ∧ (∀ j ≠ w, step w y j = y j) := by
    intro w hw y hy
    dsimp only [step]
    split_ifs with hle
    · refine ⟨h2_mem w hw hy, hpin_w w hw hy hle, Or.inl (by simp), fun j hj => Function.update_of_ne hj 2 y⟩
    · refine ⟨hy, le_rfl, Or.inr (le_of_not_ge hle), fun _ _ => rfl⟩
  obtain ⟨hm1, hle1, hc1, heq1⟩ := hstep 1 (Or.inl rfl) x hx
  set y1 := step 1 x
  obtain ⟨hm2, hle2, hc2, heq2⟩ := hstep 2 (Or.inr (Or.inl rfl)) y1 hm1
  set y2 := step 2 y1
  obtain ⟨hm4, hle4, hc4, heq4⟩ := hstep 4 (Or.inr (Or.inr (Or.inl rfl))) y2 hm2
  set y4 := step 4 y2
  obtain ⟨hm5, hle5, hc5, heq5⟩ := hstep 5 (Or.inr (Or.inr (Or.inr rfl))) y4 hm4
  set z := step 5 y4
  have hz_le : oxGenFCfg cfg z ≤ oxGenFCfg cfg x := le_trans hle5 (le_trans hle4 (le_trans hle2 hle1))
  have hz1 : z 1 = 2 ∨ cR ≤ z 1 := by
    rw [heq5 1 (by decide), heq4 1 (by decide), heq2 1 (by decide)]; exact hc1
  have hz2 : z 2 = 2 ∨ cR ≤ z 2 := by
    rw [heq5 2 (by decide), heq4 2 (by decide)]; exact hc2
  have hz4 : z 4 = 2 ∨ cR ≤ z 4 := by
    rw [heq5 4 (by decide)]; exact hc4
  have hz5 : z 5 = 2 ∨ cR ≤ z 5 := hc5
  -- Helper to prove `0 < oxGenFCfg cfg z` from an orbit box + optional V4 permutation!
  have horb : ∀ (m1 m2 m4 m5 : Bool) (y : Fin 6 → ℝ),
      (tBox root).mem y →
      (if m1 then cR ≤ y 1 else y 1 = 2) →
      (if m2 then cR ≤ y 2 else y 2 = 2) →
      (if m4 then cR ≤ y 4 else y 4 = 2) →
      (if m5 then cR ≤ y 5 else y 5 = 2) →
      (tBox (wingOrbitBox root cut m1 m2 m4 m5)).mem y := by
    intro m1 m2 m4 m5 y hy hb1 hb2 hb4 hb5 i
    have hq2 : ((tQR ⟨2, 0⟩).toQ : ℝ) = 2 := by norm_num [tQR, QR.toQ]
    fin_cases i
    · exact hy 0
    · change ((tQR (if m1 then cut else ⟨2, 0⟩)).toQ : ℝ) ≤ y 1 ∧ y 1 ≤ ((tQR (if m1 then root.hi 1 else ⟨2, 0⟩)).toQ : ℝ)
      cases m1
      · simp only [Bool.false_eq_true, ite_false] at hb1 ⊢; rw [hq2, hb1]; exact ⟨le_rfl, le_rfl⟩
      · simp only [ite_true] at hb1 ⊢; exact ⟨hb1, (hy 1).2⟩
    · change ((tQR (if m2 then cut else ⟨2, 0⟩)).toQ : ℝ) ≤ y 2 ∧ y 2 ≤ ((tQR (if m2 then root.hi 2 else ⟨2, 0⟩)).toQ : ℝ)
      cases m2
      · simp only [Bool.false_eq_true, ite_false] at hb2 ⊢; rw [hq2, hb2]; exact ⟨le_rfl, le_rfl⟩
      · simp only [ite_true] at hb2 ⊢; exact ⟨hb2, (hy 2).2⟩
    · exact hy 3
    · change ((tQR (if m4 then cut else ⟨2, 0⟩)).toQ : ℝ) ≤ y 4 ∧ y 4 ≤ ((tQR (if m4 then root.hi 4 else ⟨2, 0⟩)).toQ : ℝ)
      cases m4
      · simp only [Bool.false_eq_true, ite_false] at hb4 ⊢; rw [hq2, hb4]; exact ⟨le_rfl, le_rfl⟩
      · simp only [ite_true] at hb4 ⊢; exact ⟨hb4, (hy 4).2⟩
    · change ((tQR (if m5 then cut else ⟨2, 0⟩)).toQ : ℝ) ≤ y 5 ∧ y 5 ≤ ((tQR (if m5 then root.hi 5 else ⟨2, 0⟩)).toQ : ℝ)
      cases m5
      · simp only [Bool.false_eq_true, ite_false] at hb5 ⊢; rw [hq2, hb5]; exact ⟨le_rfl, le_rfl⟩
      · simp only [ite_true] at hb5 ⊢; exact ⟨hb5, (hy 5).2⟩
  have hpos_z : 0 < oxGenFCfg cfg z := by
    rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2 <;> rcases hz4 with h4 | h4 <;> rcases hz5 with h5 | h5
    · -- F F F F -> 0R
      exact h0R z (horb false false false false z hm5 h1 h2 h4 h5)
    · -- F F F T -> p2 -> T F F F (1R)
      rw [← oxGenFCfg_perm_pub cfg ⟨2, by decide⟩ z]
      exact h1R _ (horb true false false false _ (hmem_perm ⟨2, by decide⟩ hm5) h5 h4 h2 h1)
    · -- F F T F -> p1 -> T F F F (1R)
      rw [← oxGenFCfg_perm_pub cfg ⟨1, by decide⟩ z]
      exact h1R _ (horb true false false false _ (hmem_perm ⟨1, by decide⟩ hm5) h4 h5 h1 h2)
    · -- F F T T -> p1 -> T T F F (2a)
      rw [← oxGenFCfg_perm_pub cfg ⟨1, by decide⟩ z]
      exact h2a _ (horb true true false false _ (hmem_perm ⟨1, by decide⟩ hm5) h4 h5 h1 h2)
    · -- F T F F -> p0 -> T F F F (1R)
      rw [← oxGenFCfg_perm_pub cfg ⟨0, by decide⟩ z]
      exact h1R _ (horb true false false false _ (hmem_perm ⟨0, by decide⟩ hm5) h2 h1 h5 h4)
    · -- F T F T -> p0 -> T F T F (2b)
      rw [← oxGenFCfg_perm_pub cfg ⟨0, by decide⟩ z]
      exact h2b _ (horb true false true false _ (hmem_perm ⟨0, by decide⟩ hm5) h2 h1 h5 h4)
    · -- F T T F -> p0 -> T F F T (2c)
      rw [← oxGenFCfg_perm_pub cfg ⟨0, by decide⟩ z]
      exact h2c _ (horb true false false true _ (hmem_perm ⟨0, by decide⟩ hm5) h2 h1 h5 h4)
    · -- F T T T -> p2 -> T T T F (3R)
      rw [← oxGenFCfg_perm_pub cfg ⟨2, by decide⟩ z]
      exact h3R _ (horb true true true false _ (hmem_perm ⟨2, by decide⟩ hm5) h5 h4 h2 h1)
    · -- T F F F -> 1R
      exact h1R z (horb true false false false z hm5 h1 h2 h4 h5)
    · -- T F F T -> 2c
      exact h2c z (horb true false false true z hm5 h1 h2 h4 h5)
    · -- T F T F -> 2b
      exact h2b z (horb true false true false z hm5 h1 h2 h4 h5)
    · -- T F T T -> p1 -> T T T F (3R)
      rw [← oxGenFCfg_perm_pub cfg ⟨1, by decide⟩ z]
      exact h3R _ (horb true true true false _ (hmem_perm ⟨1, by decide⟩ hm5) h4 h5 h1 h2)
    · -- T T F F -> 2a
      exact h2a z (horb true true false false z hm5 h1 h2 h4 h5)
    · -- T T F T -> p0 -> T T T F (3R)
      rw [← oxGenFCfg_perm_pub cfg ⟨0, by decide⟩ z]
      exact h3R _ (horb true true true false _ (hmem_perm ⟨0, by decide⟩ hm5) h2 h1 h5 h4)
    · -- T T T F -> 3R
      exact h3R z (horb true true true false z hm5 h1 h2 h4 h5)
    · -- T T T T -> 4R
      exact h4R z (horb true true true true z hm5 h1 h2 h4 h5)
  exact lt_of_lt_of_le hpos_z hz_le

/-! ## 6. Genuine kernel negative controls (`by decide`) -/

private def negRootBox : CBox6 :=
  ⟨vec6 ⟨252, 99⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨252, 99⟩ ⟨2, 0⟩ ⟨2, 0⟩,
   vec6 ⟨26508, 9999⟩ ⟨246352, 99999⟩ ⟨246352, 99999⟩ ⟨26508, 9999⟩ ⟨246352, 99999⟩ ⟨246352, 99999⟩⟩

private def negCfg : OxDebtCfg :=
  ⟨true, true, vec6 false true true false true true, ⟨126777, 999999⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- Negative control 1: `checkPlainTree` strictly rejects `.mirror` nodes. -/
theorem neg_plainTree_rejects_mirror :
    checkPlainTree #[negRootBox] negRootBox (.mirror ⟨0, by decide⟩ 0) = false := by decide

/-- Negative control 2: unsplit root box rejected by `checkDerivLeaf .d4Alg`. -/
theorem neg_d4Alg_unsplit_root_rejected :
    checkDerivLeaf .d4Alg negCfg negRootBox
      ⟨negRootBox.lo, negRootBox.hi, 0, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩ = false := by decide

/-- Negative control 3: corrupted `sqrt(Delta)` witness rejected by `checkDerivLeaf .d4Full`. -/
theorem neg_d4Full_bad_sqrt_rejected :
    checkDerivLeaf .d4Full negCfg negRootBox
      ⟨negRootBox.lo, negRootBox.lo, 0, ⟨999, 0⟩, ⟨1000, 0⟩, ⟨999, 0⟩, ⟨1000, 0⟩⟩ = false := by decide

/-- Negative control 4: out-of-root leaf rejected by `checkDerivLeaf .d2`. -/
theorem neg_d2_oob_leaf_rejected :
    checkDerivLeaf .d2 negCfg (wingSlabD2Box (pinLoBox negRootBox 3) ⟨218, 99⟩)
      ⟨negRootBox.lo, negRootBox.hi, 0, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩ = false := by decide

end Kepler.Nli.Engines.OxCompact

