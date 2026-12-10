/-
Kepler.Nli.OxCompact.WaveA.ExtBridge — Wave A Soundness Extension on top of `Y4Mono`:
1. 3-term algebraic `dXPartY 4` / `dXPartY 2` positivity on Wave A wide boxes (`y0 >= 2.52`, `n4_i4`, `n2_i3`).
2. `oxDebt_wing_pin_all4`: full-wing pinning (`W7_6D(FULL)`) directly to the single 2D face `pinAllWingsBox`.
3. `d4Lm` (`y4 <= 2*h0`, `hasBump = false`): `HasDerivAt`, V4 symmetry, `mkOxD4LmNodes` soundness,
   `oxDerivD4Lm_pos_of_compact`, `oxDerivD4Lm_mono_B`, and `oxDebt_pin_y4_lm`.
4. 3 genuine kernel negative controls (`neg_d4lm_unsplit_root_rejected`, `neg_d4lm_bad_sqrt_rejected`,
   `neg_d4lm_oob_leaf_rejected`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
import Kepler.Nli.Engines.OxCompact.Y4Mono
import Kepler.Nli.OxCompact.WaveA.ExtCore

namespace Kepler.Nli.OxCompact.WaveA

open Kepler.Nli.Engines.OxCompact
open Kepler.Geom Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero QR.toQ toQ_le)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.QitnpeaTerm (packQRup packQRup_le)
open Kepler.OxIslandBridge

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 8000000

/-! ## 1. Wide-box `dXPartY 4` / `dXPartY 2` / `upsX` positivity for Wave A -/

private theorem dXPartY4_decomp (x : Fin 6 → ℝ) :
    dXPartY 4 x =
      (x 0 * x 0 - x 5 * x 5 + x 1 * x 1) * (x 3 * x 3 - 4) +
      (x 1 * x 1 - (x 0 * x 0 - x 5 * x 5)) * (x 2 * x 2 - 4) +
      (x 1 * x 1) * (x 0 * x 0 + x 5 * x 5 + 8 - x 1 * x 1 - 2 * (x 4 * x 4)) := by
  rw [← dXPartY_eq_dX4_4]
  unfold deltaX4; ring

/-- `0 < dXPartY 4 x` whenever `x 0 ∈ [2.52, 2.6508]`, `x 3 ∈ [2, 2.6508]`, wings `∈ [2, 2.464]`. -/
theorem dXPartY4_pos_wideA_gt {x : Fin 6 → ℝ}
    (h0l : (252 : ℝ) / 100 ≤ x 0) (h0h : x 0 ≤ 26508 / 10000)
    (h1l : (2 : ℝ) ≤ x 1) (h1h : x 1 ≤ 2464 / 1000)
    (h2l : (2 : ℝ) ≤ x 2) (_h2h : x 2 ≤ 2464 / 1000)
    (h3l : (2 : ℝ) ≤ x 3) (_h3h : x 3 ≤ 26508 / 10000)
    (_h4l : (2 : ℝ) ≤ x 4) (h4h : x 4 ≤ 2464 / 1000)
    (h5l : (2 : ℝ) ≤ x 5) (h5h : x 5 ≤ 2464 / 1000) :
    0 < dXPartY 4 x := by
  rw [dXPartY4_decomp]
  have hx0l : (63504 / 10000 : ℝ) ≤ x 0 * x 0 := by nlinarith
  have hx0h : x 0 * x 0 ≤ (7027 / 1000 : ℝ) := by nlinarith
  have hx1l : (4 : ℝ) ≤ x 1 * x 1 := by nlinarith
  have hx1h : x 1 * x 1 ≤ (6072 / 1000 : ℝ) := by nlinarith
  have hx2l : (4 : ℝ) ≤ x 2 * x 2 := by nlinarith
  have hx3l : (4 : ℝ) ≤ x 3 * x 3 := by nlinarith
  have hx4h : x 4 * x 4 ≤ (6072 / 1000 : ℝ) := by nlinarith
  have hx5l : (4 : ℝ) ≤ x 5 * x 5 := by nlinarith
  have hx5h : x 5 * x 5 ≤ (6072 / 1000 : ℝ) := by nlinarith
  have ht1 : (0 : ℝ) ≤ (x 0 * x 0 - x 5 * x 5 + x 1 * x 1) * (x 3 * x 3 - 4) := by nlinarith
  have ht2 : (0 : ℝ) ≤ (x 1 * x 1 - (x 0 * x 0 - x 5 * x 5)) * (x 2 * x 2 - 4) := by nlinarith
  have ht3 : (0 : ℝ) < (x 1 * x 1) * (x 0 * x 0 + x 5 * x 5 + 8 - x 1 * x 1 - 2 * (x 4 * x 4)) := by nlinarith
  linarith

/-- `0 < dXPartY 2 x` on the exact same `wideA_gt` box (by swapping `1↔5, 2↔4`). -/
theorem dXPartY2_pos_wideA_gt {x : Fin 6 → ℝ}
    (h0l : (252 : ℝ) / 100 ≤ x 0) (h0h : x 0 ≤ 26508 / 10000)
    (h1l : (2 : ℝ) ≤ x 1) (h1h : x 1 ≤ 2464 / 1000)
    (h2l : (2 : ℝ) ≤ x 2) (h2h : x 2 ≤ 2464 / 1000)
    (h3l : (2 : ℝ) ≤ x 3) (h3h : x 3 ≤ 26508 / 10000)
    (h4l : (2 : ℝ) ≤ x 4) (h4h : x 4 ≤ 2464 / 1000)
    (h5l : (2 : ℝ) ≤ x 5) (h5h : x 5 ≤ 2464 / 1000) :
    0 < dXPartY 2 x := by
  let x' : Fin 6 → ℝ := fun i => match i with
    | 0 => x 0 | 1 => x 5 | 2 => x 4 | 3 => x 3 | 4 => x 2 | 5 => x 1
  have hpos := dXPartY4_pos_wideA_gt (x := x') h0l h0h h5l h5h h4l h4h h3l h3h h2l h2h h1l h1h
  have heq : dXPartY 4 x' = dXPartY 2 x := by
    simp only [dXPartY, x']; unfold deltaX5 g4dDX3; ring
  linarith

/-- `0 < dXPartY 4 x` on `n4_i4` box (`x 0 ∈ [2.463, 2.52]`, `x 3 ∈ [2.231, 2.464]`, wings `∈ [2, 2.464]`). -/
theorem dXPartY4_pos_wideA_n4i4 {x : Fin 6 → ℝ}
    (h0l : (2463 : ℝ) / 1000 ≤ x 0) (h0h : x 0 ≤ 252 / 100)
    (h1l : (2 : ℝ) ≤ x 1) (h1h : x 1 ≤ 2464 / 1000)
    (h2l : (2 : ℝ) ≤ x 2) (_h2h : x 2 ≤ 2464 / 1000)
    (h3l : (2231 : ℝ) / 1000 ≤ x 3) (_h3h : x 3 ≤ 2464 / 1000)
    (_h4l : (2 : ℝ) ≤ x 4) (h4h : x 4 ≤ 2464 / 1000)
    (h5l : (2 : ℝ) ≤ x 5) (h5h : x 5 ≤ 2464 / 1000) :
    0 < dXPartY 4 x := by
  rw [dXPartY4_decomp]
  have hx0l : (6066 / 1000 : ℝ) ≤ x 0 * x 0 := by nlinarith
  have hx0h : x 0 * x 0 ≤ (6351 / 1000 : ℝ) := by nlinarith
  have hx1l : (4 : ℝ) ≤ x 1 * x 1 := by nlinarith
  have hx1h : x 1 * x 1 ≤ (6072 / 1000 : ℝ) := by nlinarith
  have hx2l : (4 : ℝ) ≤ x 2 * x 2 := by nlinarith
  have hx3l : (4977 / 1000 : ℝ) ≤ x 3 * x 3 := by nlinarith
  have hx4h : x 4 * x 4 ≤ (6072 / 1000 : ℝ) := by nlinarith
  have hx5l : (4 : ℝ) ≤ x 5 * x 5 := by nlinarith
  have hx5h : x 5 * x 5 ≤ (6072 / 1000 : ℝ) := by nlinarith
  have ht1 : (3 : ℝ) ≤ (x 0 * x 0 - x 5 * x 5 + x 1 * x 1) * (x 3 * x 3 - 4) := by nlinarith
  have ht2 : (0 : ℝ) ≤ (x 1 * x 1 - (x 0 * x 0 - x 5 * x 5)) * (x 2 * x 2 - 4) := by nlinarith
  have ht3 : (-2 : ℝ) ≤ (x 1 * x 1) * (x 0 * x 0 + x 5 * x 5 + 8 - x 1 * x 1 - 2 * (x 4 * x 4)) := by nlinarith
  linarith

/-- `0 < dXPartY 4 x` on `n2_i3` `d2` slab (`x 0 ∈ [2.463, 2.52]`, `x 1 ∈ [2, 2.28]`, `x 3 ∈ [2, 2.232]`, other wings `∈ [2, 2.464]`). -/
theorem dXPartY4_pos_wideA_n2i3 {x : Fin 6 → ℝ}
    (h0l : (2463 : ℝ) / 1000 ≤ x 0) (h0h : x 0 ≤ 252 / 100)
    (h1l : (2 : ℝ) ≤ x 1) (h1h : x 1 ≤ 228 / 100)
    (h2l : (2 : ℝ) ≤ x 2) (_h2h : x 2 ≤ 2464 / 1000)
    (h3l : (2 : ℝ) ≤ x 3) (_h3h : x 3 ≤ 2232 / 1000)
    (_h4l : (2 : ℝ) ≤ x 4) (h4h : x 4 ≤ 2464 / 1000)
    (h5l : (2 : ℝ) ≤ x 5) (h5h : x 5 ≤ 2464 / 1000) :
    0 < dXPartY 4 x := by
  rw [dXPartY4_decomp]
  have hx0l : (6066 / 1000 : ℝ) ≤ x 0 * x 0 := by nlinarith
  have hx0h : x 0 * x 0 ≤ (6351 / 1000 : ℝ) := by nlinarith
  have hx1l : (4 : ℝ) ≤ x 1 * x 1 := by nlinarith
  have hx1h : x 1 * x 1 ≤ (52 / 10 : ℝ) := by nlinarith
  have hx2l : (4 : ℝ) ≤ x 2 * x 2 := by nlinarith
  have hx3l : (4 : ℝ) ≤ x 3 * x 3 := by nlinarith
  have hx4h : x 4 * x 4 ≤ (6072 / 1000 : ℝ) := by nlinarith
  have hx5l : (4 : ℝ) ≤ x 5 * x 5 := by nlinarith
  have hx5h : x 5 * x 5 ≤ (6072 / 1000 : ℝ) := by nlinarith
  have ht1 : (0 : ℝ) ≤ (x 0 * x 0 - x 5 * x 5 + x 1 * x 1) * (x 3 * x 3 - 4) := by nlinarith
  have ht2 : (0 : ℝ) ≤ (x 1 * x 1 - (x 0 * x 0 - x 5 * x 5)) * (x 2 * x 2 - 4) := by nlinarith
  have ht3 : (0 : ℝ) < (x 1 * x 1) * (x 0 * x 0 + x 5 * x 5 + 8 - x 1 * x 1 - 2 * (x 4 * x 4)) := by nlinarith
  linarith

noncomputable def wideBoxA_gt : CBox6 :=
  ⟨vec6 ⟨63, 24⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
   vec6 ⟨26508, 9999⟩ ⟨2464, 999⟩ ⟨2464, 999⟩ ⟨26508, 9999⟩ ⟨2464, 999⟩ ⟨2464, 999⟩⟩

noncomputable def wideBoxA_n4i4 : CBox6 :=
  ⟨vec6 ⟨2463, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2231, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩,
   vec6 ⟨63, 24⟩ ⟨2464, 999⟩ ⟨2464, 999⟩ ⟨2464, 999⟩ ⟨2464, 999⟩ ⟨2464, 999⟩⟩

noncomputable def wideBoxA_n2i3 : CBox6 :=
  ⟨vec6 ⟨2463, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
   vec6 ⟨63, 24⟩ ⟨57, 24⟩ ⟨2464, 999⟩ ⟨2232, 999⟩ ⟨2464, 999⟩ ⟨2464, 999⟩⟩

private theorem wideBoxA_gt_bounds {x : Fin 6 → ℝ} (hx : (tBox wideBoxA_gt).mem x) :
    ((252 : ℝ) / 100 ≤ x 0 ∧ x 0 ≤ 26508 / 10000) ∧
    ((2 : ℝ) ≤ x 1 ∧ x 1 ≤ 2464 / 1000) ∧ ((2 : ℝ) ≤ x 2 ∧ x 2 ≤ 2464 / 1000) ∧
    ((2 : ℝ) ≤ x 3 ∧ x 3 ≤ 26508 / 10000) ∧
    ((2 : ℝ) ≤ x 4 ∧ x 4 ≤ 2464 / 1000) ∧ ((2 : ℝ) ≤ x 5 ∧ x 5 ≤ 2464 / 1000) := by
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4; have h5 := hx 5
  simp only [tBox, wideBoxA_gt, vec6, tQR, QR.toQ] at h0 h1 h2 h3 h4 h5
  norm_num at h0 h1 h2 h3 h4 h5
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
         ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem dXPartY4_pos_of_sub_gt {box : CBox6} (hsub : boxSubB box wideBoxA_gt = true) :
    ∀ x, (tBox box).mem x → 0 < dXPartY 4 x := by
  intro x hx
  have ⟨h0, h1, h2, h3, h4, h5⟩ := wideBoxA_gt_bounds (boxSubB_mem hsub hx)
  exact dXPartY4_pos_wideA_gt h0.1 h0.2 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2

theorem dXPartY2_pos_of_sub_gt {box : CBox6} (hsub : boxSubB box wideBoxA_gt = true) :
    ∀ x, (tBox box).mem x → 0 < dXPartY 2 x := by
  intro x hx
  have ⟨h0, h1, h2, h3, h4, h5⟩ := wideBoxA_gt_bounds (boxSubB_mem hsub hx)
  exact dXPartY2_pos_wideA_gt h0.1 h0.2 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2

theorem upsX105_pos_of_sub_gt {box : CBox6} (hsub : boxSubB box wideBoxA_gt = true) :
    ∀ x, (tBox box).mem x → 0 < upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) := by
  intro x hx
  have ⟨h0, h1, _, _, _, h5⟩ := wideBoxA_gt_bounds (boxSubB_mem hsub hx)
  rw [← upsX_sq_heron]
  have p1 : (0 : ℝ) < x 1 + x 0 + x 5 := by linarith
  have p2 : (0 : ℝ) < x 1 + x 0 - x 5 := by linarith
  have p3 : (0 : ℝ) < x 1 + x 5 - x 0 := by linarith
  have p4 : (0 : ℝ) < x 0 + x 5 - x 1 := by linarith
  positivity

theorem dXPartY4_pos_of_sub_n4i4 {box : CBox6} (hsub : boxSubB box wideBoxA_n4i4 = true) :
    ∀ x, (tBox box).mem x → 0 < dXPartY 4 x := by
  intro x hx
  have hm := boxSubB_mem hsub hx
  have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3; have h4 := hm 4; have h5 := hm 5
  simp only [tBox, wideBoxA_n4i4, vec6, tQR, QR.toQ] at h0 h1 h2 h3 h4 h5
  norm_num at h0 h1 h2 h3 h4 h5
  exact dXPartY4_pos_wideA_n4i4 (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)

theorem dXPartY4_pos_of_sub_n2i3 {box : CBox6} (hsub : boxSubB box wideBoxA_n2i3 = true) :
    ∀ x, (tBox box).mem x → 0 < dXPartY 4 x := by
  intro x hx
  have hm := boxSubB_mem hsub hx
  have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3; have h4 := hm 4; have h5 := hm 5
  simp only [tBox, wideBoxA_n2i3, vec6, tQR, QR.toQ] at h0 h1 h2 h3 h4 h5
  norm_num at h0 h1 h2 h3 h4 h5
  exact dXPartY4_pos_wideA_n2i3 (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)

/-! ## 2. Local private helpers (shared by full-wing pin & `d4Lm` MVT) -/

private theorem some_eq_some_of_fun {α β : Type} {f g : α → β} (h : ∀ x, f x = g x) :
    some f = some g := congrArg some (funext h)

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
  have hw : ∀ k : Fin 6, ContinuousAt (fun t =>
      -(if cfg.gHalf then (1 : ℝ) / 2 else 1) *
        (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (Function.update x j t k / 2))) (x j) := by
    intro k
    have hdiv : ContinuousAt (fun t => Function.update x j t k / 2) (x j) := (hc k).div_const 2
    have hlm : ContinuousAt (fun t => lmfun (Function.update x j t k / 2)) (x j) :=
      lmfun_continuous.continuousAt.comp hdiv
    exact continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul hlm))
  have hbmp : ContinuousAt (fun t => if cfg.hasBump then
      bump (Function.update x j t 0 / 2) - bump (Function.update x j t 3 / 2) else 0) (x j) := by
    cases cfg.hasBump
    · exact continuousAt_const
    · simp only [ite_true]; unfold bump
      exact (continuousAt_const.mul (continuousAt_const.sub ((((hc 0).div_const 2).sub continuousAt_const).pow 2 |>.div_const _))).sub
        (continuousAt_const.mul (continuousAt_const.sub ((((hc 3).div_const 2).sub continuousAt_const).pow 2 |>.div_const _)))
  have hlin : ContinuousAt (fun t =>
      (qrToQ cfg.cA : ℝ) * Function.update x j t 0 +
      (qrToQ cfg.cBb : ℝ) * (Function.update x j t 1 + Function.update x j t 2 +
        Function.update x j t 4 + Function.update x j t 5) +
      (qrToQ cfg.cC : ℝ)) (x j) :=
    ((continuousAt_const.mul (hc 0)).add
      (continuousAt_const.mul ((((hc 1).add (hc 2)).add (hc 4)).add (hc 5)))).add continuousAt_const
  exact (((((((((continuousAt_const.mul hvol).add continuousAt_const).add
    (((hw 0).add continuousAt_const).mul (hd_perm 0))).add
    ((hw 1).mul (hd_perm 1))).add
    ((hw 2).mul (hd_perm 2))).add
    ((hw 3).mul (hd_perm 3))).add
    ((hw 4).mul (hd_perm 4))).add
    ((hw 5).mul (hd_perm 5))).add hbmp).add hlin

private theorem ox_mvt_coord_le (cfg : OxDebtCfg) (x : Fin 6 → ℝ) (j : Fin 6) {a b : ℝ} (hab : a ≤ b)
    (hcont : ∀ t ∈ Set.Icc a b, ContinuousAt (fun s => oxGenFCfg cfg (Function.update x j s)) t)
    (hderiv : ∀ t ∈ Set.Ioo a b, ∃ d : ℝ,
      HasDerivAt (fun s => oxGenFCfg cfg (Function.update x j s)) d t ∧ 0 ≤ d) :
    oxGenFCfg cfg (Function.update x j a) ≤ oxGenFCfg cfg (Function.update x j b) := by
  have hmono : MonotoneOn (fun s => oxGenFCfg cfg (Function.update x j s)) (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · exact fun t ht => (hcont t ht).continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht; obtain ⟨d, hd, _⟩ := hderiv t ht
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht; obtain ⟨d, hd, hd0⟩ := hderiv t ht
      rw [hd.deriv]; exact hd0
  exact hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

/-! ## 3. Full-Wing Pinning Theorem (`W7_6D(FULL)` — pins all 4 wings directly to `2`!) -/

theorem oxDebt_wing_pin_all4 (cfg : OxDebtCfg) (root : CBox6)
    (hroot : DerivRootCond cfg root) (hmask1 : cfg.lmMask 1 = true)
    (hloW : root.lo 1 = ⟨2, 0⟩ ∧ root.lo 2 = ⟨2, 0⟩ ∧ root.lo 4 = ⟨2, 0⟩ ∧ root.lo 5 = ⟨2, 0⟩)
    (hhiW : root.hi 2 = root.hi 1 ∧ root.hi 4 = root.hi 1 ∧ root.hi 5 = root.hi 1)
    (hhi_lt : (qrToQ (root.hi 1) : ℝ) < 2 * h0)
    (hd2 : ∀ x, (tBox root).mem x → 0 < oxDerivTarget .d2 cfg x)
    (h0R : ∀ x, (tBox (pinAllWingsBox root)).mem x → 0 < oxGenFCfg cfg x) :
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
  have hpin1 : ∀ {y : Fin 6 → ℝ}, (tBox root).mem y →
      oxGenFCfg cfg (Function.update y 1 2) ≤ oxGenFCfg cfg y := by
    intro y hy
    have h2y : (2 : ℝ) ≤ y 1 := hroot.coord_ge2 y hy 1
    have hmem_t : ∀ t ∈ Set.Icc (2 : ℝ) (y 1), (tBox root).mem (Function.update y 1 t) := by
      intro t ht i
      by_cases hi : i = 1
      · subst hi; simp only [Function.update_self, tBox, hloW.1, tQR_mk]
        rw [show (⟨2, 0⟩ : QR).toQ = 2 by norm_num [QR.toQ]]; push_cast
        exact ⟨ht.1, le_trans ht.2 (hy 1).2⟩
      · simp only [Function.update_of_ne hi]; exact hy i
    have hle := ox_mvt_coord_le cfg y 1 h2y (fun t ht => by
        have hmt := hmem_t t ht
        have hupd : (fun s => oxGenFCfg cfg (Function.update y 1 s)) =
            (fun s => oxGenFCfg cfg (Function.update (Function.update y 1 t) 1 s)) := by
          funext s; simp [Function.update_idem]
        rw [hupd]
        have hD : 0 < deltaXY (Function.update y 1 t) := by unfold deltaXY; linarith [hroot.delta_ge50 _ hmt]
        simpa only [Function.update_self] using
          continuousAt_oxGenFCfg_coord cfg (Function.update y 1 t) 1 (hroot.coord_pos _ hmt) hD)
      (fun t ht => by
        have hmt := hmem_t t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
        have hupd : (fun s => oxGenFCfg cfg (Function.update y 1 s)) =
            (fun s => oxGenFCfg cfg (Function.update (Function.update y 1 t) 1 s)) := by
          funext s; simp [Function.update_idem]
        rw [hupd]
        have hD : 0 < deltaXY (Function.update y 1 t) := by unfold deltaXY; linarith [hroot.delta_ge50 _ hmt]
        have h1lt : Function.update y 1 t 1 < 2 * h0 := by
          have hy1 : y 1 ≤ (qrToQ (root.hi 1) : ℝ) := (hy 1).2
          simp only [Function.update_self]; linarith [ht.2, hy1, hhi_lt]
        have hdv := oxGenFCfg_hasDerivAt_y2 cfg (Function.update y 1 t) hmask1
          (hroot.coord_pos _ hmt) hD (hroot.lm_ok _ hmt) h1lt
        refine ⟨_, by simpa only [Function.update_self] using hdv, ?_⟩
        exact div_nonneg (le_of_lt (hd2 _ hmt)) (Real.sqrt_nonneg _))
    rwa [Function.update_eq_self] at hle
  have hpin_w : ∀ (w : Fin 6), (w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 5) →
      ∀ {y : Fin 6 → ℝ}, (tBox root).mem y → oxGenFCfg cfg (Function.update y w 2) ≤ oxGenFCfg cfg y := by
    intro w hw y hy
    rcases hw with rfl | rfl | rfl | rfl
    · exact hpin1 hy
    · have h1 := hpin1 (hmem_perm ⟨0, by decide⟩ hy)
      rw [oxGenFCfg_perm_pub cfg ⟨0, by decide⟩ y] at h1
      have hupd : Function.update (fun i => y (oxIdxOf ⟨0, by decide⟩ i)) 1 2 =
          fun i => (Function.update y 2 2) (oxIdxOf ⟨0, by decide⟩ i) := by funext i; fin_cases i <;> rfl
      rw [hupd, oxGenFCfg_perm_pub cfg ⟨0, by decide⟩] at h1; exact h1
    · have h1 := hpin1 (hmem_perm ⟨1, by decide⟩ hy)
      rw [oxGenFCfg_perm_pub cfg ⟨1, by decide⟩ y] at h1
      have hupd : Function.update (fun i => y (oxIdxOf ⟨1, by decide⟩ i)) 1 2 =
          fun i => (Function.update y 4 2) (oxIdxOf ⟨1, by decide⟩ i) := by funext i; fin_cases i <;> rfl
      rw [hupd, oxGenFCfg_perm_pub cfg ⟨1, by decide⟩] at h1; exact h1
    · have h1 := hpin1 (hmem_perm ⟨2, by decide⟩ hy)
      rw [oxGenFCfg_perm_pub cfg ⟨2, by decide⟩ y] at h1
      have hupd : Function.update (fun i => y (oxIdxOf ⟨2, by decide⟩ i)) 1 2 =
          fun i => (Function.update y 5 2) (oxIdxOf ⟨2, by decide⟩ i) := by funext i; fin_cases i <;> rfl
      rw [hupd, oxGenFCfg_perm_pub cfg ⟨2, by decide⟩] at h1; exact h1
  have h2_mem : ∀ (w : Fin 6), (w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 5) →
      ∀ {y : Fin 6 → ℝ}, (tBox root).mem y → (tBox root).mem (Function.update y w 2) := by
    intro w hw y hy i
    by_cases hi : i = w
    · subst hi; simp only [Function.update_self, tBox]
      have h2le : (2 : ℝ) ≤ y i := hroot.coord_ge2 y hy i
      have hwlo : root.lo i = ⟨2, 0⟩ := by rcases hw with rfl | rfl | rfl | rfl <;> [exact hloW.1; exact hloW.2.1; exact hloW.2.2.1; exact hloW.2.2.2]
      rw [hwlo, tQR_mk, show (⟨2, 0⟩ : QR).toQ = 2 by norm_num [QR.toQ]]; push_cast
      exact ⟨le_rfl, le_trans h2le (hy i).2⟩
    · simp only [Function.update_of_ne hi]; exact hy i
  intro x hx
  set y1 := Function.update x 1 2
  have hm1 : (tBox root).mem y1 := h2_mem 1 (Or.inl rfl) hx
  have hl1 : oxGenFCfg cfg y1 ≤ oxGenFCfg cfg x := hpin_w 1 (Or.inl rfl) hx
  set y2 := Function.update y1 2 2
  have hm2 : (tBox root).mem y2 := h2_mem 2 (Or.inr (Or.inl rfl)) hm1
  have hl2 : oxGenFCfg cfg y2 ≤ oxGenFCfg cfg y1 := hpin_w 2 (Or.inr (Or.inl rfl)) hm1
  set y3 := Function.update y2 4 2
  have hm3 : (tBox root).mem y3 := h2_mem 4 (Or.inr (Or.inr (Or.inl rfl))) hm2
  have hl3 : oxGenFCfg cfg y3 ≤ oxGenFCfg cfg y2 := hpin_w 4 (Or.inr (Or.inr (Or.inl rfl))) hm2
  set y4 := Function.update y3 5 2
  have hl4 : oxGenFCfg cfg y4 ≤ oxGenFCfg cfg y3 := hpin_w 5 (Or.inr (Or.inr (Or.inr rfl))) hm3
  have hmem0 : (tBox (pinAllWingsBox root)).mem y4 := by
    intro i
    fin_cases i
    · simpa [tBox, pinAllWingsBox, wingOrbitBox, y4, y3, y2, y1] using hx 0
    · change ((tQR ⟨2, 0⟩).toQ : ℝ) ≤ y4 1 ∧ y4 1 ≤ ((tQR ⟨2, 0⟩).toQ : ℝ)
      simp [y4, y3, y2, y1, tQR, QR.toQ]
    · change ((tQR ⟨2, 0⟩).toQ : ℝ) ≤ y4 2 ∧ y4 2 ≤ ((tQR ⟨2, 0⟩).toQ : ℝ)
      simp [y4, y3, y2, y1, tQR, QR.toQ]
    · simpa [tBox, pinAllWingsBox, wingOrbitBox, y4, y3, y2, y1] using hx 3
    · change ((tQR ⟨2, 0⟩).toQ : ℝ) ≤ y4 4 ∧ y4 4 ≤ ((tQR ⟨2, 0⟩).toQ : ℝ)
      simp [y4, y3, y2, y1, tQR, QR.toQ]
    · change ((tQR ⟨2, 0⟩).toQ : ℝ) ≤ y4 5 ∧ y4 5 ≤ ((tQR ⟨2, 0⟩).toQ : ℝ)
      simp [y4, y3, y2, y1, tQR, QR.toQ]
  have hpos0 := h0R y4 hmem0
  linarith

/-! ## 4. `d4Lm` (`y4 <= 2*h0`, `hasBump = false`): Analytic Derivative, V4 Symmetry & Soundness -/

/-- Exact scaled derivative `sqrt(Delta) * ∂F/∂y4` when `lmMask 3 = true` and `hasBump = false`. -/
noncomputable def oxDerivTargetD4Lm (cfg : OxDebtCfg) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  oxDerivAlg4 cfg x - (dihYPerm 3 x * (gchi1R * gR)) * Real.sqrt (deltaXY x)

/-- V4 invariance of `dihYPerm 3` (all 3 non-trivial V4 permutations fix `x 0` and `x 3`
and permute the wing pairs symmetrically around edge `x 3`). -/
theorem dihYPerm3_perm (p : Fin 3) (x : Fin 6 → ℝ) :
    dihYPerm 3 (fun i => x (oxIdxOf p i)) = dihYPerm 3 x := by
  unfold dihYPerm
  match p with
  | ⟨0, _⟩ =>
    change dihY (x 3) (x 1) (x 5) (x 0) (x 4) (x 2) = dihY (x 3) (x 2) (x 4) (x 0) (x 5) (x 1)
    unfold dihY dihXf
    congr 1; refine congrArg₂ atn2 ?_ ?_
    · congr 1; unfold deltaX; ring
    · congr 1; unfold deltaX4; ring
  | ⟨1, _⟩ =>
    change dihY (x 3) (x 5) (x 1) (x 0) (x 2) (x 4) = dihY (x 3) (x 2) (x 4) (x 0) (x 5) (x 1)
    unfold dihY dihXf
    congr 1; refine congrArg₂ atn2 ?_ ?_
    · congr 1; unfold deltaX; ring
    · congr 1; unfold deltaX4; ring
  | ⟨2, _⟩ =>
    change dihY (x 3) (x 4) (x 2) (x 0) (x 1) (x 5) = dihY (x 3) (x 2) (x 4) (x 0) (x 5) (x 1)
    unfold dihY dihXf
    congr 1; refine congrArg₂ atn2 ?_ ?_
    · congr 1; unfold deltaX; ring
    · congr 1; unfold deltaX4; ring

theorem oxDerivTargetD4Lm_perm (cfg : OxDebtCfg)
    (hlm_w : cfg.lmMask 1 = cfg.lmMask 2 ∧ cfg.lmMask 1 = cfg.lmMask 4 ∧ cfg.lmMask 1 = cfg.lmMask 5)
    (p : Fin 3) (x : Fin 6 → ℝ) :
    oxDerivTargetD4Lm cfg (fun i => x (oxIdxOf p i)) = oxDerivTargetD4Lm cfg x := by
  unfold oxDerivTargetD4Lm
  rw [oxDerivAlg4_perm cfg hlm_w p x, dihYPerm3_perm p x]
  have hD : deltaXY (fun i => x (oxIdxOf p i)) = deltaXY x := by
    unfold deltaXY deltaX
    match p with
    | ⟨0, _⟩ => dsimp [oxIdxOf, cOxIdx1, vec6]; ring
    | ⟨1, _⟩ => dsimp [oxIdxOf, cOxIdx2, vec6]; ring
    | ⟨2, _⟩ => dsimp [oxIdxOf, cOxIdx3, vec6]; ring
  rw [hD]

/-- B-monotonicity of `oxDerivTargetD4Lm`: increasing `cB` strictly increases `oxDerivTargetD4Lm`! -/
theorem oxDerivD4Lm_mono_B {cfg1 cfg2 : OxDebtCfg} {x : Fin 6 → ℝ}
    (hg : cfg1.gHalf = cfg2.gHalf) (hlm : cfg1.lmMask = cfg2.lmMask)
    (hB : (qrToQ cfg1.cB : ℝ) ≤ (qrToQ cfg2.cB : ℝ))
    (hx0 : 0 < x 0) (hx3 : 0 < x 3)
    (h1 : 0 < oxDerivTargetD4Lm cfg1 x) :
    0 < oxDerivTargetD4Lm cfg2 x := by
  have hc_other : ∀ k : Fin 6, k ≠ 0 → oxDerivCoef cfg1 k x = oxDerivCoef cfg2 k x := by
    intro k hk; unfold oxDerivCoef; simp [hg, hlm, hk]
  have hc0 : oxDerivCoef cfg2 0 x - oxDerivCoef cfg1 0 x = (qrToQ cfg2.cB : ℝ) - (qrToQ cfg1.cB : ℝ) := by
    unfold oxDerivCoef; simp [hg, hlm]
  have hdiff : oxDerivTargetD4Lm cfg2 x - oxDerivTargetD4Lm cfg1 x =
      2 * x 3 * x 0 * ((qrToQ cfg2.cB : ℝ) - (qrToQ cfg1.cB : ℝ)) := by
    unfold oxDerivTargetD4Lm oxDerivAlg4
    rw [← hg, ← hc_other 1 (by decide), ← hc_other 2 (by decide),
        ← hc_other 3 (by decide), ← hc_other 4 (by decide), ← hc_other 5 (by decide)]
    have h0' : oxDerivCoef cfg2 0 x = oxDerivCoef cfg1 0 x + ((qrToQ cfg2.cB : ℝ) - (qrToQ cfg1.cB : ℝ)) := by
      linarith [hc0]
    rw [h0']; ring
  have hnn : 0 ≤ 2 * x 3 * x 0 * ((qrToQ cfg2.cB : ℝ) - (qrToQ cfg1.cB : ℝ)) := by
    have : 0 ≤ (qrToQ cfg2.cB : ℝ) - (qrToQ cfg1.cB : ℝ) := by linarith
    positivity
  linarith

/-- Exact `HasDerivAt` of `oxGenFCfg cfg` in `y4` (`j = 3`) when `x 3 < 2 * h0` (`lmMask 3 = true`)
and `hasBump = false`. -/
theorem oxGenFCfg_hasDerivAt_y4_lm (cfg : OxDebtCfg) (x : Fin 6 → ℝ)
    (hmask3 : cfg.lmMask 3 = true) (hnb : cfg.hasBump = false)
    (hpos : ∀ i : Fin 6, 0 < x i) (hd : 0 < deltaXY x)
    (hlm : ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (h3lt : x 3 < 2 * h0) :
    HasDerivAt (fun t => oxGenFCfg cfg (Function.update x 3 t))
      (oxDerivTargetD4Lm cfg x / Real.sqrt (deltaXY x)) (x 3) := by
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
        + 0
        + ((qrToQ cfg.cA : ℝ) * x 0 + (qrToQ cfg.cBb : ℝ) * (x 1 + x 2 + x 4 + x 5) + (qrToQ cfg.cC : ℝ)) := by
    funext t
    rw [oxGenFCfg_eq_sum cfg (Function.update x 3 t)]
    unfold dihYPerm
    simp [Function.update, hnb]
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
  have htot := (((((((((hv.add_const ((8 * mm1) * gR)).add hd0).add hd1).add hd2).add hd3).add hd4).add hd5).add_const (0 : ℝ)).add_const ((qrToQ cfg.cA : ℝ) * x 0 + (qrToQ cfg.cBb : ℝ) * (x 1 + x 2 + x 4 + x 5) + (qrToQ cfg.cC : ℝ)))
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
  unfold oxDerivTargetD4Lm oxDerivAlg4 dihYPerm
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
  simp only [deltaY, dXPartY_eq_dX4_3, hDp1, hDp2, hDp3, hDp4, hDp5]
  rw [show deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) = deltaXY x from rfl]
  rw [hschlafli4]
  field_simp [hsD_ne, hy0_ne, hy1_ne, hy2_ne, hy3_ne, hy4_ne, hy5_ne, hUa_ne, hUb_ne]
  try (simp only [← sq] at hUa_ne hUb_ne; field_simp [hUa_ne, hUb_ne])
  ring

/-- **PIN `y4` (`j = 3`) TO `root.lo 3` when `lmMask 3 = true`, `hasBump = false`**! -/
theorem oxDebt_pin_y4_lm (cfg : OxDebtCfg) (root : CBox6)
    (hroot : DerivRootCond cfg root) (hmask3 : cfg.lmMask 3 = true) (hnb : cfg.hasBump = false)
    (hd4 : ∀ x, (tBox root).mem x → 0 < oxDerivTargetD4Lm cfg x)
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
      have hD : 0 < deltaXY (Function.update x 3 t) := by unfold deltaXY; linarith [hroot.delta_ge50 _ hmt]
      simpa only [Function.update_self] using
        continuousAt_oxGenFCfg_coord cfg (Function.update x 3 t) 3 (hroot.coord_pos _ hmt) hD
    · intro t ht
      have hmt := hmem_t t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hupd : (fun s => oxGenFCfg cfg (Function.update x 3 s)) =
          (fun s => oxGenFCfg cfg (Function.update (Function.update x 3 t) 3 s)) := by
        funext s; simp [Function.update_idem]
      rw [hupd]
      have hD : 0 < deltaXY (Function.update x 3 t) := by unfold deltaXY; linarith [hroot.delta_ge50 _ hmt]
      have hx3_le : x 3 ≤ 2 * h0 := by
        have hlm3 := hroot.lm_ok x hx 3
        rw [hmask3] at hlm3; simpa using hlm3
      have h3lt : Function.update x 3 t 3 < 2 * h0 := by simp only [Function.update_self]; linarith [ht.2, hx3_le]
      have hdv := oxGenFCfg_hasDerivAt_y4_lm cfg (Function.update x 3 t) hmask3 hnb
        (hroot.coord_pos _ hmt) hD (hroot.lm_ok _ hmt) h3lt
      refine ⟨_, by simpa only [Function.update_self] using hdv, ?_⟩
      exact div_nonneg (le_of_lt (hd4 _ hmt)) (Real.sqrt_nonneg _)
  rw [Function.update_eq_self] at hle
  have hface_mem : (tBox (pinLoBox root 3)).mem (Function.update x 3 a) := by
    intro i; by_cases hi : i = 3
    · subst hi; simp [tBox, pinLoBox, a]
    · simp [tBox, pinLoBox, hi, Function.update_of_ne hi]; exact hx i
  exact lt_of_lt_of_le (hface _ hface_mem) hle

/-! ## 5. Compositional `FoldI` Soundness for `mkOxD4LmNodes` & `oxDerivD4Lm_pos_of_compact` -/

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
    | succ j => exact ih j (by simp at hlt; omega)

private theorem fold_heronUps_loc {ns : Bool} {acc : List ((Fin 6 → ℝ) → ℝ)} (hpre : DerivPreludeInv ns acc)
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

private theorem fold_derivCoefBlock_loc {ns : Bool} {acc : List ((Fin 6 → ℝ) → ℝ)}
    (hpre : DerivPreludeInv ns acc) (cfg : OxDebtCfg) (k : Fin 6)
    (negGIdx bIdx : Nat) (hng : negGIdx < acc.length) (hb : bIdx < acc.length)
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
  · let w0 : (Fin 6 → ℝ) → ℝ := fun _ => (4 * mm1 / Real.pi) * (-gR)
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
        exact some_eq_some_of_fun fun x => by unfold oxDerivCoef; simp [hm, w1, w0, gR]
    · have hbeq : (k == 0) = false := beq_false_of_ne hk0
      refine ⟨[w0], ?_, by unfold derivCoefBlock; simp [hbeq], ?_⟩
      · unfold derivCoefBlock; simp only [Bool.not_false, hbeq, ite_false, ite_true, List.length_singleton]
        exact fold_cons_eq sw0 rfl
      · simp only [List.length_cons, List.length_nil]
        rw [show base + 1 - 1 = base + 0 by omega, idxGetG_of_prefix _ acc 0 (by simp)]
        exact some_eq_some_of_fun fun x => by unfold oxDerivCoef; simp [hm, hk0, w0, gR]
  · let t0 : (Fin 6 → ℝ) → ℝ := fun x => x k * gchi1R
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
        exact some_eq_some_of_fun fun x => by unfold oxDerivCoef; simp [hm, w1, w0, t1, t0, gR]
    · have hbeq : (k == 0) = false := beq_false_of_ne hk0
      refine ⟨[w0, t1, t0], ?_, by unfold derivCoefBlock; simp [hbeq], ?_⟩
      · unfold derivCoefBlock; simp only [Bool.not_true, hbeq, ite_false, Bool.false_eq_true, List.length_cons, List.length_nil]
        exact fold_cons_eq st0 (fold_cons_eq st1 (fold_cons_eq sw0 rfl))
      · simp only [List.length_cons, List.length_nil]
        rw [show base + 3 - 1 = base + 2 by omega, idxGetG_of_prefix _ acc 2 (by simp)]
        exact some_eq_some_of_fun fun x => by unfold oxDerivCoef; simp [hm, hk0, w0, t1, t0, gR]

private theorem fold_derivAlgBody4 {acc : List ((Fin 6 → ℝ) → ℝ)}
    (hpre : DerivPreludeInv true acc) (cfg : OxDebtCfg)
    (c0 c1 c2 c4 c5 c3 : Nat)
    (hDx3 : 84 < acc.length ∧ idxGetG acc 84 = some (dXPartY 3))
    (hDx5 : 102 < acc.length ∧ idxGetG acc 102 = some (dXPartY 5))
    (hDx4 : 93 < acc.length ∧ idxGetG acc 93 = some (dXPartY 4))
    (hDx2 : 75 < acc.length ∧ idxGetG acc 75 = some (dXPartY 2))
    (hDx1 : 66 < acc.length ∧ idxGetG acc 66 = some (dXPartY 1))
    (hc0 : c0 < acc.length ∧ idxGetG acc c0 = some (oxDerivCoef cfg 0))
    (hc1 : c1 < acc.length ∧ idxGetG acc c1 = some (oxDerivCoef cfg 1))
    (hc2 : c2 < acc.length ∧ idxGetG acc c2 = some (oxDerivCoef cfg 2))
    (hc4 : c4 < acc.length ∧ idxGetG acc c4 = some (oxDerivCoef cfg 4))
    (hc5 : c5 < acc.length ∧ idxGetG acc c5 = some (oxDerivCoef cfg 5))
    (hc3 : c3 < acc.length ∧ idxGetG acc c3 = some (oxDerivCoef cfg 3)) :
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalOxFunI (derivAlgBody cfg 3 0 84 1 2 102 93 4 5 75 66 c0 c1 c2 c4 c5 c3 acc.length) acc =
        some (oxDerivAlg4 cfg :: more ++ acc) ∧
      (oxDerivAlg4 cfg :: more).length = 57 := by
  have hl := hpre.hlen
  obtain ⟨mUa, hfUa, hlUa, hgUa⟩ := fold_heronUps_loc hpre 3 1 2
  have hp1 := hpre.append mUa
  have hl1 : (mUa ++ acc).length = acc.length + 10 := by simp [hlUa]; omega
  obtain ⟨mUb, hfUb, hlUb, hgUb⟩ := fold_heronUps_loc hp1 3 4 5
  set acc2 := mUb ++ (mUa ++ acc)
  have hp2 : DerivPreludeInv true acc2 := hp1.append mUb
  have hl2 : acc2.length = acc.length + 20 := by simp [acc2, hlUb, hl1]; omega
  rw [hl1] at hfUb hgUb
  have hgetUa : idxGetG acc2 (acc.length + 9) = some (fun x => upsX (x 3 * x 3) (x 1 * x 1) (x 2 * x 2)) := by
    rw [show acc2 = mUb ++ (mUa ++ acc) from rfl, idxGetG_append mUb _ _ (by omega), hgUa]
  have hgetUb : idxGetG acc2 (acc.length + 19) = some (fun x => upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) := by
    simpa [acc2, Nat.add_assoc] using hgUb
  have get_acc : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat) (f : (Fin 6 → ℝ) → ℝ),
      idx < acc.length ∧ idxGetG acc idx = some f → idxGetG (m ++ acc2) idx = some f := by
    intro m idx f ⟨hlt, hf⟩
    rw [idxGetG_append m acc2 idx (by omega), show acc2 = (mUb ++ mUa) ++ acc by simp [acc2, List.append_assoc],
        idxGetG_append (mUb ++ mUa) acc idx hlt, hf]
  have get_y0 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)), idxGetG (m ++ acc2) 0 = some (fun x => x 0) := fun m => by
    rw [idxGetG_append m acc2 0 (by omega)]; exact hp2.hy 0
  have get_y1 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)), idxGetG (m ++ acc2) 1 = some (fun x => x 1) := fun m => by
    rw [idxGetG_append m acc2 1 (by omega)]; exact hp2.hy 1
  have get_y2 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)), idxGetG (m ++ acc2) 2 = some (fun x => x 2) := fun m => by
    rw [idxGetG_append m acc2 2 (by omega)]; exact hp2.hy 2
  have get_y3 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)), idxGetG (m ++ acc2) 3 = some (fun x => x 3) := fun m => by
    rw [idxGetG_append m acc2 3 (by omega)]; exact hp2.hy 3
  have get_y4 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)), idxGetG (m ++ acc2) 4 = some (fun x => x 4) := fun m => by
    rw [idxGetG_append m acc2 4 (by omega)]; exact hp2.hy 4
  have get_y5 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)), idxGetG (m ++ acc2) 5 = some (fun x => x 5) := fun m => by
    rw [idxGetG_append m acc2 5 (by omega)]; exact hp2.hy 5
  have get_pre : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 49 → idxGetG (m ++ acc2) idx = idxGetG acc2 idx := fun m idx hi =>
    idxGetG_append m acc2 idx (by omega)
  set r := acc.length + 20
  have hr : r = acc2.length := hl2.symm
  let Ua : (Fin 6 → ℝ) → ℝ := fun x => upsX (x 3 * x 3) (x 1 * x 1) (x 2 * x 2)
  let Ub : (Fin 6 → ℝ) → ℝ := fun x => upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  have hcVol : ((tQR (if cfg.gHalf then (⟨1, 23⟩ : OxI.QR) else ⟨1, 11⟩)).toQ : ℝ) = gR / 12 := by
    cases hg : cfg.gHalf <;> (dsimp only [gR]; simp only [hg, Bool.false_eq_true, ite_false, ite_true]; rw [tQR_mk]; norm_num [QR.toQ])
  let t0 : (Fin 6 → ℝ) → ℝ := fun x => (Ua x)⁻¹
  let t1 : (Fin 6 → ℝ) → ℝ := fun x => (Ub x)⁻¹
  let t2 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 0 x * x 3
  let t3 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 3 x * x 0
  let t4 : (Fin 6 → ℝ) → ℝ := fun x => t2 x - t3 x
  let t5 : (Fin 6 → ℝ) → ℝ := fun x => t4 x * x 0
  let t6 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 1 x * x 3
  let t7 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 3 x * x 1
  let t8 : (Fin 6 → ℝ) → ℝ := fun x => t6 x - t7 x
  let t9 : (Fin 6 → ℝ) → ℝ := fun x => t8 x * x 1
  let t10 : (Fin 6 → ℝ) → ℝ := fun x => t9 x * dXPartY 5 x
  let t11 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 2 x * x 3
  let t12 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 3 x * x 2
  let t13 : (Fin 6 → ℝ) → ℝ := fun x => t11 x - t12 x
  let t14 : (Fin 6 → ℝ) → ℝ := fun x => t13 x * x 2
  let t15 : (Fin 6 → ℝ) → ℝ := fun x => t14 x * dXPartY 4 x
  let t16 : (Fin 6 → ℝ) → ℝ := fun x => t10 x + t15 x
  let t17 : (Fin 6 → ℝ) → ℝ := fun x => t16 x * t0 x
  let t18 : (Fin 6 → ℝ) → ℝ := fun x => t5 x - t17 x
  let t19 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 4 x * x 3
  let t20 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 3 x * x 4
  let t21 : (Fin 6 → ℝ) → ℝ := fun x => t19 x - t20 x
  let t22 : (Fin 6 → ℝ) → ℝ := fun x => t21 x * x 4
  let t23 : (Fin 6 → ℝ) → ℝ := fun x => t22 x * dXPartY 2 x
  let t24 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 5 x * x 3
  let t25 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 3 x * x 5
  let t26 : (Fin 6 → ℝ) → ℝ := fun x => t24 x - t25 x
  let t27 : (Fin 6 → ℝ) → ℝ := fun x => t26 x * x 5
  let t28 : (Fin 6 → ℝ) → ℝ := fun x => t27 x * dXPartY 1 x
  let t29 : (Fin 6 → ℝ) → ℝ := fun x => t23 x + t28 x
  let t30 : (Fin 6 → ℝ) → ℝ := fun x => t29 x * t1 x
  let t31 : (Fin 6 → ℝ) → ℝ := fun x => t18 x - t30 x
  let t32 : (Fin 6 → ℝ) → ℝ := fun x => t31 x * 2
  let t33 : (Fin 6 → ℝ) → ℝ := fun _ => gR / 12
  let t34 : (Fin 6 → ℝ) → ℝ := fun x => x 3 * dXPartY 3 x
  let t35 : (Fin 6 → ℝ) → ℝ := fun x => t34 x * t33 x
  let t36 : (Fin 6 → ℝ) → ℝ := fun x => t35 x + t32 x
  have s0 : evalOxFunI acc2 (mk2 5 (acc.length + 9) 0) = some t0 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hgetUa]; rfl
  have s1 : evalOxFunI ([t0] ++ acc2) (mk2 5 (acc.length + 19) 0) = some t1 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [idxGetG_append [t0] acc2 (acc.length + 19) (by omega), hgetUb]; rfl
  have s2 : evalOxFunI ([t1, t0] ++ acc2) (mk2 4 c0 3) = some t2 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_acc _ c0 _ hc0, get_y3]; rfl
  have s3 : evalOxFunI ([t2, t1, t0] ++ acc2) (mk2 4 c3 0) = some t3 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_acc _ c3 _ hc3, get_y0]; rfl
  have s4 : evalOxFunI ([t3, t2, t1, t0] ++ acc2) (mk2 3 (r + 2) (r + 3)) = some t4 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hr, idxGetG_of_prefix _ acc2 2 (by simp), idxGetG_of_prefix _ acc2 3 (by simp)]; rfl
  have s5 : evalOxFunI ([t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 4) 0) = some t5 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hr, idxGetG_of_prefix _ acc2 4 (by simp), get_y0]; rfl
  have s6 : evalOxFunI ([t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 c1 3) = some t6 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_acc _ c1 _ hc1, get_y3]; rfl
  have s7 : evalOxFunI ([t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 c3 1) = some t7 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_acc _ c3 _ hc3, get_y1]; rfl
  have s8 : evalOxFunI ([t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 3 (r + 6) (r + 7)) = some t8 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hr, idxGetG_of_prefix _ acc2 6 (by simp), idxGetG_of_prefix _ acc2 7 (by simp)]; rfl
  have s9 : evalOxFunI ([t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 8) 1) = some t9 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hr, idxGetG_of_prefix _ acc2 8 (by simp), get_y1]; rfl
  have s10 : evalOxFunI ([t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 9) 102) = some t10 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hr, idxGetG_of_prefix _ acc2 9 (by simp), get_acc _ 102 _ hDx5]; rfl
  have s11 : evalOxFunI ([t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 c2 3) = some t11 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_acc _ c2 _ hc2, get_y3]; rfl
  have s12 : evalOxFunI ([t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 c3 2) = some t12 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_acc _ c3 _ hc3, get_y2]; rfl
  have s13 : evalOxFunI ([t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 3 (r + 11) (r + 12)) = some t13 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hr, idxGetG_of_prefix _ acc2 11 (by simp), idxGetG_of_prefix _ acc2 12 (by simp)]; rfl
  have s14 : evalOxFunI ([t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 13) 2) = some t14 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hr, idxGetG_of_prefix _ acc2 13 (by simp), get_y2]; rfl
  have s15 : evalOxFunI ([t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 14) 93) = some t15 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hr, idxGetG_of_prefix _ acc2 14 (by simp), get_acc _ 93 _ hDx4]; rfl
  have s16 : evalOxFunI ([t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 2 (r + 10) (r + 15)) = some t16 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hr, idxGetG_of_prefix _ acc2 10 (by simp), idxGetG_of_prefix _ acc2 15 (by simp)]; rfl
  have s17 : evalOxFunI ([t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 16) r) = some t17 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [hr, idxGetG_of_prefix _ acc2 16 (by simp), show acc2.length = acc2.length + 0 from rfl, idxGetG_of_prefix _ acc2 0 (by simp)]; rfl
  have s18 : evalOxFunI ([t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 3 (r + 5) (r + 17)) = some t18 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hr, idxGetG_of_prefix _ acc2 5 (by simp), idxGetG_of_prefix _ acc2 17 (by simp)]; rfl
  have s19 : evalOxFunI ([t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 c4 3) = some t19 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_acc _ c4 _ hc4, get_y3]; rfl
  have s20 : evalOxFunI ([t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 c3 4) = some t20 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_acc _ c3 _ hc3, get_y4]; rfl
  have s21 : evalOxFunI ([t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 3 (r + 19) (r + 20)) = some t21 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hr, idxGetG_of_prefix _ acc2 19 (by simp), idxGetG_of_prefix _ acc2 20 (by simp)]; rfl
  have s22 : evalOxFunI ([t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 21) 4) = some t22 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hr, idxGetG_of_prefix _ acc2 21 (by simp), get_y4]; rfl
  have s23 : evalOxFunI ([t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 22) 75) = some t23 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hr, idxGetG_of_prefix _ acc2 22 (by simp), get_acc _ 75 _ hDx2]; rfl
  have s24 : evalOxFunI ([t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 c5 3) = some t24 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_acc _ c5 _ hc5, get_y3]; rfl
  have s25 : evalOxFunI ([t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 c3 5) = some t25 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_acc _ c3 _ hc3, get_y5]; rfl
  have s26 : evalOxFunI ([t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 3 (r + 24) (r + 25)) = some t26 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hr, idxGetG_of_prefix _ acc2 24 (by simp), idxGetG_of_prefix _ acc2 25 (by simp)]; rfl
  have s27 : evalOxFunI ([t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 26) 5) = some t27 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hr, idxGetG_of_prefix _ acc2 26 (by simp), get_y5]; rfl
  have s28 : evalOxFunI ([t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 27) 66) = some t28 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hr, idxGetG_of_prefix _ acc2 27 (by simp), get_acc _ 66 _ hDx1]; rfl
  have s29 : evalOxFunI ([t28, t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 2 (r + 23) (r + 28)) = some t29 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hr, idxGetG_of_prefix _ acc2 23 (by simp), idxGetG_of_prefix _ acc2 28 (by simp)]; rfl
  have s30 : evalOxFunI ([t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 29) (r + 1)) = some t30 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hr, idxGetG_of_prefix _ acc2 29 (by simp), idxGetG_of_prefix _ acc2 1 (by simp)]; rfl
  have s31 : evalOxFunI ([t30, t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 3 (r + 18) (r + 30)) = some t31 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hr, idxGetG_of_prefix _ acc2 18 (by simp), idxGetG_of_prefix _ acc2 30 (by simp)]; rfl
  have s32 : evalOxFunI ([t31, t30, t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 31) 14) = some t32 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hr, idxGetG_of_prefix _ acc2 31 (by simp), get_pre _ 14 (by decide), hp2.hc2]; rfl
  have s33 : evalOxFunI ([t32, t31, t30, t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2)
      (mkc (if cfg.gHalf then ⟨1, 23⟩ else ⟨1, 11⟩)) = some t33 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mkc]; rw [hcVol]; rfl
  have s34 : evalOxFunI ([t33, t32, t31, t30, t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 3 84) = some t34 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [get_y3, get_acc _ 84 _ hDx3]; rfl
  have s35 : evalOxFunI ([t34, t33, t32, t31, t30, t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (r + 34) (r + 33)) = some t35 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hr, idxGetG_of_prefix _ acc2 34 (by simp), idxGetG_of_prefix _ acc2 33 (by simp)]; rfl
  have s36 : evalOxFunI ([t35, t34, t33, t32, t31, t30, t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 2 (r + 35) (r + 32)) = some t36 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [hr, idxGetG_of_prefix _ acc2 35 (by simp), idxGetG_of_prefix _ acc2 32 (by simp)]; rfl
  let tailList : List ((Fin 6 → ℝ) → ℝ) :=
    [t35, t34, t33, t32, t31, t30, t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19,
     t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0]
  have hht : t36 = oxDerivAlg4 cfg := rfl
  rw [← hht]
  have htail : FoldI evalOxFunI (derivAlgBody cfg 3 0 84 1 2 102 93 4 5 75 66 c0 c1 c2 c4 c5 c3 acc.length) acc =
      some (t36 :: (tailList ++ mUb ++ mUa) ++ acc) := by
    unfold derivAlgBody
    have h12 : FoldI evalOxFunI (heronUpsNodes 3 1 2 acc.length ++ heronUpsNodes 3 4 5 (acc.length + 10)) acc = some acc2 :=
      fold_append_chain hfUa hfUb
    have ht : FoldI evalOxFunI [
        mk2 5 (acc.length + 9) 0, mk2 5 (acc.length + 19) 0,
        mk2 4 c0 3, mk2 4 c3 0, mk2 3 (r+2) (r+3), mk2 4 (r+4) 0,
        mk2 4 c1 3, mk2 4 c3 1, mk2 3 (r+6) (r+7), mk2 4 (r+8) 1, mk2 4 (r+9) 102,
        mk2 4 c2 3, mk2 4 c3 2, mk2 3 (r+11) (r+12), mk2 4 (r+13) 2, mk2 4 (r+14) 93,
        mk2 2 (r+10) (r+15), mk2 4 (r+16) r, mk2 3 (r+5) (r+17),
        mk2 4 c4 3, mk2 4 c3 4, mk2 3 (r+19) (r+20), mk2 4 (r+21) 4, mk2 4 (r+22) 75,
        mk2 4 c5 3, mk2 4 c3 5, mk2 3 (r+24) (r+25), mk2 4 (r+26) 5, mk2 4 (r+27) 66,
        mk2 2 (r+23) (r+28), mk2 4 (r+29) (r+1), mk2 3 (r+18) (r+30),
        mk2 4 (r+31) 14, mkc (if cfg.gHalf then ⟨1, 23⟩ else ⟨1, 11⟩),
        mk2 4 3 84, mk2 4 (r+34) (r+33), mk2 2 (r+35) (r+32)] acc2 =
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

theorem mkOxD4LmNodes_eval {cfg : OxDebtCfg} {root : CBox6} (hroot : DerivRootCond cfg root)
    (s0 s1 s2 s3 : OxI.QR) :
    ∃ (f : (Fin 6 → ℝ) → ℝ) (rest : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI (mkOxD4LmNodes cfg s0 s1 s2 s3) [] = some (f :: rest) ∧
      (∀ x, (tBox root).mem x → f x = oxDerivTargetD4Lm cfg x) := by
  obtain ⟨acc0, hf0, hl0, hp0⟩ := fold_derivPrelude true s0 s1 s2 s3
  obtain ⟨acc1, hf1, hl1, hdx1⟩ := fold_dxAll hp0 hl0
  have hfPre0 : FoldI evalOxFunI (derivPreludeNodes true s0 s1 s2 s3 ++ dxAllNodes) [] = some acc1 :=
    fold_append_chain hf0 hf1
  set gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  have hcNegG : ((tQR (if cfg.gHalf then (⟨-1, 1⟩ : OxI.QR) else ⟨-1, 0⟩)).toQ : ℝ) = -gR := by
    cases hg : cfg.gHalf <;> (dsimp only [gR]; simp only [hg, Bool.false_eq_true, ite_false, ite_true]; rw [tQR_mk]; norm_num [QR.toQ])
  let fnNegG : (Fin 6 → ℝ) → ℝ := fun _ => -gR
  let fnB : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ cfg.cB : ℝ)
  have sh0 : evalOxFunI acc1 (mkc (if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩)) = some fnNegG := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mkc]; rw [hcNegG]; rfl
  have sh1 : evalOxFunI ([fnNegG] ++ acc1) (mkc cfg.cB) = some fnB := rfl
  set accH := [fnB, fnNegG] ++ acc1
  have hfH : FoldI evalOxFunI [mkc (if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩), mkc cfg.cB] acc1 = some accH :=
    fold_cons_eq sh0 (fold_cons_eq sh1 rfl)
  have hlH : accH.length = 105 := by simp [accH, hl1]
  have hdxH : DxAllInv true accH := hdx1.append [fnB, fnNegG]
  have hngH : idxGetG accH 103 = some fnNegG := by
    rw [show (103 : Nat) = acc1.length + 0 by omega]; exact idxGetG_of_prefix [fnB, fnNegG] acc1 0 (by simp)
  have hbH : idxGetG accH 104 = some fnB := by
    rw [show (104 : Nat) = acc1.length + 1 by omega]; exact idxGetG_of_prefix [fnB, fnNegG] acc1 1 (by simp)
  -- Fold the 6 coefficient blocks
  obtain ⟨cm0, hfk0, hlk0, hgk0⟩ := fold_derivCoefBlock_loc hdxH.pre cfg 0 103 104 (by omega) (by omega) hngH hbH
  set accK0 := cm0 ++ accH
  have hdxK0 : DxAllInv true accK0 := hdxH.append cm0
  have hngK0 : idxGetG accK0 103 = some fnNegG := by rw [idxGetG_append cm0 accH 103 (by omega)]; exact hngH
  have hbK0 : idxGetG accK0 104 = some fnB := by rw [idxGetG_append cm0 accH 104 (by omega)]; exact hbH
  obtain ⟨cm1, hfk1, hlk1, hgk1⟩ := fold_derivCoefBlock_loc hdxK0.pre cfg 1 103 104 (by simp [accK0]; omega) (by simp [accK0]; omega) hngK0 hbK0
  set accK1 := cm1 ++ accK0
  have hdxK1 : DxAllInv true accK1 := hdxK0.append cm1
  have hngK1 : idxGetG accK1 103 = some fnNegG := by rw [idxGetG_append cm1 accK0 103 (by simp [accK0]; omega)]; exact hngK0
  have hbK1 : idxGetG accK1 104 = some fnB := by rw [idxGetG_append cm1 accK0 104 (by simp [accK0]; omega)]; exact hbK0
  obtain ⟨cm2, hfk2, hlk2, hgk2⟩ := fold_derivCoefBlock_loc hdxK1.pre cfg 2 103 104 (by simp [accK1, accK0]; omega) (by simp [accK1, accK0]; omega) hngK1 hbK1
  set accK2 := cm2 ++ accK1
  have hdxK2 : DxAllInv true accK2 := hdxK1.append cm2
  have hngK2 : idxGetG accK2 103 = some fnNegG := by rw [idxGetG_append cm2 accK1 103 (by simp [accK1, accK0]; omega)]; exact hngK1
  have hbK2 : idxGetG accK2 104 = some fnB := by rw [idxGetG_append cm2 accK1 104 (by simp [accK1, accK0]; omega)]; exact hbK1
  obtain ⟨cm3, hfk3, hlk3, hgk3⟩ := fold_derivCoefBlock_loc hdxK2.pre cfg 3 103 104 (by simp [accK2, accK1, accK0]; omega) (by simp [accK2, accK1, accK0]; omega) hngK2 hbK2
  set accK3 := cm3 ++ accK2
  have hdxK3 : DxAllInv true accK3 := hdxK2.append cm3
  have hngK3 : idxGetG accK3 103 = some fnNegG := by rw [idxGetG_append cm3 accK2 103 (by simp [accK2, accK1, accK0]; omega)]; exact hngK2
  have hbK3 : idxGetG accK3 104 = some fnB := by rw [idxGetG_append cm3 accK2 104 (by simp [accK2, accK1, accK0]; omega)]; exact hbK2
  obtain ⟨cm4, hfk4, hlk4, hgk4⟩ := fold_derivCoefBlock_loc hdxK3.pre cfg 4 103 104 (by simp [accK3, accK2, accK1, accK0]; omega) (by simp [accK3, accK2, accK1, accK0]; omega) hngK3 hbK3
  set accK4 := cm4 ++ accK3
  have hdxK4 : DxAllInv true accK4 := hdxK3.append cm4
  have hngK4 : idxGetG accK4 103 = some fnNegG := by rw [idxGetG_append cm4 accK3 103 (by simp [accK3, accK2, accK1, accK0]; omega)]; exact hngK3
  have hbK4 : idxGetG accK4 104 = some fnB := by rw [idxGetG_append cm4 accK3 104 (by simp [accK3, accK2, accK1, accK0]; omega)]; exact hbK3
  obtain ⟨cm5, hfk5, hlk5, hgk5⟩ := fold_derivCoefBlock_loc hdxK4.pre cfg 5 103 104 (by simp [accK4, accK3, accK2, accK1, accK0]; omega) (by simp [accK4, accK3, accK2, accK1, accK0]; omega) hngK4 hbK4
  set accP := cm5 ++ accK4
  have hdxP : DxAllInv true accP := hdxK4.append cm5
  have hpos_cm0 : 0 < cm0.length := by rw [hlk0]; unfold derivCoefBlock; cases cfg.lmMask 0 <;> simp
  have hpos_cm1 : 0 < cm1.length := by rw [hlk1]; unfold derivCoefBlock; cases cfg.lmMask 1 <;> simp
  have hpos_cm2 : 0 < cm2.length := by rw [hlk2]; unfold derivCoefBlock; cases cfg.lmMask 2 <;> simp
  have hpos_cm3 : 0 < cm3.length := by rw [hlk3]; unfold derivCoefBlock; cases cfg.lmMask 3 <;> simp
  have hpos_cm4 : 0 < cm4.length := by rw [hlk4]; unfold derivCoefBlock; cases cfg.lmMask 4 <;> simp
  have hpos_cm5 : 0 < cm5.length := by rw [hlk5]; unfold derivCoefBlock; cases cfg.lmMask 5 <;> simp
  set c0 := accH.length + cm0.length - 1
  set c1 := accK0.length + cm1.length - 1
  set c2 := accK1.length + cm2.length - 1
  set c3 := accK2.length + cm3.length - 1
  set c4 := accK3.length + cm4.length - 1
  set c5 := accK4.length + cm5.length - 1
  have hlK0 : accK0.length = accH.length + cm0.length := by simp [accK0]; omega
  have hlK1 : accK1.length = accK0.length + cm1.length := by simp [accK1]; omega
  have hlK2 : accK2.length = accK1.length + cm2.length := by simp [accK2]; omega
  have hlK3 : accK3.length = accK2.length + cm3.length := by simp [accK3]; omega
  have hlK4 : accK4.length = accK3.length + cm4.length := by simp [accK4]; omega
  have hlP  : accP.length  = accK4.length + cm5.length := by simp [accP]; omega
  have hc0 : c0 < accP.length ∧ idxGetG accP c0 = some (oxDerivCoef cfg 0) := by
    refine ⟨by omega, ?_⟩
    rw [idxGetG_append cm5 _ c0 (by omega), idxGetG_append cm4 _ c0 (by omega),
        idxGetG_append cm3 _ c0 (by omega), idxGetG_append cm2 _ c0 (by omega),
        idxGetG_append cm1 _ c0 (by omega)]; exact hgk0
  have hc1 : c1 < accP.length ∧ idxGetG accP c1 = some (oxDerivCoef cfg 1) := by
    refine ⟨by omega, ?_⟩
    rw [idxGetG_append cm5 _ c1 (by omega), idxGetG_append cm4 _ c1 (by omega),
        idxGetG_append cm3 _ c1 (by omega), idxGetG_append cm2 _ c1 (by omega)]; exact hgk1
  have hc2 : c2 < accP.length ∧ idxGetG accP c2 = some (oxDerivCoef cfg 2) := by
    refine ⟨by omega, ?_⟩
    rw [idxGetG_append cm5 _ c2 (by omega), idxGetG_append cm4 _ c2 (by omega),
        idxGetG_append cm3 _ c2 (by omega)]; exact hgk2
  have hc3 : c3 < accP.length ∧ idxGetG accP c3 = some (oxDerivCoef cfg 3) := by
    refine ⟨by omega, ?_⟩
    rw [idxGetG_append cm5 _ c3 (by omega), idxGetG_append cm4 _ c3 (by omega)]; exact hgk3
  have hc4 : c4 < accP.length ∧ idxGetG accP c4 = some (oxDerivCoef cfg 4) := by
    refine ⟨by omega, ?_⟩
    rw [idxGetG_append cm5 _ c4 (by omega)]; exact hgk4
  have hc5 : c5 < accP.length ∧ idxGetG accP c5 = some (oxDerivCoef cfg 5) := ⟨by omega, hgk5⟩
  have hdxP1 : 66 < accP.length ∧ idxGetG accP 66 = some (dXPartY 1) := ⟨by have := hdxP.hlen; omega, hdxP.hdx1⟩
  have hdxP2 : 75 < accP.length ∧ idxGetG accP 75 = some (dXPartY 2) := ⟨by have := hdxP.hlen; omega, hdxP.hdx2⟩
  have hdxP3 : 84 < accP.length ∧ idxGetG accP 84 = some (dXPartY 3) := ⟨by have := hdxP.hlen; omega, hdxP.hdx3⟩
  have hdxP4 : 93 < accP.length ∧ idxGetG accP 93 = some (dXPartY 4) := ⟨by have := hdxP.hlen; omega, hdxP.hdx4⟩
  have hdxP5 : 102 < accP.length ∧ idxGetG accP 102 = some (dXPartY 5) := ⟨by have := hdxP.hlen; omega, hdxP.hdx5⟩
  -- Chain prefix fold cleanly matching `mkOxD4LmNodes` let-bindings!
  have hPrefixFold :
      let pre := derivPreludeNodes true s0 s1 s2 s3 ++ dxAllNodes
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
                  (fold_append_chain hfPre0 hfH)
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
  -- Fold alg4
  obtain ⟨mAlg, hfAlg, hlAlg⟩ := fold_derivAlgBody4 hdxP.pre cfg c0 c1 c2 c4 c5 c3
    hdxP3 hdxP5 hdxP4 hdxP2 hdxP1 hc0 hc1 hc2 hc4 hc5 hc3
  set accA := oxDerivAlg4 cfg :: mAlg ++ accP
  have hdxA : DxAllInv true accA := hdxP.append (oxDerivAlg4 cfg :: mAlg)
  have hlA : accA.length = accP.length + 57 := by simp only [List.length_cons] at hlAlg; simp [accA]; omega
  have hidxAlg : idxGetG accA (accP.length + 56) = some (oxDerivAlg4 cfg) := by
    have h : accP.length + 56 = (mAlg ++ accP).length := by simp [accA] at hlA ⊢; omega
    rw [h]; exact idxGetG_cons_top _ _
  -- Fold 13-node d4Lm tail
  have hqG : ((tQR (if cfg.gHalf then (⟨1, 1⟩ : OxI.QR) else ⟨1, 0⟩)).toQ : ℝ) = gR := by
    cases hg : cfg.gHalf <;> (dsimp only [gR]; simp only [hg, Bool.false_eq_true, ite_false, ite_true]; rw [tQR_mk]; norm_num [QR.toQ])
  have hq0 : ((tQR (⟨0, 0⟩ : OxI.QR)).toQ : ℝ) = 0 := by rw [tQR_mk]; norm_num [QR.toQ]
  set t := accA.length
  let q0 : (Fin 6 → ℝ) → ℝ := fun _ => gR
  let q1 : (Fin 6 → ℝ) → ℝ := fun _ => gchi1R * gR
  let q2 : (Fin 6 → ℝ) → ℝ := fun x => x 3 * (Real.sqrt (deltaXY x) * 2)
  let q3 : (Fin 6 → ℝ) → ℝ := fun _ => (0 : ℝ)
  let q4 : (Fin 6 → ℝ) → ℝ := fun x => 0 - dXPartY 0 x
  let q5 : (Fin 6 → ℝ) → ℝ := fun x => (q2 x)⁻¹
  let q6 : (Fin 6 → ℝ) → ℝ := fun x => q4 x * q5 x
  let q7 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (q6 x)
  let q8 : (Fin 6 → ℝ) → ℝ := fun _ => Real.pi / 2
  let q9 : (Fin 6 → ℝ) → ℝ := fun x => Real.pi / 2 + q7 x
  let q10 : (Fin 6 → ℝ) → ℝ := fun x => q9 x * q1 x
  let q11 : (Fin 6 → ℝ) → ℝ := fun x => q10 x * Real.sqrt (deltaXY x)
  let q12 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivAlg4 cfg x - q11 x
  have s0' : evalOxFunI accA (mkc (if cfg.gHalf then ⟨1, 1⟩ else ⟨1, 0⟩)) = some q0 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mkc]; rw [hqG]; rfl
  have s1' : evalOxFunI ([q0] ++ accA) (mk2 4 47 t) = some q1 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [idxGetG_append _ accA 47 (by have := hdxA.hlen; omega), hdxA.pre.hGchi1,
        show t = accA.length + 0 from rfl, idxGetG_of_prefix _ accA 0 (by simp)]; rfl
  have s2' : evalOxFunI ([q1, q0] ++ accA) (mk2 4 3 48) = some q2 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [idxGetG_append _ accA 3 (by have := hdxA.hlen; omega),
        show idxGetG accA 3 = some (fun x => x 3) from hdxA.pre.hy 3,
        idxGetG_append _ accA 48 (by have := hdxA.hlen; omega), hdxA.pre.h2SqrtD]; rfl
  have s3' : evalOxFunI ([q2, q1, q0] ++ accA) (mkc ⟨0, 0⟩) = some q3 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mkc]; rw [hq0]; rfl
  have s4' : evalOxFunI ([q3, q2, q1, q0] ++ accA) (mk2 3 (t + 3) 57) = some q4 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [idxGetG_of_prefix _ accA 3 (by simp), idxGetG_append _ accA 57 (by have := hdxA.hlen; omega), hdxA.hdx0]; rfl
  have s5' : evalOxFunI ([q4, q3, q2, q1, q0] ++ accA) (mk2 5 (t + 2) 0) = some q5 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [idxGetG_of_prefix _ accA 2 (by simp)]; rfl
  have s6' : evalOxFunI ([q5, q4, q3, q2, q1, q0] ++ accA) (mk2 4 (t + 4) (t + 5)) = some q6 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [idxGetG_of_prefix _ accA 4 (by simp), idxGetG_of_prefix _ accA 5 (by simp)]; rfl
  have s7' : evalOxFunI ([q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 11 (t + 6) 0) = some q7 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]; rw [idxGetG_of_prefix _ accA 6 (by simp)]; rfl
  have s8' : evalOxFunI ([q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk7 0) = some q8 := rfl
  have s9' : evalOxFunI ([q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 2 (t + 8) (t + 7)) = some q9 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [idxGetG_of_prefix _ accA 8 (by simp), idxGetG_of_prefix _ accA 7 (by simp)]; rfl
  have s10' : evalOxFunI ([q9, q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 4 (t + 9) (t + 1)) = some q10 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [idxGetG_of_prefix _ accA 9 (by simp), idxGetG_of_prefix _ accA 1 (by simp)]; rfl
  have s11' : evalOxFunI ([q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 4 (t + 10) 38) = some q11 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [idxGetG_of_prefix _ accA 10 (by simp), idxGetG_append _ accA 38 (by have := hdxA.hlen; omega), hdxA.pre.hsqrtD]; rfl
  have s12' : evalOxFunI ([q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 3 (accP.length + 56) (t + 11)) = some q12 := by
    dsimp only [evalOxFunI, evalOxFun, tNNode, mk2]
    rw [idxGetG_append _ accA (accP.length + 56) (by omega), hidxAlg, idxGetG_of_prefix _ accA 11 (by simp)]; rfl
  refine ⟨q12, [q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA, ?_, ?_⟩
  · unfold mkOxD4LmNodes; dsimp only
    rw [ec0, ec1, ec2, ec3, ec4, ec5, ebAlg]
    have hlenAlg : (derivAlgBody cfg 3 0 84 1 2 102 93 4 5 75 66 c0 c1 c2 c4 c5 c3 accP.length).length = 57 := by
      unfold derivAlgBody heronUpsNodes; simp
    rw [hlenAlg, show accP.length + 57 - 1 = accP.length + 56 by omega, ← hlA]
    exact fold_append_chain (fold_append_chain hfPre hfAlg)
      (fold_cons_eq s0' (fold_cons_eq s1' (fold_cons_eq s2' (fold_cons_eq s3'
        (fold_cons_eq s4' (fold_cons_eq s5' (fold_cons_eq s6' (fold_cons_eq s7'
          (fold_cons_eq s8' (fold_cons_eq s9' (fold_cons_eq s10' (fold_cons_eq s11'
            (fold_cons_eq s12' rfl)))))))))))))
  · intro x hx
    unfold oxDerivTargetD4Lm
    have hD50 := hroot.delta_ge50 x hx
    have hDpos : 0 < deltaXY x := by unfold deltaXY; linarith
    have hy3 : 0 < x 3 := hroot.coord_pos x hx 3
    have hq9 : q9 x = dihYPerm 3 x := by
      dsimp only [q9, q7, q6, q5, q4, q2]
      unfold dihYPerm
      rw [Kepler.Text.OxAtanBridge.dihY_eq_atn hy3 (by rw [g4d_deltaX_p435162]; exact hDpos),
          g4d_deltaX_p435162, dXPartY_eq_dX4_0, sqrt_4_sq_mul hy3]
      have hden : x 3 * (Real.sqrt (deltaXY x) * 2) = 2 * x 3 * Real.sqrt (deltaXY x) := by ring
      rw [hden]
      simp only [zero_sub, deltaXY, div_eq_mul_inv]
    dsimp only [q12, q11, q10, q1]
    rw [hq9]

theorem mkOxD4LmNodes_vocab (cfg : OxDebtCfg) (s0 s1 s2 s3 : OxI.QR) :
    ∀ nd ∈ mkOxD4LmNodes cfg s0 s1 s2 s3, nd.op ≤ 7 ∨ nd.op = 11 := by
  have hbase : ∀ nd ∈ mkOxDerivNodes .d4Full { cfg with hasBump := false } s0 s1 s2 s3, nd.op ≤ 7 ∨ nd.op = 11 :=
    mkOxDerivNodes_vocab .d4Full { cfg with hasBump := false } s0 s1 s2 s3
  intro nd hnd
  unfold mkOxD4LmNodes at hnd; dsimp only at hnd
  simp only [List.mem_append] at hnd
  rcases hnd with hpre_alg | htail
  · apply hbase nd
    unfold mkOxDerivNodes; dsimp only; simp only [Bool.not_false, ite_true, List.append_nil, List.mem_append]
    exact hpre_alg
  · simp [mk2, mkc, mk7] at htail
    rcases htail with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only; decide)

private noncomputable def mkD4LmCtx (cfg : OxDebtCfg) (lf : CompactLeaf)
    (hv : boxValidB lf.lo lf.hi = true) : NLCtx (tNLICert (mkOxD4LmCert cfg lf)) := by
  have hle : ∀ i : Fin 6, qrToQ (lf.lo i) ≤ qrToQ (lf.hi i) := fun i =>
    (toQ_le _ _).mp (by simpa only [c_QR_le] using List.all_eq_true.mp hv i (List.mem_finRange i))
  refine Kepler.Text.TaylorCert.NliKit.mkCtx (tNLICert (mkOxD4LmCert cfg lf)) ?_ ?_ ?_ ?_
  · intro i; simp only [tNLICert_lo, tNLICert_cq, mkOxD4LmCert]
    rw [show (tQR (qrMid (lf.lo i) (lf.hi i))).toQ = qrToQ (qrMid (lf.lo i) (lf.hi i)) from rfl, qrMid_toQ]
    have := hle i; exact_mod_cast (show qrToQ (lf.lo i) ≤ (qrToQ (lf.lo i) + qrToQ (lf.hi i)) / 2 by linarith)
  · intro i; simp only [tNLICert_hi, tNLICert_cq, mkOxD4LmCert]
    rw [show (tQR (qrMid (lf.lo i) (lf.hi i))).toQ = qrToQ (qrMid (lf.lo i) (lf.hi i)) from rfl, qrMid_toQ]
    have := hle i; exact_mod_cast (show (qrToQ (lf.lo i) + qrToQ (lf.hi i)) / 2 ≤ qrToQ (lf.hi i) by linarith)
  · intro i; simp only [tNLICert_lo, tNLICert_cq, tNLICert_wq, mkOxD4LmCert]
    rw [show (tQR (qrMid (lf.lo i) (lf.hi i))).toQ = qrToQ (qrMid (lf.lo i) (lf.hi i)) from rfl,
        show (tQR (qrRad (lf.lo i) (lf.hi i))).toQ = qrToQ (qrRad (lf.lo i) (lf.hi i)) from rfl,
        qrMid_toQ, qrRad_toQ]
    push_cast; linarith
  · intro i; simp only [tNLICert_hi, tNLICert_cq, tNLICert_wq, mkOxD4LmCert]
    rw [show (tQR (qrMid (lf.lo i) (lf.hi i))).toQ = qrToQ (qrMid (lf.lo i) (lf.hi i)) from rfl,
        show (tQR (qrRad (lf.lo i) (lf.hi i))).toQ = qrToQ (qrRad (lf.lo i) (lf.hi i)) from rfl,
        qrMid_toQ, qrRad_toQ]
    push_cast; linarith

private theorem d4lm_wq_nonneg (cfg : OxDebtCfg) (lf : CompactLeaf)
    (hv : boxValidB lf.lo lf.hi = true) (i : Fin 6) :
    0 ≤ ((tNLICert (mkOxD4LmCert cfg lf)).wq i).toQ := by
  have hle : qrToQ (lf.lo i) ≤ qrToQ (lf.hi i) :=
    (toQ_le _ _).mp (by simpa only [c_QR_le] using List.all_eq_true.mp hv i (List.mem_finRange i))
  simp only [tNLICert_wq, mkOxD4LmCert]
  rw [show (tQR (qrRad (lf.lo i) (lf.hi i))).toQ = qrToQ (qrRad (lf.lo i) (lf.hi i)) from rfl, qrRad_toQ]
  linarith

private theorem d4lm_wp_le (cfg : OxDebtCfg) (lf : CompactLeaf) (i : Fin 6) :
    ((tNLICert (mkOxD4LmCert cfg lf)).wq i).toQ ≤ (tWP (wpOfLeaf lf) i).toQ := by
  simp only [tNLICert_wq, mkOxD4LmCert, tWP, wpOfLeaf, Kepler.Nli.Engines.OxCompact.c_packQRup]
  exact packQRup_le _

theorem checkD4LmLeaf_sound {cfg : OxDebtCfg} {root : CBox6} (hroot : DerivRootCond cfg root)
    {lf : CompactLeaf} (hchk : checkD4LmLeaf cfg root lf = true) :
    ∀ x, (tBox (CBox6.mk lf.lo lf.hi)).mem x → 0 < oxDerivTargetD4Lm cfg x := by
  unfold checkD4LmLeaf at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hsub, hval⟩, hpack⟩ := hchk
  obtain ⟨ff, fs, hfoldF, heqF⟩ := mkOxD4LmNodes_eval hroot lf.s0 lf.s1 lf.s2 lf.s3
  have hpos := pCheckFuseSymK2S_pos
    (cert := mkOxD4LmCert cfg lf) (ctx := mkD4LmCtx cfg lf hval) (wp := wpOfLeaf lf)
    (d4lm_wp_le cfg lf) (d4lm_wq_nonneg cfg lf hval)
    (mkOxD4LmNodes_vocab cfg lf.s0 lf.s1 lf.s2 lf.s3) hfoldF hpack
  intro x hx
  have hxr : (tBox root).mem x := boxSubB_mem hsub hx
  rw [← heqF x hxr]
  exact hpos x hx

theorem checkD4LmBatch_sound {cfg : OxDebtCfg} {root : CBox6} (hroot : DerivRootCond cfg root)
    {leaves : List CompactLeaf} (hbatch : checkD4LmBatch cfg root leaves = true) :
    ∀ lf ∈ leaves, ∀ x, (tBox (CBox6.mk lf.lo lf.hi)).mem x → 0 < oxDerivTargetD4Lm cfg x :=
  fun lf hlf => checkD4LmLeaf_sound hroot (List.all_eq_true.mp hbatch lf hlf)

/-- One-shot V4-symmetric `d4Lm` positivity (`lmMask 3 = true, hasBump = false`). -/
theorem oxDerivD4Lm_pos_of_compact (cfg : OxDebtCfg) (root : CBox6)
    (hlm_w : cfg.lmMask 1 = cfg.lmMask 2 ∧ cfg.lmMask 1 = cfg.lmMask 4 ∧ cfg.lmMask 1 = cfg.lmMask 5)
    (batches : List (List CompactLeaf)) (tree : CompactTree)
    (hrootB : checkDerivRootB cfg root = true)
    (hbatches : ∀ b ∈ batches, checkD4LmBatch cfg root b = true)
    (htree : checkCompactTree ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) root tree = true) :
    ∀ x, (tBox root).mem x → 0 < oxDerivTargetD4Lm cfg x := by
  have hroot := derivRootCond_of_checkDerivRootB cfg root hrootB
  have hperm : ∀ (p : Fin 3) (x : Fin 6 → ℝ),
      oxDerivTargetD4Lm cfg (fun i => x (oxIdxOf p i)) = oxDerivTargetD4Lm cfg x :=
    oxDerivTargetD4Lm_perm cfg hlm_w
  have hcert : ∀ idx (h : idx < ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray).size),
      ∀ x, (tBox (((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray)[idx])).mem x →
        0 < oxDerivTargetD4Lm cfg x := by
    intro idx hlt x hx
    have hmem : ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray)[idx] ∈
        batches.flatten.map (fun lf => CBox6.mk lf.lo lf.hi) := by simp
    obtain ⟨lf, hlf_flat, hbox_eq⟩ := List.mem_map.mp hmem
    obtain ⟨b, hb_mem, hlf_b⟩ := List.mem_flatten.mp hlf_flat
    rw [← hbox_eq] at hx
    exact checkD4LmBatch_sound hroot (hbatches b hb_mem) lf hlf_b x hx
  exact checkCompactTree_sound_gen _ hperm _ hcert tree root htree

/-! ## 6. Three Genuine Kernel Negative Controls for Wave A `d4Lm` Checker -/

private def negD4LmBox : CBox6 :=
  ⟨vec6 ⟨130905, 49999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
   vec6 ⟨26508, 9999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨105794, 49999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩

private def negD4LmCfg : OxDebtCfg :=
  ⟨false, false, vec6 false true true true true true, ⟨30857, 499999⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- Negative Control 1: Unsplit root box with bogus sqrt witness is rejected by `checkD4LmLeaf`. -/
theorem neg_d4lm_unsplit_root_rejected :
    checkD4LmLeaf negD4LmCfg negD4LmBox
      ⟨negD4LmBox.lo, negD4LmBox.hi, 0, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩ = false := by
  decide +kernel

/-- Negative Control 2: Invalid (zero) sqrt witness on a valid sub-box is rejected by `checkD4LmLeaf`. -/
theorem neg_d4lm_bad_sqrt_rejected :
    checkD4LmLeaf negD4LmCfg negD4LmBox
      ⟨negD4LmBox.lo, negD4LmBox.lo, 0, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ = false := by
  decide +kernel

/-- Negative Control 3: Out-of-bounds leaf (escaping `root`) is rejected by `checkD4LmLeaf`. -/
theorem neg_d4lm_oob_leaf_rejected :
    checkD4LmLeaf negD4LmCfg negD4LmBox
      ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
       vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
       0, ⟨10, 0⟩, ⟨10, 0⟩, ⟨10, 0⟩, ⟨10, 0⟩⟩ = false := by
  decide +kernel

end Kepler.Nli.OxCompact.WaveA

