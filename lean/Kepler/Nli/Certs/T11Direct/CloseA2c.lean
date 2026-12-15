/-
Kepler.Nli.T11Direct.CloseA2c — lane `t11-direct-20-close-w1` (2026-12-10).

Closes Batch A2c (the 2 Wave P1b deferred `taudD1numX` debts):
  - `mainEstimate_1347067436_proved` (9 leaves, zero-Mathlib sharded `BernBoxCore`)
  - `mainEstimate_6877738680_proved` (26 leaves, zero-Mathlib sharded `BernBoxCore`)

All heavy `by decide` leaf checks live in zero-Mathlib shards (`CertTaud134S*`,
`CertTaud687S*`) at < 4.5 GB RSS; this bridge module performs ZERO `by decide`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.T11Direct.BernBoxSound
public import Kepler.Nli.Certs.T11Direct.CertTaud134All
public import Kepler.Nli.Certs.T11Direct.CertTaud687All
public import Kepler.Text.Local.LocalAuto1

@[expose] public section

set_option autoImplicit false

namespace Kepler.Nli.T11Direct.CloseA2c

open Kepler.Text
open Kepler.Nli.Engines.BernPoly.Subbox (sol0_gt_5512 sol0_lt_5513)
open Kepler.Nli.T11Direct.BernBoxCore
open Kepler.Nli.T11Direct.BernBoxSound

private theorem deltaX_scale (c x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX (c * x1) (c * x2) (c * x3) (c * x4) (c * x5) (c * x6) =
      c ^ 3 * deltaX x1 x2 x3 x4 x5 x6 := by
  unfold deltaX; ring

private theorem deltaX1_t11_scale (c x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX1_t11 (c * x1) (c * x2) (c * x3) (c * x4) (c * x5) (c * x6) =
      c ^ 2 * deltaX1_t11 x1 x2 x3 x4 x5 x6 := by
  unfold deltaX1_t11; ring

/-! ## 1. `mainEstimate_1347067436_proved` (9 leaves) -/

section Taud134
open Kepler.Nli.T11Direct.Taud134Polys
open Kepler.Nli.T11Direct.CertTaud134All

private structure EvalCtx134 (y1 y2 y3 y4 : ℝ) (t : Fin 4 → ℝ) : Prop where
  hy1 : evalPoly pY1 t = 1000 * y1
  hy2 : evalPoly pY2 t = 1000 * y2
  hy3 : evalPoly pY3 t = 1000 * y3
  hx4 : evalPoly pX4 t = 1000000 * (y4 * y4)

private theorem mkCtx134 (y1 y2 y3 y4 : ℝ) :
    EvalCtx134 y1 y2 y3 y4
      ![(1000 * y1 - 2000) / 520, (1000 * y2 - 2000) / 520,
        (1000 * y3 - 2000) / 520, (1000000 * (y4 * y4) - 9060100) / 1418069] := by
  constructor <;>
    (simp only [pY1, pY2, pY3, pX4, c_evalPoly_pLin, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; push_cast; ring)

private theorem eval134_pD {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx134 y1 y2 y3 y4 t) :
    evalPoly pD_lit t = (1000000 : ℝ) ^ 3 * deltaY y1 y2 y3 y4 2 2 := by
  rw [← pD_lit_eq, c_evalPoly_trim]
  have hc4 : evalPoly pC4 t = 1000000 * ((2 : ℝ) * 2) := by rw [pC4, c_evalPoly_const]; norm_num
  have hs1 : evalPoly (pSq pY1) t = 1000000 * (y1 * y1) := by rw [c_evalPoly_pSq, h.hy1]; ring
  have hs2 : evalPoly (pSq pY2) t = 1000000 * (y2 * y2) := by rw [c_evalPoly_pSq, h.hy2]; ring
  have hs3 : evalPoly (pSq pY3) t = 1000000 * (y3 * y3) := by rw [c_evalPoly_pSq, h.hy3]; ring
  unfold pD; rw [c_evalPoly_pDeltaX, hs1, hs2, hs3, h.hx4, hc4, deltaX_scale]; rfl

private theorem eval134_pD1 {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx134 y1 y2 y3 y4 t) :
    evalPoly pD1_lit t = (1000000 : ℝ) ^ 2 * yOfX deltaX1_t11 y1 y2 y3 y4 2 2 := by
  rw [← pD1_lit_eq, c_evalPoly_trim]
  have hc4 : evalPoly pC4 t = 1000000 * ((2 : ℝ) * 2) := by rw [pC4, c_evalPoly_const]; norm_num
  have hs1 : evalPoly (pSq pY1) t = 1000000 * (y1 * y1) := by rw [c_evalPoly_pSq, h.hy1]; ring
  have hs2 : evalPoly (pSq pY2) t = 1000000 * (y2 * y2) := by rw [c_evalPoly_pSq, h.hy2]; ring
  have hs3 : evalPoly (pSq pY3) t = 1000000 * (y3 * y3) := by rw [c_evalPoly_pSq, h.hy3]; ring
  unfold pD1; rw [c_evalPoly_pDeltaX1, hs1, hs2, hs3, h.hx4, hc4]
  have heq := deltaX1_t11_scale 1000000 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2)
  unfold yOfX deltaX1_t11 at heq ⊢
  linarith

private theorem eval134_pDP {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx134 y1 y2 y3 y4 t) :
    evalPoly pDP_lit t = (1000 : ℝ) ^ 5 * (yOfX deltaX1_t11 y1 y2 y3 y4 2 2 * 2 * y1) := by
  rw [← pDP_lit_eq, c_evalPoly_trim]; unfold pDP
  rw [c_evalPoly_mul, c_evalPoly_const, c_evalPoly_mul, eval134_pD1 h, h.hy1]
  push_cast; ring

private theorem eval134_pDPP {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx134 y1 y2 y3 y4 t) :
    evalPoly pDPP_lit t = (1000 : ℝ) ^ 4 * ((-8 : ℝ) * (y1 * y1) * (y4 * y4) +
      yOfX deltaX1_t11 y1 y2 y3 y4 2 2 * 2) := by
  rw [← pDPP_lit_eq, c_evalPoly_trim]; unfold pDPP
  have hs1 : evalPoly (pSq pY1) t = 1000000 * (y1 * y1) := by rw [c_evalPoly_pSq, h.hy1]; ring
  rw [c_evalPoly_add, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_mul, hs1, h.hx4,
    c_evalPoly_mul, c_evalPoly_const, eval134_pD1 h]
  push_cast; ring

private theorem eval134_pMU {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx134 y1 y2 y3 y4 t) :
    evalPoly pMU t = (100000 : ℝ) * muY_t11 y1 y2 y3 := by
  unfold pMU
  rw [c_evalPoly_sub, c_evalPoly_sub, c_evalPoly_sub, c_evalPoly_const, c_evalPoly_mul,
    c_evalPoly_const, h.hy1, h.hy2, h.hy3]
  unfold muY_t11; push_cast; ring

private theorem eval134_pNegTD2 {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (hy1 : 0 ≤ y1)
    (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3) (h : EvalCtx134 y1 y2 y3 y4 t) :
    evalPoly pNegTD2_lit t = -(400 : ℝ) * (1000 : ℝ) ^ 11 * yOfX taudD2numX_t11 y1 y2 y3 y4 2 2 := by
  rw [← pNegTD2_lit_eq, c_evalPoly_trim]; unfold pNegTD2
  have hD := eval134_pD h; have hDP := eval134_pDP h
  have hDPP := eval134_pDPP h; have hMU := eval134_pMU h
  have hsq1 : Real.sqrt (y1 * y1) = y1 := Real.sqrt_mul_self hy1
  have hsq2 : Real.sqrt (y2 * y2) = y2 := Real.sqrt_mul_self hy2
  have hsq3 : Real.sqrt (y3 * y3) = y3 := Real.sqrt_mul_self hy3
  rw [c_evalPoly_sub, c_evalPoly_add, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_mul,
    c_evalPoly_mul, c_evalPoly_pSq, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_mul,
    c_evalPoly_mul, hD, hDP, hDPP, hMU]
  unfold yOfX taudD2numX_t11 mu6X_t11 deltaY
  rw [hsq1, hsq2, hsq3]; push_cast; ring

theorem mainEstimate_1347067436_proved : mainEstimate_1347067436 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy5 : y5 = 2 := le_antisymm h5h h5l
  have hy6 : y6 = 2 := le_antisymm h6h h6l
  subst hy5; subst hy6
  have hx4 : (9.0601 : ℝ) ≤ y4 * y4 ∧ y4 * y4 ≤ 10.478169 := ⟨by nlinarith, by nlinarith⟩
  let t : Fin 4 → ℝ :=
    ![(1000 * y1 - 2000) / 520, (1000 * y2 - 2000) / 520,
      (1000 * y3 - 2000) / 520, (1000000 * (y4 * y4) - 9060100) / 1418069]
  have ht : ∀ i : Fin 4, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i <;> dsimp [t] <;> constructor <;>
      linarith [h1l, h1h, h2l, h2h, h3l, h3h, hx4.1, hx4.2]
  have hctx : EvalCtx134 y1 y2 y3 y4 t := mkCtx134 y1 y2 y3 y4
  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps134 degs134 tree134 p134_degs_ok p134_box_ok t ht
  simp only [ps134, List.mem_cons, List.not_mem_nil, or_false] at hp
  have hsq1 : Real.sqrt (y1 * y1) = y1 := Real.sqrt_mul_self (by linarith)
  have hsq2 : Real.sqrt (y2 * y2) = y2 := Real.sqrt_mul_self (by linarith)
  have hsq3 : Real.sqrt (y3 * y3) = y3 := Real.sqrt_mul_self (by linarith)
  rcases hp with rfl | rfl | rfl
  · right; right; left
    rw [eval134_pNegTD2 (by linarith) (by linarith) (by linarith) hctx] at hpos
    linarith
  · right; right; right; left
    rw [← pTau134_lit_eq, c_evalPoly_trim] at hpos
    have hD := eval134_pD hctx; have hMU := eval134_pMU hctx
    have heval : evalPoly pTau134 t = ((52 : ℝ) * (10 : ℝ) ^ 14) ^ 2 *
        (muY_t11 y1 y2 y3 ^ 2 * deltaY y1 y2 y3 y4 2 2 -
          ((0.12 : ℝ) + (5513 : ℝ) / 5200 * (2.52 - y1)) ^ 2) := by
      unfold pTau134; dsimp only
      rw [c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_pSq, c_evalPoly_mul, c_evalPoly_const,
        c_evalPoly_pSq, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_add, c_evalPoly_const,
        c_evalPoly_mul, c_evalPoly_const, c_evalPoly_sub, c_evalPoly_const,
        hD, hMU, hctx.hy1]
      push_cast; ring
    rw [heval] at hpos
    have hdiff : 0 < muY_t11 y1 y2 y3 ^ 2 * deltaY y1 y2 y3 y4 2 2 -
        ((0.12 : ℝ) + (5513 : ℝ) / 5200 * (2.52 - y1)) ^ 2 := by linarith
    have hmu_pos : 0 < muY_t11 y1 y2 y3 := by unfold muY_t11; linarith
    have hrhs_pos : 0 < (0.12 : ℝ) + (5513 : ℝ) / 5200 * (2.52 - y1) := by linarith
    have hd_pos : 0 < deltaY y1 y2 y3 y4 2 2 := by
      have hsq : 0 < muY_t11 y1 y2 y3 ^ 2 * deltaY y1 y2 y3 y4 2 2 := by
        linarith [sq_nonneg ((0.12 : ℝ) + (5513 : ℝ) / 5200 * (2.52 - y1))]
      exact pos_of_mul_pos_right hsq (sq_nonneg _)
    have hsqrt_sq : (Real.sqrt (deltaY y1 y2 y3 y4 2 2) * muY_t11 y1 y2 y3) ^ 2 =
        muY_t11 y1 y2 y3 ^ 2 * deltaY y1 y2 y3 y4 2 2 := by
      rw [mul_pow, Real.sq_sqrt hd_pos.le]; ring
    have hsqrt_gt : (0.12 : ℝ) + (5513 : ℝ) / 5200 * (2.52 - y1) <
        Real.sqrt (deltaY y1 y2 y3 y4 2 2) * muY_t11 y1 y2 y3 := by
      have hlt : ((0.12 : ℝ) + (5513 : ℝ) / 5200 * (2.52 - y1)) ^ 2 <
          (Real.sqrt (deltaY y1 y2 y3 y4 2 2) * muY_t11 y1 y2 y3) ^ 2 := by linarith
      have hprod_nn : 0 ≤ Real.sqrt (deltaY y1 y2 y3 y4 2 2) * muY_t11 y1 y2 y3 := by positivity
      have habs := sq_lt_sq.mp hlt
      rw [abs_of_pos hrhs_pos, abs_of_nonneg hprod_nn] at habs
      exact habs
    have hsol_lt := sol0_lt_5513
    have h0v : h0 = (1.26 : ℝ) := rfl
    have hft : -((5513 : ℝ) / 5200 * (2.52 - y1)) ≤ flatTerm_t11 y1 := by
      unfold flatTerm_t11; rw [h0v]
      have hden : (2 : ℝ) * 1.26 - 2 = 52 / 100 := by norm_num
      have hnum : y1 - 2 * 1.26 = -(2.52 - y1) := by ring
      rw [hden, hnum]
      have hprod : sol0 * (2.52 - y1) ≤ (5513 : ℝ) / 10000 * (2.52 - y1) :=
        mul_le_mul_of_nonneg_right hsol_lt.le (by linarith)
      linarith
    unfold yOfX taudX_t11 flatTermX_t11; rw [hsq1, hsq2, hsq3]
    change (0.12 : ℝ) < flatTerm_t11 y1 + Real.sqrt (deltaY y1 y2 y3 y4 2 2) * muY_t11 y1 y2 y3
    linarith
  · left
    rw [← pD1Pos134_lit_eq, c_evalPoly_trim] at hpos
    have hD := eval134_pD hctx; have hDP := eval134_pDP hctx; have hMU := eval134_pMU hctx
    set d := deltaY y1 y2 y3 y4 2 2
    set A := (-0.07 : ℝ) * d + (1 / 2 : ℝ) * muY_t11 y1 y2 y3 *
        (yOfX deltaX1_t11 y1 y2 y3 y4 2 2 * 2 * y1)
    have hAeval : evalPoly pA134_lit t = (200 : ℝ) * (1000000 : ℝ) ^ 3 * A := by
      rw [← pA134_lit_eq, c_evalPoly_trim]; unfold pA134
      rw [c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_mul, c_evalPoly_const, hMU, hDP, hD]
      dsimp only [d, A]; push_cast; ring
    have heval : evalPoly pD1Pos134 t = ((200 : ℝ) * (1000000 : ℝ) ^ 3) ^ 2 *
        (((53 : ℝ) / 50) ^ 2 * d - A ^ 2) := by
      unfold pD1Pos134
      rw [c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_pSq, hD, hAeval]
      dsimp only [d]; push_cast; ring
    rw [heval] at hpos
    have hdiff : 0 < ((53 : ℝ) / 50) ^ 2 * d - A ^ 2 := by linarith
    have hd_pos : 0 < d := by linarith [sq_nonneg A]
    have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
    have hA_gt : -((53 : ℝ) / 50 * Real.sqrt d) < A := by
      have hsq : ((53 : ℝ) / 50 * Real.sqrt d) ^ 2 = ((53 : ℝ) / 50) ^ 2 * d := by
        rw [mul_pow, Real.sq_sqrt hd_pos.le]
      have hlt : A ^ 2 < ((53 : ℝ) / 50 * Real.sqrt d) ^ 2 := by linarith
      have hrhs_pos : 0 < (53 : ℝ) / 50 * Real.sqrt d := by positivity
      have habs := sq_lt_sq.mp hlt
      rw [abs_of_pos hrhs_pos] at habs
      exact (abs_lt.mp habs).1
    have hsol_gt := sol0_gt_5512
    have hc_lt : (53 : ℝ) / 50 < sol0 / 0.52 := by
      have h52 : (0.52 : ℝ) = 52 / 100 := by norm_num
      rw [h52]; linarith
    have hterm : (53 : ℝ) / 50 * Real.sqrt d < (sol0 / 0.52) * Real.sqrt d :=
      mul_lt_mul_of_pos_right hc_lt hsqd_pos
    unfold yOfX taudD1numX_t11 mu6X_t11; rw [hsq1, hsq2, hsq3]
    change (0 : ℝ) < A + (sol0 / 0.52) * Real.sqrt d
    linarith

end Taud134

/-! ## 2. `mainEstimate_6877738680_proved` (26 leaves) -/

section Taud687
open Kepler.Nli.T11Direct.Taud687Polys
open Kepler.Nli.T11Direct.CertTaud687All

private structure EvalCtx687 (y1 y2 y3 y4 : ℝ) (t : Fin 4 → ℝ) : Prop where
  hy1 : evalPoly pY1 t = 200 * y1
  hy2 : evalPoly pY2 t = 200 * y2
  hy3 : evalPoly pY3 t = 200 * y3
  hx4 : evalPoly pX4 t = 40000 * (y4 * y4)

private theorem mkCtx687 (y1 y2 y3 y4 : ℝ) :
    EvalCtx687 y1 y2 y3 y4
      ![(200 * y1 - 400) / 104, (200 * y2 - 400) / 104,
        (200 * y3 - 400) / 104, (40000 * (y4 * y4) - 362404) / 250685] := by
  constructor <;>
    (simp only [pY1, pY2, pY3, pX4, c_evalPoly_pLin, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; push_cast; ring)

private theorem eval687_pD {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx687 y1 y2 y3 y4 t) :
    evalPoly pD_lit t = (40000 : ℝ) ^ 3 * deltaY y1 y2 y3 y4 2 2 := by
  rw [← pD_lit_eq, c_evalPoly_trim]
  have hc4 : evalPoly pC4 t = 40000 * ((2 : ℝ) * 2) := by rw [pC4, c_evalPoly_const]; norm_num
  have hs1 : evalPoly (pSq pY1) t = 40000 * (y1 * y1) := by rw [c_evalPoly_pSq, h.hy1]; ring
  have hs2 : evalPoly (pSq pY2) t = 40000 * (y2 * y2) := by rw [c_evalPoly_pSq, h.hy2]; ring
  have hs3 : evalPoly (pSq pY3) t = 40000 * (y3 * y3) := by rw [c_evalPoly_pSq, h.hy3]; ring
  unfold pD; rw [c_evalPoly_pDeltaX, hs1, hs2, hs3, h.hx4, hc4, deltaX_scale]; rfl

private theorem eval687_pD1 {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx687 y1 y2 y3 y4 t) :
    evalPoly pD1_lit t = (40000 : ℝ) ^ 2 * yOfX deltaX1_t11 y1 y2 y3 y4 2 2 := by
  rw [← pD1_lit_eq, c_evalPoly_trim]
  have hc4 : evalPoly pC4 t = 40000 * ((2 : ℝ) * 2) := by rw [pC4, c_evalPoly_const]; norm_num
  have hs1 : evalPoly (pSq pY1) t = 40000 * (y1 * y1) := by rw [c_evalPoly_pSq, h.hy1]; ring
  have hs2 : evalPoly (pSq pY2) t = 40000 * (y2 * y2) := by rw [c_evalPoly_pSq, h.hy2]; ring
  have hs3 : evalPoly (pSq pY3) t = 40000 * (y3 * y3) := by rw [c_evalPoly_pSq, h.hy3]; ring
  unfold pD1; rw [c_evalPoly_pDeltaX1, hs1, hs2, hs3, h.hx4, hc4]
  have heq := deltaX1_t11_scale 40000 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2)
  unfold yOfX deltaX1_t11 at heq ⊢
  linarith

private theorem eval687_pDP {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx687 y1 y2 y3 y4 t) :
    evalPoly pDP_lit t = (200 : ℝ) ^ 5 * (yOfX deltaX1_t11 y1 y2 y3 y4 2 2 * 2 * y1) := by
  rw [← pDP_lit_eq, c_evalPoly_trim]; unfold pDP
  rw [c_evalPoly_mul, c_evalPoly_const, c_evalPoly_mul, eval687_pD1 h, h.hy1]
  push_cast; ring

private theorem eval687_pDPP {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx687 y1 y2 y3 y4 t) :
    evalPoly pDPP_lit t = (200 : ℝ) ^ 4 * ((-8 : ℝ) * (y1 * y1) * (y4 * y4) +
      yOfX deltaX1_t11 y1 y2 y3 y4 2 2 * 2) := by
  rw [← pDPP_lit_eq, c_evalPoly_trim]; unfold pDPP
  have hs1 : evalPoly (pSq pY1) t = 40000 * (y1 * y1) := by rw [c_evalPoly_pSq, h.hy1]; ring
  rw [c_evalPoly_add, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_mul, hs1, h.hx4,
    c_evalPoly_mul, c_evalPoly_const, eval687_pD1 h]
  push_cast; ring

private theorem eval687_pMU {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx687 y1 y2 y3 y4 t) :
    evalPoly pMU t = (20000 : ℝ) * muY_t11 y1 y2 y3 := by
  unfold pMU
  rw [c_evalPoly_sub, c_evalPoly_sub, c_evalPoly_sub, c_evalPoly_const, c_evalPoly_mul,
    c_evalPoly_const, h.hy1, h.hy2, h.hy3]
  unfold muY_t11; push_cast; ring

private theorem eval687_pNegTD2 {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (hy1 : 0 ≤ y1)
    (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3) (h : EvalCtx687 y1 y2 y3 y4 t) :
    evalPoly pNegTD2_lit t = -(400 : ℝ) * (200 : ℝ) ^ 11 * yOfX taudD2numX_t11 y1 y2 y3 y4 2 2 := by
  rw [← pNegTD2_lit_eq, c_evalPoly_trim]; unfold pNegTD2
  have hD := eval687_pD h; have hDP := eval687_pDP h
  have hDPP := eval687_pDPP h; have hMU := eval687_pMU h
  have hsq1 : Real.sqrt (y1 * y1) = y1 := Real.sqrt_mul_self hy1
  have hsq2 : Real.sqrt (y2 * y2) = y2 := Real.sqrt_mul_self hy2
  have hsq3 : Real.sqrt (y3 * y3) = y3 := Real.sqrt_mul_self hy3
  rw [c_evalPoly_sub, c_evalPoly_add, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_mul,
    c_evalPoly_mul, c_evalPoly_pSq, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_mul,
    c_evalPoly_mul, hD, hDP, hDPP, hMU]
  unfold yOfX taudD2numX_t11 mu6X_t11 deltaY
  rw [hsq1, hsq2, hsq3]; push_cast; ring

theorem mainEstimate_6877738680_proved : mainEstimate_6877738680 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy5 : y5 = 2 := le_antisymm h5h h5l
  have hy6 : y6 = 2 := le_antisymm h6h h6l
  subst hy5; subst hy6
  have hx4 : (9.0601 : ℝ) ≤ y4 * y4 ∧ y4 * y4 ≤ 15.327225 := ⟨by nlinarith, by nlinarith⟩
  let t : Fin 4 → ℝ :=
    ![(200 * y1 - 400) / 104, (200 * y2 - 400) / 104,
      (200 * y3 - 400) / 104, (40000 * (y4 * y4) - 362404) / 250685]
  have ht : ∀ i : Fin 4, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i <;> dsimp [t] <;> constructor <;>
      linarith [h1l, h1h, h2l, h2h, h3l, h3h, hx4.1, hx4.2]
  have hctx : EvalCtx687 y1 y2 y3 y4 t := mkCtx687 y1 y2 y3 y4
  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps687 degs687 tree687 p687_degs_ok p687_box_ok t ht
  simp only [ps687, List.mem_cons, List.not_mem_nil, or_false] at hp
  have hsq1 : Real.sqrt (y1 * y1) = y1 := Real.sqrt_mul_self (by linarith)
  have hsq2 : Real.sqrt (y2 * y2) = y2 := Real.sqrt_mul_self (by linarith)
  have hsq3 : Real.sqrt (y3 * y3) = y3 := Real.sqrt_mul_self (by linarith)
  rcases hp with rfl | rfl | rfl | rfl
  · right; right; right; right
    rw [← pDLt15_lit_eq, c_evalPoly_trim, c_evalPoly_sub, c_evalPoly_const, eval687_pD hctx] at hpos
    push_cast at hpos; linarith
  · right; right; left
    rw [eval687_pNegTD2 (by linarith) (by linarith) (by linarith) hctx] at hpos
    linarith
  · right; right; right; left
    rw [← pTau687_lit_eq, c_evalPoly_trim] at hpos
    have hD := eval687_pD hctx; have hMU := eval687_pMU hctx
    have heval : evalPoly pTau687 t = ((13 : ℝ) * 16 * (10 : ℝ) ^ 10) ^ 2 *
        (muY_t11 y1 y2 y3 ^ 2 * deltaY y1 y2 y3 y4 2 2 -
          ((5513 : ℝ) / 5200 * (2.52 - y1)) ^ 2) := by
      unfold pTau687; dsimp only
      rw [c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_pSq, c_evalPoly_mul, c_evalPoly_const,
        c_evalPoly_pSq, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_sub, c_evalPoly_const,
        hD, hMU, hctx.hy1]
      push_cast; ring
    rw [heval] at hpos
    have hdiff : 0 < muY_t11 y1 y2 y3 ^ 2 * deltaY y1 y2 y3 y4 2 2 -
        ((5513 : ℝ) / 5200 * (2.52 - y1)) ^ 2 := by linarith
    have hmu_pos : 0 < muY_t11 y1 y2 y3 := by unfold muY_t11; linarith
    have hrhs_nn : 0 ≤ (5513 : ℝ) / 5200 * (2.52 - y1) := by linarith
    have hd_pos : 0 < deltaY y1 y2 y3 y4 2 2 := by
      have hsq : 0 < muY_t11 y1 y2 y3 ^ 2 * deltaY y1 y2 y3 y4 2 2 := by
        linarith [sq_nonneg ((5513 : ℝ) / 5200 * (2.52 - y1))]
      exact pos_of_mul_pos_right hsq (sq_nonneg _)
    have hsqrt_sq : (Real.sqrt (deltaY y1 y2 y3 y4 2 2) * muY_t11 y1 y2 y3) ^ 2 =
        muY_t11 y1 y2 y3 ^ 2 * deltaY y1 y2 y3 y4 2 2 := by
      rw [mul_pow, Real.sq_sqrt hd_pos.le]; ring
    have hsqrt_gt : (5513 : ℝ) / 5200 * (2.52 - y1) <
        Real.sqrt (deltaY y1 y2 y3 y4 2 2) * muY_t11 y1 y2 y3 := by
      have hlt : ((5513 : ℝ) / 5200 * (2.52 - y1)) ^ 2 <
          (Real.sqrt (deltaY y1 y2 y3 y4 2 2) * muY_t11 y1 y2 y3) ^ 2 := by linarith
      have hprod_nn : 0 ≤ Real.sqrt (deltaY y1 y2 y3 y4 2 2) * muY_t11 y1 y2 y3 := by positivity
      have habs := sq_lt_sq.mp hlt
      rw [abs_of_nonneg hrhs_nn, abs_of_nonneg hprod_nn] at habs
      exact habs
    have hsol_lt := sol0_lt_5513
    have h0v : h0 = (1.26 : ℝ) := rfl
    have hft : -((5513 : ℝ) / 5200 * (2.52 - y1)) ≤ flatTerm_t11 y1 := by
      unfold flatTerm_t11; rw [h0v]
      have hden : (2 : ℝ) * 1.26 - 2 = 52 / 100 := by norm_num
      have hnum : y1 - 2 * 1.26 = -(2.52 - y1) := by ring
      rw [hden, hnum]
      have hprod : sol0 * (2.52 - y1) ≤ (5513 : ℝ) / 10000 * (2.52 - y1) :=
        mul_le_mul_of_nonneg_right hsol_lt.le (by linarith)
      linarith
    unfold yOfX taudX_t11 flatTermX_t11; rw [hsq1, hsq2, hsq3]
    change (0 : ℝ) < flatTerm_t11 y1 + Real.sqrt (deltaY y1 y2 y3 y4 2 2) * muY_t11 y1 y2 y3
    linarith
  · left
    rw [← pD1Pos687_lit_eq, c_evalPoly_trim] at hpos
    have hD := eval687_pD hctx; have hDP := eval687_pDP hctx; have hMU := eval687_pMU hctx
    set d := deltaY y1 y2 y3 y4 2 2
    set A := (-0.07 : ℝ) * d + (1 / 2 : ℝ) * muY_t11 y1 y2 y3 *
        (yOfX deltaX1_t11 y1 y2 y3 y4 2 2 * 2 * y1)
    have hAeval : evalPoly pA687_lit t = (200 : ℝ) * (40000 : ℝ) ^ 3 * A := by
      rw [← pA687_lit_eq, c_evalPoly_trim]; unfold pA687
      rw [c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_mul, c_evalPoly_const, hMU, hDP, hD]
      dsimp only [d, A]; push_cast; ring
    have heval : evalPoly pD1Pos687 t = ((200 : ℝ) * (40000 : ℝ) ^ 3) ^ 2 *
        (((53 : ℝ) / 50) ^ 2 * d - A ^ 2) := by
      unfold pD1Pos687
      rw [c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_pSq, hD, hAeval]
      dsimp only [d]; push_cast; ring
    rw [heval] at hpos
    have hdiff : 0 < ((53 : ℝ) / 50) ^ 2 * d - A ^ 2 := by linarith
    have hd_pos : 0 < d := by linarith [sq_nonneg A]
    have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
    have hA_gt : -((53 : ℝ) / 50 * Real.sqrt d) < A := by
      have hsq : ((53 : ℝ) / 50 * Real.sqrt d) ^ 2 = ((53 : ℝ) / 50) ^ 2 * d := by
        rw [mul_pow, Real.sq_sqrt hd_pos.le]
      have hlt : A ^ 2 < ((53 : ℝ) / 50 * Real.sqrt d) ^ 2 := by linarith
      have hrhs_pos : 0 < (53 : ℝ) / 50 * Real.sqrt d := by positivity
      have habs := sq_lt_sq.mp hlt
      rw [abs_of_pos hrhs_pos] at habs
      exact (abs_lt.mp habs).1
    have hsol_gt := sol0_gt_5512
    have hc_lt : (53 : ℝ) / 50 < sol0 / 0.52 := by
      have h52 : (0.52 : ℝ) = 52 / 100 := by norm_num
      rw [h52]; linarith
    have hterm : (53 : ℝ) / 50 * Real.sqrt d < (sol0 / 0.52) * Real.sqrt d :=
      mul_lt_mul_of_pos_right hc_lt hsqd_pos
    unfold yOfX taudD1numX_t11 mu6X_t11; rw [hsq1, hsq2, hsq3]
    change (0 : ℝ) < A + (sol0 / 0.52) * Real.sqrt d
    linarith

end Taud687

/-- Kernel-verified negative control for Batch A2c (`BernBoxCore`): a bogus 1-leaf
    witness on the unsplit root box for `1347067436` must be rejected (`false`). -/
theorem nc_a2c_neg_taud134 :
    Kepler.Nli.T11Direct.BernBoxCore.checkLeaf
      Kepler.Nli.T11Direct.Taud134Polys.ps134
      Kepler.Nli.T11Direct.Taud134Polys.degs134
      (fun _ => (0, 0)) [(0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (1, 1)] = false := by
  decide +kernel

end Kepler.Nli.T11Direct.CloseA2c
