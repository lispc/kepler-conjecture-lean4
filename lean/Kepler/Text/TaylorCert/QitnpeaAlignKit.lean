/-
Kepler.Text.TaylorCert.QitnpeaAlignKit — lane `qitnpea-align-assembly-w1` (2026-12-03).

Generic bridge kit for the 413-node `gamma4fgcy` value DAG → `bank_QITNPEA1_1_2`:

* `lmfunLin` — the DAG's linear `lmfun` branch `(126/100 − h)·(50/13)` and its
  two facts (`= (h0 − h)·(50/13)` below the kink; `lmfunLin ≤ lmfun` everywhere);
* `gamma4Lin` — `gamma4fgcy` with `lmfunLin`, definitionally the DAG's target;
* `gamma4Lin_le_gamma4` — the one-sided kink bridge (`γ4_lin ≤ γ4`), from
  `mm2 > 0`, `dihY ≥ 0`, `lmfunLin ≤ lmfun` (no kink split needed);
* `dihAtnP0..P13` — the 14 `dihY (permuted)` in the DAG's `mul`/`inv` shape,
  with the `deltaX` permutation invariance (the DAG reuses the *unpermuted*
  `deltaX` inside every dihedral `sqrt`) and the `atn2 → arctan` bridge
  (`OxAtanBridge.dihXf_eq_atn`);
* `deltaX_ge_50_stmt` — `Δ ≥ 50` on the whole statement box
  (`[2hminus,2hplus] × [2,2hminus] × [2hminus,2hplus] × [2hplus,√8] × [2,2hminus]²`),
  via the landed `Kepler.NliBanks5.dX_box_ge_wide`;
* `checkNLI6M` / `checkNLI6M_sound` — the exact checker plus an explicit
  rational **margin** on the root slack (what `checkNLI6` alone does not
  expose); `57/5000` is the QITNPEA γ4 threshold.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.OxAtanBridge
import Kepler.Nli.Banks.Rest.NliBanks5
import Kepler.Nli.Banks.Rest.NliBanks17
import Kepler.Text.Gamma4Val

namespace Kepler.Text.QitnpeaAlign

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dHalf)

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## 1. The linear `lmfun` branch and `gamma4Lin` -/

/-- The DAG's `lmfun` replacement: `(126/100 − h) · (50/13)`
(`126/100 = h0`, `50/13 = 1/(h0 − 1)`). -/
noncomputable def lmfunLin (h : ℝ) : ℝ := ((126 : ℝ) / 100 - h) * ((50 : ℝ) / 13)

/-- Below the kink this is exactly `lmfun`. -/
theorem lmfunLin_eq_h0 (h : ℝ) : lmfunLin h = (h0 - h) * (50 / 13) := by
  unfold lmfunLin
  rw [show h0 = (126 : ℝ) / 100 by norm_num [h0]]

/-- The linear branch never exceeds the true `lmfun` (it is negative above the
kink `h0 = 1.26`, where `lmfun = 0`). -/
theorem lmfunLin_eq_lfun (h : ℝ) : lmfunLin h = (h0 - h) / (h0 - 1) := by
  unfold lmfunLin
  rw [show h0 = (126 : ℝ) / 100 by norm_num [h0]]
  field_simp
  ring

theorem lmfunLin_le_lmfun (h : ℝ) : lmfunLin h ≤ lmfun h := by
  unfold lmfun
  by_cases hh : h ≤ h0
  · rw [if_pos hh, lmfunLin_eq_lfun]
  · rw [if_neg hh]
    unfold lmfunLin
    have hh0 : h0 = (126 : ℝ) / 100 := by norm_num [h0]
    have hlt : ((126 : ℝ) / 100) < h := by linarith [not_le.mp hh]
    have hneg : (126 : ℝ) / 100 - h < 0 := by linarith
    have h50 : (0 : ℝ) < (50 : ℝ) / 13 := by norm_num
    nlinarith

/-- The four `solY` terms of `vol4f` (statement order). -/
noncomputable def solYSum (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  solY y1 y2 y3 y4 y5 y6 + solY y1 y5 y6 y4 y2 y3 +
    solY y4 y5 y3 y1 y2 y6 + solY y4 y2 y6 y1 y5 y3

/-- The six `f(y_i/2)·dihY` terms of `vol4f`, with `lmfunLin`. -/
noncomputable def dihTermLin (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  lmfunLin (y1 / 2) * dihY y1 y2 y3 y4 y5 y6 +
    lmfunLin (y2 / 2) * dihY y2 y3 y1 y5 y6 y4 +
    lmfunLin (y3 / 2) * dihY y3 y1 y2 y6 y4 y5 +
    lmfunLin (y4 / 2) * dihY y4 y3 y5 y1 y6 y2 +
    lmfunLin (y5 / 2) * dihY y5 y1 y6 y2 y4 y3 +
    lmfunLin (y6 / 2) * dihY y6 y1 y5 y3 y4 y2

/-- `vol4f` with the linear `lmfun`. -/
noncomputable def vol4fLin (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  (2 * mm1 / Real.pi) * solYSum y1 y2 y3 y4 y5 y6 -
    (8 * mm2 / Real.pi) * dihTermLin y1 y2 y3 y4 y5 y6

/-- `gamma4fgcy` with the linear `lmfun`. -/
noncomputable def gamma4Lin (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  volY y1 y2 y3 y4 y5 y6 - vol4fLin y1 y2 y3 y4 y5 y6

theorem gamma4Lin_eq_gamma4fgcy (y1 y2 y3 y4 y5 y6 : ℝ) :
    gamma4Lin y1 y2 y3 y4 y5 y6 = gamma4fgcy y1 y2 y3 y4 y5 y6 lmfunLin := rfl

/-! ## 2. Positivity facts -/

theorem mm2_pos : (0 : ℝ) < mm2 := by
  obtain ⟨s1, s2⟩ := Kepler.Text.g4v_sol0_bounds
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  have h6 : (0 : ℝ) < 6 * sol0 - Real.pi := by nlinarith
  have htau : (0 : ℝ) < tau0 := by unfold tau0; nlinarith
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  unfold mm2
  exact div_pos (mul_pos h6 hs2) (by linarith [htau])

theorem dihY_nonneg (y1 y2 y3 y4 y5 y6 : ℝ) (h1 : 0 < y1) :
    0 ≤ dihY y1 y2 y3 y4 y5 y6 := by
  unfold dihY
  exact Kepler.Text.OxAtanBridge.dihXf_nonneg (mul_self_pos.mpr (ne_of_gt h1))

/-- **The kink bridge**: `γ4_lin ≤ γ4` pointwise (no kink split). -/
theorem gamma4Lin_le_gamma4 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 0 < y1) (h2 : 0 < y2) (h3 : 0 < y3) (h4 : 0 < y4) (h5 : 0 < y5) (h6 : 0 < y6) :
    gamma4Lin y1 y2 y3 y4 y5 y6 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  have hK : (0 : ℝ) ≤ 8 * mm2 / Real.pi := by
    have := mm2_pos; positivity
  have ht1 := mul_le_mul_of_nonneg_right (lmfunLin_le_lmfun (y1 / 2)) (dihY_nonneg y1 y2 y3 y4 y5 y6 h1)
  have ht2 := mul_le_mul_of_nonneg_right (lmfunLin_le_lmfun (y2 / 2)) (dihY_nonneg y2 y3 y1 y5 y6 y4 h2)
  have ht3 := mul_le_mul_of_nonneg_right (lmfunLin_le_lmfun (y3 / 2)) (dihY_nonneg y3 y1 y2 y6 y4 y5 h3)
  have ht4 := mul_le_mul_of_nonneg_right (lmfunLin_le_lmfun (y4 / 2)) (dihY_nonneg y4 y3 y5 y1 y6 y2 h4)
  have ht5 := mul_le_mul_of_nonneg_right (lmfunLin_le_lmfun (y5 / 2)) (dihY_nonneg y5 y1 y6 y2 y4 y3 h5)
  have ht6 := mul_le_mul_of_nonneg_right (lmfunLin_le_lmfun (y6 / 2)) (dihY_nonneg y6 y1 y5 y3 y4 y2 h6)
  have hterm : lmfunLin (y1 / 2) * dihY y1 y2 y3 y4 y5 y6 +
      lmfunLin (y2 / 2) * dihY y2 y3 y1 y5 y6 y4 +
      lmfunLin (y3 / 2) * dihY y3 y1 y2 y6 y4 y5 +
      lmfunLin (y4 / 2) * dihY y4 y3 y5 y1 y6 y2 +
      lmfunLin (y5 / 2) * dihY y5 y1 y6 y2 y4 y3 +
      lmfunLin (y6 / 2) * dihY y6 y1 y5 y3 y4 y2 ≤
      lmfun (y1 / 2) * dihY y1 y2 y3 y4 y5 y6 +
      lmfun (y2 / 2) * dihY y2 y3 y1 y5 y6 y4 +
      lmfun (y3 / 2) * dihY y3 y1 y2 y6 y4 y5 +
      lmfun (y4 / 2) * dihY y4 y3 y5 y1 y6 y2 +
      lmfun (y5 / 2) * dihY y5 y1 y6 y2 y4 y3 +
      lmfun (y6 / 2) * dihY y6 y1 y5 y3 y4 y2 := by linarith
  have hneg : -(8 * mm2 / Real.pi) *
        (lmfun (y1 / 2) * dihY y1 y2 y3 y4 y5 y6 +
         lmfun (y2 / 2) * dihY y2 y3 y1 y5 y6 y4 +
         lmfun (y3 / 2) * dihY y3 y1 y2 y6 y4 y5 +
         lmfun (y4 / 2) * dihY y4 y3 y5 y1 y6 y2 +
         lmfun (y5 / 2) * dihY y5 y1 y6 y2 y4 y3 +
         lmfun (y6 / 2) * dihY y6 y1 y5 y3 y4 y2) ≤
      -(8 * mm2 / Real.pi) *
        (lmfunLin (y1 / 2) * dihY y1 y2 y3 y4 y5 y6 +
         lmfunLin (y2 / 2) * dihY y2 y3 y1 y5 y6 y4 +
         lmfunLin (y3 / 2) * dihY y3 y1 y2 y6 y4 y5 +
         lmfunLin (y4 / 2) * dihY y4 y3 y5 y1 y6 y2 +
         lmfunLin (y5 / 2) * dihY y5 y1 y6 y2 y4 y3 +
         lmfunLin (y6 / 2) * dihY y6 y1 y5 y3 y4 y2) := by
    nlinarith [hK, hterm]
  unfold gamma4Lin vol4fLin dihTermLin solYSum gamma4fgcy vol4f
  linarith

/-! ## 3. Statement box and statement-box facts -/

/-- The statement box of `bank_QITNPEA1tmpl 1 2` (`i3 = 1`, `i4 = 2`). -/
def stmtBox (x : Fin 6 → ℝ) : Prop :=
  2 * hminus ≤ x 0 ∧ x 0 ≤ 2 * hplus ∧
  2 ≤ x 1 ∧ x 1 ≤ 2 * hminus ∧
  2 * hminus ≤ x 2 ∧ x 2 ≤ 2 * hplus ∧
  2 * hplus ≤ x 3 ∧ x 3 ≤ Real.sqrt 8 ∧
  2 ≤ x 4 ∧ x 4 ≤ 2 * hminus ∧
  2 ≤ x 5 ∧ x 5 ≤ 2 * hminus

/-- Membership in a rational box. -/
def boxMem (lo hi : Fin 6 → ℚ) (x : Fin 6 → ℝ) : Prop :=
  ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ (hi i : ℝ)

theorem two_hminus_bounds : (2.4635 : ℝ) ≤ 2 * hminus ∧ 2 * hminus ≤ 2.46352 :=
  Kepler.NliBanks17.nb17_two_hminus_bounds

theorem sqrt8_le_cover : Real.sqrt 8 ≤ (2.8284272 : ℝ) := by
  rw [Real.sqrt_le_iff]
  constructor
  · norm_num
  · norm_num

theorem hplus_eq : hplus = (1.3254 : ℝ) := rfl

/-- **`Δ ≥ 50` on the whole statement box** (via `dX_box_ge_wide`). -/
theorem deltaX_ge_50_stmt {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (h3l : 2 * hminus ≤ y3) (h3h : y3 ≤ 2 * hplus)
    (h4l : 2 * hplus ≤ y4) (h4h : y4 ≤ Real.sqrt 8)
    (h5l : (2 : ℝ) ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : (2 : ℝ) ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    (50 : ℝ) ≤ deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
  have hm := two_hminus_bounds
  have hp : hplus = (1.3254 : ℝ) := hplus_eq
  have s1l : (6.0650528 : ℝ) ≤ y1 * y1 := by nlinarith
  have s1h : y1 * y1 ≤ (7.02674064 : ℝ) := by nlinarith
  have s2l : (4 : ℝ) ≤ y2 * y2 := by nlinarith
  have s2h : y2 * y2 ≤ (8 : ℝ) := by nlinarith
  have s3l : (4 : ℝ) ≤ y3 * y3 := by nlinarith
  have s3h : y3 * y3 ≤ (8 : ℝ) := by nlinarith
  have s4l : (4 : ℝ) ≤ y4 * y4 := by nlinarith
  have s4h : y4 * y4 ≤ (8 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num), Real.sqrt_nonneg 8]
  have s5l : (4 : ℝ) ≤ y5 * y5 := by nlinarith
  have s5h : y5 * y5 ≤ (8 : ℝ) := by nlinarith
  have s6l : (4 : ℝ) ≤ y6 * y6 := by nlinarith
  have s6h : y6 * y6 ≤ (8 : ℝ) := by nlinarith
  exact Kepler.NliBanks5.dX_box_ge_wide _ _ _ _ _ _ s1l s1h s2l s2h s3l s3h s4l s4h s5l s5h s6l s6h

/-! ## 4. The 14 dihedral instances (`dihY` at the DAG's `mul`/`inv` shape) -/

/-- The `dihY` of permutation `(1, 2, 3, 4, 5, 6)` in the DAG's `mul`/`inv` shape. -/
noncomputable def dihAtnP0 (x : Fin 6 → ℝ) : ℝ :=
  Real.pi * ((1 : ℝ) / 2) + Real.arctan
    ((-(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5))) * (Real.sqrt ((4 * (x 0 * x 0)) * deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)))⁻¹)

/-- The DAG reuses the unpermuted `deltaX`; this is the edge symmetry `(1, 2, 3, 4, 5, 6)`. -/
theorem deltaX_sym0 (x : Fin 6 → ℝ) :
    deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
      deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by
  unfold deltaX; ring

/-- `dihXf` at the permuted squares is `dihY` of the permuted arguments. -/
theorem dihAtnP0_eq_dihY (x : Fin 6 → ℝ) (h1 : 0 < x 0)
    (hΔ : 0 < deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) :
    dihAtnP0 x = dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  have h1' : 0 < x 0 * x 0 := mul_self_pos.mpr (ne_of_gt h1)
  rw [show dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = dihXf (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) from rfl,
    Kepler.Text.OxAtanBridge.dihXf_eq_atn h1' hΔ]
  unfold dihAtnP0
  ring

/-- The `dihY` of permutation `(2, 3, 1, 5, 6, 4)` in the DAG's `mul`/`inv` shape. -/
noncomputable def dihAtnP1 (x : Fin 6 → ℝ) : ℝ :=
  Real.pi * ((1 : ℝ) / 2) + Real.arctan
    ((-(deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3))) * (Real.sqrt ((4 * (x 1 * x 1)) * deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3)))⁻¹)

/-- The DAG reuses the unpermuted `deltaX`; this is the edge symmetry `(2, 3, 1, 5, 6, 4)`. -/
theorem deltaX_sym1 (x : Fin 6 → ℝ) :
    deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
      deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) := by
  unfold deltaX; ring

/-- `dihXf` at the permuted squares is `dihY` of the permuted arguments. -/
theorem dihAtnP1_eq_dihY (x : Fin 6 → ℝ) (h1 : 0 < x 1)
    (hΔ : 0 < deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3)) :
    dihAtnP1 x = dihY (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) := by
  have h1' : 0 < x 1 * x 1 := mul_self_pos.mpr (ne_of_gt h1)
  rw [show dihY (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) = dihXf (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) from rfl,
    Kepler.Text.OxAtanBridge.dihXf_eq_atn h1' hΔ]
  unfold dihAtnP1
  ring

/-- The `dihY` of permutation `(3, 1, 2, 6, 4, 5)` in the DAG's `mul`/`inv` shape. -/
noncomputable def dihAtnP2 (x : Fin 6 → ℝ) : ℝ :=
  Real.pi * ((1 : ℝ) / 2) + Real.arctan
    ((-(deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4))) * (Real.sqrt ((4 * (x 2 * x 2)) * deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4)))⁻¹)

/-- The DAG reuses the unpermuted `deltaX`; this is the edge symmetry `(3, 1, 2, 6, 4, 5)`. -/
theorem deltaX_sym2 (x : Fin 6 → ℝ) :
    deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
      deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) := by
  unfold deltaX; ring

/-- `dihXf` at the permuted squares is `dihY` of the permuted arguments. -/
theorem dihAtnP2_eq_dihY (x : Fin 6 → ℝ) (h1 : 0 < x 2)
    (hΔ : 0 < deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4)) :
    dihAtnP2 x = dihY (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) := by
  have h1' : 0 < x 2 * x 2 := mul_self_pos.mpr (ne_of_gt h1)
  rw [show dihY (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) = dihXf (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) from rfl,
    Kepler.Text.OxAtanBridge.dihXf_eq_atn h1' hΔ]
  unfold dihAtnP2
  ring

/-- The `dihY` of permutation `(4, 3, 5, 1, 6, 2)` in the DAG's `mul`/`inv` shape. -/
noncomputable def dihAtnP3 (x : Fin 6 → ℝ) : ℝ :=
  Real.pi * ((1 : ℝ) / 2) + Real.arctan
    ((-(deltaX4 (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1))) * (Real.sqrt ((4 * (x 3 * x 3)) * deltaX (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1)))⁻¹)

/-- The DAG reuses the unpermuted `deltaX`; this is the edge symmetry `(4, 3, 5, 1, 6, 2)`. -/
theorem deltaX_sym3 (x : Fin 6 → ℝ) :
    deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
      deltaX (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) := by
  unfold deltaX; ring

/-- `dihXf` at the permuted squares is `dihY` of the permuted arguments. -/
theorem dihAtnP3_eq_dihY (x : Fin 6 → ℝ) (h1 : 0 < x 3)
    (hΔ : 0 < deltaX (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1)) :
    dihAtnP3 x = dihY (x 3) (x 2) (x 4) (x 0) (x 5) (x 1) := by
  have h1' : 0 < x 3 * x 3 := mul_self_pos.mpr (ne_of_gt h1)
  rw [show dihY (x 3) (x 2) (x 4) (x 0) (x 5) (x 1) = dihXf (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) from rfl,
    Kepler.Text.OxAtanBridge.dihXf_eq_atn h1' hΔ]
  unfold dihAtnP3
  ring

/-- The `dihY` of permutation `(5, 1, 6, 2, 4, 3)` in the DAG's `mul`/`inv` shape. -/
noncomputable def dihAtnP4 (x : Fin 6 → ℝ) : ℝ :=
  Real.pi * ((1 : ℝ) / 2) + Real.arctan
    ((-(deltaX4 (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2))) * (Real.sqrt ((4 * (x 4 * x 4)) * deltaX (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2)))⁻¹)

/-- The DAG reuses the unpermuted `deltaX`; this is the edge symmetry `(5, 1, 6, 2, 4, 3)`. -/
theorem deltaX_sym4 (x : Fin 6 → ℝ) :
    deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
      deltaX (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2) := by
  unfold deltaX; ring

/-- `dihXf` at the permuted squares is `dihY` of the permuted arguments. -/
theorem dihAtnP4_eq_dihY (x : Fin 6 → ℝ) (h1 : 0 < x 4)
    (hΔ : 0 < deltaX (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2)) :
    dihAtnP4 x = dihY (x 4) (x 0) (x 5) (x 1) (x 3) (x 2) := by
  have h1' : 0 < x 4 * x 4 := mul_self_pos.mpr (ne_of_gt h1)
  rw [show dihY (x 4) (x 0) (x 5) (x 1) (x 3) (x 2) = dihXf (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2) from rfl,
    Kepler.Text.OxAtanBridge.dihXf_eq_atn h1' hΔ]
  unfold dihAtnP4
  ring

/-- The `dihY` of permutation `(6, 1, 5, 3, 4, 2)` in the DAG's `mul`/`inv` shape. -/
noncomputable def dihAtnP5 (x : Fin 6 → ℝ) : ℝ :=
  Real.pi * ((1 : ℝ) / 2) + Real.arctan
    ((-(deltaX4 (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1))) * (Real.sqrt ((4 * (x 5 * x 5)) * deltaX (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1)))⁻¹)

/-- The DAG reuses the unpermuted `deltaX`; this is the edge symmetry `(6, 1, 5, 3, 4, 2)`. -/
theorem deltaX_sym5 (x : Fin 6 → ℝ) :
    deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
      deltaX (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) := by
  unfold deltaX; ring

/-- `dihXf` at the permuted squares is `dihY` of the permuted arguments. -/
theorem dihAtnP5_eq_dihY (x : Fin 6 → ℝ) (h1 : 0 < x 5)
    (hΔ : 0 < deltaX (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1)) :
    dihAtnP5 x = dihY (x 5) (x 0) (x 4) (x 2) (x 3) (x 1) := by
  have h1' : 0 < x 5 * x 5 := mul_self_pos.mpr (ne_of_gt h1)
  rw [show dihY (x 5) (x 0) (x 4) (x 2) (x 3) (x 1) = dihXf (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) from rfl,
    Kepler.Text.OxAtanBridge.dihXf_eq_atn h1' hΔ]
  unfold dihAtnP5
  ring

/-- The `dihY` of permutation `(1, 5, 6, 4, 2, 3)` in the DAG's `mul`/`inv` shape. -/
noncomputable def dihAtnP6 (x : Fin 6 → ℝ) : ℝ :=
  Real.pi * ((1 : ℝ) / 2) + Real.arctan
    ((-(deltaX4 (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) (x 1 * x 1) (x 2 * x 2))) * (Real.sqrt ((4 * (x 0 * x 0)) * deltaX (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) (x 1 * x 1) (x 2 * x 2)))⁻¹)

/-- The DAG reuses the unpermuted `deltaX`; this is the edge symmetry `(1, 5, 6, 4, 2, 3)`. -/
theorem deltaX_sym6 (x : Fin 6 → ℝ) :
    deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
      deltaX (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) := by
  unfold deltaX; ring

/-- `dihXf` at the permuted squares is `dihY` of the permuted arguments. -/
theorem dihAtnP6_eq_dihY (x : Fin 6 → ℝ) (h1 : 0 < x 0)
    (hΔ : 0 < deltaX (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) (x 1 * x 1) (x 2 * x 2)) :
    dihAtnP6 x = dihY (x 0) (x 4) (x 5) (x 3) (x 1) (x 2) := by
  have h1' : 0 < x 0 * x 0 := mul_self_pos.mpr (ne_of_gt h1)
  rw [show dihY (x 0) (x 4) (x 5) (x 3) (x 1) (x 2) = dihXf (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) from rfl,
    Kepler.Text.OxAtanBridge.dihXf_eq_atn h1' hΔ]
  unfold dihAtnP6
  ring

/-- The `dihY` of permutation `(5, 6, 1, 2, 3, 4)` in the DAG's `mul`/`inv` shape. -/
noncomputable def dihAtnP7 (x : Fin 6 → ℝ) : ℝ :=
  Real.pi * ((1 : ℝ) / 2) + Real.arctan
    ((-(deltaX4 (x 4 * x 4) (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))) * (Real.sqrt ((4 * (x 4 * x 4)) * deltaX (x 4 * x 4) (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)))⁻¹)

/-- The DAG reuses the unpermuted `deltaX`; this is the edge symmetry `(5, 6, 1, 2, 3, 4)`. -/
theorem deltaX_sym7 (x : Fin 6 → ℝ) :
    deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
      deltaX (x 4 * x 4) (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) := by
  unfold deltaX; ring

/-- `dihXf` at the permuted squares is `dihY` of the permuted arguments. -/
theorem dihAtnP7_eq_dihY (x : Fin 6 → ℝ) (h1 : 0 < x 4)
    (hΔ : 0 < deltaX (x 4 * x 4) (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)) :
    dihAtnP7 x = dihY (x 4) (x 5) (x 0) (x 1) (x 2) (x 3) := by
  have h1' : 0 < x 4 * x 4 := mul_self_pos.mpr (ne_of_gt h1)
  rw [show dihY (x 4) (x 5) (x 0) (x 1) (x 2) (x 3) = dihXf (x 4 * x 4) (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) from rfl,
    Kepler.Text.OxAtanBridge.dihXf_eq_atn h1' hΔ]
  unfold dihAtnP7
  ring

/-- The `dihY` of permutation `(4, 5, 3, 1, 2, 6)` in the DAG's `mul`/`inv` shape. -/
noncomputable def dihAtnP8 (x : Fin 6 → ℝ) : ℝ :=
  Real.pi * ((1 : ℝ) / 2) + Real.arctan
    ((-(deltaX4 (x 3 * x 3) (x 4 * x 4) (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))) * (Real.sqrt ((4 * (x 3 * x 3)) * deltaX (x 3 * x 3) (x 4 * x 4) (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)))⁻¹)

/-- The DAG reuses the unpermuted `deltaX`; this is the edge symmetry `(4, 5, 3, 1, 2, 6)`. -/
theorem deltaX_sym8 (x : Fin 6 → ℝ) :
    deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
      deltaX (x 3 * x 3) (x 4 * x 4) (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) := by
  unfold deltaX; ring

/-- `dihXf` at the permuted squares is `dihY` of the permuted arguments. -/
theorem dihAtnP8_eq_dihY (x : Fin 6 → ℝ) (h1 : 0 < x 3)
    (hΔ : 0 < deltaX (x 3 * x 3) (x 4 * x 4) (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) :
    dihAtnP8 x = dihY (x 3) (x 4) (x 2) (x 0) (x 1) (x 5) := by
  have h1' : 0 < x 3 * x 3 := mul_self_pos.mpr (ne_of_gt h1)
  rw [show dihY (x 3) (x 4) (x 2) (x 0) (x 1) (x 5) = dihXf (x 3 * x 3) (x 4 * x 4) (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) from rfl,
    Kepler.Text.OxAtanBridge.dihXf_eq_atn h1' hΔ]
  unfold dihAtnP8
  ring

/-- The `dihY` of permutation `(5, 3, 4, 2, 6, 1)` in the DAG's `mul`/`inv` shape. -/
noncomputable def dihAtnP9 (x : Fin 6 → ℝ) : ℝ :=
  Real.pi * ((1 : ℝ) / 2) + Real.arctan
    ((-(deltaX4 (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0))) * (Real.sqrt ((4 * (x 4 * x 4)) * deltaX (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0)))⁻¹)

/-- The DAG reuses the unpermuted `deltaX`; this is the edge symmetry `(5, 3, 4, 2, 6, 1)`. -/
theorem deltaX_sym9 (x : Fin 6 → ℝ) :
    deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
      deltaX (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) := by
  unfold deltaX; ring

/-- `dihXf` at the permuted squares is `dihY` of the permuted arguments. -/
theorem dihAtnP9_eq_dihY (x : Fin 6 → ℝ) (h1 : 0 < x 4)
    (hΔ : 0 < deltaX (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0)) :
    dihAtnP9 x = dihY (x 4) (x 2) (x 3) (x 1) (x 5) (x 0) := by
  have h1' : 0 < x 4 * x 4 := mul_self_pos.mpr (ne_of_gt h1)
  rw [show dihY (x 4) (x 2) (x 3) (x 1) (x 5) (x 0) = dihXf (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) from rfl,
    Kepler.Text.OxAtanBridge.dihXf_eq_atn h1' hΔ]
  unfold dihAtnP9
  ring

/-- The `dihY` of permutation `(3, 4, 5, 6, 1, 2)` in the DAG's `mul`/`inv` shape. -/
noncomputable def dihAtnP10 (x : Fin 6 → ℝ) : ℝ :=
  Real.pi * ((1 : ℝ) / 2) + Real.arctan
    ((-(deltaX4 (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) (x 0 * x 0) (x 1 * x 1))) * (Real.sqrt ((4 * (x 2 * x 2)) * deltaX (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) (x 0 * x 0) (x 1 * x 1)))⁻¹)

/-- The DAG reuses the unpermuted `deltaX`; this is the edge symmetry `(3, 4, 5, 6, 1, 2)`. -/
theorem deltaX_sym10 (x : Fin 6 → ℝ) :
    deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
      deltaX (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) := by
  unfold deltaX; ring

/-- `dihXf` at the permuted squares is `dihY` of the permuted arguments. -/
theorem dihAtnP10_eq_dihY (x : Fin 6 → ℝ) (h1 : 0 < x 2)
    (hΔ : 0 < deltaX (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) (x 0 * x 0) (x 1 * x 1)) :
    dihAtnP10 x = dihY (x 2) (x 3) (x 4) (x 5) (x 0) (x 1) := by
  have h1' : 0 < x 2 * x 2 := mul_self_pos.mpr (ne_of_gt h1)
  rw [show dihY (x 2) (x 3) (x 4) (x 5) (x 0) (x 1) = dihXf (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) from rfl,
    Kepler.Text.OxAtanBridge.dihXf_eq_atn h1' hΔ]
  unfold dihAtnP10
  ring

/-- The `dihY` of permutation `(4, 2, 6, 1, 5, 3)` in the DAG's `mul`/`inv` shape. -/
noncomputable def dihAtnP11 (x : Fin 6 → ℝ) : ℝ :=
  Real.pi * ((1 : ℝ) / 2) + Real.arctan
    ((-(deltaX4 (x 3 * x 3) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2))) * (Real.sqrt ((4 * (x 3 * x 3)) * deltaX (x 3 * x 3) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2)))⁻¹)

/-- The DAG reuses the unpermuted `deltaX`; this is the edge symmetry `(4, 2, 6, 1, 5, 3)`. -/
theorem deltaX_sym11 (x : Fin 6 → ℝ) :
    deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
      deltaX (x 3 * x 3) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) := by
  unfold deltaX; ring

/-- `dihXf` at the permuted squares is `dihY` of the permuted arguments. -/
theorem dihAtnP11_eq_dihY (x : Fin 6 → ℝ) (h1 : 0 < x 3)
    (hΔ : 0 < deltaX (x 3 * x 3) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2)) :
    dihAtnP11 x = dihY (x 3) (x 1) (x 5) (x 0) (x 4) (x 2) := by
  have h1' : 0 < x 3 * x 3 := mul_self_pos.mpr (ne_of_gt h1)
  rw [show dihY (x 3) (x 1) (x 5) (x 0) (x 4) (x 2) = dihXf (x 3 * x 3) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) from rfl,
    Kepler.Text.OxAtanBridge.dihXf_eq_atn h1' hΔ]
  unfold dihAtnP11
  ring

/-- The `dihY` of permutation `(2, 6, 4, 5, 3, 1)` in the DAG's `mul`/`inv` shape. -/
noncomputable def dihAtnP12 (x : Fin 6 → ℝ) : ℝ :=
  Real.pi * ((1 : ℝ) / 2) + Real.arctan
    ((-(deltaX4 (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) (x 2 * x 2) (x 0 * x 0))) * (Real.sqrt ((4 * (x 1 * x 1)) * deltaX (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) (x 2 * x 2) (x 0 * x 0)))⁻¹)

/-- The DAG reuses the unpermuted `deltaX`; this is the edge symmetry `(2, 6, 4, 5, 3, 1)`. -/
theorem deltaX_sym12 (x : Fin 6 → ℝ) :
    deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
      deltaX (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) (x 2 * x 2) (x 0 * x 0) := by
  unfold deltaX; ring

/-- `dihXf` at the permuted squares is `dihY` of the permuted arguments. -/
theorem dihAtnP12_eq_dihY (x : Fin 6 → ℝ) (h1 : 0 < x 1)
    (hΔ : 0 < deltaX (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) (x 2 * x 2) (x 0 * x 0)) :
    dihAtnP12 x = dihY (x 1) (x 5) (x 3) (x 4) (x 2) (x 0) := by
  have h1' : 0 < x 1 * x 1 := mul_self_pos.mpr (ne_of_gt h1)
  rw [show dihY (x 1) (x 5) (x 3) (x 4) (x 2) (x 0) = dihXf (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) (x 2 * x 2) (x 0 * x 0) from rfl,
    Kepler.Text.OxAtanBridge.dihXf_eq_atn h1' hΔ]
  unfold dihAtnP12
  ring

/-- The `dihY` of permutation `(6, 4, 2, 3, 1, 5)` in the DAG's `mul`/`inv` shape. -/
noncomputable def dihAtnP13 (x : Fin 6 → ℝ) : ℝ :=
  Real.pi * ((1 : ℝ) / 2) + Real.arctan
    ((-(deltaX4 (x 5 * x 5) (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4))) * (Real.sqrt ((4 * (x 5 * x 5)) * deltaX (x 5 * x 5) (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4)))⁻¹)

/-- The DAG reuses the unpermuted `deltaX`; this is the edge symmetry `(6, 4, 2, 3, 1, 5)`. -/
theorem deltaX_sym13 (x : Fin 6 → ℝ) :
    deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) =
      deltaX (x 5 * x 5) (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) := by
  unfold deltaX; ring

/-- `dihXf` at the permuted squares is `dihY` of the permuted arguments. -/
theorem dihAtnP13_eq_dihY (x : Fin 6 → ℝ) (h1 : 0 < x 5)
    (hΔ : 0 < deltaX (x 5 * x 5) (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4)) :
    dihAtnP13 x = dihY (x 5) (x 3) (x 1) (x 2) (x 0) (x 4) := by
  have h1' : 0 < x 5 * x 5 := mul_self_pos.mpr (ne_of_gt h1)
  rw [show dihY (x 5) (x 3) (x 1) (x 2) (x 0) (x 4) = dihXf (x 5 * x 5) (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) from rfl,
    Kepler.Text.OxAtanBridge.dihXf_eq_atn h1' hΔ]
  unfold dihAtnP13
  ring

/-! ## 5. The exact checker with an explicit root-slack margin -/

/-- `checkNLI`-shape checker plus the **margin** `m` on the root slack:
`v.lo − (Σ w|g| + err/2) > m`, with `w = cert.wq` (one fold only). -/
noncomputable def checkNLI6M (pre : NNode 6 → Bool) (cert : NLICert6) (m : ℚ) : Bool :=
  cert.nodes.all pre && dBoxOK cert &&
    (match Fold (evalStep cert) cert.nodes [] with
     | some (r :: _) => dSlackOk cert.wq r && decide ((dInfl cert.wq r).toQ + m < r.v.lo.toQ)
     | _ => false)

/-- **`slackN` margin**: the data-level margin transfers to the semantic slack. -/
theorem slackN_margin {D : Set (Fin 6 → ℝ)} {c : Fin 6 → ℝ} {wQ : Fin 6 → ℚ}
    {f : (Fin 6 → ℝ) → ℝ} {J : HOL2JetN D c wQ f} {X : Jet 6} {w : Fin 6 → QR} {m : ℚ}
    (ha : JetEqN J X) (hW : ∀ i, (w i).toQ = wQ i)
    (h : (dInfl w X).toQ + m < X.v.lo.toQ) :
    (m : ℝ) < slackN J := by
  have hinfl := infl_eqN ha hW
  have hv : J.v.lo = X.v.lo.toQ := by rw [ha.v]; rfl
  have hq : (m : ℚ) < J.v.lo - (sum2qN J + errqN J / 2) := by
    have h1 : (dInfl w X).toQ + m < J.v.lo := by rw [hv]; exact h
    have h2 : (dInfl w X).toQ = sum2qN J + errqN J / 2 := hinfl.symm
    linarith
  have hcast : ((m : ℚ) : ℝ) < (((J.v.lo - (sum2qN J + errqN J / 2)) : ℚ) : ℝ) := by
    exact_mod_cast hq
  show (m : ℝ) < (J.v.lo : ℝ) - ((sum2qN J + errqN J / 2 : ℚ) : ℝ)
  push_cast at hcast ⊢
  linarith

/-- **Pass terminal with margin**: `m < slackN J` gives `m < f` on the box. -/
theorem pos_of_slackN_margin {D : Set (Fin 6 → ℝ)} {c : Fin 6 → ℝ} {wQ : Fin 6 → ℚ}
    {f : (Fin 6 → ℝ) → ℝ} (J : HOL2JetN D c wQ f)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hw : ∀ x ∈ D, ∀ i, |x i - c i| ≤ (wQ i : ℝ))
    (m : ℝ) (hslack : m < slackN J) :
    ∀ x ∈ D, m < f x := by
  have hg : ∀ i, |partial1 i f c| ≤ ((J.g i).iabs : ℝ) :=
    fun i => QInterval.abs_le_iabs (J.g_mem i)
  have he : ∀ y ∈ D, ∀ i j, |partial2 j i f y| ≤ ((eLN J i j).iabs : ℝ) := by
    intro y hy i j
    by_cases h : j ≤ i
    · simp only [eLN, dif_pos h]
      exact QInterval.abs_le_iabs (J.e_mem y hy i j h)
    · simp only [eLN, dif_neg h]
      rw [partial2_comm (J.diff2c y hy) j i]
      exact QInterval.abs_le_iabs (J.e_mem y hy j i (le_of_lt (lt_of_not_ge h)))
  intro x hx
  have h := taylorN_lower (f := f) (D := D) (c := c) (w := fun i => (wQ i : ℝ))
      (fc := (J.v.lo : ℝ)) (g := fun i => ((J.g i).iabs : ℝ))
      (e := fun i j => ((eLN J i j).iabs : ℝ))
      J.hc hconv J.diff2c hw J.v_mem.1 hg he x hx
  have hcast : ((sum2qN J + errqN J / 2 : ℚ) : ℝ)
      = (∑ i, (wQ i : ℝ) * ((J.g i).iabs : ℝ)
        + (1 / 2 : ℝ) * ∑ i, ∑ j, (wQ i : ℝ) * (wQ j : ℝ) * ((eLN J i j).iabs : ℝ)) := by
    have h1 : ((sum2qN J : ℚ) : ℝ) = ∑ i, (wQ i : ℝ) * ((J.g i).iabs : ℝ) := by
      simp only [sum2qN]
      push_cast
      rfl
    have h2 : ((errqN J : ℚ) : ℝ)
        = ∑ i, ∑ j, (wQ i : ℝ) * (wQ j : ℝ) * ((eLN J i j).iabs : ℝ) := by
      simp only [errqN]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    calc ((sum2qN J + errqN J / 2 : ℚ) : ℝ)
        = ((sum2qN J : ℚ) : ℝ) + ((errqN J : ℚ) : ℝ) / 2 := by push_cast; ring
      _ = _ := by rw [h1, h2]; ring
  have hs : slackN J = (J.v.lo : ℝ) - ((sum2qN J + errqN J / 2 : ℚ) : ℝ) := rfl
  linarith

/-- `checkNLI6M` implies the plain exact checker (drop the margin). -/
theorem checkNLI6_of_checkNLI6M {cert : NLICert6} {m : ℚ}
    (h : checkNLI6M preC cert m = true) : checkNLI6 preC cert = true := by
  unfold checkNLI6M at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  unfold checkNLI6 checkNLI
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨h1, h2⟩, ?_⟩
  cases hf : Fold (evalStep cert) cert.nodes [] with
  | none => simpa [hf] using h3
  | some acc =>
    cases acc with
    | nil => simpa [hf] using h3
    | cons r rs =>
      have h4 : (dSlackOk cert.wq r && decide ((dInfl cert.wq r).toQ + m < r.v.lo.toQ)) = true := by
        simpa [hf] using h3
      rw [Bool.and_eq_true] at h4
      simpa [hf] using h4.1

/-- **The margin checker is sound**: a passing `checkNLI6M` proves `m < sRoot.f`
on the whole certificate box. -/
theorem checkNLI6M_sound (cert : NLICert6) (ctx : NLCtx cert) (m : ℚ)
    (hcheck : checkNLI6M preC cert m = true) :
    ∀ x ∈ ctx.D, (m : ℝ) < (sRoot cert ctx (sStepOf ctx)).f x := by
  unfold checkNLI6M at hcheck
  rw [Bool.and_eq_true, Bool.and_eq_true] at hcheck
  obtain ⟨⟨hshape, _hbox⟩, hterm⟩ := hcheck
  have hshape' : ∀ nd ∈ cert.nodes, preC nd = true := List.all_eq_true.mp hshape
  generalize hroot : Fold (evalStep cert) cert.nodes [] = r at hterm
  cases r with
  | none => simp at hterm
  | some acc =>
    cases acc with
    | nil => simp at hterm
    | cons root rest =>
      simp only [] at hterm
      rw [Bool.and_eq_true] at hterm
      obtain ⟨_hslack, hmargin⟩ := hterm
      obtain ⟨prev', hprev', hmap⟩ :=
        fold_sound (evalStep cert) (sStepOf ctx) preC (hstepOf ctx) cert.nodes [] [] hshape'
          rfl (root :: rest) hroot
      cases prev' with
      | nil => simp at hmap
      | cons r rs =>
        have hmap' : r.X = root ∧ List.map (fun x => x.X) rs = rest := by
          simpa only [List.map_cons, List.cons.injEq] using hmap
        have hX : r.X = root := hmap'.1
        have hm : ((dInfl cert.wq root).toQ + m < root.v.lo.toQ) := of_decide_eq_true hmargin
        have hsl : (m : ℝ) < slackN r.J := by
          apply slackN_margin (w := cert.wq) r.ok ctx.hW
          simpa only [hX] using hm
        have hpos := pos_of_slackN_margin r.J ctx.hconv ctx.hw (m : ℝ) hsl
        intro x hx
        simpa only [sRoot, hprev'] using hpos x hx

#print axioms lmfunLin_eq_h0
#print axioms lmfunLin_le_lmfun
#print axioms gamma4Lin_eq_gamma4fgcy
#print axioms mm2_pos
#print axioms dihY_nonneg
#print axioms gamma4Lin_le_gamma4
#print axioms two_hminus_bounds
#print axioms sqrt8_le_cover
#print axioms deltaX_ge_50_stmt
#print axioms slackN_margin
#print axioms pos_of_slackN_margin
#print axioms checkNLI6M_sound

end Kepler.Text.QitnpeaAlign
