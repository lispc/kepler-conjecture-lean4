/-
Kepler.Text.OxN1I30BridgeB — lane `ox-n1_i30-close-w1` (2026-12-05).

**The `xOxF_sq` variant for the actual `i30RootBox` enclosure.**

`OxXSpaceBridge.xOxF_sq` states the y-space bridge under the *statement*
bounds `y2..y6 ≤ 2 hminus`.  The cover root `i30RootBox` encloses the y-box
image with `x2..x6 ≤ 6068931/1000000 = 6.068931 ≤ (2.46352)^2`, so for
`x` in `i30RootBox` the point `y = sqrt x` can exceed `2 hminus` (the sliver
`(2 hminus)^2 < x ≤ 6068931/1000000`; `sqrt(qQ) = 2.46352004... > 2.46352`).
The bridge nevertheless holds with the looser rational bound
`y_i ≤ 24636/10000 = 2.4636` because the `lmfun`/`gchi` branches used are
still the statement's ones (`y_i/2 ≤ 1.2318 < h0 = 1.26`).

Proof: verbatim `xOxF_sq`; no new mathematics.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.OxPrepCoverInstances

namespace Kepler.Text

noncomputable section

open Kepler.Text

/-- **The loose-box x-space bridge**: the same identity as `xOxF_sq`, with
`y2,y3,y5,y6 ∈ [2, 2.4636]` instead of `[2, 2 hminus]`. -/
theorem xOxF_sqB (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * h0 ≤ y1) (h1h : y1 ≤ 7 * h0 / 4 + 1 * hplus / 4)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ 24636 / 10000)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ 24636 / 10000)
    (h4l : 1 * h0 / 2 + 3 * hplus / 2 ≤ y4) (h4h : y4 ≤ 2 * hplus)
    (h5l : (2 : ℝ) ≤ y5) (h5h : y5 ≤ 24636 / 10000)
    (h6l : (2 : ℝ) ≤ y6) (h6h : y6 ≤ 24636 / 10000) :
    xOxF (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2))
        + (-0.17025) * dihY y1 y2 y3 y4 y5 y6 + 0.094709 * y1
        + 0.098535 * (y2 + y3 + y5 + y6) + (-0.692034) := by
  -- positivity (for `sqrt (y * y) = y`)
  have h1p : (0 : ℝ) < y1 := by
    have := h0_pos'
    linarith
  have h2p : (0 : ℝ) < y2 := by linarith
  have h3p : (0 : ℝ) < y3 := by linarith
  have h4p : (0 : ℝ) < y4 := by
    have h0p := h0_pos'
    have hpp := hplus_pos'
    linarith
  have h5p : (0 : ℝ) < y5 := by linarith
  have h6p : (0 : ℝ) < y6 := by linarith
  have s1 : Real.sqrt (y1 * y1) = y1 := Real.sqrt_mul_self (le_of_lt h1p)
  have s2 : Real.sqrt (y2 * y2) = y2 := Real.sqrt_mul_self (le_of_lt h2p)
  have s3 : Real.sqrt (y3 * y3) = y3 := Real.sqrt_mul_self (le_of_lt h3p)
  have s4 : Real.sqrt (y4 * y4) = y4 := Real.sqrt_mul_self (le_of_lt h4p)
  have s5 : Real.sqrt (y5 * y5) = y5 := Real.sqrt_mul_self (le_of_lt h5p)
  have s6 : Real.sqrt (y6 * y6) = y6 := Real.sqrt_mul_self (le_of_lt h6p)
  -- the box-uniform `lmfun` branches
  have b1 : lmfun (y1 / 2) = 0 := by
    apply lmfun_eq_zero'
    linarith
  have b4 : lmfun (y4 / 2) = 0 := by
    apply lmfun_eq_zero'
    have hhp := h0_le_hplus'
    linarith
  have hcut : (24636 : ℝ) / 10000 / 2 ≤ h0 := by norm_num [h0]
  have b2 : gchi y2 = 4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y2 / 2) :=
    gchi_eq_lin (by linarith [hcut])
  have b3 : gchi y3 = 4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y3 / 2) :=
    gchi_eq_lin (by linarith [hcut])
  have b5 : gchi y5 = 4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y5 / 2) :=
    gchi_eq_lin (by linarith [hcut])
  have b6 : gchi y6 = 4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y6 / 2) :=
    gchi_eq_lin (by linarith [hcut])
  -- the six HOL dihedrals at `x = y * y` are the six `vol4f` `dihY` arms
  have d1' : xDih1 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = dihY y1 y2 y3 y4 y5 y6 := rfl
  have d2' : xDih2 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = dihY y2 y3 y1 y5 y6 y4 := rfl
  have d3' : xDih3 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = dihY y3 y1 y2 y6 y4 y5 := rfl
  have d4' : xDih4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = dihY y4 y3 y5 y1 y6 y2 := by
    show dihY y4 y2 y6 y1 y5 y3 = dihY y4 y3 y5 y1 y6 y2
    exact dihY_sym26 y4 y2 y6 y1 y5 y3
  have d5' : xDih5 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = dihY y5 y1 y6 y2 y4 y3 := by
    show dihY y5 y3 y4 y2 y6 y1 = dihY y5 y1 y6 y2 y4 y3
    exact dihY_sym26 y5 y3 y4 y2 y6 y1
  have d6' : xDih6 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = dihY y6 y1 y5 y3 y4 y2 := rfl
  have vol' : volXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = volY y1 y2 y3 y4 y5 y6 := rfl
  have bump1 : bump (Real.sqrt (y1 * y1) / 2) = bump (y1 / 2) := by rw [s1]
  have bump4 : bump (Real.sqrt (y4 * y4) / 2) = bump (y4 / 2) := by rw [s4]
  rw [xOxF]
  simp only [d1', d2', d3', d4', d5', d6', vol', s1, s2, s3, s4, s5, s6]
  rw [gamma4fgcy, vol4f_eq]
  rw [b1, b4, b2, b3, b5, b6]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- The `FnI30` form used by `OxPrepCoverInstances.n1_i30_e2e`. -/
theorem xOxF_sqB_FnI30 (y : Fin 6 → ℝ)
    (h1l : 2 * h0 ≤ y 0) (h1h : y 0 ≤ 7 * h0 / 4 + 1 * hplus / 4)
    (h2l : (2 : ℝ) ≤ y 1) (h2h : y 1 ≤ 24636 / 10000)
    (h3l : (2 : ℝ) ≤ y 2) (h3h : y 2 ≤ 24636 / 10000)
    (h4l : 1 * h0 / 2 + 3 * hplus / 2 ≤ y 3) (h4h : y 3 ≤ 2 * hplus)
    (h5l : (2 : ℝ) ≤ y 4) (h5h : y 4 ≤ 24636 / 10000)
    (h6l : (2 : ℝ) ≤ y 5) (h6h : y 5 ≤ 24636 / 10000) :
    xOxF (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 * y 4) (y 5 * y 5)
      = FnI30 y :=
  xOxF_sqB (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
    h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

#print axioms xOxF_sqB
#print axioms xOxF_sqB_FnI30

end

end Kepler.Text
