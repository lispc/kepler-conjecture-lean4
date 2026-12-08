/-
Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgMono — lane `tsk-wkguesb-2d-close-w3`
(2026-12-09).

Monotonicity and 4-step V4 coordinate reduction for `TSKAJXY-WKGUESB sym`:
* `wkg_mono_slot2` — MVT monotonicity (`monotoneOn_of_deriv_nonneg`) along slot 2
  whenever `Δ > 0` and `QexprF > 0` on the segment;
* `wkg_reduce_to_face2d` — reduces `gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun` down to the
  2D base face `gamma4fgcy y1 2.01 2 y4 2 2 lmfun` in four steps (`y3→2` via `σ23`,
  `y5→2` via `ρ`, `y6→2` via `σ01`, `y2→2.01` directly), keeping `y2 ≥ 2.01` active
  through steps 1–3 so `Δ > 0` holds at every point of every segment.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgSchlafli

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace Wkg2D

open Kepler.Text
open Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgDerivAlign

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- 1D monotonicity of `gamma4fgcy` in slot 2 on `[a, b] ⊆ [2, 2·hminus]`. -/
theorem wkg_mono_slot2 {a b y1 y3 y4 y5 y6 : ℝ}
    (h1l : 2 * hplus ≤ y1) (h1h : y1 ≤ Real.sqrt 8)
    (hal : (2 : ℝ) ≤ a) (hab : a ≤ b) (hbh : b ≤ 2 * hminus)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 * hplus ≤ y4) (h4h : y4 ≤ Real.sqrt 8)
    (h5l : (2 : ℝ) ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : (2 : ℝ) ≤ y6) (h6h : y6 ≤ 2 * hminus)
    (hdelta : ∀ t ∈ Set.Icc a b, 0 < deltaY y1 t y3 y4 y5 y6)
    (hQ : ∀ t ∈ Set.Icc a b, 0 < QexprF ![y1, t, y3, y4, y5, y6]) :
    gamma4fgcy y1 a y3 y4 y5 y6 lmfun ≤ gamma4fgcy y1 b y3 y4 y5 y6 lmfun := by
  have hhm : 2 * hminus ≤ (15397 : ℝ) / 6250 := wkg_two_hminus_le_hi
  have hh0 : h0 = (1.26 : ℝ) := rfl
  have h1gt : 2 * h0 < y1 := by rw [wkg_two_hplus_eq] at h1l; rw [hh0]; linarith
  have h4gt : 2 * h0 < y4 := by rw [wkg_two_hplus_eq] at h4l; rw [hh0]; linarith
  have hy1p : 0 < y1 := by rw [hh0] at h1gt; linarith
  have hy4p : 0 < y4 := by rw [hh0] at h4gt; linarith
  have h3h' : y3 ≤ (15397 : ℝ) / 6250 := le_trans h3h hhm
  have h5h' : y5 ≤ (15397 : ℝ) / 6250 := le_trans h5h hhm
  have h6h' : y6 ≤ (15397 : ℝ) / 6250 := le_trans h6h hhm
  have h3le : y3 ≤ 2 * h0 := by rw [hh0]; linarith
  have h5le : y5 ≤ 2 * h0 := by rw [hh0]; linarith
  have h6le : y6 ≤ 2 * h0 := by rw [hh0]; linarith
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s => gamma4fgcy y1 s y3 y4 y5 y6 lmfun)
        (g4dDVolY2 y1 t y3 y4 y5 y6 - g4dDVol4f2 y1 t y3 y4 y5 y6 (-1 / (h0 - 1))) t := by
    intro t ht
    have htl : (2 : ℝ) ≤ t := le_trans hal ht.1
    have hth : t ≤ (15397 : ℝ) / 6250 := le_trans ht.2 (le_trans hbh hhm)
    have ht_lt : t / 2 < h0 := by rw [hh0]; linarith
    exact gamma4fgcy_hasDerivAt_y2 y1 t y3 y4 y5 y6 (-1 / (h0 - 1))
      hy1p (by linarith) (by linarith) hy4p (by linarith) (by linarith)
      (hdelta t ht) (g4d_lmfun_hasDerivAt_of_lt ht_lt)
  have hmono : MonotoneOn (fun s => gamma4fgcy y1 s y3 y4 y5 y6 lmfun) (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · intro t ht; exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.le⟩
      rw [(hderiv t ht').deriv]
      have htl : (2 : ℝ) ≤ t := le_trans hal ht'.1
      have hth : t ≤ (15397 : ℝ) / 6250 := le_trans ht'.2 (le_trans hbh hhm)
      have htle : t ≤ 2 * h0 := by rw [hh0]; linarith
      have hd5 := wkg_deltaX5_pos h1l h1h htl hth h3l h3h' h4l h4h h5l h5h' h6l h6h'
      have hu1 := wkg_upsX_pos h1l h1h htl hth h6l h6h'
      have hu3 := wkg_upsX_pos h4l h4h htl hth h3l h3h'
      exact le_of_lt (wkg_d2_pos_of_QexprF_pos h1gt h4gt (by linarith) htle
        (by linarith) h3le (by linarith) h5le (by linarith) h6le
        (hdelta t ht') hd5 hu1 hu3 (hQ t ht'))
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- **Four-step V4 reduction** from any point in the WKGUESB box with `y4 ≤ y1`
down to the 2D base face `(y1, 2.01, 2, y4, 2, 2)`. -/
theorem wkg_reduce_to_face2d
    (hQ6 : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
      2 * hplus ≤ a1 → a1 ≤ Real.sqrt 8 →
      (2 : ℝ) ≤ a2 → a2 ≤ 2 * hminus →
      (2 : ℝ) ≤ a3 → a3 ≤ 2 * hminus →
      2 * hplus ≤ a4 → a4 ≤ Real.sqrt 8 →
      (2 : ℝ) ≤ a5 → a5 ≤ 2 * hminus →
      (2 : ℝ) ≤ a6 → a6 ≤ 2 * hminus →
      a4 ≤ a1 → 0 < QexprF ![a1, a2, a3, a4, a5, a6])
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1l : 2 * hplus ≤ y1) (h1h : y1 ≤ Real.sqrt 8)
    (h2l : (2.01 : ℝ) ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 * hplus ≤ y4) (h4h : y4 ≤ Real.sqrt 8)
    (h5l : (2 : ℝ) ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : (2 : ℝ) ≤ y6) (h6h : y6 ≤ 2 * hminus)
    (h14 : y4 ≤ y1) :
    gamma4fgcy y1 2.01 2 y4 2 2 lmfun ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  have hhm : 2 * hminus ≤ (15397 : ℝ) / 6250 := wkg_two_hminus_le_hi
  have h2le : (2 : ℝ) ≤ 2 * hminus := by linarith [wkg_two_hminus_ge_lo]
  have h201le : (2.01 : ℝ) ≤ 2 * hminus := by linarith [wkg_two_hminus_ge_lo]
  have h2le' : (2 : ℝ) ≤ (15397 : ℝ) / 6250 := by norm_num
  have h2h' : y2 ≤ (15397 : ℝ) / 6250 := le_trans h2h hhm
  have h3h' : y3 ≤ (15397 : ℝ) / 6250 := le_trans h3h hhm
  have h5h' : y5 ≤ (15397 : ℝ) / 6250 := le_trans h5h hhm
  have h6h' : y6 ≤ (15397 : ℝ) / 6250 := le_trans h6h hhm
  -- Step 1: reduce y3 → 2 (via σ23: slot 2 carries t ∈ [2, y3], slot 3 carries y2 ≥ 2.01)
  have hstep1 : gamma4fgcy y1 y2 2 y4 y5 y6 lmfun ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
    rw [gamma4_s23 y1 y2 2 y4 y5 y6 lmfun, gamma4_s23 y1 y2 y3 y4 y5 y6 lmfun]
    exact wkg_mono_slot2 h1l h1h le_rfl h3l h3h (by linarith) h2h h4l h4h h6l h6h h5l h5h
      (fun t ht => wkg_deltaY_pos_y3 h1l h1h ht.1 (le_trans ht.2 h3h') h2l h2h' h4l h4h h6l h6h' h5l h5h')
      (fun t ht => hQ6 y1 t y2 y4 y6 y5 h1l h1h ht.1 (le_trans ht.2 h3h) (by linarith) h2h h4l h4h h6l h6h h5l h5h h14)
  -- Step 2: reduce y5 → 2 (via ρ: slot 2 carries t ∈ [2, y5], slot 5 carries y2 ≥ 2.01)
  have hstep2 : gamma4fgcy y1 y2 2 y4 2 y6 lmfun ≤ gamma4fgcy y1 y2 2 y4 y5 y6 lmfun := by
    rw [gamma4_rho y1 y2 2 y4 2 y6 lmfun, gamma4_rho y1 y2 2 y4 y5 y6 lmfun]
    exact wkg_mono_slot2 h1l h1h le_rfl h5l h5h h6l h6h h4l h4h (by linarith) h2h le_rfl h2le
      (fun t ht => wkg_deltaY_pos_y5 h1l h1h ht.1 (le_trans ht.2 h5h') h6l h6h' h4l h4h h2l h2h' le_rfl h2le')
      (fun t ht => hQ6 y1 t y6 y4 y2 2 h1l h1h ht.1 (le_trans ht.2 h5h) h6l h6h h4l h4h (by linarith) h2h le_rfl h2le h14)
  -- Step 3: reduce y6 → 2 (via σ01: slot 2 carries t ∈ [2, y6], slot 6 carries y2 ≥ 2.01)
  have hstep3 : gamma4fgcy y1 y2 2 y4 2 2 lmfun ≤ gamma4fgcy y1 y2 2 y4 2 y6 lmfun := by
    rw [gamma4_s01 y1 y2 2 y4 2 2 lmfun, gamma4_s01 y1 y2 2 y4 2 y6 lmfun]
    exact wkg_mono_slot2 h1l h1h le_rfl h6l h6h le_rfl h2le h4l h4h le_rfl h2le (by linarith) h2h
      (fun t ht => wkg_deltaY_pos_y6 h1l h1h ht.1 (le_trans ht.2 h6h') le_rfl h2le' h4l h4h le_rfl h2le' h2l h2h')
      (fun t ht => hQ6 y1 t 2 y4 2 y2 h1l h1h ht.1 (le_trans ht.2 h6h) le_rfl h2le h4l h4h le_rfl h2le (by linarith) h2h h14)
  -- Step 4: reduce y2 → 2.01 (direct: slot 2 carries t ∈ [2.01, y2], so t ≥ 2.01)
  have hstep4 : gamma4fgcy y1 2.01 2 y4 2 2 lmfun ≤ gamma4fgcy y1 y2 2 y4 2 2 lmfun := by
    exact wkg_mono_slot2 h1l h1h (by norm_num) h2l h2h le_rfl h2le h4l h4h le_rfl h2le le_rfl h2le
      (fun t ht => wkg_deltaY_pos_y2 h1l h1h ht.1 (le_trans ht.2 h2h') le_rfl h2le' h4l h4h le_rfl h2le' le_rfl h2le')
      (fun t ht => hQ6 y1 t 2 y4 2 2 h1l h1h (by linarith [ht.1]) (le_trans ht.2 h2h) le_rfl h2le h4l h4h le_rfl h2le le_rfl h2le h14)
  linarith

#print axioms wkg_mono_slot2
#print axioms wkg_reduce_to_face2d

end Wkg2D
end NLI6
end Kepler.Text.TaylorSecond
