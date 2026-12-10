/-
Kepler.Nli.Slim.T11_3665919985 — lane `slim-t11pilot-2b-w1` (2026-12-10).

Compact replacement for T11Pilot whale `3665919985`
(replacing 52 files / 100,913 lines / 1.026 GB `.olean`):
  ∀ y1,y2,y3 ∈ [2, 2.52], y4 = 2, y5,y6 ∈ [3.01, 3.237],
    taum y1 y2 y3 y4 y5 y6 > 0.541.

Proof structure:
1. `BoxBMono.boxB_taum_mono_y5` and `boxB_taum_mono_y6` pin `y5 = y6 = 3.01`
   (reducing 5D → 3D with zero leaves via 5D `BernPoly` `num1 > 0`).
2. `BoxBMono.taum_swap23` reduces to the `Z2` fundamental wedge `y2 ≤ y3`.
3. `T11_3665919985Cert.target3665_pos` closes the 3D wedge in 84 `PackedFuseSymK2T` leaves.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
import Kepler.Nli.Slim.BoxBMono
import Kepler.Nli.Slim.T11_3665919985Cert

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Kepler.Nli.Slim.T11_3665919985

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR.toQ)
open Kepler.Nli.Slim.BoxBMono
open Kepler.Nli.Slim.T11_3665919985Cert

private theorem target3665_eq_taum {y1 y2 y3 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 2 ((301 : ℝ) / 100) ((301 : ℝ) / 100)) :
    target3665 ![y1, y2, y3, 0, 0, 0] =
      taum y1 y2 y3 2 ((301 : ℝ) / 100) ((301 : ℝ) / 100) - (541 : ℝ) / 1000 := by
  set v : Fin 6 → ℝ := ![y1, y2, y3, 0, 0, 0]
  have hv0 : v 0 = y1 := rfl
  have hv1 : v 1 = y2 := rfl
  have hv2 : v 2 = y3 := rfl
  have hdx : f42 v = deltaX (y1 * y1) (y2 * y2) (y3 * y3) ((2 : ℝ) * 2)
      (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) := by
    simp only [f42, f34, f32, f30, f31, f33, f41, f37, f35, f36, f40, f38, f39,
      f22, f23, f24, f25, f26, f27, f29, f17, f16, f19, f18, f21, f20,
      f13, f14, f15, f4, f5, f6, f7, f8, f1, f2, f3, hv0, hv1, hv2, deltaX]
    norm_num; ring
  have hD1 : f49 v = deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) ((2 : ℝ) * 2)
      (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) := by
    simp only [f49, f45, f44, f48, f46, f47, f23, f24, f25, f28, f17, f16,
      f13, f14, f15, f4, f5, f6, f7, f8, f1, f2, f3, hv0, hv1, hv2, deltaX4]
    norm_num; ring
  have hD2 : f55 v = deltaX4 (y2 * y2) (y3 * y3) (y1 * y1)
      (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) ((2 : ℝ) * 2) := by
    simp only [f55, f51, f50, f54, f52, f53, f24, f22, f26, f29, f19, f18,
      f13, f14, f15, f4, f5, f6, f7, f8, f1, f2, f3, hv0, hv1, hv2, deltaX4]
    norm_num; ring
  have hD3 : f61 v = deltaX4 (y3 * y3) (y1 * y1) (y2 * y2)
      (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) ((2 : ℝ) * 2) (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) := by
    simp only [f61, f57, f56, f60, f58, f59, f22, f23, f27, f29, f21, f20,
      f13, f14, f15, f4, f5, f6, f7, f8, f1, f2, f3, hv0, hv1, hv2, deltaX4]
    norm_num; ring
  have hsD : f43 v = Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) ((2 : ℝ) * 2)
      (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) (((301 : ℝ) / 100) * ((301 : ℝ) / 100))) := by
    simp only [f43, hdx]
  have ht1 : f76 v = Real.arctan (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) ((2 : ℝ) * 2)
      (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) (((301 : ℝ) / 100) * ((301 : ℝ) / 100))) *
      (y1 * (2 * f43 v))⁻¹) := by
    simp only [f76, f67, f64, f66, f65, f63, f62, f0, f1, hv0, hD1]
    congr 1; norm_num
  have ht2 : f77 v = Real.arctan (-(deltaX4 (y2 * y2) (y3 * y3) (y1 * y1)
      (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) ((2 : ℝ) * 2)) *
      (y2 * (2 * f43 v))⁻¹) := by
    simp only [f77, f71, f68, f70, f69, f63, f62, f0, f2, hv1, hD2]
    congr 1; norm_num
  have ht3 : f78 v = Real.arctan (-(deltaX4 (y3 * y3) (y1 * y1) (y2 * y2)
      (((301 : ℝ) / 100) * ((301 : ℝ) / 100)) ((2 : ℝ) * 2) (((301 : ℝ) / 100) * ((301 : ℝ) / 100))) *
      (y3 * (2 * f43 v))⁻¹) := by
    simp only [f78, f75, f72, f74, f73, f63, f62, f0, f3, hv2, hD3]
    congr 1; norm_num
  have hcomp := taum_eq_compact hy1 hy2 hy3 hd
  dsimp only at hcomp
  rw [hcomp]
  simp only [target3665, f110, f109, f108, f106, f104, f105, f107, f102, f100, f101, f103,
    f98, f94, f92, f93, f97, f95, f96, f91, f99, f84, f83, f82, f87, f86, f85, f90, f89, f88,
    f80, f79, f81, f62, f12, f11, f10, f9, f1, f2, f3, hv0, hv1, hv2, ht1, ht2, ht3, hsD]
  norm_num; ring

private theorem slice3665_pos {y1 y2 y3 : ℝ}
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ (63 : ℝ) / 25)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ (63 : ℝ) / 25)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ (63 : ℝ) / 25)
    (h23 : y2 ≤ y3) :
    (541 : ℝ) / 1000 < taum y1 y2 y3 2 ((301 : ℝ) / 100) ((301 : ℝ) / 100) := by
  have hd : 0 < deltaY y1 y2 y3 2 ((301 : ℝ) / 100) ((301 : ℝ) / 100) := by
    linarith [boxB_deltaY_gt_144 h1l h1h h2l h2h h3l h3h (le_rfl) (by norm_num) (le_rfl) (by norm_num)]
  have hmem : rootBox3665.mem ![y1, y2, y3, 0, 0, 0] := by
    intro i; fin_cases i
    · simp only [rootBox3665, QR.toQ]; norm_num; exact ⟨h1l, h1h⟩
    · simp only [rootBox3665, QR.toQ]; norm_num; exact ⟨h2l, h2h⟩
    · simp only [rootBox3665, QR.toQ]; norm_num; exact ⟨h3l, h3h⟩
    · simp only [rootBox3665, QR.toQ]; norm_num
    · simp only [rootBox3665, QR.toQ]; norm_num
    · simp only [rootBox3665, QR.toQ]; norm_num
  have hpos := target3665_pos ![y1, y2, y3, 0, 0, 0] hmem h23
  rw [target3665_eq_taum (by linarith) (by linarith) (by linarith) hd] at hpos
  linarith

/-- Pure Standard-Three compact replacement for `mainEstimate_3665919985`. -/
theorem mainEstimate_3665919985_proved : mainEstimate_3665919985 := by
  unfold mainEstimate_3665919985
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy4 : y4 = 2 := le_antisymm h4h h4l
  subst hy4
  have h1h' : y1 ≤ (63 : ℝ) / 25 := by norm_num at h1h ⊢; linarith
  have h2h' : y2 ≤ (63 : ℝ) / 25 := by norm_num at h2h ⊢; linarith
  have h3h' : y3 ≤ (63 : ℝ) / 25 := by norm_num at h3h ⊢; linarith
  have h5l' : (301 : ℝ) / 100 ≤ y5 := by norm_num at h5l ⊢; linarith
  have h5h' : y5 ≤ (3237 : ℝ) / 1000 := by norm_num at h5h ⊢; linarith
  have h6l' : (301 : ℝ) / 100 ≤ y6 := by norm_num at h6l ⊢; linarith
  have h6h' : y6 ≤ (3237 : ℝ) / 1000 := by norm_num at h6h ⊢; linarith
  have hm5 := boxB_taum_mono_y5 h1l h1h' h2l h2h' h3l h3h' h5l' h5h' h6l' h6h'
  have hm6 := boxB_taum_mono_y6 h1l h1h' h2l h2h' h3l h3h' (le_rfl) (by norm_num) h6l' h6h'
  have h3d : (541 : ℝ) / 1000 < taum y1 y2 y3 2 ((301 : ℝ) / 100) ((301 : ℝ) / 100) := by
    rcases le_total y2 y3 with hle | hle
    · exact slice3665_pos h1l h1h' h2l h2h' h3l h3h' hle
    · rw [← taum_swap23 y1 y2 y3 2 ((301 : ℝ) / 100) ((301 : ℝ) / 100)]
      exact slice3665_pos h1l h1h' h3l h3h' h2l h2h' hle
  norm_num
  linarith

#print axioms mainEstimate_3665919985_proved

end Kepler.Nli.Slim.T11_3665919985
