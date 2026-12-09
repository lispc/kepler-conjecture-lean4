/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Pcert — lane
`t11-has1-wave0-mono-and-111-w1` (2026-12-09).

Five lifted `targetP3d` positivity certificates (decimal literals match the
generated `pos_c_*` corner theorems). Assembled from the 46 mirror-verified
corner covers of `Has1MCert` via `targetP3d_pos_corners`.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1MCert

namespace Kepler.Text.TaylorSecond.NLI6.Has1Family

open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero QR.toQ)
open Kepler.Text.TaylorSecond.NLI6.LP829Family

set_option autoImplicit false
set_option maxRecDepth 20000

theorem mem231 {y1 y2 y3 : ℝ} (hy : rootBox3D.mem ![y1, y2, y3]) :
    rootBox3D.mem ![y2, y3, y1] := by
  intro i
  fin_cases i
  · exact hy 1
  · exact hy 2
  · exact hy 0

theorem mem312 {y1 y2 y3 : ℝ} (hy : rootBox3D.mem ![y1, y2, y3]) :
    rootBox3D.mem ![y3, y1, y2] := by
  intro i
  fin_cases i
  · exact hy 2
  · exact hy 0
  · exact hy 1

private theorem sq_lo9 {q : ℝ} (h : 3.01 ≤ q) : (9.0601 : ℝ) ≤ q * q := by
  nlinarith [h]

private theorem sq_hi370 {q : ℝ} (h0 : 3.01 ≤ q) (h : q ≤ 3.70) : q * q ≤ (13.69 : ℝ) := by
  nlinarith [h0, h]

private theorem sq_sand {q : ℝ} (h0 : 3.01 ≤ q) (h : q ≤ 3.915) : q * q ≤ (15.327225 : ℝ) := by
  nlinarith [h0, h]

private theorem sq_cut2 {q : ℝ} (h : 3.70 ≤ q) : (13.69 : ℝ) ≤ q * q := by
  nlinarith [h]

theorem PcertM1y4 {y1 y2 y3 y5 y6 : ℝ} (hy : rootBox3D.mem ![y1, y2, y3])
    (h5 : 3.01 ≤ y5) (h5h : y5 ≤ 3.70) (h6 : 3.01 ≤ y6) (h6h : y6 ≤ 3.70)
    (t : ℝ) (ht : 3.01 ≤ t) (hth : t ≤ 3.70) :
    0 < targetP3d (t * t) (y5 * y5) (y6 * y6) ![y1, y2, y3] :=
  targetP3d_pos_corners (y := ![y1, y2, y3])
    (a4 := 9.0601) (b4 := 13.69) (a5 := 9.0601) (b5 := 13.69) (a6 := 9.0601) (b6 := 13.69)
    (by norm_num) (by norm_num) (by norm_num)
    (by have h := (hy 0).1; norm_num [rootBox3D, QR.toQ, Matrix.cons_val_zero] at h; exact h)
    ⟨sq_lo9 ht, sq_hi370 ht hth⟩ ⟨sq_lo9 h5, sq_hi370 h5 h5h⟩ ⟨sq_lo9 h6, sq_hi370 h6 h6h⟩
    (pos_c_M1_slot0_0 _ hy) (pos_c_M1_slot0_1 _ hy) (pos_c_M1_slot0_2 _ hy)
    (pos_c_M1_slot0_3 _ hy) (pos_c_M1_slot0_4 _ hy) (pos_c_M1_slot0_5 _ hy)
    (pos_c_M1_slot0_6 _ hy) (pos_c_M1_slot0_7 _ hy)

theorem PcertM1y5 {y1 y2 y3 y4 y6 : ℝ} (hy : rootBox3D.mem ![y1, y2, y3])
    (h4 : 3.01 ≤ y4) (h4h : y4 ≤ 3.70) (h6 : 3.01 ≤ y6) (h6h : y6 ≤ 3.70)
    (t : ℝ) (ht : 3.01 ≤ t) (hth : t ≤ 3.70) :
    0 < targetP3d (t * t) (y6 * y6) (y4 * y4) ![y2, y3, y1] :=
  targetP3d_pos_corners (y := ![y2, y3, y1])
    (a4 := 9.0601) (b4 := 13.69) (a5 := 9.0601) (b5 := 13.69) (a6 := 9.0601) (b6 := 13.69)
    (by norm_num) (by norm_num) (by norm_num)
    (by have h := (mem231 hy 0).1; norm_num [rootBox3D, QR.toQ, Matrix.cons_val_zero] at h; exact h)
    ⟨sq_lo9 ht, sq_hi370 ht hth⟩ ⟨sq_lo9 h6, sq_hi370 h6 h6h⟩ ⟨sq_lo9 h4, sq_hi370 h4 h4h⟩
    (pos_c_M1_slot1_0 _ (mem231 hy)) (pos_c_M1_slot1_1 _ (mem231 hy))
    (pos_c_M1_slot1_2 _ (mem231 hy)) (pos_c_M1_slot1_3 _ (mem231 hy))
    (pos_c_M1_slot1_4 _ (mem231 hy)) (pos_c_M1_slot1_5 _ (mem231 hy))
    (pos_c_M1_slot1_6 _ (mem231 hy)) (pos_c_M1_slot1_7 _ (mem231 hy))

theorem PcertM1y6 {y1 y2 y3 y4 y5 : ℝ} (hy : rootBox3D.mem ![y1, y2, y3])
    (h4 : 3.01 ≤ y4) (h4h : y4 ≤ 3.70) (h5 : 3.01 ≤ y5) (h5h : y5 ≤ 3.70)
    (t : ℝ) (ht : 3.01 ≤ t) (hth : t ≤ 3.70) :
    0 < targetP3d (t * t) (y4 * y4) (y5 * y5) ![y3, y1, y2] :=
  targetP3d_pos_corners (y := ![y3, y1, y2])
    (a4 := 9.0601) (b4 := 13.69) (a5 := 9.0601) (b5 := 13.69) (a6 := 9.0601) (b6 := 13.69)
    (by norm_num) (by norm_num) (by norm_num)
    (by have h := (mem312 hy 0).1; norm_num [rootBox3D, QR.toQ, Matrix.cons_val_zero] at h; exact h)
    ⟨sq_lo9 ht, sq_hi370 ht hth⟩ ⟨sq_lo9 h4, sq_hi370 h4 h4h⟩ ⟨sq_lo9 h5, sq_hi370 h5 h5h⟩
    (pos_c_M1_slot2_0 _ (mem312 hy)) (pos_c_M1_slot2_1 _ (mem312 hy))
    (pos_c_M1_slot2_2 _ (mem312 hy)) (pos_c_M1_slot2_3 _ (mem312 hy))
    (pos_c_M1_slot2_4 _ (mem312 hy)) (pos_c_M1_slot2_5 _ (mem312 hy))
    (pos_c_M1_slot2_6 _ (mem312 hy)) (pos_c_M1_slot2_7 _ (mem312 hy))

theorem PcertM2y4 {y1 y2 y3 y5 y6 : ℝ} (hy : rootBox3D.mem ![y1, y2, y3])
    (h5 : 3.70 ≤ y5) (h5h : y5 ≤ 3.915) (h6 : 3.01 ≤ y6) (h6h : y6 ≤ 3.915)
    (t : ℝ) (ht : 3.01 ≤ t) (hth : t ≤ 3.915) :
    0 < targetP3d (t * t) (y5 * y5) (y6 * y6) ![y1, y2, y3] :=
  targetP3d_pos_corners (y := ![y1, y2, y3])
    (a4 := 9.0601) (b4 := 15.327225) (a5 := 13.69) (b5 := 15.327225)
    (a6 := 9.0601) (b6 := 15.327225)
    (by norm_num) (by norm_num) (by norm_num)
    (by have h := (hy 0).1; norm_num [rootBox3D, QR.toQ, Matrix.cons_val_zero] at h; exact h)
    ⟨sq_lo9 ht, sq_sand ht hth⟩ ⟨sq_cut2 h5, sq_sand (by linarith : (3.01 : ℝ) ≤ y5) h5h⟩ ⟨sq_lo9 h6, sq_sand h6 h6h⟩
    (pos_c_M2_slot0_0 _ hy) (pos_c_M2_slot0_1 _ hy) (pos_c_M2_slot0_2 _ hy)
    (pos_c_M2_slot0_3 _ hy) (pos_c_M2_slot0_4 _ hy) (pos_c_M2_slot0_5 _ hy)
    (pos_c_M2_slot0_6 _ hy) (pos_c_M2_slot0_7 _ hy)

theorem PcertM2y6 {y1 y2 y3 y4 y5 : ℝ} (hy : rootBox3D.mem ![y1, y2, y3])
    (h4 : 3.01 ≤ y4) (h4h : y4 ≤ 3.915) (h5 : 3.70 ≤ y5) (h5h : y5 ≤ 3.915)
    (t : ℝ) (ht : 3.01 ≤ t) (hth : t ≤ 3.915) :
    0 < targetP3d (t * t) (y4 * y4) (y5 * y5) ![y3, y1, y2] :=
  targetP3d_pos_corners (y := ![y3, y1, y2])
    (a4 := 9.0601) (b4 := 15.327225) (a5 := 9.0601) (b5 := 15.327225)
    (a6 := 13.69) (b6 := 15.327225)
    (by norm_num) (by norm_num) (by norm_num)
    (by have h := (mem312 hy 0).1; norm_num [rootBox3D, QR.toQ, Matrix.cons_val_zero] at h; exact h)
    ⟨sq_lo9 ht, sq_sand ht hth⟩ ⟨sq_lo9 h4, sq_sand h4 h4h⟩ ⟨sq_cut2 h5, sq_sand (by linarith : (3.01 : ℝ) ≤ y5) h5h⟩
    (pos_c_M2_slot2_0 _ (mem312 hy)) (pos_c_M2_slot2_1 _ (mem312 hy))
    (pos_c_M2_slot2_2 _ (mem312 hy)) (pos_c_M2_slot2_3 _ (mem312 hy))
    (pos_c_M2_slot2_4 _ (mem312 hy)) (pos_c_M2_slot2_5 _ (mem312 hy))
    (pos_c_M2_slot2_6 _ (mem312 hy)) (pos_c_M2_slot2_7 _ (mem312 hy))

#print axioms PcertM1y4
#print axioms PcertM2y6

end Kepler.Text.TaylorSecond.NLI6.Has1Family
