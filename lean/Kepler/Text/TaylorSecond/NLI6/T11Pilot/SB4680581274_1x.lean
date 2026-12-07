/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.SB4680581274_1x — lane `t11-cayley-geom-land-w1` (2026-12-01).

Statement bridge for T11 B-farm `4680581274_1x`: root box, per-disjunct `disj_ok_*`, `bankP`, `bank_bridge`.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option` beyond `autoImplicit false`.
-/

import Kepler.Text.TaylorSecond.NLI6.T11Pilot.F4680581274_1x
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.Common
import Kepler.Text.TaylorSecond.NLI6.Cover6
import Kepler.Text.LocalAuto1

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace SB4680581274_1x

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QR.toQ)

set_option autoImplicit false

/-- The x-space root box for `4680581274_1x`. -/
def rootBox : Box6 where
  lo := ![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]
  hi := ![⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(2505889 : Int), 249999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]

/-- All coordinates of the root box are nonnegative. -/
theorem rootBox_pos {x : Fin 6 → ℝ} (hx : rootBox.mem x) :
    ∀ i : Fin 6, 0 < x i := by
  intro i
  fin_cases i
  · have hb := hx ⟨0, by decide⟩
    norm_num [rootBox, QR.toQ] at hb ⊢
    linarith
  · have hb := hx ⟨1, by decide⟩
    norm_num [rootBox, QR.toQ] at hb ⊢
    linarith
  · have hb := hx ⟨2, by decide⟩
    norm_num [rootBox, QR.toQ] at hb ⊢
    linarith
  · have hb := hx ⟨3, by decide⟩
    norm_num [rootBox, QR.toQ] at hb ⊢
    linarith
  · have hb := hx ⟨4, by decide⟩
    norm_num [rootBox, QR.toQ] at hb ⊢
    linarith
  · have hb := hx ⟨5, by decide⟩
    norm_num [rootBox, QR.toQ] at hb ⊢
    linarith

/-- Disjunct 0 bridge: `targetFun0 x > 0` implies disjunct 0. -/
def d0 : (Fin 6 → ℝ) → Prop := fun x => taudX_t11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > (((-7 : ℝ) / 250))
theorem disj_ok_0 {x : Fin 6 → ℝ} (hx : rootBox.mem x)
    (hpos : 0 < F4680581274_1x.targetFun0 x) : d0 x := by
  unfold F4680581274_1x.targetFun0 at hpos
  unfold d0
  linarith

/-- Disjunct 1 bridge: `targetFun1 x > 0` implies disjunct 1. -/
def d1 : (Fin 6 → ℝ) → Prop := fun x => deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) < ((10 : ℝ))
theorem disj_ok_1 {x : Fin 6 → ℝ} (hx : rootBox.mem x)
    (hpos : 0 < F4680581274_1x.targetFun1 x) : d1 x := by
  unfold F4680581274_1x.targetFun1 at hpos
  unfold d1
  linarith

/-- The bank statement in x-space (bank ops at sqrt-x args). -/
def bankP : (Fin 6 → ℝ) → Prop := fun x => d0 x ∨ d1 x

theorem memVec {x1 x2 x3 x4 x5 x6 : ℝ} (h1l : (4 : ℝ) ≤ x1) (h1h : x1 ≤ ((3969 : ℝ) / 625)) (h2l : (4 : ℝ) ≤ x2) (h2h : x2 ≤ ((3969 : ℝ) / 625)) (h3l : (4 : ℝ) ≤ x3) (h3h : x3 ≤ ((3969 : ℝ) / 625)) (h4l : ((90601 : ℝ) / 10000) ≤ x4) (h4h : x4 ≤ ((2505889 : ℝ) / 250000)) (h5l : (4 : ℝ) ≤ x5) (h5h : x5 ≤ (4 : ℝ)) (h6l : (4 : ℝ) ≤ x6) (h6h : x6 ≤ (4 : ℝ)) :
    rootBox.mem ![ x1, x2, x3, x4, x5, x6 ] := by
  intro i
  fin_cases i
  · simp only [rootBox, QR.toQ]
    norm_num
    exact ⟨h1l, h1h⟩
  · simp only [rootBox, QR.toQ]
    norm_num
    exact ⟨h2l, h2h⟩
  · simp only [rootBox, QR.toQ]
    norm_num
    exact ⟨h3l, h3h⟩
  · simp only [rootBox, QR.toQ]
    norm_num
    exact ⟨h4l, h4h⟩
  · simp only [rootBox, QR.toQ]
    norm_num
    exact ⟨h5l, h5h⟩
  · simp only [rootBox, QR.toQ]
    norm_num
    exact ⟨h6l, h6h⟩

/-- End-to-end bank bridge for T11 `4680581274_1x`. -/
theorem bank_bridge_4680581274_1x
    (hcover : ∀ x : Fin 6 → ℝ, rootBox.mem x → bankP x) :
    mainEstimate_4680581274_1x := by
  unfold mainEstimate_4680581274_1x
  intro x1 x2 x3 x4 x5 x6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have conv_h0sq : ((2 : ℝ) * h0) ^ 2 = (3969 : ℝ) / 625 := by norm_num [h0]
  have conv_301sq : (3.01 : ℝ) ^ 2 = (90601 : ℝ) / 10000 := by norm_num
  have conv_166sq : (3.166 : ℝ) * (3.166 : ℝ) = (2505889 : ℝ) / 250000 := by norm_num
  rcases hcover ![ x1, x2, x3, x4, x5, x6 ] (memVec (by linarith [h1l] : (4 : ℝ) ≤ x1) (by linarith [conv_h0sq, h1h] : x1 ≤ ((3969 : ℝ) / 625)) (by linarith [h2l] : (4 : ℝ) ≤ x2) (by linarith [conv_h0sq, h2h] : x2 ≤ ((3969 : ℝ) / 625)) (by linarith [h3l] : (4 : ℝ) ≤ x3) (by linarith [conv_h0sq, h3h] : x3 ≤ ((3969 : ℝ) / 625)) (by linarith [conv_301sq, h4l] : ((90601 : ℝ) / 10000) ≤ x4) (by linarith [conv_166sq, h4h] : x4 ≤ ((2505889 : ℝ) / 250000)) (by linarith [h5l] : (4 : ℝ) ≤ x5) (by linarith [h5h] : x5 ≤ (4 : ℝ)) (by linarith [h6l] : (4 : ℝ) ≤ x6) (by linarith [h6h] : x6 ≤ (4 : ℝ))) with h0 | h1
  · unfold d0 at h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
    exact Or.inl (by linarith [h0])
  · unfold d1 at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
    exact Or.inr ( (by linarith [h1]))


#print axioms bank_bridge_4680581274_1x

end SB4680581274_1x
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
