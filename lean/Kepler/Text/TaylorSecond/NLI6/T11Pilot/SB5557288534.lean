/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.SB5557288534 — lane `t11-fastwin-fleet-w1` (2026-12-01).

Statement bridge for T11 B-farm `5557288534`: root box, corner descent (161 ≤ deltaX), `dihAtn1 = dihY` at sqrt-args, per-disjunct `disj_ok_*`, `bankP`, `bank_bridge`.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option` beyond `autoImplicit false`.
-/

import Kepler.Text.TaylorSecond.NLI6.T11Pilot.F5557288534
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.Common
import Kepler.Text.TaylorSecond.NLI6.Cover6
import Kepler.Text.LocalAuto1
import Kepler.Text.Gamma4Val

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace SB5557288534

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QR.toQ)

set_option autoImplicit false

/-- The x-space root box for `5557288534`. -/
def rootBox : Box6 where
  lo := ![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩]
  hi := ![⟨(4 : Int), 0⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(90601 : Int), 9999⟩, ⟨(1089 : Int), 99⟩, ⟨(3969 : Int), 624⟩]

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

/-- Concave-quadratic one-dimensional descent for `deltaX` (pilot `StmtBridge` template, generalized). -/
private theorem quadMin2 {a b c x x0 x1 : ℝ} (ha : a < 0) (h0 : x0 ≤ x) (h1 : x ≤ x1) :
    a * x0 * x0 + b * x0 + c ≤ a * x * x + b * x + c ∨
    a * x1 * x1 + b * x1 + c ≤ a * x * x + b * x + c := by
  by_cases h : 0 ≤ a * (x0 + x1) + b
  · left
    have hfac : (a * x * x + b * x + c) - (a * x0 * x0 + b * x0 + c) =
        (x - x0) * (a * (x + x0) + b) := by ring
    have h2 : 0 ≤ a * (x + x0) + b := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h0) h2]
  · right
    have hfac : (a * x * x + b * x + c) - (a * x1 * x1 + b * x1 + c) =
        (x1 - x) * (-(a * (x + x1) + b)) := by ring
    have h2 : 0 ≤ -(a * (x + x1) + b) := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) h2]

private theorem slot1 (x1 x2 x3 x4 x5 x6 : ℝ)
    (hpos : 0 < x5) (h0 : (4 : ℝ) ≤ x2) (h1 : x2 ≤ ((3969 : ℝ) / 625)) :
    deltaX x1 (4 : ℝ) x3 x4 x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 ∨
    deltaX x1 ((3969 : ℝ) / 625) x3 x4 x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have heq : ∀ t : ℝ, deltaX x1 t x3 x4 x5 x6 =
      (-(1 : ℝ) * x5) * t * t + ((1 : ℝ) * x1 * x4 + (1 : ℝ) * x1 * x5 + (1 : ℝ) * x3 * x5 + (1 : ℝ) * x4 * x5 - (1 : ℝ) * x5 * x5 + (1 : ℝ) * x5 * x6 + (1 : ℝ) * x3 * x6 - (1 : ℝ) * x3 * x4 - (1 : ℝ) * x1 * x6) * t + (-(1 : ℝ) * x1 * x1 * x4 + (1 : ℝ) * x1 * x3 * x4 - (1 : ℝ) * x1 * x4 * x4 + (1 : ℝ) * x1 * x4 * x5 + (1 : ℝ) * x1 * x4 * x6 + (1 : ℝ) * x1 * x3 * x6 - (1 : ℝ) * x3 * x3 * x6 + (1 : ℝ) * x3 * x4 * x6 + (1 : ℝ) * x3 * x5 * x6 - (1 : ℝ) * x3 * x6 * x6 - (1 : ℝ) * x1 * x3 * x5 - (1 : ℝ) * x4 * x5 * x6) := by
    intro t; unfold deltaX; ring
  rw [heq (4 : ℝ), heq ((3969 : ℝ) / 625), heq x2]
  exact quadMin2 (by linarith) h0 h1

private theorem slot2 (x1 x2 x3 x4 x5 x6 : ℝ)
    (hpos : 0 < x6) (h0 : (4 : ℝ) ≤ x3) (h1 : x3 ≤ ((3969 : ℝ) / 625)) :
    deltaX x1 x2 (4 : ℝ) x4 x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 ∨
    deltaX x1 x2 ((3969 : ℝ) / 625) x4 x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have heq : ∀ t : ℝ, deltaX x1 x2 t x4 x5 x6 =
      (-(1 : ℝ) * x6) * t * t + ((1 : ℝ) * x1 * x4 + (1 : ℝ) * x2 * x5 + (1 : ℝ) * x1 * x6 + (1 : ℝ) * x2 * x6 + (1 : ℝ) * x4 * x6 + (1 : ℝ) * x5 * x6 - (1 : ℝ) * x6 * x6 - (1 : ℝ) * x2 * x4 - (1 : ℝ) * x1 * x5) * t + (-(1 : ℝ) * x1 * x1 * x4 + (1 : ℝ) * x1 * x2 * x4 - (1 : ℝ) * x1 * x4 * x4 + (1 : ℝ) * x1 * x4 * x5 + (1 : ℝ) * x1 * x4 * x6 + (1 : ℝ) * x1 * x2 * x5 - (1 : ℝ) * x2 * x2 * x5 + (1 : ℝ) * x2 * x4 * x5 - (1 : ℝ) * x2 * x5 * x5 + (1 : ℝ) * x2 * x5 * x6 - (1 : ℝ) * x1 * x2 * x6 - (1 : ℝ) * x4 * x5 * x6) := by
    intro t; unfold deltaX; ring
  rw [heq (4 : ℝ), heq ((3969 : ℝ) / 625), heq x3]
  exact quadMin2 (by linarith) h0 h1

private theorem slot4 (x1 x2 x3 x4 x5 x6 : ℝ)
    (hpos : 0 < x2) (h0 : ((90601 : ℝ) / 10000) ≤ x5) (h1 : x5 ≤ ((1089 : ℝ) / 100)) :
    deltaX x1 x2 x3 x4 ((90601 : ℝ) / 10000) x6 ≤ deltaX x1 x2 x3 x4 x5 x6 ∨
    deltaX x1 x2 x3 x4 ((1089 : ℝ) / 100) x6 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have heq : ∀ t : ℝ, deltaX x1 x2 x3 x4 t x6 =
      (-(1 : ℝ) * x2) * t * t + ((1 : ℝ) * x1 * x4 + (1 : ℝ) * x1 * x2 - (1 : ℝ) * x2 * x2 + (1 : ℝ) * x2 * x3 + (1 : ℝ) * x2 * x4 + (1 : ℝ) * x2 * x6 + (1 : ℝ) * x3 * x6 - (1 : ℝ) * x1 * x3 - (1 : ℝ) * x4 * x6) * t + (-(1 : ℝ) * x1 * x1 * x4 + (1 : ℝ) * x1 * x2 * x4 + (1 : ℝ) * x1 * x3 * x4 - (1 : ℝ) * x1 * x4 * x4 + (1 : ℝ) * x1 * x4 * x6 + (1 : ℝ) * x1 * x3 * x6 + (1 : ℝ) * x2 * x3 * x6 - (1 : ℝ) * x3 * x3 * x6 + (1 : ℝ) * x3 * x4 * x6 - (1 : ℝ) * x3 * x6 * x6 - (1 : ℝ) * x2 * x3 * x4 - (1 : ℝ) * x1 * x2 * x6) := by
    intro t; unfold deltaX; ring
  rw [heq ((90601 : ℝ) / 10000), heq ((1089 : ℝ) / 100), heq x5]
  exact quadMin2 (by linarith) h0 h1

private theorem slot5 (x1 x2 x3 x4 x5 x6 : ℝ)
    (hpos : 0 < x3) (h0 : (4 : ℝ) ≤ x6) (h1 : x6 ≤ ((3969 : ℝ) / 625)) :
    deltaX x1 x2 x3 x4 x5 (4 : ℝ) ≤ deltaX x1 x2 x3 x4 x5 x6 ∨
    deltaX x1 x2 x3 x4 x5 ((3969 : ℝ) / 625) ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have heq : ∀ t : ℝ, deltaX x1 x2 x3 x4 x5 t =
      (-(1 : ℝ) * x3) * t * t + ((1 : ℝ) * x1 * x4 + (1 : ℝ) * x2 * x5 + (1 : ℝ) * x1 * x3 + (1 : ℝ) * x2 * x3 - (1 : ℝ) * x3 * x3 + (1 : ℝ) * x3 * x4 + (1 : ℝ) * x3 * x5 - (1 : ℝ) * x1 * x2 - (1 : ℝ) * x4 * x5) * t + (-(1 : ℝ) * x1 * x1 * x4 + (1 : ℝ) * x1 * x2 * x4 + (1 : ℝ) * x1 * x3 * x4 - (1 : ℝ) * x1 * x4 * x4 + (1 : ℝ) * x1 * x4 * x5 + (1 : ℝ) * x1 * x2 * x5 - (1 : ℝ) * x2 * x2 * x5 + (1 : ℝ) * x2 * x3 * x5 + (1 : ℝ) * x2 * x4 * x5 - (1 : ℝ) * x2 * x5 * x5 - (1 : ℝ) * x2 * x3 * x4 - (1 : ℝ) * x1 * x3 * x5) := by
    intro t; unfold deltaX; ring
  rw [heq (4 : ℝ), heq ((3969 : ℝ) / 625), heq x6]
  exact quadMin2 (by linarith) h0 h1

private theorem corner0 : ((161 : ℝ)) ≤ deltaX (4 : ℝ) (4 : ℝ) (4 : ℝ) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) (4 : ℝ) := by
  unfold deltaX; norm_num
private theorem corner1 : ((161 : ℝ)) ≤ deltaX (4 : ℝ) (4 : ℝ) (4 : ℝ) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) ((3969 : ℝ) / 625) := by
  unfold deltaX; norm_num
private theorem corner2 : ((161 : ℝ)) ≤ deltaX (4 : ℝ) (4 : ℝ) (4 : ℝ) ((90601 : ℝ) / 10000) ((1089 : ℝ) / 100) (4 : ℝ) := by
  unfold deltaX; norm_num
private theorem corner3 : ((161 : ℝ)) ≤ deltaX (4 : ℝ) (4 : ℝ) (4 : ℝ) ((90601 : ℝ) / 10000) ((1089 : ℝ) / 100) ((3969 : ℝ) / 625) := by
  unfold deltaX; norm_num
private theorem corner4 : ((161 : ℝ)) ≤ deltaX (4 : ℝ) (4 : ℝ) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) (4 : ℝ) := by
  unfold deltaX; norm_num
private theorem corner5 : ((161 : ℝ)) ≤ deltaX (4 : ℝ) (4 : ℝ) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) ((3969 : ℝ) / 625) := by
  unfold deltaX; norm_num
private theorem corner6 : ((161 : ℝ)) ≤ deltaX (4 : ℝ) (4 : ℝ) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((1089 : ℝ) / 100) (4 : ℝ) := by
  unfold deltaX; norm_num
private theorem corner7 : ((161 : ℝ)) ≤ deltaX (4 : ℝ) (4 : ℝ) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((1089 : ℝ) / 100) ((3969 : ℝ) / 625) := by
  unfold deltaX; norm_num
private theorem corner8 : ((161 : ℝ)) ≤ deltaX (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) (4 : ℝ) := by
  unfold deltaX; norm_num
private theorem corner9 : ((161 : ℝ)) ≤ deltaX (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) ((3969 : ℝ) / 625) := by
  unfold deltaX; norm_num
private theorem corner10 : ((161 : ℝ)) ≤ deltaX (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) ((90601 : ℝ) / 10000) ((1089 : ℝ) / 100) (4 : ℝ) := by
  unfold deltaX; norm_num
private theorem corner11 : ((161 : ℝ)) ≤ deltaX (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) ((90601 : ℝ) / 10000) ((1089 : ℝ) / 100) ((3969 : ℝ) / 625) := by
  unfold deltaX; norm_num
private theorem corner12 : ((161 : ℝ)) ≤ deltaX (4 : ℝ) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) (4 : ℝ) := by
  unfold deltaX; norm_num
private theorem corner13 : ((161 : ℝ)) ≤ deltaX (4 : ℝ) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) ((3969 : ℝ) / 625) := by
  unfold deltaX; norm_num
private theorem corner14 : ((161 : ℝ)) ≤ deltaX (4 : ℝ) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((1089 : ℝ) / 100) (4 : ℝ) := by
  unfold deltaX; norm_num
private theorem corner15 : ((161 : ℝ)) ≤ deltaX (4 : ℝ) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((1089 : ℝ) / 100) ((3969 : ℝ) / 625) := by
  unfold deltaX; norm_num

theorem deltaX_ge_161_5557288534 {x1 x2 x3 x4 x5 x6 : ℝ}
    (h0e : (4 : ℝ) = x1) (h1l : (4 : ℝ) ≤ x2) (h1h : x2 ≤ ((3969 : ℝ) / 625)) (h2l : (4 : ℝ) ≤ x3) (h2h : x3 ≤ ((3969 : ℝ) / 625)) (h3e : ((90601 : ℝ) / 10000) = x4) (h4l : ((90601 : ℝ) / 10000) ≤ x5) (h4h : x5 ≤ ((1089 : ℝ) / 100)) (h5l : (4 : ℝ) ≤ x6) (h5h : x6 ≤ ((3969 : ℝ) / 625)) :
    ((161 : ℝ)) ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  subst h0e
  subst h3e
  rcases slot1 (4 : ℝ) x2 x3 ((90601 : ℝ) / 10000) x5 x6 (by linarith [h4l, h4h]) h1l h1h with hd0 | hd0
  · refine le_trans ?_ hd0
    rcases slot2 (4 : ℝ) (4 : ℝ) x3 ((90601 : ℝ) / 10000) x5 x6 (by linarith [h5l, h5h]) h2l h2h with hd1 | hd1
    · refine le_trans ?_ hd1
      rcases slot4 (4 : ℝ) (4 : ℝ) (4 : ℝ) ((90601 : ℝ) / 10000) x5 x6 (by norm_num) h4l h4h with hd2 | hd2
      · refine le_trans ?_ hd2
        rcases slot5 (4 : ℝ) (4 : ℝ) (4 : ℝ) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) x6 (by norm_num) h5l h5h with hd3 | hd3
        · refine le_trans ?_ hd3
          exact corner0
        · refine le_trans ?_ hd3
          exact corner1
      · refine le_trans ?_ hd2
        rcases slot5 (4 : ℝ) (4 : ℝ) (4 : ℝ) ((90601 : ℝ) / 10000) ((1089 : ℝ) / 100) x6 (by norm_num) h5l h5h with hd3 | hd3
        · refine le_trans ?_ hd3
          exact corner2
        · refine le_trans ?_ hd3
          exact corner3
    · refine le_trans ?_ hd1
      rcases slot4 (4 : ℝ) (4 : ℝ) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) x5 x6 (by norm_num) h4l h4h with hd2 | hd2
      · refine le_trans ?_ hd2
        rcases slot5 (4 : ℝ) (4 : ℝ) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) x6 (by norm_num) h5l h5h with hd3 | hd3
        · refine le_trans ?_ hd3
          exact corner4
        · refine le_trans ?_ hd3
          exact corner5
      · refine le_trans ?_ hd2
        rcases slot5 (4 : ℝ) (4 : ℝ) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((1089 : ℝ) / 100) x6 (by norm_num) h5l h5h with hd3 | hd3
        · refine le_trans ?_ hd3
          exact corner6
        · refine le_trans ?_ hd3
          exact corner7
  · refine le_trans ?_ hd0
    rcases slot2 (4 : ℝ) ((3969 : ℝ) / 625) x3 ((90601 : ℝ) / 10000) x5 x6 (by linarith [h5l, h5h]) h2l h2h with hd1 | hd1
    · refine le_trans ?_ hd1
      rcases slot4 (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) ((90601 : ℝ) / 10000) x5 x6 (by norm_num) h4l h4h with hd2 | hd2
      · refine le_trans ?_ hd2
        rcases slot5 (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) x6 (by norm_num) h5l h5h with hd3 | hd3
        · refine le_trans ?_ hd3
          exact corner8
        · refine le_trans ?_ hd3
          exact corner9
      · refine le_trans ?_ hd2
        rcases slot5 (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) ((90601 : ℝ) / 10000) ((1089 : ℝ) / 100) x6 (by norm_num) h5l h5h with hd3 | hd3
        · refine le_trans ?_ hd3
          exact corner10
        · refine le_trans ?_ hd3
          exact corner11
    · refine le_trans ?_ hd1
      rcases slot4 (4 : ℝ) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) x5 x6 (by norm_num) h4l h4h with hd2 | hd2
      · refine le_trans ?_ hd2
        rcases slot5 (4 : ℝ) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) x6 (by norm_num) h5l h5h with hd3 | hd3
        · refine le_trans ?_ hd3
          exact corner12
        · refine le_trans ?_ hd3
          exact corner13
      · refine le_trans ?_ hd2
        rcases slot5 (4 : ℝ) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((1089 : ℝ) / 100) x6 (by norm_num) h5l h5h with hd3 | hd3
        · refine le_trans ?_ hd3
          exact corner14
        · refine le_trans ?_ hd3
          exact corner15

/-- `dihAtn1 x = dihY (sqrt x ...)` (pilot hd1 at x directly). -/
theorem dihAtn1_eq_dihY_sqrt {x : Fin 6 → ℝ}
    (hp : ∀ i : Fin 6, 0 < x i)
    (hd : (0 : ℝ) < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    F5557288534.dihAtn1 x = dihY (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) := by
  have hsq : ∀ i : Fin 6, Real.sqrt (x i) * Real.sqrt (x i) = x i :=
    fun i => Real.mul_self_sqrt (le_of_lt (hp i))
  have hp1 : (0 : ℝ) < Real.sqrt (4 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := Real.sqrt_pos.mpr (mul_pos (by have hx0 := hp 0; linarith [hx0] : (0 : ℝ) < 4 * x 0) hd)
  unfold F5557288534.dihAtn1 dihY dihXf
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsq]
  rw [atn2_eq_arctan hp1]

/-- Disjunct 0 bridge: `targetFun0 x > 0` implies disjunct 0. -/
def d0 : (Fin 6 → ℝ) → Prop := fun x => dihY (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) < (1.7 : ℝ)
theorem disj_ok_0 {x : Fin 6 → ℝ} (hx : rootBox.mem x)
    (hpos : 0 < F5557288534.targetFun0 x) : d0 x := by
  have hp := rootBox_pos hx
  have hsq : ∀ i : Fin 6, Real.sqrt (x i) * Real.sqrt (x i) = x i :=
    fun i => Real.mul_self_sqrt (le_of_lt (hp i))
  have hbl1 : (4 : ℝ) ≤ x 1 := by
    have hb := hx ⟨1, by decide⟩
    norm_num [rootBox, QR.toQ] at hb
    exact hb.1
  have hbh1 : x 1 ≤ ((3969 : ℝ) / 625) := by
    have hb := hx ⟨1, by decide⟩
    norm_num [rootBox, QR.toQ] at hb
    exact hb.2
  have hbl2 : (4 : ℝ) ≤ x 2 := by
    have hb := hx ⟨2, by decide⟩
    norm_num [rootBox, QR.toQ] at hb
    exact hb.1
  have hbh2 : x 2 ≤ ((3969 : ℝ) / 625) := by
    have hb := hx ⟨2, by decide⟩
    norm_num [rootBox, QR.toQ] at hb
    exact hb.2
  have hbl4 : ((90601 : ℝ) / 10000) ≤ x 4 := by
    have hb := hx ⟨4, by decide⟩
    norm_num [rootBox, QR.toQ] at hb
    exact hb.1
  have hbh4 : x 4 ≤ ((1089 : ℝ) / 100) := by
    have hb := hx ⟨4, by decide⟩
    norm_num [rootBox, QR.toQ] at hb
    exact hb.2
  have hbl5 : (4 : ℝ) ≤ x 5 := by
    have hb := hx ⟨5, by decide⟩
    norm_num [rootBox, QR.toQ] at hb
    exact hb.1
  have hbh5 : x 5 ≤ ((3969 : ℝ) / 625) := by
    have hb := hx ⟨5, by decide⟩
    norm_num [rootBox, QR.toQ] at hb
    exact hb.2
  have hdk : ((161 : ℝ)) ≤ deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := deltaX_ge_161_5557288534 (by have hb := hx ⟨0, by decide⟩; norm_num [rootBox, QR.toQ] at hb; exact le_antisymm hb.1 hb.2 : (4 : ℝ) = x 0) hbl1 hbh1 hbl2 hbh2 (by have hb := hx ⟨3, by decide⟩; norm_num [rootBox, QR.toQ] at hb; exact le_antisymm hb.1 hb.2 : ((90601 : ℝ) / 10000) = x 3) hbl4 hbh4 hbl5 hbh5
  have hdp : (0 : ℝ) < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by linarith
  have hridh := dihAtn1_eq_dihY_sqrt hp hdp
  unfold F5557288534.targetFun0 at hpos
  rw [hridh] at hpos
  unfold d0
  linarith

/-- The bank statement in x-space (bank ops at sqrt-x args). -/
def bankP : (Fin 6 → ℝ) → Prop := fun x => d0 x

theorem memVec {y1 y2 y3 y4 y5 y6 : ℝ} (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ (2 : ℝ)) (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ ((63 : ℝ) / 25)) (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ ((63 : ℝ) / 25)) (h4l : ((301 : ℝ) / 100) ≤ y4) (h4h : y4 ≤ ((301 : ℝ) / 100)) (h5l : ((301 : ℝ) / 100) ≤ y5) (h5h : y5 ≤ ((33 : ℝ) / 10)) (h6l : (2 : ℝ) ≤ y6) (h6h : y6 ≤ ((63 : ℝ) / 25)) :
    rootBox.mem ![ y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6 ] := by
  intro i
  fin_cases i
  · have hyv : y1 = (2 : ℝ) := le_antisymm h1h h1l
    simp only [rootBox, QR.toQ]
    rw [hyv]
    norm_num
  · simp only [rootBox, QR.toQ]
    have hlo : (4 : ℝ) ≤ y2 * y2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ y2 - (2 : ℝ)) (by linarith : (0 : ℝ) ≤ y2 + (2 : ℝ))]
    have hhi : y2 * y2 ≤ ((3969 : ℝ) / 625) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ((63 : ℝ) / 25) - y2) (by linarith : (0 : ℝ) ≤ ((63 : ℝ) / 25) + y2)]
    norm_num
    exact ⟨hlo, hhi⟩
  · simp only [rootBox, QR.toQ]
    have hlo : (4 : ℝ) ≤ y3 * y3 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ y3 - (2 : ℝ)) (by linarith : (0 : ℝ) ≤ y3 + (2 : ℝ))]
    have hhi : y3 * y3 ≤ ((3969 : ℝ) / 625) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ((63 : ℝ) / 25) - y3) (by linarith : (0 : ℝ) ≤ ((63 : ℝ) / 25) + y3)]
    norm_num
    exact ⟨hlo, hhi⟩
  · have hyv : y4 = ((301 : ℝ) / 100) := le_antisymm h4h h4l
    simp only [rootBox, QR.toQ]
    rw [hyv]
    norm_num
  · simp only [rootBox, QR.toQ]
    have hlo : ((90601 : ℝ) / 10000) ≤ y5 * y5 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ y5 - ((301 : ℝ) / 100)) (by linarith : (0 : ℝ) ≤ y5 + ((301 : ℝ) / 100))]
    have hhi : y5 * y5 ≤ ((1089 : ℝ) / 100) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ((33 : ℝ) / 10) - y5) (by linarith : (0 : ℝ) ≤ ((33 : ℝ) / 10) + y5)]
    norm_num
    exact ⟨hlo, hhi⟩
  · simp only [rootBox, QR.toQ]
    have hlo : (4 : ℝ) ≤ y6 * y6 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ y6 - (2 : ℝ)) (by linarith : (0 : ℝ) ≤ y6 + (2 : ℝ))]
    have hhi : y6 * y6 ≤ ((3969 : ℝ) / 625) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ((63 : ℝ) / 25) - y6) (by linarith : (0 : ℝ) ≤ ((63 : ℝ) / 25) + y6)]
    norm_num
    exact ⟨hlo, hhi⟩

/-- End-to-end bank bridge for T11 `5557288534`. -/
theorem bank_bridge_5557288534
    (hcover : ∀ x : Fin 6 → ℝ, rootBox.mem x → bankP x) :
    mainEstimate_5557288534 := by
  unfold mainEstimate_5557288534
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hh0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hyv1 : y1 = (2 : ℝ) := by linarith
  have hs1 : Real.sqrt (y1 * y1) = y1 := by
    rw [hyv1]; norm_num
  have hs2 : Real.sqrt (y2 * y2) = y2 := Real.sqrt_mul_self (by linarith)
  have hs3 : Real.sqrt (y3 * y3) = y3 := Real.sqrt_mul_self (by linarith)
  have hyv4 : y4 = ((301 : ℝ) / 100) := by linarith
  have hs4 : Real.sqrt (y4 * y4) = y4 := by
    rw [hyv4]; norm_num
  have hs5 : Real.sqrt (y5 * y5) = y5 := Real.sqrt_mul_self (by linarith)
  have hs6 : Real.sqrt (y6 * y6) = y6 := Real.sqrt_mul_self (by linarith)
  have hc0 : (1.7 : ℝ) = ((17 : ℝ) / 10) := by norm_num
  rcases hcover ![ y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6 ] (memVec (by linarith [h1l] : (2 : ℝ) ≤ y1) (by linarith [h1h] : y1 ≤ (2 : ℝ)) (by linarith [h2l] : (2 : ℝ) ≤ y2) (by linarith [h2h] : y2 ≤ ((63 : ℝ) / 25)) (by linarith [h3l] : (2 : ℝ) ≤ y3) (by linarith [h3h] : y3 ≤ ((63 : ℝ) / 25)) (by linarith [h4l] : ((301 : ℝ) / 100) ≤ y4) (by linarith [h4h] : y4 ≤ ((301 : ℝ) / 100)) (by linarith [h5l] : ((301 : ℝ) / 100) ≤ y5) (by linarith [h5h] : y5 ≤ ((33 : ℝ) / 10)) (by linarith [h6l] : (2 : ℝ) ≤ y6) (by linarith [h6h] : y6 ≤ ((63 : ℝ) / 25))) with h0
  · unfold bankP at h0
    unfold d0 at h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs1, hs2, hs3, hs4, hs5, hs6] at h0
    first | exact h0 | rw [hc0] at h0 ⊢ <;> exact h0


#print axioms bank_bridge_5557288534

end SB5557288534
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
