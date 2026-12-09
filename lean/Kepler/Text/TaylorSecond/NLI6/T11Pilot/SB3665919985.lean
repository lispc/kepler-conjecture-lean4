/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.SB3665919985 — lane `t11-boxb-emitter-w1` (pipeline inherited from t11-fastwin-fleet-w1) (2026-12-01).

Statement bridge for T11 B-farm `3665919985`: root box, corner descent (167 ≤ deltaX), `taumAtn = taum` at sqrt-args, per-disjunct `disj_ok_*`, `bankP`, `bank_bridge`.
Trust: pure proof terms; no trust-bypassing declarations; no `set_option` beyond `autoImplicit false`.
-/

import Kepler.Text.TaylorSecond.NLI6.T11Pilot.F3665919985
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.Common
import Kepler.Text.TaylorSecond.NLI6.Cover6
import Kepler.Text.LocalAuto1
import Kepler.Text.Gamma4Val

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace SB3665919985

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QR.toQ)

set_option autoImplicit false

/-- The x-space root box for `3665919985`. -/
def rootBox : Box6 where
  lo := ![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(90601 : Int), 9999⟩]
  hi := ![⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(4 : Int), 0⟩, ⟨(10478169 : Int), 999999⟩, ⟨(10478169 : Int), 999999⟩]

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

private theorem slot0 (x1 x2 x3 x4 x5 x6 : ℝ)
    (hpos : 0 < x4) (h0 : (4 : ℝ) ≤ x1) (h1 : x1 ≤ ((3969 : ℝ) / 625)) :
    deltaX (4 : ℝ) x2 x3 x4 x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 ∨
    deltaX ((3969 : ℝ) / 625) x2 x3 x4 x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have heq : ∀ t : ℝ, deltaX t x2 x3 x4 x5 x6 =
      (-(1 : ℝ) * x4) * t * t + ((1 : ℝ) * x2 * x4 + (1 : ℝ) * x3 * x4 - (1 : ℝ) * x4 * x4 + (1 : ℝ) * x4 * x5 + (1 : ℝ) * x4 * x6 + (1 : ℝ) * x2 * x5 + (1 : ℝ) * x3 * x6 - (1 : ℝ) * x3 * x5 - (1 : ℝ) * x2 * x6) * t + (-(1 : ℝ) * x2 * x2 * x5 + (1 : ℝ) * x2 * x3 * x5 + (1 : ℝ) * x2 * x4 * x5 - (1 : ℝ) * x2 * x5 * x5 + (1 : ℝ) * x2 * x5 * x6 + (1 : ℝ) * x2 * x3 * x6 - (1 : ℝ) * x3 * x3 * x6 + (1 : ℝ) * x3 * x4 * x6 + (1 : ℝ) * x3 * x5 * x6 - (1 : ℝ) * x3 * x6 * x6 - (1 : ℝ) * x2 * x3 * x4 - (1 : ℝ) * x4 * x5 * x6) := by
    intro t; unfold deltaX; ring
  rw [heq (4 : ℝ), heq ((3969 : ℝ) / 625), heq x1]
  exact quadMin2 (by linarith) h0 h1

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
    (hpos : 0 < x2) (h0 : ((90601 : ℝ) / 10000) ≤ x5) (h1 : x5 ≤ ((10478169 : ℝ) / 1000000)) :
    deltaX x1 x2 x3 x4 ((90601 : ℝ) / 10000) x6 ≤ deltaX x1 x2 x3 x4 x5 x6 ∨
    deltaX x1 x2 x3 x4 ((10478169 : ℝ) / 1000000) x6 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have heq : ∀ t : ℝ, deltaX x1 x2 x3 x4 t x6 =
      (-(1 : ℝ) * x2) * t * t + ((1 : ℝ) * x1 * x4 + (1 : ℝ) * x1 * x2 - (1 : ℝ) * x2 * x2 + (1 : ℝ) * x2 * x3 + (1 : ℝ) * x2 * x4 + (1 : ℝ) * x2 * x6 + (1 : ℝ) * x3 * x6 - (1 : ℝ) * x1 * x3 - (1 : ℝ) * x4 * x6) * t + (-(1 : ℝ) * x1 * x1 * x4 + (1 : ℝ) * x1 * x2 * x4 + (1 : ℝ) * x1 * x3 * x4 - (1 : ℝ) * x1 * x4 * x4 + (1 : ℝ) * x1 * x4 * x6 + (1 : ℝ) * x1 * x3 * x6 + (1 : ℝ) * x2 * x3 * x6 - (1 : ℝ) * x3 * x3 * x6 + (1 : ℝ) * x3 * x4 * x6 - (1 : ℝ) * x3 * x6 * x6 - (1 : ℝ) * x2 * x3 * x4 - (1 : ℝ) * x1 * x2 * x6) := by
    intro t; unfold deltaX; ring
  rw [heq ((90601 : ℝ) / 10000), heq ((10478169 : ℝ) / 1000000), heq x5]
  exact quadMin2 (by linarith) h0 h1

private theorem slot5 (x1 x2 x3 x4 x5 x6 : ℝ)
    (hpos : 0 < x3) (h0 : ((90601 : ℝ) / 10000) ≤ x6) (h1 : x6 ≤ ((10478169 : ℝ) / 1000000)) :
    deltaX x1 x2 x3 x4 x5 ((90601 : ℝ) / 10000) ≤ deltaX x1 x2 x3 x4 x5 x6 ∨
    deltaX x1 x2 x3 x4 x5 ((10478169 : ℝ) / 1000000) ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have heq : ∀ t : ℝ, deltaX x1 x2 x3 x4 x5 t =
      (-(1 : ℝ) * x3) * t * t + ((1 : ℝ) * x1 * x4 + (1 : ℝ) * x2 * x5 + (1 : ℝ) * x1 * x3 + (1 : ℝ) * x2 * x3 - (1 : ℝ) * x3 * x3 + (1 : ℝ) * x3 * x4 + (1 : ℝ) * x3 * x5 - (1 : ℝ) * x1 * x2 - (1 : ℝ) * x4 * x5) * t + (-(1 : ℝ) * x1 * x1 * x4 + (1 : ℝ) * x1 * x2 * x4 + (1 : ℝ) * x1 * x3 * x4 - (1 : ℝ) * x1 * x4 * x4 + (1 : ℝ) * x1 * x4 * x5 + (1 : ℝ) * x1 * x2 * x5 - (1 : ℝ) * x2 * x2 * x5 + (1 : ℝ) * x2 * x3 * x5 + (1 : ℝ) * x2 * x4 * x5 - (1 : ℝ) * x2 * x5 * x5 - (1 : ℝ) * x2 * x3 * x4 - (1 : ℝ) * x1 * x3 * x5) := by
    intro t; unfold deltaX; ring
  rw [heq ((90601 : ℝ) / 10000), heq ((10478169 : ℝ) / 1000000), heq x6]
  exact quadMin2 (by linarith) h0 h1

private theorem corner0 : ((167 : ℝ)) ≤ deltaX (4 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem corner1 : ((167 : ℝ)) ≤ deltaX (4 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) ((90601 : ℝ) / 10000) ((10478169 : ℝ) / 1000000) := by
  unfold deltaX; norm_num
private theorem corner2 : ((167 : ℝ)) ≤ deltaX (4 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) ((10478169 : ℝ) / 1000000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem corner3 : ((167 : ℝ)) ≤ deltaX (4 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) ((10478169 : ℝ) / 1000000) ((10478169 : ℝ) / 1000000) := by
  unfold deltaX; norm_num
private theorem corner4 : ((167 : ℝ)) ≤ deltaX (4 : ℝ) (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem corner5 : ((167 : ℝ)) ≤ deltaX (4 : ℝ) (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) ((90601 : ℝ) / 10000) ((10478169 : ℝ) / 1000000) := by
  unfold deltaX; norm_num
private theorem corner6 : ((167 : ℝ)) ≤ deltaX (4 : ℝ) (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) ((10478169 : ℝ) / 1000000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem corner7 : ((167 : ℝ)) ≤ deltaX (4 : ℝ) (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) ((10478169 : ℝ) / 1000000) ((10478169 : ℝ) / 1000000) := by
  unfold deltaX; norm_num
private theorem corner8 : ((167 : ℝ)) ≤ deltaX (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) (4 : ℝ) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem corner9 : ((167 : ℝ)) ≤ deltaX (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) (4 : ℝ) ((90601 : ℝ) / 10000) ((10478169 : ℝ) / 1000000) := by
  unfold deltaX; norm_num
private theorem corner10 : ((167 : ℝ)) ≤ deltaX (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) (4 : ℝ) ((10478169 : ℝ) / 1000000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem corner11 : ((167 : ℝ)) ≤ deltaX (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) (4 : ℝ) ((10478169 : ℝ) / 1000000) ((10478169 : ℝ) / 1000000) := by
  unfold deltaX; norm_num
private theorem corner12 : ((167 : ℝ)) ≤ deltaX (4 : ℝ) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) (4 : ℝ) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem corner13 : ((167 : ℝ)) ≤ deltaX (4 : ℝ) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) (4 : ℝ) ((90601 : ℝ) / 10000) ((10478169 : ℝ) / 1000000) := by
  unfold deltaX; norm_num
private theorem corner14 : ((167 : ℝ)) ≤ deltaX (4 : ℝ) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) (4 : ℝ) ((10478169 : ℝ) / 1000000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem corner15 : ((167 : ℝ)) ≤ deltaX (4 : ℝ) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) (4 : ℝ) ((10478169 : ℝ) / 1000000) ((10478169 : ℝ) / 1000000) := by
  unfold deltaX; norm_num
private theorem corner16 : ((167 : ℝ)) ≤ deltaX ((3969 : ℝ) / 625) (4 : ℝ) (4 : ℝ) (4 : ℝ) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem corner17 : ((167 : ℝ)) ≤ deltaX ((3969 : ℝ) / 625) (4 : ℝ) (4 : ℝ) (4 : ℝ) ((90601 : ℝ) / 10000) ((10478169 : ℝ) / 1000000) := by
  unfold deltaX; norm_num
private theorem corner18 : ((167 : ℝ)) ≤ deltaX ((3969 : ℝ) / 625) (4 : ℝ) (4 : ℝ) (4 : ℝ) ((10478169 : ℝ) / 1000000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem corner19 : ((167 : ℝ)) ≤ deltaX ((3969 : ℝ) / 625) (4 : ℝ) (4 : ℝ) (4 : ℝ) ((10478169 : ℝ) / 1000000) ((10478169 : ℝ) / 1000000) := by
  unfold deltaX; norm_num
private theorem corner20 : ((167 : ℝ)) ≤ deltaX ((3969 : ℝ) / 625) (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem corner21 : ((167 : ℝ)) ≤ deltaX ((3969 : ℝ) / 625) (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) ((90601 : ℝ) / 10000) ((10478169 : ℝ) / 1000000) := by
  unfold deltaX; norm_num
private theorem corner22 : ((167 : ℝ)) ≤ deltaX ((3969 : ℝ) / 625) (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) ((10478169 : ℝ) / 1000000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem corner23 : ((167 : ℝ)) ≤ deltaX ((3969 : ℝ) / 625) (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) ((10478169 : ℝ) / 1000000) ((10478169 : ℝ) / 1000000) := by
  unfold deltaX; norm_num
private theorem corner24 : ((167 : ℝ)) ≤ deltaX ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) (4 : ℝ) (4 : ℝ) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem corner25 : ((167 : ℝ)) ≤ deltaX ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) (4 : ℝ) (4 : ℝ) ((90601 : ℝ) / 10000) ((10478169 : ℝ) / 1000000) := by
  unfold deltaX; norm_num
private theorem corner26 : ((167 : ℝ)) ≤ deltaX ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) (4 : ℝ) (4 : ℝ) ((10478169 : ℝ) / 1000000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem corner27 : ((167 : ℝ)) ≤ deltaX ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) (4 : ℝ) (4 : ℝ) ((10478169 : ℝ) / 1000000) ((10478169 : ℝ) / 1000000) := by
  unfold deltaX; norm_num
private theorem corner28 : ((167 : ℝ)) ≤ deltaX ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) (4 : ℝ) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem corner29 : ((167 : ℝ)) ≤ deltaX ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) (4 : ℝ) ((90601 : ℝ) / 10000) ((10478169 : ℝ) / 1000000) := by
  unfold deltaX; norm_num
private theorem corner30 : ((167 : ℝ)) ≤ deltaX ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) (4 : ℝ) ((10478169 : ℝ) / 1000000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem corner31 : ((167 : ℝ)) ≤ deltaX ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) (4 : ℝ) ((10478169 : ℝ) / 1000000) ((10478169 : ℝ) / 1000000) := by
  unfold deltaX; norm_num

theorem deltaX_ge_167_3665919985 {x1 x2 x3 x4 x5 x6 : ℝ}
    (h0l : (4 : ℝ) ≤ x1) (h0h : x1 ≤ ((3969 : ℝ) / 625)) (h1l : (4 : ℝ) ≤ x2) (h1h : x2 ≤ ((3969 : ℝ) / 625)) (h2l : (4 : ℝ) ≤ x3) (h2h : x3 ≤ ((3969 : ℝ) / 625)) (h3e : (4 : ℝ) = x4) (h4l : ((90601 : ℝ) / 10000) ≤ x5) (h4h : x5 ≤ ((10478169 : ℝ) / 1000000)) (h5l : ((90601 : ℝ) / 10000) ≤ x6) (h5h : x6 ≤ ((10478169 : ℝ) / 1000000)) :
    ((167 : ℝ)) ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  subst h3e
  rcases slot0 x1 x2 x3 (4 : ℝ) x5 x6 (by norm_num) h0l h0h with hd0 | hd0
  · refine le_trans ?_ hd0
    rcases slot1 (4 : ℝ) x2 x3 (4 : ℝ) x5 x6 (by linarith [h4l, h4h]) h1l h1h with hd1 | hd1
    · refine le_trans ?_ hd1
      rcases slot2 (4 : ℝ) (4 : ℝ) x3 (4 : ℝ) x5 x6 (by linarith [h5l, h5h]) h2l h2h with hd2 | hd2
      · refine le_trans ?_ hd2
        rcases slot4 (4 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) x5 x6 (by norm_num) h4l h4h with hd3 | hd3
        · refine le_trans ?_ hd3
          rcases slot5 (4 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) ((90601 : ℝ) / 10000) x6 (by norm_num) h5l h5h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact corner0
          · refine le_trans ?_ hd4
            exact corner1
        · refine le_trans ?_ hd3
          rcases slot5 (4 : ℝ) (4 : ℝ) (4 : ℝ) (4 : ℝ) ((10478169 : ℝ) / 1000000) x6 (by norm_num) h5l h5h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact corner2
          · refine le_trans ?_ hd4
            exact corner3
      · refine le_trans ?_ hd2
        rcases slot4 (4 : ℝ) (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) x5 x6 (by norm_num) h4l h4h with hd3 | hd3
        · refine le_trans ?_ hd3
          rcases slot5 (4 : ℝ) (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) ((90601 : ℝ) / 10000) x6 (by norm_num) h5l h5h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact corner4
          · refine le_trans ?_ hd4
            exact corner5
        · refine le_trans ?_ hd3
          rcases slot5 (4 : ℝ) (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) ((10478169 : ℝ) / 1000000) x6 (by norm_num) h5l h5h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact corner6
          · refine le_trans ?_ hd4
            exact corner7
    · refine le_trans ?_ hd1
      rcases slot2 (4 : ℝ) ((3969 : ℝ) / 625) x3 (4 : ℝ) x5 x6 (by linarith [h5l, h5h]) h2l h2h with hd2 | hd2
      · refine le_trans ?_ hd2
        rcases slot4 (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) (4 : ℝ) x5 x6 (by norm_num) h4l h4h with hd3 | hd3
        · refine le_trans ?_ hd3
          rcases slot5 (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) (4 : ℝ) ((90601 : ℝ) / 10000) x6 (by norm_num) h5l h5h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact corner8
          · refine le_trans ?_ hd4
            exact corner9
        · refine le_trans ?_ hd3
          rcases slot5 (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) (4 : ℝ) ((10478169 : ℝ) / 1000000) x6 (by norm_num) h5l h5h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact corner10
          · refine le_trans ?_ hd4
            exact corner11
      · refine le_trans ?_ hd2
        rcases slot4 (4 : ℝ) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) (4 : ℝ) x5 x6 (by norm_num) h4l h4h with hd3 | hd3
        · refine le_trans ?_ hd3
          rcases slot5 (4 : ℝ) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) (4 : ℝ) ((90601 : ℝ) / 10000) x6 (by norm_num) h5l h5h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact corner12
          · refine le_trans ?_ hd4
            exact corner13
        · refine le_trans ?_ hd3
          rcases slot5 (4 : ℝ) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) (4 : ℝ) ((10478169 : ℝ) / 1000000) x6 (by norm_num) h5l h5h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact corner14
          · refine le_trans ?_ hd4
            exact corner15
  · refine le_trans ?_ hd0
    rcases slot1 ((3969 : ℝ) / 625) x2 x3 (4 : ℝ) x5 x6 (by linarith [h4l, h4h]) h1l h1h with hd1 | hd1
    · refine le_trans ?_ hd1
      rcases slot2 ((3969 : ℝ) / 625) (4 : ℝ) x3 (4 : ℝ) x5 x6 (by linarith [h5l, h5h]) h2l h2h with hd2 | hd2
      · refine le_trans ?_ hd2
        rcases slot4 ((3969 : ℝ) / 625) (4 : ℝ) (4 : ℝ) (4 : ℝ) x5 x6 (by norm_num) h4l h4h with hd3 | hd3
        · refine le_trans ?_ hd3
          rcases slot5 ((3969 : ℝ) / 625) (4 : ℝ) (4 : ℝ) (4 : ℝ) ((90601 : ℝ) / 10000) x6 (by norm_num) h5l h5h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact corner16
          · refine le_trans ?_ hd4
            exact corner17
        · refine le_trans ?_ hd3
          rcases slot5 ((3969 : ℝ) / 625) (4 : ℝ) (4 : ℝ) (4 : ℝ) ((10478169 : ℝ) / 1000000) x6 (by norm_num) h5l h5h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact corner18
          · refine le_trans ?_ hd4
            exact corner19
      · refine le_trans ?_ hd2
        rcases slot4 ((3969 : ℝ) / 625) (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) x5 x6 (by norm_num) h4l h4h with hd3 | hd3
        · refine le_trans ?_ hd3
          rcases slot5 ((3969 : ℝ) / 625) (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) ((90601 : ℝ) / 10000) x6 (by norm_num) h5l h5h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact corner20
          · refine le_trans ?_ hd4
            exact corner21
        · refine le_trans ?_ hd3
          rcases slot5 ((3969 : ℝ) / 625) (4 : ℝ) ((3969 : ℝ) / 625) (4 : ℝ) ((10478169 : ℝ) / 1000000) x6 (by norm_num) h5l h5h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact corner22
          · refine le_trans ?_ hd4
            exact corner23
    · refine le_trans ?_ hd1
      rcases slot2 ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) x3 (4 : ℝ) x5 x6 (by linarith [h5l, h5h]) h2l h2h with hd2 | hd2
      · refine le_trans ?_ hd2
        rcases slot4 ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) (4 : ℝ) (4 : ℝ) x5 x6 (by norm_num) h4l h4h with hd3 | hd3
        · refine le_trans ?_ hd3
          rcases slot5 ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) (4 : ℝ) (4 : ℝ) ((90601 : ℝ) / 10000) x6 (by norm_num) h5l h5h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact corner24
          · refine le_trans ?_ hd4
            exact corner25
        · refine le_trans ?_ hd3
          rcases slot5 ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) (4 : ℝ) (4 : ℝ) ((10478169 : ℝ) / 1000000) x6 (by norm_num) h5l h5h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact corner26
          · refine le_trans ?_ hd4
            exact corner27
      · refine le_trans ?_ hd2
        rcases slot4 ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) (4 : ℝ) x5 x6 (by norm_num) h4l h4h with hd3 | hd3
        · refine le_trans ?_ hd3
          rcases slot5 ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) (4 : ℝ) ((90601 : ℝ) / 10000) x6 (by norm_num) h5l h5h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact corner28
          · refine le_trans ?_ hd4
            exact corner29
        · refine le_trans ?_ hd3
          rcases slot5 ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) (4 : ℝ) ((10478169 : ℝ) / 1000000) x6 (by norm_num) h5l h5h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact corner30
          · refine le_trans ?_ hd4
            exact corner31

theorem h0v : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
theorem h02 : (2 : ℝ) * h0 * (2 : ℝ) * h0 = 3969 / 625 := by norm_num [h0]
theorem h0sq2 : ((2 : ℝ) * h0) ^ 2 = 3969 / 625 := by norm_num [h0]

private theorem deltaX_rot2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x2 x3 x1 x5 x6 x4 = deltaX x1 x2 x3 x4 x5 x6 := by
  unfold deltaX; ring

private theorem deltaX_rot3 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x3 x1 x2 x6 x4 x5 = deltaX x1 x2 x3 x4 x5 x6 := by
  unfold deltaX; ring

/-- `taumAtn` at x equals `taum` at the sqrt point (pilot `StmtBridge.taumAtn_sq_eq_taum`, reargued at x directly). -/
theorem taumAtn_sq_eq_sqrt {x : Fin 6 → ℝ}
    (hy1 : (0 : ℝ) < Real.sqrt (x 0)) (hy2 : (0 : ℝ) < Real.sqrt (x 1)) (hy3 : (0 : ℝ) < Real.sqrt (x 2))
    (hx3 : (0 : ℝ) ≤ x 3) (hx4 : (0 : ℝ) ≤ x 4) (hx5 : (0 : ℝ) ≤ x 5)
    (hd : (0 : ℝ) < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    F3665919985.taumAtn x = taum (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) := by
  have hsq1 : Real.sqrt (x 0) * Real.sqrt (x 0) = x 0 :=
    Real.mul_self_sqrt (le_of_lt (Real.sqrt_pos.mp hy1))
  have hsq2 : Real.sqrt (x 1) * Real.sqrt (x 1) = x 1 :=
    Real.mul_self_sqrt (le_of_lt (Real.sqrt_pos.mp hy2))
  have hsq3 : Real.sqrt (x 2) * Real.sqrt (x 2) = x 2 :=
    Real.mul_self_sqrt (le_of_lt (Real.sqrt_pos.mp hy3))
  have hx0p : (0 : ℝ) < x 0 := Real.sqrt_pos.mp hy1
  have hx1p : (0 : ℝ) < x 1 := Real.sqrt_pos.mp hy2
  have hx2p : (0 : ℝ) < x 2 := Real.sqrt_pos.mp hy3
  have hsq4 : Real.sqrt (x 3) * Real.sqrt (x 3) = x 3 := Real.mul_self_sqrt hx3
  have hsq5 : Real.sqrt (x 4) * Real.sqrt (x 4) = x 4 := Real.mul_self_sqrt hx4
  have hsq6 : Real.sqrt (x 5) * Real.sqrt (x 5) = x 5 := Real.mul_self_sqrt hx5
  have hp1 : (0 : ℝ) < Real.sqrt (4 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := Real.sqrt_pos.mpr (mul_pos (by linarith [hx0p] : (0 : ℝ) < 4 * x 0) hd)
  have hp2 : (0 : ℝ) < Real.sqrt (4 * x 1 * deltaX (x 1) (x 2) (x 0) (x 4) (x 5) (x 3)) := by
    rw [deltaX_rot2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)]
    exact Real.sqrt_pos.mpr (mul_pos (by linarith [hx1p] : (0 : ℝ) < 4 * x 1) hd)
  have hp3 : (0 : ℝ) < Real.sqrt (4 * x 2 * deltaX (x 2) (x 0) (x 1) (x 5) (x 3) (x 4)) := by
    rw [deltaX_rot3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)]
    exact Real.sqrt_pos.mpr (mul_pos (by linarith [hx2p] : (0 : ℝ) < 4 * x 2) hd)
  have hd1 : F3665919985.dihAtn1 x = dihY (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) := by
    unfold F3665919985.dihAtn1 dihY dihXf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hsq1, hsq2, hsq3, hsq4, hsq5, hsq6]
    rw [atn2_eq_arctan hp1]
  have hd2 : F3665919985.dihAtn2 x = dihY (Real.sqrt (x 1)) (Real.sqrt (x 2)) (Real.sqrt (x 0)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) (Real.sqrt (x 3)) := by
    unfold F3665919985.dihAtn2 dihY dihXf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hsq1, hsq2, hsq3, hsq4, hsq5, hsq6]
    rw [atn2_eq_arctan hp2, deltaX_rot2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)]
  have hd3 : F3665919985.dihAtn3 x = dihY (Real.sqrt (x 2)) (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 5)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) := by
    unfold F3665919985.dihAtn3 dihY dihXf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hsq1, hsq2, hsq3, hsq4, hsq5, hsq6]
    rw [atn2_eq_arctan hp3, deltaX_rot3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)]
  have hly : ∀ y : ℝ, ((63 : ℝ) / 25 - y) * ((25 : ℝ) / 13) = ly y := by
    intro y; unfold ly; ring
  have hrot2 : deltaX (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := deltaX_rot2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  have hrot3 : deltaX (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := deltaX_rot3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  unfold F3665919985.taumAtn F3665919985.solAtn F3665919985.lyAtn taum solY lnazim
  rw [hd1, hd2, hd3]
  simp only [hsq1, hsq2, hsq3, hsq4, hsq5, hsq6, hly]

/-- Disjunct 0 bridge: `targetFun0 x > 0` implies disjunct 0. -/
def d0 : (Fin 6 → ℝ) → Prop := fun x => taum (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) > (0.541 : ℝ)
theorem disj_ok_0 {x : Fin 6 → ℝ} (hx : rootBox.mem x)
    (hpos : 0 < F3665919985.targetFun0 x) : d0 x := by
  have hp := rootBox_pos hx
  have hsq : ∀ i : Fin 6, Real.sqrt (x i) * Real.sqrt (x i) = x i :=
    fun i => Real.mul_self_sqrt (le_of_lt (hp i))
  have hbl0 : (4 : ℝ) ≤ x 0 := by
    have hb := hx ⟨0, by decide⟩
    norm_num [rootBox, QR.toQ] at hb
    exact hb.1
  have hbh0 : x 0 ≤ ((3969 : ℝ) / 625) := by
    have hb := hx ⟨0, by decide⟩
    norm_num [rootBox, QR.toQ] at hb
    exact hb.2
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
  have hbh4 : x 4 ≤ ((10478169 : ℝ) / 1000000) := by
    have hb := hx ⟨4, by decide⟩
    norm_num [rootBox, QR.toQ] at hb
    exact hb.2
  have hbl5 : ((90601 : ℝ) / 10000) ≤ x 5 := by
    have hb := hx ⟨5, by decide⟩
    norm_num [rootBox, QR.toQ] at hb
    exact hb.1
  have hbh5 : x 5 ≤ ((10478169 : ℝ) / 1000000) := by
    have hb := hx ⟨5, by decide⟩
    norm_num [rootBox, QR.toQ] at hb
    exact hb.2
  have hdk : ((167 : ℝ)) ≤ deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := deltaX_ge_167_3665919985 hbl0 hbh0 hbl1 hbh1 hbl2 hbh2 (by have hb := hx ⟨3, by decide⟩; norm_num [rootBox, QR.toQ] at hb; exact le_antisymm hb.1 hb.2 : (4 : ℝ) = x 3) hbl4 hbh4 hbl5 hbh5
  have hdp : (0 : ℝ) < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by linarith
  have hritm := taumAtn_sq_eq_sqrt (Real.sqrt_pos.mpr (hp 0)) (Real.sqrt_pos.mpr (hp 1)) (Real.sqrt_pos.mpr (hp 2)) (le_of_lt (hp 3)) (le_of_lt (hp 4)) (le_of_lt (hp 5)) hdp
  unfold F3665919985.targetFun0 at hpos
  rw [hritm] at hpos
  unfold d0
  linarith

/-- The bank statement in x-space (bank ops at sqrt-x args). -/
def bankP : (Fin 6 → ℝ) → Prop := fun x => d0 x

theorem memVec {y1 y2 y3 y4 y5 y6 : ℝ} (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ ((63 : ℝ) / 25)) (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ ((63 : ℝ) / 25)) (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ ((63 : ℝ) / 25)) (h4l : (2 : ℝ) ≤ y4) (h4h : y4 ≤ (2 : ℝ)) (h5l : ((301 : ℝ) / 100) ≤ y5) (h5h : y5 ≤ ((3237 : ℝ) / 1000)) (h6l : ((301 : ℝ) / 100) ≤ y6) (h6h : y6 ≤ ((3237 : ℝ) / 1000)) :
    rootBox.mem ![ y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6 ] := by
  intro i
  fin_cases i
  · simp only [rootBox, QR.toQ]
    have hlo : (4 : ℝ) ≤ y1 * y1 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ y1 - (2 : ℝ)) (by linarith : (0 : ℝ) ≤ y1 + (2 : ℝ))]
    have hhi : y1 * y1 ≤ ((3969 : ℝ) / 625) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ((63 : ℝ) / 25) - y1) (by linarith : (0 : ℝ) ≤ ((63 : ℝ) / 25) + y1)]
    norm_num
    exact ⟨hlo, hhi⟩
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
  · have hyv : y4 = (2 : ℝ) := le_antisymm h4h h4l
    simp only [rootBox, QR.toQ]
    rw [hyv]
    norm_num
  · simp only [rootBox, QR.toQ]
    have hlo : ((90601 : ℝ) / 10000) ≤ y5 * y5 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ y5 - ((301 : ℝ) / 100)) (by linarith : (0 : ℝ) ≤ y5 + ((301 : ℝ) / 100))]
    have hhi : y5 * y5 ≤ ((10478169 : ℝ) / 1000000) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ((3237 : ℝ) / 1000) - y5) (by linarith : (0 : ℝ) ≤ ((3237 : ℝ) / 1000) + y5)]
    norm_num
    exact ⟨hlo, hhi⟩
  · simp only [rootBox, QR.toQ]
    have hlo : ((90601 : ℝ) / 10000) ≤ y6 * y6 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ y6 - ((301 : ℝ) / 100)) (by linarith : (0 : ℝ) ≤ y6 + ((301 : ℝ) / 100))]
    have hhi : y6 * y6 ≤ ((10478169 : ℝ) / 1000000) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ((3237 : ℝ) / 1000) - y6) (by linarith : (0 : ℝ) ≤ ((3237 : ℝ) / 1000) + y6)]
    norm_num
    exact ⟨hlo, hhi⟩

/-- End-to-end bank bridge for T11 `3665919985`. -/
theorem bank_bridge_3665919985
    (hcover : ∀ x : Fin 6 → ℝ, rootBox.mem x → bankP x) :
    mainEstimate_3665919985 := by
  unfold mainEstimate_3665919985
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  try dsimp only
  have hh0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hs1 : Real.sqrt (y1 * y1) = y1 := Real.sqrt_mul_self (by linarith)
  have hs2 : Real.sqrt (y2 * y2) = y2 := Real.sqrt_mul_self (by linarith)
  have hs3 : Real.sqrt (y3 * y3) = y3 := Real.sqrt_mul_self (by linarith)
  have hyv4 : y4 = (2 : ℝ) := by linarith
  have hs4 : Real.sqrt (y4 * y4) = y4 := by
    rw [hyv4]; norm_num
  have hs5 : Real.sqrt (y5 * y5) = y5 := Real.sqrt_mul_self (by linarith)
  have hs6 : Real.sqrt (y6 * y6) = y6 := Real.sqrt_mul_self (by linarith)
  have hc0 : (0.541 : ℝ) = ((541 : ℝ) / 1000) := by norm_num
  rcases hcover ![ y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6 ] (memVec (by linarith [h1l] : (2 : ℝ) ≤ y1) (by linarith [h1h] : y1 ≤ ((63 : ℝ) / 25)) (by linarith [h2l] : (2 : ℝ) ≤ y2) (by linarith [h2h] : y2 ≤ ((63 : ℝ) / 25)) (by linarith [h3l] : (2 : ℝ) ≤ y3) (by linarith [h3h] : y3 ≤ ((63 : ℝ) / 25)) (by linarith [h4l] : (2 : ℝ) ≤ y4) (by linarith [h4h] : y4 ≤ (2 : ℝ)) (by linarith [h5l] : ((301 : ℝ) / 100) ≤ y5) (by linarith [h5h] : y5 ≤ ((3237 : ℝ) / 1000)) (by linarith [h6l] : ((301 : ℝ) / 100) ≤ y6) (by linarith [h6h] : y6 ≤ ((3237 : ℝ) / 1000))) with h0
  · unfold bankP at h0
    unfold d0 at h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs1, hs2, hs3, hs4, hs5, hs6] at h0
    first | exact h0 | rw [hc0] at h0 ⊢ <;> exact h0


#print axioms bank_bridge_3665919985

end SB3665919985
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
