/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.SB1008824382 — lane `t11-boxb-compact-f7fix-w1` (emitter lineage: t11-boxb-emitter-w1 -> t11-5546-atan-bracket-w1 fixes, 2026-12-08).

Statement bridge for T11 B-farm `1008824382`: root box, corner descent (167 ≤ deltaX), `taumAtn = taum` at sqrt-args, per-disjunct `disj_ok_*`, `bankP`, `bank_bridge`.
Trust: pure proof terms; no trust-bypassing declarations; no `set_option` beyond `autoImplicit false`.
-/

import Kepler.Text.TaylorSecond.NLI6.T11Pilot.F1008824382
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.Common
import Kepler.Text.TaylorSecond.NLI6.Cover6
import Kepler.Text.LocalAuto1
import Kepler.Text.Gamma4Val

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace SB1008824382

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QR.toQ)

set_option autoImplicit false

/-- The x-space root box for `1008824382`. -/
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

theorem deltaX_ge_167_1008824382 {x1 x2 x3 x4 x5 x6 : ℝ}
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

theorem deltaX_rot2 {x : Fin 6 → ℝ} :
    deltaX (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  unfold deltaX; ring

theorem deltaX_rot3 {x : Fin 6 → ℝ} :
    deltaX (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  unfold deltaX; ring

/-- `taumAtn` at x equals `taum` at the sqrt point (pilot `StmtBridge.taumAtn_sq_eq_taum`, reargued at x directly). -/
theorem taumAtn_sq_eq_sqrt {x : Fin 6 → ℝ}
    (hp : ∀ i : Fin 6, 0 < x i)
    (hd : (0 : ℝ) < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    F1008824382.taumAtn x = taum (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) := by
  have hsq0 : Real.sqrt (x 0) * Real.sqrt (x 0) = x 0 :=
    Real.mul_self_sqrt (le_of_lt (hp ⟨0, by decide⟩))
  have hsq1 : Real.sqrt (x 1) * Real.sqrt (x 1) = x 1 :=
    Real.mul_self_sqrt (le_of_lt (hp ⟨1, by decide⟩))
  have hsq2 : Real.sqrt (x 2) * Real.sqrt (x 2) = x 2 :=
    Real.mul_self_sqrt (le_of_lt (hp ⟨2, by decide⟩))
  have hsq3 : Real.sqrt (x 3) * Real.sqrt (x 3) = x 3 :=
    Real.mul_self_sqrt (le_of_lt (hp ⟨3, by decide⟩))
  have hsq4 : Real.sqrt (x 4) * Real.sqrt (x 4) = x 4 :=
    Real.mul_self_sqrt (le_of_lt (hp ⟨4, by decide⟩))
  have hsq5 : Real.sqrt (x 5) * Real.sqrt (x 5) = x 5 :=
    Real.mul_self_sqrt (le_of_lt (hp ⟨5, by decide⟩))
  have hp1 : (0 : ℝ) < Real.sqrt (4 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := Real.sqrt_pos.mpr (mul_pos (by have h := hp (0 : Fin 6); linarith : (0 : ℝ) < 4 * x 0) hd)
  have hp2 : (0 : ℝ) < Real.sqrt (4 * x 1 * deltaX (x 1) (x 2) (x 0) (x 4) (x 5) (x 3)) := by
    rw [deltaX_rot2]
    exact Real.sqrt_pos.mpr (mul_pos (by have h := hp (1 : Fin 6); linarith : (0 : ℝ) < 4 * x 1) hd)
  have hp3 : (0 : ℝ) < Real.sqrt (4 * x 2 * deltaX (x 2) (x 0) (x 1) (x 5) (x 3) (x 4)) := by
    rw [deltaX_rot3]
    exact Real.sqrt_pos.mpr (mul_pos (by have h := hp (2 : Fin 6); linarith : (0 : ℝ) < 4 * x 2) hd)
  have hd1 : F1008824382.dihAtn1 x = dihY (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) := by
    unfold F1008824382.dihAtn1 dihY dihXf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hsq0, hsq1, hsq2, hsq3, hsq4, hsq5]
    rw [atn2_eq_arctan hp1]
  have hd2 : F1008824382.dihAtn2 x = dihY (Real.sqrt (x 1)) (Real.sqrt (x 2)) (Real.sqrt (x 0)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) (Real.sqrt (x 3)) := by
    unfold F1008824382.dihAtn2 dihY dihXf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hsq0, hsq1, hsq2, hsq3, hsq4, hsq5]
    rw [atn2_eq_arctan hp2, ← deltaX_rot2]
  have hd3 : F1008824382.dihAtn3 x = dihY (Real.sqrt (x 2)) (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 5)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) := by
    unfold F1008824382.dihAtn3 dihY dihXf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hsq0, hsq1, hsq2, hsq3, hsq4, hsq5]
    rw [atn2_eq_arctan hp3, ← deltaX_rot3]
  have hly : ∀ y : ℝ, ((63 : ℝ) / 25 - y) * ((25 : ℝ) / 13) = ly y := by
    intro y; unfold ly; ring
  have hrot2 : deltaX (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := deltaX_rot2
  have hrot3 : deltaX (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) = deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := deltaX_rot3
  unfold F1008824382.taumAtn F1008824382.solAtn F1008824382.lyAtn taum solY lnazim
  rw [hd1, hd2, hd3]
  simp only [hsq0, hsq1, hsq2, hsq3, hsq4, hsq5, hly]

theorem taumAtn_eq_taum_sqrt {x : Fin 6 → ℝ}
    (hp : ∀ i : Fin 6, 0 < x i)
    (hsq : ∀ i : Fin 6, Real.sqrt (x i) * Real.sqrt (x i) = x i)
    (hd : (0 : ℝ) < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    : F1008824382.taumAtn x = taum (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) := by
  have hy1 : (0 : ℝ) < Real.sqrt (x 0) := Real.sqrt_pos.mpr (hp 0)
  have hy2 : (0 : ℝ) < Real.sqrt (x 1) := Real.sqrt_pos.mpr (hp 1)
  have hy3 : (0 : ℝ) < Real.sqrt (x 2) := Real.sqrt_pos.mpr (hp 2)
  have h := taumAtn_sq_eq_sqrt hp hd
  simpa only [hsq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h

/-- Disjunct 0 bridge: `targetFun0 x > 0` implies disjunct 0. -/
def d0 : (Fin 6 → ℝ) → Prop := fun x => taum (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) + (((141 : ℝ) / 200)) * (yOfX (flatTerm2_135x_t11 (((20 : ℝ) / 1) : ℝ) (((4 : ℝ) / 1) : ℝ) (((4 : ℝ) / 1) : ℝ)) (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5))) + ((((3 : ℝ) / 250) : ℝ) + (((1 : ℝ) / 100) : ℝ) * ((((63 : ℝ) / 25) : ℝ) * (2 : ℝ) - Real.sqrt (x 0) - Real.sqrt (x 2))) * (((447 : ℝ) / 100) : ℝ) + yOfX (flatTerm2_126x_t11 (((0 : ℝ) / 1) : ℝ) (((4 : ℝ) / 1) : ℝ) (((4 : ℝ) / 1) : ℝ)) (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) > (((77 : ℝ) / 125) : ℝ)
theorem disj_ok_0 {x : Fin 6 → ℝ} (hx : rootBox.mem x)
    (hpos : 0 < F1008824382.targetFun0 x) : d0 x := by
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
  have hdk : ((167 : ℝ)) ≤ deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := deltaX_ge_167_1008824382 hbl0 hbh0 hbl1 hbh1 hbl2 hbh2 (by have hb := hx ⟨3, by decide⟩; norm_num [rootBox, QR.toQ] at hb; exact le_antisymm hb.1 hb.2 : (4 : ℝ) = x 3) hbl4 hbh4 hbl5 hbh5
  have hdp : (0 : ℝ) < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by linarith
  have hritm := taumAtn_eq_taum_sqrt hp hsq hdp
  unfold F1008824382.targetFun0 at hpos
  rw [hritm] at hpos
  unfold d0
  simp only [hsq, yOfX] at hpos ⊢
  linarith

/-- Disjunct 1 bridge: `targetFun1 x > 0` implies disjunct 1. -/
def d1 : (Fin 6 → ℝ) → Prop := fun x => yOfX (delta135x_t11 (((3969 : ℝ) / 625) : ℝ) (((4 : ℝ) / 1) : ℝ) (((4 : ℝ) / 1) : ℝ)) (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) > (((20 : ℝ) / 1) : ℝ)
theorem disj_ok_1 {x : Fin 6 → ℝ} (hx : rootBox.mem x)
    (hpos : 0 < F1008824382.targetFun1 x) : d1 x := by
  have hp := rootBox_pos hx
  have hsq : ∀ i : Fin 6, Real.sqrt (x i) * Real.sqrt (x i) = x i :=
    fun i => Real.mul_self_sqrt (le_of_lt (hp i))
  unfold F1008824382.targetFun1 at hpos
  unfold d1
  simp only [yOfX, hsq] at hpos ⊢
  linarith

/-- Disjunct 2 bridge: `targetFun2 x > 0` implies disjunct 2. -/
def d2 : (Fin 6 → ℝ) → Prop := fun x => yOfX (delta126x_t11 (((3969 : ℝ) / 625) : ℝ) (((4 : ℝ) / 1) : ℝ) (((4 : ℝ) / 1) : ℝ)) (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) > (((0 : ℝ) / 1) : ℝ)
theorem disj_ok_2 {x : Fin 6 → ℝ} (hx : rootBox.mem x)
    (hpos : 0 < F1008824382.targetFun2 x) : d2 x := by
  have hp := rootBox_pos hx
  have hsq : ∀ i : Fin 6, Real.sqrt (x i) * Real.sqrt (x i) = x i :=
    fun i => Real.mul_self_sqrt (le_of_lt (hp i))
  unfold F1008824382.targetFun2 at hpos
  unfold d2
  simp only [yOfX, hsq] at hpos ⊢
  linarith

/-- The bank statement in x-space (bank ops at sqrt-x args). -/
def bankP : (Fin 6 → ℝ) → Prop := fun x => d0 x ∨ d1 x ∨ d2 x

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

/-- End-to-end bank bridge for T11 `1008824382`. -/
theorem bank_bridge_1008824382
    (hcover : ∀ x : Fin 6 → ℝ, rootBox.mem x → bankP x) :
    mainEstimate_1008824382 := by
  unfold mainEstimate_1008824382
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
  rcases hcover ![ y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6 ] (memVec (by linarith [h1l] : (2 : ℝ) ≤ y1) (by linarith [h1h] : y1 ≤ ((63 : ℝ) / 25)) (by linarith [h2l] : (2 : ℝ) ≤ y2) (by linarith [h2h] : y2 ≤ ((63 : ℝ) / 25)) (by linarith [h3l] : (2 : ℝ) ≤ y3) (by linarith [h3h] : y3 ≤ ((63 : ℝ) / 25)) (by linarith [h4l] : (2 : ℝ) ≤ y4) (by linarith [h4h] : y4 ≤ (2 : ℝ)) (by linarith [h5l] : ((301 : ℝ) / 100) ≤ y5) (by linarith [h5h] : y5 ≤ ((3237 : ℝ) / 1000)) (by linarith [h6l] : ((301 : ℝ) / 100) ≤ y6) (by linarith [h6h] : y6 ≤ ((3237 : ℝ) / 1000))) with hd0 | hd1 | hd2
  · refine Or.inl ?_
    unfold d0 at hd0
    simp only [Kepler.Text.h0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs1, hs2, hs3, hs4, hs5, hs6] at hd0
    try simp only [Kepler.Text.h0]
    norm_num
    linarith
  · refine Or.inr (Or.inl ?_)
    unfold d1 at hd1
    simp only [Kepler.Text.h0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs1, hs2, hs3, hs4, hs5, hs6] at hd1
    try simp only [Kepler.Text.h0]
    norm_num
    linarith
  · refine Or.inr (Or.inr (?_))
    unfold d2 at hd2
    simp only [Kepler.Text.h0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs1, hs2, hs3, hs4, hs5, hs6] at hd2
    try simp only [Kepler.Text.h0]
    norm_num
    linarith


#print axioms bank_bridge_1008824382

end SB1008824382
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
