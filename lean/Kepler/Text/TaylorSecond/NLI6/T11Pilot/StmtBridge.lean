/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.StmtBridge — lane `t11-bfarm-pilot-w1` (2026-11-30).

Statement bridge for T11 7881254908 (`LocalAuto1.mainEstimate_7881254908`,
`main_estimate_ineq.hl:1802`):
  `(∀ x, rootBox.mem x → 0 < targetFun x) → mainEstimate_7881254908`.

Components:
* 32-corner concave-quadratic descent proving `200 ≤ deltaX` on the 5-free-dim
  x-box `[4, 3969/625]^3 × {3969/625} × [8, 90601/10000]^2`;
* `taumAtn_sq_eq_taum`: identifies `taumAtn ![y1*y1, ..., y6*y6]` with
  `taum y1..y6` whenever `0 < yi` and `0 < deltaX`;
* `bank_bridge_7881254908`: exact embedding of the `mainEstimate_7881254908`
  y-box (handling `(2.0 : ℝ)` and `Real.sqrt 8`) into `rootBox`.

Generated whole-file by `gen_t11_modules.py`.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option` beyond `autoImplicit false`.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.Common
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.F7881254908
import Kepler.Text.TaylorSecond.NLI6.Cover6
import Kepler.Text.LocalAuto1

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QR.toQ)

set_option autoImplicit false

/-- The x-space root box for T11 7881254908:
`[4, 3969/625]^3 × {3969/625} × [8, 90601/10000]^2`. -/
def rootBox788 : Box6 where
  lo := ![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(3969 : Int), 624⟩, ⟨(8 : Int), 0⟩, ⟨(8 : Int), 0⟩]
  hi := ![⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(90601 : Int), 9999⟩, ⟨(90601 : Int), 9999⟩]

/-! ## 1. Concave-quadratic 32-corner descent for `200 ≤ deltaX` -/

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
    (hpos : 0 < x4) (h0 : ((4 : ℝ)) ≤ x1) (h1 : x1 ≤ ((3969 : ℝ) / 625)) :
    deltaX ((4 : ℝ)) x2 x3 x4 x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 ∨
    deltaX ((3969 : ℝ) / 625) x2 x3 x4 x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have heq : ∀ t : ℝ, deltaX t x2 x3 x4 x5 x6 =
      (-x4) * t * t + (x4 * (x2 + x3 - x4 + x5 + x6) + x2 * x5 + x3 * x6 - x3 * x5 - x2 * x6) * t +
      (x2 * x5 * (-x2 + x3 + x4 - x5 + x6) + x3 * x6 * (x2 - x3 + x4 + x5 - x6) - x2 * x3 * x4 - x4 * x5 * x6) := by
    intro t; unfold deltaX; ring
  rw [heq ((4 : ℝ)), heq ((3969 : ℝ) / 625), heq x1]
  exact quadMin2 (by linarith) h0 h1

private theorem slot2 (x1 x2 x3 x4 x5 x6 : ℝ)
    (hpos : 0 < x5) (h0 : ((4 : ℝ)) ≤ x2) (h1 : x2 ≤ ((3969 : ℝ) / 625)) :
    deltaX x1 ((4 : ℝ)) x3 x4 x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 ∨
    deltaX x1 ((3969 : ℝ) / 625) x3 x4 x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have heq : ∀ t : ℝ, deltaX x1 t x3 x4 x5 x6 =
      (-x5) * t * t + (x5 * (x1 + x3 + x4 - x5 + x6) + x1 * x4 + x3 * x6 - x3 * x4 - x1 * x6) * t +
      (x1 * x4 * (-x1 + x3 - x4 + x5 + x6) + x3 * x6 * (x1 - x3 + x4 + x5 - x6) - x1 * x3 * x5 - x4 * x5 * x6) := by
    intro t; unfold deltaX; ring
  rw [heq ((4 : ℝ)), heq ((3969 : ℝ) / 625), heq x2]
  exact quadMin2 (by linarith) h0 h1

private theorem slot3 (x1 x2 x3 x4 x5 x6 : ℝ)
    (hpos : 0 < x6) (h0 : ((4 : ℝ)) ≤ x3) (h1 : x3 ≤ ((3969 : ℝ) / 625)) :
    deltaX x1 x2 ((4 : ℝ)) x4 x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 ∨
    deltaX x1 x2 ((3969 : ℝ) / 625) x4 x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have heq : ∀ t : ℝ, deltaX x1 x2 t x4 x5 x6 =
      (-x6) * t * t + (x6 * (x1 + x2 + x4 + x5 - x6) + x1 * x4 + x2 * x5 - x2 * x4 - x1 * x5) * t +
      (x1 * x4 * (-x1 + x2 - x4 + x5 + x6) + x2 * x5 * (x1 - x2 + x4 - x5 + x6) - x1 * x2 * x6 - x4 * x5 * x6) := by
    intro t; unfold deltaX; ring
  rw [heq ((4 : ℝ)), heq ((3969 : ℝ) / 625), heq x3]
  exact quadMin2 (by linarith) h0 h1

private theorem slot5 (x1 x2 x3 x4 x5 x6 : ℝ)
    (hpos : 0 < x2) (h0 : ((8 : ℝ)) ≤ x5) (h1 : x5 ≤ ((90601 : ℝ) / 10000)) :
    deltaX x1 x2 x3 x4 ((8 : ℝ)) x6 ≤ deltaX x1 x2 x3 x4 x5 x6 ∨
    deltaX x1 x2 x3 x4 ((90601 : ℝ) / 10000) x6 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have heq : ∀ t : ℝ, deltaX x1 x2 x3 x4 t x6 =
      (-x2) * t * t + (x2 * (x1 - x2 + x3 + x4 + x6) + x1 * x4 + x3 * x6 - x1 * x3 - x4 * x6) * t +
      (x1 * x4 * (-x1 + x2 + x3 - x4 + x6) + x3 * x6 * (x1 + x2 - x3 + x4 - x6) - x2 * x3 * x4 - x1 * x2 * x6) := by
    intro t; unfold deltaX; ring
  rw [heq ((8 : ℝ)), heq ((90601 : ℝ) / 10000), heq x5]
  exact quadMin2 (by linarith) h0 h1

private theorem slot6 (x1 x2 x3 x4 x5 x6 : ℝ)
    (hpos : 0 < x3) (h0 : ((8 : ℝ)) ≤ x6) (h1 : x6 ≤ ((90601 : ℝ) / 10000)) :
    deltaX x1 x2 x3 x4 x5 ((8 : ℝ)) ≤ deltaX x1 x2 x3 x4 x5 x6 ∨
    deltaX x1 x2 x3 x4 x5 ((90601 : ℝ) / 10000) ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have heq : ∀ t : ℝ, deltaX x1 x2 x3 x4 x5 t =
      (-x3) * t * t + (x3 * (x1 + x2 - x3 + x4 + x5) + x1 * x4 + x2 * x5 - x1 * x2 - x4 * x5) * t +
      (x1 * x4 * (-x1 + x2 + x3 - x4 + x5) + x2 * x5 * (x1 - x2 + x3 + x4 - x5) - x2 * x3 * x4 - x1 * x3 * x5) := by
    intro t; unfold deltaX; ring
  rw [heq ((8 : ℝ)), heq ((90601 : ℝ) / 10000), heq x6]
  exact quadMin2 (by linarith) h0 h1

private theorem c00000 : (200 : ℝ) ≤ deltaX ((4 : ℝ)) ((4 : ℝ)) ((4 : ℝ)) ((3969 : ℝ) / 625) ((8 : ℝ)) ((8 : ℝ)) := by
  unfold deltaX; norm_num
private theorem c00001 : (200 : ℝ) ≤ deltaX ((4 : ℝ)) ((4 : ℝ)) ((4 : ℝ)) ((3969 : ℝ) / 625) ((8 : ℝ)) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem c00010 : (200 : ℝ) ≤ deltaX ((4 : ℝ)) ((4 : ℝ)) ((4 : ℝ)) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((8 : ℝ)) := by
  unfold deltaX; norm_num
private theorem c00011 : (200 : ℝ) ≤ deltaX ((4 : ℝ)) ((4 : ℝ)) ((4 : ℝ)) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem c00100 : (200 : ℝ) ≤ deltaX ((4 : ℝ)) ((4 : ℝ)) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((8 : ℝ)) ((8 : ℝ)) := by
  unfold deltaX; norm_num
private theorem c00101 : (200 : ℝ) ≤ deltaX ((4 : ℝ)) ((4 : ℝ)) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((8 : ℝ)) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem c00110 : (200 : ℝ) ≤ deltaX ((4 : ℝ)) ((4 : ℝ)) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((8 : ℝ)) := by
  unfold deltaX; norm_num
private theorem c00111 : (200 : ℝ) ≤ deltaX ((4 : ℝ)) ((4 : ℝ)) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem c01000 : (200 : ℝ) ≤ deltaX ((4 : ℝ)) ((3969 : ℝ) / 625) ((4 : ℝ)) ((3969 : ℝ) / 625) ((8 : ℝ)) ((8 : ℝ)) := by
  unfold deltaX; norm_num
private theorem c01001 : (200 : ℝ) ≤ deltaX ((4 : ℝ)) ((3969 : ℝ) / 625) ((4 : ℝ)) ((3969 : ℝ) / 625) ((8 : ℝ)) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem c01010 : (200 : ℝ) ≤ deltaX ((4 : ℝ)) ((3969 : ℝ) / 625) ((4 : ℝ)) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((8 : ℝ)) := by
  unfold deltaX; norm_num
private theorem c01011 : (200 : ℝ) ≤ deltaX ((4 : ℝ)) ((3969 : ℝ) / 625) ((4 : ℝ)) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem c01100 : (200 : ℝ) ≤ deltaX ((4 : ℝ)) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((8 : ℝ)) ((8 : ℝ)) := by
  unfold deltaX; norm_num
private theorem c01101 : (200 : ℝ) ≤ deltaX ((4 : ℝ)) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((8 : ℝ)) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem c01110 : (200 : ℝ) ≤ deltaX ((4 : ℝ)) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((8 : ℝ)) := by
  unfold deltaX; norm_num
private theorem c01111 : (200 : ℝ) ≤ deltaX ((4 : ℝ)) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem c10000 : (200 : ℝ) ≤ deltaX ((3969 : ℝ) / 625) ((4 : ℝ)) ((4 : ℝ)) ((3969 : ℝ) / 625) ((8 : ℝ)) ((8 : ℝ)) := by
  unfold deltaX; norm_num
private theorem c10001 : (200 : ℝ) ≤ deltaX ((3969 : ℝ) / 625) ((4 : ℝ)) ((4 : ℝ)) ((3969 : ℝ) / 625) ((8 : ℝ)) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem c10010 : (200 : ℝ) ≤ deltaX ((3969 : ℝ) / 625) ((4 : ℝ)) ((4 : ℝ)) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((8 : ℝ)) := by
  unfold deltaX; norm_num
private theorem c10011 : (200 : ℝ) ≤ deltaX ((3969 : ℝ) / 625) ((4 : ℝ)) ((4 : ℝ)) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem c10100 : (200 : ℝ) ≤ deltaX ((3969 : ℝ) / 625) ((4 : ℝ)) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((8 : ℝ)) ((8 : ℝ)) := by
  unfold deltaX; norm_num
private theorem c10101 : (200 : ℝ) ≤ deltaX ((3969 : ℝ) / 625) ((4 : ℝ)) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((8 : ℝ)) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem c10110 : (200 : ℝ) ≤ deltaX ((3969 : ℝ) / 625) ((4 : ℝ)) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((8 : ℝ)) := by
  unfold deltaX; norm_num
private theorem c10111 : (200 : ℝ) ≤ deltaX ((3969 : ℝ) / 625) ((4 : ℝ)) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem c11000 : (200 : ℝ) ≤ deltaX ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((4 : ℝ)) ((3969 : ℝ) / 625) ((8 : ℝ)) ((8 : ℝ)) := by
  unfold deltaX; norm_num
private theorem c11001 : (200 : ℝ) ≤ deltaX ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((4 : ℝ)) ((3969 : ℝ) / 625) ((8 : ℝ)) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem c11010 : (200 : ℝ) ≤ deltaX ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((4 : ℝ)) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((8 : ℝ)) := by
  unfold deltaX; norm_num
private theorem c11011 : (200 : ℝ) ≤ deltaX ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((4 : ℝ)) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem c11100 : (200 : ℝ) ≤ deltaX ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((8 : ℝ)) ((8 : ℝ)) := by
  unfold deltaX; norm_num
private theorem c11101 : (200 : ℝ) ≤ deltaX ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((8 : ℝ)) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num
private theorem c11110 : (200 : ℝ) ≤ deltaX ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((8 : ℝ)) := by
  unfold deltaX; norm_num
private theorem c11111 : (200 : ℝ) ≤ deltaX ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) ((90601 : ℝ) / 10000) := by
  unfold deltaX; norm_num

theorem deltaX_ge_200_788 {x1 x2 x3 x5 x6 : ℝ}
    (h1l : ((4 : ℝ)) ≤ x1) (h1h : x1 ≤ ((3969 : ℝ) / 625))
    (h2l : ((4 : ℝ)) ≤ x2) (h2h : x2 ≤ ((3969 : ℝ) / 625))
    (h3l : ((4 : ℝ)) ≤ x3) (h3h : x3 ≤ ((3969 : ℝ) / 625))
    (h5l : ((8 : ℝ)) ≤ x5) (h5h : x5 ≤ ((90601 : ℝ) / 10000))
    (h6l : ((8 : ℝ)) ≤ x6) (h6h : x6 ≤ ((90601 : ℝ) / 10000)) :
    (200 : ℝ) ≤ deltaX x1 x2 x3 ((3969 : ℝ) / 625) x5 x6 := by
  rcases slot1 x1 x2 x3 ((3969 : ℝ) / 625) x5 x6 (by norm_num) h1l h1h with hd0 | hd0
  · refine le_trans ?_ hd0
    rcases slot2 ((4 : ℝ)) x2 x3 ((3969 : ℝ) / 625) x5 x6 (by linarith) h2l h2h with hd1 | hd1
    · refine le_trans ?_ hd1
      rcases slot3 ((4 : ℝ)) ((4 : ℝ)) x3 ((3969 : ℝ) / 625) x5 x6 (by linarith) h3l h3h with hd2 | hd2
      · refine le_trans ?_ hd2
        rcases slot5 ((4 : ℝ)) ((4 : ℝ)) ((4 : ℝ)) ((3969 : ℝ) / 625) x5 x6 (by norm_num) h5l h5h with hd3 | hd3
        · refine le_trans ?_ hd3
          rcases slot6 ((4 : ℝ)) ((4 : ℝ)) ((4 : ℝ)) ((3969 : ℝ) / 625) ((8 : ℝ)) x6 (by norm_num) h6l h6h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact c00000
          · refine le_trans ?_ hd4
            exact c00001
        · refine le_trans ?_ hd3
          rcases slot6 ((4 : ℝ)) ((4 : ℝ)) ((4 : ℝ)) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) x6 (by norm_num) h6l h6h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact c00010
          · refine le_trans ?_ hd4
            exact c00011
      · refine le_trans ?_ hd2
        rcases slot5 ((4 : ℝ)) ((4 : ℝ)) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) x5 x6 (by norm_num) h5l h5h with hd3 | hd3
        · refine le_trans ?_ hd3
          rcases slot6 ((4 : ℝ)) ((4 : ℝ)) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((8 : ℝ)) x6 (by norm_num) h6l h6h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact c00100
          · refine le_trans ?_ hd4
            exact c00101
        · refine le_trans ?_ hd3
          rcases slot6 ((4 : ℝ)) ((4 : ℝ)) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) x6 (by norm_num) h6l h6h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact c00110
          · refine le_trans ?_ hd4
            exact c00111
    · refine le_trans ?_ hd1
      rcases slot3 ((4 : ℝ)) ((3969 : ℝ) / 625) x3 ((3969 : ℝ) / 625) x5 x6 (by linarith) h3l h3h with hd2 | hd2
      · refine le_trans ?_ hd2
        rcases slot5 ((4 : ℝ)) ((3969 : ℝ) / 625) ((4 : ℝ)) ((3969 : ℝ) / 625) x5 x6 (by norm_num) h5l h5h with hd3 | hd3
        · refine le_trans ?_ hd3
          rcases slot6 ((4 : ℝ)) ((3969 : ℝ) / 625) ((4 : ℝ)) ((3969 : ℝ) / 625) ((8 : ℝ)) x6 (by norm_num) h6l h6h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact c01000
          · refine le_trans ?_ hd4
            exact c01001
        · refine le_trans ?_ hd3
          rcases slot6 ((4 : ℝ)) ((3969 : ℝ) / 625) ((4 : ℝ)) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) x6 (by norm_num) h6l h6h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact c01010
          · refine le_trans ?_ hd4
            exact c01011
      · refine le_trans ?_ hd2
        rcases slot5 ((4 : ℝ)) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) x5 x6 (by norm_num) h5l h5h with hd3 | hd3
        · refine le_trans ?_ hd3
          rcases slot6 ((4 : ℝ)) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((8 : ℝ)) x6 (by norm_num) h6l h6h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact c01100
          · refine le_trans ?_ hd4
            exact c01101
        · refine le_trans ?_ hd3
          rcases slot6 ((4 : ℝ)) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) x6 (by norm_num) h6l h6h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact c01110
          · refine le_trans ?_ hd4
            exact c01111
  · refine le_trans ?_ hd0
    rcases slot2 ((3969 : ℝ) / 625) x2 x3 ((3969 : ℝ) / 625) x5 x6 (by linarith) h2l h2h with hd1 | hd1
    · refine le_trans ?_ hd1
      rcases slot3 ((3969 : ℝ) / 625) ((4 : ℝ)) x3 ((3969 : ℝ) / 625) x5 x6 (by linarith) h3l h3h with hd2 | hd2
      · refine le_trans ?_ hd2
        rcases slot5 ((3969 : ℝ) / 625) ((4 : ℝ)) ((4 : ℝ)) ((3969 : ℝ) / 625) x5 x6 (by norm_num) h5l h5h with hd3 | hd3
        · refine le_trans ?_ hd3
          rcases slot6 ((3969 : ℝ) / 625) ((4 : ℝ)) ((4 : ℝ)) ((3969 : ℝ) / 625) ((8 : ℝ)) x6 (by norm_num) h6l h6h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact c10000
          · refine le_trans ?_ hd4
            exact c10001
        · refine le_trans ?_ hd3
          rcases slot6 ((3969 : ℝ) / 625) ((4 : ℝ)) ((4 : ℝ)) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) x6 (by norm_num) h6l h6h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact c10010
          · refine le_trans ?_ hd4
            exact c10011
      · refine le_trans ?_ hd2
        rcases slot5 ((3969 : ℝ) / 625) ((4 : ℝ)) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) x5 x6 (by norm_num) h5l h5h with hd3 | hd3
        · refine le_trans ?_ hd3
          rcases slot6 ((3969 : ℝ) / 625) ((4 : ℝ)) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((8 : ℝ)) x6 (by norm_num) h6l h6h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact c10100
          · refine le_trans ?_ hd4
            exact c10101
        · refine le_trans ?_ hd3
          rcases slot6 ((3969 : ℝ) / 625) ((4 : ℝ)) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) x6 (by norm_num) h6l h6h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact c10110
          · refine le_trans ?_ hd4
            exact c10111
    · refine le_trans ?_ hd1
      rcases slot3 ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) x3 ((3969 : ℝ) / 625) x5 x6 (by linarith) h3l h3h with hd2 | hd2
      · refine le_trans ?_ hd2
        rcases slot5 ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((4 : ℝ)) ((3969 : ℝ) / 625) x5 x6 (by norm_num) h5l h5h with hd3 | hd3
        · refine le_trans ?_ hd3
          rcases slot6 ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((4 : ℝ)) ((3969 : ℝ) / 625) ((8 : ℝ)) x6 (by norm_num) h6l h6h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact c11000
          · refine le_trans ?_ hd4
            exact c11001
        · refine le_trans ?_ hd3
          rcases slot6 ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((4 : ℝ)) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) x6 (by norm_num) h6l h6h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact c11010
          · refine le_trans ?_ hd4
            exact c11011
      · refine le_trans ?_ hd2
        rcases slot5 ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) x5 x6 (by norm_num) h5l h5h with hd3 | hd3
        · refine le_trans ?_ hd3
          rcases slot6 ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((8 : ℝ)) x6 (by norm_num) h6l h6h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact c11100
          · refine le_trans ?_ hd4
            exact c11101
        · refine le_trans ?_ hd3
          rcases slot6 ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((3969 : ℝ) / 625) ((90601 : ℝ) / 10000) x6 (by norm_num) h6l h6h with hd4 | hd4
          · refine le_trans ?_ hd4
            exact c11110
          · refine le_trans ?_ hd4
            exact c11111

/-! ## 2. `taumAtn` at squared lengths = `taum` -/

private theorem deltaX_rot2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x2 x3 x1 x5 x6 x4 = deltaX x1 x2 x3 x4 x5 x6 := by
  unfold deltaX; ring

private theorem deltaX_rot3 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x3 x1 x2 x6 x4 x5 = deltaX x1 x2 x3 x4 x5 x6 := by
  unfold deltaX; ring

theorem taumAtn_sq_eq_taum {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    taumAtn ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] =
      taum y1 y2 y3 y4 y5 y6 := by
  have hsq1 : Real.sqrt (y1 * y1) = y1 := Real.sqrt_mul_self (le_of_lt hy1)
  have hsq2 : Real.sqrt (y2 * y2) = y2 := Real.sqrt_mul_self (le_of_lt hy2)
  have hsq3 : Real.sqrt (y3 * y3) = y3 := Real.sqrt_mul_self (le_of_lt hy3)
  have hp1 : 0 < Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hp2 : 0 < Real.sqrt (4 * (y2 * y2) * deltaX (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4)) := by
    rw [deltaX_rot2]; exact Real.sqrt_pos.mpr (by positivity)
  have hp3 : 0 < Real.sqrt (4 * (y3 * y3) * deltaX (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5)) := by
    rw [deltaX_rot3]; exact Real.sqrt_pos.mpr (by positivity)
  have hd1 : dihAtn1 ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] = dihY y1 y2 y3 y4 y5 y6 := by
    unfold dihAtn1 dihY dihXf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [atn2_eq_arctan hp1]
  have hd2 : dihAtn2 ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] = dihY y2 y3 y1 y5 y6 y4 := by
    unfold dihAtn2 dihY dihXf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [atn2_eq_arctan hp2, ← deltaX_rot2]
  have hd3 : dihAtn3 ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] = dihY y3 y1 y2 y6 y4 y5 := by
    unfold dihAtn3 dihY dihXf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [atn2_eq_arctan hp3, ← deltaX_rot3]
  have hly : ∀ y : ℝ, ((63 : ℝ) / 25 - y) * ((25 : ℝ) / 13) = ly y := by
    intro y; unfold ly; ring
  unfold taumAtn solAtn lyAtn taum solY lnazim
  rw [hd1, hd2, hd3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hsq1, hsq2, hsq3, hly]

/-! ## 3. Bank bridge to `mainEstimate_7881254908` -/

/-- End-to-end bank bridge for T11 `7881254908` (`LocalAuto1.lean:1378`,
`main_estimate_ineq.hl:1802`). -/
theorem bank_bridge_7881254908
    (hcover : ∀ x : Fin 6 → ℝ, rootBox788.mem x → 0 < targetFun x) :
    mainEstimate_7881254908 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy2l : (2 : ℝ) ≤ y2 := by linarith
  have hy4 : y4 = (2.52 : ℝ) := le_antisymm h4h h4l
  have hsq8_nonneg : (0 : ℝ) ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
  have h1s_lo : (4 : ℝ) ≤ y1 * y1 := by nlinarith
  have h1s_hi : y1 * y1 ≤ (3969 : ℝ) / 625 := by nlinarith
  have h2s_lo : (4 : ℝ) ≤ y2 * y2 := by nlinarith
  have h2s_hi : y2 * y2 ≤ (3969 : ℝ) / 625 := by nlinarith
  have h3s_lo : (4 : ℝ) ≤ y3 * y3 := by nlinarith
  have h3s_hi : y3 * y3 ≤ (3969 : ℝ) / 625 := by nlinarith
  have h4s_eq : y4 * y4 = (3969 : ℝ) / 625 := by rw [hy4]; norm_num
  have h5s_lo : (8 : ℝ) ≤ y5 * y5 := by
    have hsq : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have h5s_hi : y5 * y5 ≤ (90601 : ℝ) / 10000 := by nlinarith
  have h6s_lo : (8 : ℝ) ≤ y6 * y6 := by
    have hsq : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have h6s_hi : y6 * y6 ≤ (90601 : ℝ) / 10000 := by nlinarith
  have hmem : rootBox788.mem ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] := by
    intro i
    fin_cases i
    · simp only [rootBox788, QR.toQ]; norm_num; exact ⟨h1s_lo, h1s_hi⟩
    · simp only [rootBox788, QR.toQ]; norm_num; exact ⟨h2s_lo, h2s_hi⟩
    · simp only [rootBox788, QR.toQ]; norm_num; exact ⟨h3s_lo, h3s_hi⟩
    · simp only [rootBox788, QR.toQ]; norm_num; exact ⟨le_of_eq h4s_eq.symm, le_of_eq h4s_eq⟩
    · simp only [rootBox788, QR.toQ]; norm_num; exact ⟨h5s_lo, h5s_hi⟩
    · simp only [rootBox788, QR.toQ]; norm_num; exact ⟨h6s_lo, h6s_hi⟩
  have hd200 : (200 : ℝ) ≤ deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    rw [h4s_eq]
    exact deltaX_ge_200_788 h1s_lo h1s_hi h2s_lo h2s_hi h3s_lo h3s_hi h5s_lo h5s_hi h6s_lo h6s_hi
  have hdpos : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by linarith
  have hpos := hcover ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] hmem
  unfold targetFun at hpos
  rw [taumAtn_sq_eq_taum (by linarith) (by linarith) (by linarith) hdpos] at hpos
  linarith

#print axioms deltaX_ge_200_788
#print axioms taumAtn_sq_eq_taum
#print axioms bank_bridge_7881254908

end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
