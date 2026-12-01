/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.SB4821120729 — lane `t11-fastwin-fleet-w1` (2026-12-01).

Statement bridge for T11 B-farm `4821120729`: root box, per-disjunct `disj_ok_*`, `bankP`, `bank_bridge`.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option` beyond `autoImplicit false`.
-/

import Kepler.Text.TaylorSecond.NLI6.T11Pilot.F4821120729
import Kepler.Text.TaylorSecond.NLI6.Cover6
import Kepler.Text.LocalAuto22

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace SB4821120729

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QR.toQ)

set_option autoImplicit false

/-- The x-space root box for `4821120729`. -/
def rootBox : Box6 where
  lo := ![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]
  hi := ![⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(613089 : Int), 39999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]

/-- All coordinates of the root box are nonnegative. -/
theorem rootBox_pos {x : Fin 6 → ℝ} (hx : rootBox.mem x) :
    ∀ i : Fin 6, 0 ≤ x i := by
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
def d0 : (Fin 6 → ℝ) → Prop := fun x => yOfX eulerAX_t11 (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) > (0 : ℝ)
theorem disj_ok_0 {x : Fin 6 → ℝ} (hx : rootBox.mem x)
    (hpos : 0 < F4821120729.targetFun0 x) : d0 x := by
  have hp := rootBox_pos hx
  have hsq : ∀ i : Fin 6, Real.sqrt (x i) * Real.sqrt (x i) = x i :=
    fun i => Real.mul_self_sqrt (hp i)
  unfold F4821120729.targetFun0 at hpos
  unfold d0
  simp only [hsq, yOfX] at hpos ⊢
  linarith

/-- The bank statement in x-space (bank ops at sqrt-x args). -/
def bankP : (Fin 6 → ℝ) → Prop := fun x => d0 x

theorem memVec {y1 y2 y3 y4 y5 y6 : ℝ} (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ ((2 : ℝ) * h0)) (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ ((2 : ℝ) * h0)) (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ ((2 : ℝ) * h0)) (h4l : ((301 : ℝ) / 100) ≤ y4) (h4h : y4 ≤ ((783 : ℝ) / 200)) (h5l : (2 : ℝ) ≤ y5) (h5h : y5 ≤ (2 : ℝ)) (h6l : (2 : ℝ) ≤ y6) (h6h : y6 ≤ (2 : ℝ)) :
    rootBox.mem ![ y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6 ] := by
  have hh0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  intro i
  fin_cases i
  · simp only [rootBox, QR.toQ]
    have hlo : (4 : ℝ) ≤ y1 * y1 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ y1 - (2 : ℝ)) (by linarith : (0 : ℝ) ≤ y1 + (2 : ℝ))]
    rw [hh0] at h1h
    have hhi : y1 * y1 ≤ ((3969 : ℝ) / 625) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ((63 : ℝ) / 25) - y1) (by linarith : (0 : ℝ) ≤ ((63 : ℝ) / 25) + y1)]
    norm_num
    exact ⟨hlo, hhi⟩
  · simp only [rootBox, QR.toQ]
    have hlo : (4 : ℝ) ≤ y2 * y2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ y2 - (2 : ℝ)) (by linarith : (0 : ℝ) ≤ y2 + (2 : ℝ))]
    rw [hh0] at h2h
    have hhi : y2 * y2 ≤ ((3969 : ℝ) / 625) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ((63 : ℝ) / 25) - y2) (by linarith : (0 : ℝ) ≤ ((63 : ℝ) / 25) + y2)]
    norm_num
    exact ⟨hlo, hhi⟩
  · simp only [rootBox, QR.toQ]
    have hlo : (4 : ℝ) ≤ y3 * y3 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ y3 - (2 : ℝ)) (by linarith : (0 : ℝ) ≤ y3 + (2 : ℝ))]
    rw [hh0] at h3h
    have hhi : y3 * y3 ≤ ((3969 : ℝ) / 625) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ((63 : ℝ) / 25) - y3) (by linarith : (0 : ℝ) ≤ ((63 : ℝ) / 25) + y3)]
    norm_num
    exact ⟨hlo, hhi⟩
  · simp only [rootBox, QR.toQ]
    have hlo : ((90601 : ℝ) / 10000) ≤ y4 * y4 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ y4 - ((301 : ℝ) / 100)) (by linarith : (0 : ℝ) ≤ y4 + ((301 : ℝ) / 100))]
    have hhi : y4 * y4 ≤ ((613089 : ℝ) / 40000) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ((783 : ℝ) / 200) - y4) (by linarith : (0 : ℝ) ≤ ((783 : ℝ) / 200) + y4)]
    norm_num
    exact ⟨hlo, hhi⟩
  · have hyv : y5 = (2 : ℝ) := le_antisymm h5h h5l
    simp only [rootBox, QR.toQ]
    rw [hyv]
    norm_num
  · have hyv : y6 = (2 : ℝ) := le_antisymm h6h h6l
    simp only [rootBox, QR.toQ]
    rw [hyv]
    norm_num

/-- End-to-end bank bridge for T11 `4821120729`. -/
theorem bank_bridge_4821120729
    (hcover : ∀ x : Fin 6 → ℝ, rootBox.mem x → bankP x) :
    mainEstimate_4821120729 := by
  unfold mainEstimate_4821120729
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hh0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hs1 : Real.sqrt (y1 * y1) = y1 := Real.sqrt_mul_self (by linarith)
  have hs2 : Real.sqrt (y2 * y2) = y2 := Real.sqrt_mul_self (by linarith)
  have hs3 : Real.sqrt (y3 * y3) = y3 := Real.sqrt_mul_self (by linarith)
  have hs4 : Real.sqrt (y4 * y4) = y4 := Real.sqrt_mul_self (by linarith)
  have hyv5 : y5 = (2 : ℝ) := le_antisymm h5h h5l
  have hs5 : Real.sqrt (y5 * y5) = y5 := by
    rw [hyv5]; norm_num
  have hyv6 : y6 = (2 : ℝ) := le_antisymm h6h h6l
  have hs6 : Real.sqrt (y6 * y6) = y6 := by
    rw [hyv6]; norm_num
  rcases hcover ![ y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6 ] (memVec (by linarith [h1l] : (2 : ℝ) ≤ y1) h1h (by linarith [h2l] : (2 : ℝ) ≤ y2) h2h (by linarith [h3l] : (2 : ℝ) ≤ y3) h3h (by linarith [h4l] : ((301 : ℝ) / 100) ≤ y4) (by linarith [h4h] : y4 ≤ ((783 : ℝ) / 200)) (by linarith [h5l] : (2 : ℝ) ≤ y5) (by linarith [h5h] : y5 ≤ (2 : ℝ)) (by linarith [h6l] : (2 : ℝ) ≤ y6) (by linarith [h6h] : y6 ≤ (2 : ℝ))) with h0
  · unfold bankP at h0
    unfold d0 at h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs1, hs2, hs3, hs4, hs5, hs6] at h0
    exact h0


#print axioms bank_bridge_4821120729

end SB4821120729
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
