/-
Kepler.Text.TaylorSecond.NLI6.T11Pilot.SB6762190381 — lane `t11-cayley-geom-land-w1` (2026-12-01).

Statement bridge for T11 B-farm `6762190381`: root box, `taumAtn = taum` at sqrt-args, per-disjunct `disj_ok_*`, `bankP`, `bank_bridge`.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option` beyond `autoImplicit false`.
-/

import Kepler.Text.TaylorSecond.NLI6.T11Pilot.F6762190381
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.Common
import Kepler.Text.TaylorSecond.NLI6.Cover6
import Kepler.Text.LocalAuto1
import Kepler.Text.Gamma4Val

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace SB6762190381

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QR.toQ)

set_option autoImplicit false

/-- The x-space root box for `6762190381`. -/
def rootBox : Box6 where
  lo := ![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]
  hi := ![⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(613089 : Int), 39999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]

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

theorem h0v : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
theorem h02 : (2 : ℝ) * h0 * (2 : ℝ) * h0 = 3969 / 625 := by norm_num [h0]
theorem h0sq2 : ((2 : ℝ) * h0) ^ 2 = 3969 / 625 := by norm_num [h0]

/-- `deltaX` rotation lemmas (leg-square permutations). -/
private theorem deltaX_rot2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x2 x3 x1 x5 x6 x4 = deltaX x1 x2 x3 x4 x5 x6 := by
  unfold deltaX; ring

private theorem deltaX_rot3 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x3 x1 x2 x6 x4 x5 = deltaX x1 x2 x3 x4 x5 x6 := by
  unfold deltaX; ring

/-- `taumAtn` at x equals `taum` at the sqrt point (pilot `StmtBridge`). -/
theorem taumAtn_sq_eq_sqrt {x : Fin 6 → ℝ}
    (hp : ∀ i : Fin 6, 0 < x i)
    (hsq : ∀ i : Fin 6, Real.sqrt (x i) * Real.sqrt (x i) = x i)
    (hd : (0 : ℝ) < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    F6762190381.taumAtn x = taum (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) := by
  have hx0p : (0 : ℝ) < x 0 := hp ⟨0, by decide⟩
  have hx1p : (0 : ℝ) < x 1 := hp ⟨1, by decide⟩
  have hx2p : (0 : ℝ) < x 2 := hp ⟨2, by decide⟩
  have hp1 : (0 : ℝ) < Real.sqrt (4 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith : (0 : ℝ) < 4 * x 0) hd)
  have hp2 : (0 : ℝ) < Real.sqrt (4 * x 1 * deltaX (x 1) (x 2) (x 0) (x 4) (x 5) (x 3)) := by
    rw [deltaX_rot2]
    exact Real.sqrt_pos.mpr (mul_pos (by linarith : (0 : ℝ) < 4 * x 1) hd)
  have hp3 : (0 : ℝ) < Real.sqrt (4 * x 2 * deltaX (x 2) (x 0) (x 1) (x 5) (x 3) (x 4)) := by
    rw [deltaX_rot3]
    exact Real.sqrt_pos.mpr (mul_pos (by linarith : (0 : ℝ) < 4 * x 2) hd)
  have hd1 : F6762190381.dihAtn1 x = dihY (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) := by
    unfold F6762190381.dihAtn1 dihY dihXf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsq]
    rw [atn2_eq_arctan hp1]
  have hd2 : F6762190381.dihAtn2 x = dihY (Real.sqrt (x 1)) (Real.sqrt (x 2)) (Real.sqrt (x 0)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) (Real.sqrt (x 3)) := by
    unfold F6762190381.dihAtn2 dihY dihXf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsq]
    rw [atn2_eq_arctan hp2, ← deltaX_rot2]
  have hd3 : F6762190381.dihAtn3 x = dihY (Real.sqrt (x 2)) (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 5)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) := by
    unfold F6762190381.dihAtn3 dihY dihXf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsq]
    rw [atn2_eq_arctan hp3, ← deltaX_rot3]
  have hly : ∀ y : ℝ, ((63 : ℝ) / 25 - y) * ((25 : ℝ) / 13) = ly y := by
    intro y; unfold ly; ring
  unfold F6762190381.taumAtn F6762190381.solAtn F6762190381.lyAtn taum solY lnazim
  rw [hd1, hd2, hd3]
  simp only [hsq, hly]

/-- Disjunct 0 bridge: `targetFun0 x > 0` implies disjunct 0. -/
def d0 : (Fin 6 → ℝ) → Prop := fun x => deltaY (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) < ((200 : ℝ))
theorem disj_ok_0 {x : Fin 6 → ℝ} (hx : rootBox.mem x)
    (hpos : 0 < F6762190381.targetFun0 x) : d0 x := by
  have hp := rootBox_pos hx
  have hsq : ∀ i : Fin 6, Real.sqrt (x i) * Real.sqrt (x i) = x i :=
    fun i => Real.mul_self_sqrt (le_of_lt (hp i))
  unfold F6762190381.targetFun0 at hpos
  unfold d0
  simp only [deltaY, hsq] at hpos ⊢
  linarith

/-- Disjunct 1 bridge: `targetFun1 x > 0` implies disjunct 1. -/
def d1 : (Fin 6 → ℝ) → Prop := fun x => taum (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2)) (Real.sqrt (x 3)) (Real.sqrt (x 4)) (Real.sqrt (x 5)) > ((0 : ℝ))
theorem disj_ok_1 {x : Fin 6 → ℝ} (hx : rootBox.mem x)
    (hd : (0 : ℝ) < deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hpos : 0 < F6762190381.targetFun1 x) : d1 x := by
  have hp := rootBox_pos hx
  have hsq : ∀ i : Fin 6, Real.sqrt (x i) * Real.sqrt (x i) = x i :=
    fun i => Real.mul_self_sqrt (le_of_lt (hp i))
  have hritm := taumAtn_sq_eq_sqrt hp hsq hd
  unfold F6762190381.targetFun1 at hpos
  rw [hritm] at hpos
  unfold d1
  linarith

/-- The bank statement in x-space (bank ops at sqrt-x args). -/
def bankP : (Fin 6 → ℝ) → Prop := fun x => d0 x ∨ d1 x

theorem memVec {y1 y2 y3 y4 y5 y6 : ℝ} (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ ((63 : ℝ) / 25)) (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ ((63 : ℝ) / 25)) (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ ((63 : ℝ) / 25)) (h4l : ((301 : ℝ) / 100) ≤ y4) (h4h : y4 ≤ ((783 : ℝ) / 200)) (h5l : (2 : ℝ) ≤ y5) (h5h : y5 ≤ (2 : ℝ)) (h6l : (2 : ℝ) ≤ y6) (h6h : y6 ≤ (2 : ℝ)) :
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

/-- End-to-end bank bridge for T11 `6762190381`. -/
theorem bank_bridge_6762190381
    (hcover : ∀ x : Fin 6 → ℝ, rootBox.mem x → bankP x) :
    mainEstimate_6762190381 := by
  unfold mainEstimate_6762190381
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hh0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hs1 : Real.sqrt (y1 * y1) = y1 := Real.sqrt_mul_self (by linarith)
  have hs2 : Real.sqrt (y2 * y2) = y2 := Real.sqrt_mul_self (by linarith)
  have hs3 : Real.sqrt (y3 * y3) = y3 := Real.sqrt_mul_self (by linarith)
  have hs4 : Real.sqrt (y4 * y4) = y4 := Real.sqrt_mul_self (by linarith)
  have hyv5 : y5 = (2 : ℝ) := by linarith
  have hs5 : Real.sqrt (y5 * y5) = y5 := by
    rw [hyv5]; norm_num
  have hyv6 : y6 = (2 : ℝ) := by linarith
  have hs6 : Real.sqrt (y6 * y6) = y6 := by
    rw [hyv6]; norm_num
  have hc0 : (200.0 : ℝ) = (200 : ℝ) := by norm_num
  have hc1 : (0.0 : ℝ) = (0 : ℝ) := by norm_num
  rcases hcover ![ y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6 ] (memVec (by linarith [h1l] : (2 : ℝ) ≤ y1) (by linarith [h1h] : y1 ≤ ((63 : ℝ) / 25)) (by linarith [h2l] : (2 : ℝ) ≤ y2) (by linarith [h2h] : y2 ≤ ((63 : ℝ) / 25)) (by linarith [h3l] : (2 : ℝ) ≤ y3) (by linarith [h3h] : y3 ≤ ((63 : ℝ) / 25)) (by linarith [h4l] : ((301 : ℝ) / 100) ≤ y4) (by linarith [h4h] : y4 ≤ ((783 : ℝ) / 200)) (by linarith [h5l] : (2 : ℝ) ≤ y5) (by linarith [h5h] : y5 ≤ (2 : ℝ)) (by linarith [h6l] : (2 : ℝ) ≤ y6) (by linarith [h6h] : y6 ≤ (2 : ℝ))) with h0 | h1
  · unfold d0 at h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs1, hs2, hs3, hs4, hs5, hs6] at h0
    first | exact Or.inl h0 | rw [hc0] at h0; exact Or.inl h0
  · unfold d1 at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs1, hs2, hs3, hs4, hs5, hs6] at h1
    first | exact Or.inr ( h1) | rw [hc1] at h1; exact Or.inr ( h1)


#print axioms bank_bridge_6762190381

end SB6762190381
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
