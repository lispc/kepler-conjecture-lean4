/-
Kepler.Text.OxN1I30Full.Lift — lane `ox-n1_i30-full-w1` (2026-12-05).

**The x→y lifting kit**: a leaf's y-space positivity `0 < f y` (from the
shared-shape semantic terminal), the shape bridge `f y = FnI30 y`, and the
squared y-box enclosure turn into `0 < xOxF x` on the leaf's x-box
(`y i = sqrt (x i)`, `xOxF (y ⊙ y) = FnI30 y` by the landed
`OxN1I30BridgeB.xOxF_sqB_FnI30`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.OxN1I30BridgeB
import Kepler.Text.OxN1I30CoverProto

namespace Kepler.Text.OxN1I30Full

open Kepler.Text

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- **The x→y lift** (see the module docstring). -/
theorem lift_pos {f : (Fin 6 → ℝ) → ℝ} (x : Fin 6 → ℝ) (yl yh : Fin 6 → ℝ)
    (hx0l : (6.3504 : ℝ) ≤ x 0) (hx0h : x 0 ≤ (6.4330713225 : ℝ))
    (hx1l : (4 : ℝ) ≤ x 1) (hx1h : x 1 ≤ (6.06932496 : ℝ))
    (hx2l : (4 : ℝ) ≤ x 2) (hx2h : x 2 ≤ (6.06932496 : ℝ))
    (hx3l : (6.85444761 : ℝ) ≤ x 3) (hx3h : x 3 ≤ (7.02674064 : ℝ))
    (hx4l : (4 : ℝ) ≤ x 4) (hx4h : x 4 ≤ (6.06932496 : ℝ))
    (hx5l : (4 : ℝ) ≤ x 5) (hx5h : x 5 ≤ (6.06932496 : ℝ))
    (hyl : ∀ i, (0 : ℝ) ≤ yl i) (hyh : ∀ i, (0 : ℝ) ≤ yh i)
    (hsqlo : ∀ i, (yl i) ^ 2 ≤ x i) (hsqhi : ∀ i, x i ≤ (yh i) ^ 2)
    (hpos : ∀ y, (∀ i, yl i ≤ y i ∧ y i ≤ yh i) → 0 < f y)
    (hbr : ∀ y, (2.52 : ℝ) ≤ y 0 → y 0 ≤ (2.53635 : ℝ) →
      (2 : ℝ) ≤ y 1 → y 1 ≤ (2.4636 : ℝ) →
      (2 : ℝ) ≤ y 2 → y 2 ≤ (2.4636 : ℝ) →
      (2.6181 : ℝ) ≤ y 3 → y 3 ≤ (2.6508 : ℝ) →
      (2 : ℝ) ≤ y 4 → y 4 ≤ (2.4636 : ℝ) →
      (2 : ℝ) ≤ y 5 → y 5 ≤ (2.4636 : ℝ) → f y = FnI30 y) :
    0 < xOxF (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  have hxnn : ∀ i, (0 : ℝ) ≤ x i := fun i => le_trans (sq_nonneg (yl i)) (hsqlo i)
  have hh0 : Kepler.Text.h0 = (1.26 : ℝ) := rfl
  have hhp : Kepler.Text.hplus = (1.3254 : ℝ) := rfl
  have h2h0 : (2 : ℝ) * h0 = 2.52 := by rw [hh0]; norm_num
  have h7h0 : 7 * h0 / 4 + 1 * hplus / 4 = 2.53635 := by rw [hh0, hhp]; norm_num
  have h3h0 : 1 * h0 / 2 + 3 * hplus / 2 = 2.6181 := by rw [hh0, hhp]; norm_num
  have h2hp : (2 : ℝ) * hplus = 2.6508 := by rw [hhp]; norm_num
  have hy0l : (2.52 : ℝ) ≤ Real.sqrt (x 0) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hy0h : Real.sqrt (x 0) ≤ (2.53635 : ℝ) := by
    have h : x 0 ≤ (2.53635 : ℝ) ^ 2 := by nlinarith
    calc Real.sqrt (x 0) ≤ Real.sqrt ((2.53635 : ℝ) ^ 2) := Real.sqrt_le_sqrt h
      _ = (2.53635 : ℝ) := Real.sqrt_sq (by norm_num)
  have hy1l : (2 : ℝ) ≤ Real.sqrt (x 1) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hy1h : Real.sqrt (x 1) ≤ (2.4636 : ℝ) := by
    have h : x 1 ≤ (2.4636 : ℝ) ^ 2 := by nlinarith
    calc Real.sqrt (x 1) ≤ Real.sqrt ((2.4636 : ℝ) ^ 2) := Real.sqrt_le_sqrt h
      _ = (2.4636 : ℝ) := Real.sqrt_sq (by norm_num)
  have hy2l : (2 : ℝ) ≤ Real.sqrt (x 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hy2h : Real.sqrt (x 2) ≤ (2.4636 : ℝ) := by
    have h : x 2 ≤ (2.4636 : ℝ) ^ 2 := by nlinarith
    calc Real.sqrt (x 2) ≤ Real.sqrt ((2.4636 : ℝ) ^ 2) := Real.sqrt_le_sqrt h
      _ = (2.4636 : ℝ) := Real.sqrt_sq (by norm_num)
  have hy3l : (2.6181 : ℝ) ≤ Real.sqrt (x 3) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hy3h : Real.sqrt (x 3) ≤ (2.6508 : ℝ) := by
    have h : x 3 ≤ (2.6508 : ℝ) ^ 2 := by nlinarith
    calc Real.sqrt (x 3) ≤ Real.sqrt ((2.6508 : ℝ) ^ 2) := Real.sqrt_le_sqrt h
      _ = (2.6508 : ℝ) := Real.sqrt_sq (by norm_num)
  have hy4l : (2 : ℝ) ≤ Real.sqrt (x 4) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hy4h : Real.sqrt (x 4) ≤ (2.4636 : ℝ) := by
    have h : x 4 ≤ (2.4636 : ℝ) ^ 2 := by nlinarith
    calc Real.sqrt (x 4) ≤ Real.sqrt ((2.4636 : ℝ) ^ 2) := Real.sqrt_le_sqrt h
      _ = (2.4636 : ℝ) := Real.sqrt_sq (by norm_num)
  have hy5l : (2 : ℝ) ≤ Real.sqrt (x 5) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hy5h : Real.sqrt (x 5) ≤ (2.4636 : ℝ) := by
    have h : x 5 ≤ (2.4636 : ℝ) ^ 2 := by nlinarith
    calc Real.sqrt (x 5) ≤ Real.sqrt ((2.4636 : ℝ) ^ 2) := Real.sqrt_le_sqrt h
      _ = (2.4636 : ℝ) := Real.sqrt_sq (by norm_num)
  -- y lies in the leaf y-box
  have hybox : ∀ i, yl i ≤ Real.sqrt (x i) ∧ Real.sqrt (x i) ≤ yh i := by
    intro i
    constructor
    · exact Real.le_sqrt_of_sq_le (hsqlo i)
    · exact Real.sqrt_le_iff.mpr ⟨hyh i, hsqhi i⟩
  have hp : 0 < f (fun i => Real.sqrt (x i)) := hpos _ hybox
  have hb : f (fun i => Real.sqrt (x i)) = FnI30 (fun i => Real.sqrt (x i)) :=
    hbr _ hy0l hy0h hy1l hy1h hy2l hy2h hy3l hy3h hy4l hy4h hy5l hy5h
  have hxx : ∀ i, Real.sqrt (x i) * Real.sqrt (x i) = x i := fun i =>
    Real.mul_self_sqrt (hxnn i)
  calc 0 < f (fun i => Real.sqrt (x i)) := hp
    _ = FnI30 (fun i => Real.sqrt (x i)) := hb
    _ = xOxF (Real.sqrt (x 0) * Real.sqrt (x 0)) (Real.sqrt (x 1) * Real.sqrt (x 1))
          (Real.sqrt (x 2) * Real.sqrt (x 2)) (Real.sqrt (x 3) * Real.sqrt (x 3))
          (Real.sqrt (x 4) * Real.sqrt (x 4)) (Real.sqrt (x 5) * Real.sqrt (x 5)) :=
        (xOxF_sqB_FnI30 (fun i => Real.sqrt (x i))
          (by linarith) (by linarith)
          hy1l (by linarith) hy2l (by linarith) (by linarith) (by linarith)
          hy4l (by linarith) hy5l (by linarith)).symm
    _ = xOxF (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by simp only [hxx]

#print axioms lift_pos

end Kepler.Text.OxN1I30Full
