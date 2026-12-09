/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1DeltaConc — lane
`t11-782-s3-close-w1` (2026-12-09).

Corner-concavity kit for the `7823243247` S3 cover:

* `deltaX` is concave in each coordinate on the positive orthant (the leading
  coefficient of the coordinate-quadratic is minus the partner coordinate
  `x_{i±3}`), so the minimum of `deltaX` over a box is attained at a vertex
  (`vertex_min`, sequential greedy coordinate rounding);
* 64 corner values `> 0` (exact rational arithmetic in the kernel via
  `deltaXQ` / `corner64OK`) imply `deltaX > 0` on the whole box;
* `targetEA = -eulerAX_t11` is increasing in each long coordinate, so a
  certificate on the degenerate `lo`-face lifts to the whole box
  (`targetEA_of_face`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Align782
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1MonoKit
import Mathlib.Data.Fin.VecNotation

namespace Kepler.Text.TaylorSecond.NLI6.Has1Family

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero QR.toQ)
open Kepler.Text.TaylorSecond.NLI6.LP829Family
open Kepler.Text.TaylorCert.Packed

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-! ## 1. Interpolation identities (quadratic structure per slot) -/

theorem deltaX_interp0 (x2 x3 x4 x5 x6 m u v : ℝ) :
    deltaX (m * u + (1 - m) * v) x2 x3 x4 x5 x6 =
      m * deltaX u x2 x3 x4 x5 x6 + (1 - m) * deltaX v x2 x3 x4 x5 x6
        + x4 * m * (1 - m) * (u - v) * (u - v) := by
  simp only [deltaX]
  ring

theorem deltaX_interp1 (x1 x3 x4 x5 x6 m u v : ℝ) :
    deltaX x1 (m * u + (1 - m) * v) x3 x4 x5 x6 =
      m * deltaX x1 u x3 x4 x5 x6 + (1 - m) * deltaX x1 v x3 x4 x5 x6
        + x5 * m * (1 - m) * (u - v) * (u - v) := by
  simp only [deltaX]
  ring

theorem deltaX_interp2 (x1 x2 x4 x5 x6 m u v : ℝ) :
    deltaX x1 x2 (m * u + (1 - m) * v) x4 x5 x6 =
      m * deltaX x1 x2 u x4 x5 x6 + (1 - m) * deltaX x1 x2 v x4 x5 x6
        + x6 * m * (1 - m) * (u - v) * (u - v) := by
  simp only [deltaX]
  ring

theorem deltaX_interp3 (x1 x2 x3 x5 x6 m u v : ℝ) :
    deltaX x1 x2 x3 (m * u + (1 - m) * v) x5 x6 =
      m * deltaX x1 x2 x3 u x5 x6 + (1 - m) * deltaX x1 x2 x3 v x5 x6
        + x1 * m * (1 - m) * (u - v) * (u - v) := by
  simp only [deltaX]
  ring

theorem deltaX_interp4 (x1 x2 x3 x4 x6 m u v : ℝ) :
    deltaX x1 x2 x3 x4 (m * u + (1 - m) * v) x6 =
      m * deltaX x1 x2 x3 x4 u x6 + (1 - m) * deltaX x1 x2 x3 x4 v x6
        + x2 * m * (1 - m) * (u - v) * (u - v) := by
  simp only [deltaX]
  ring

theorem deltaX_interp5 (x1 x2 x3 x4 x5 m u v : ℝ) :
    deltaX x1 x2 x3 x4 x5 (m * u + (1 - m) * v) =
      m * deltaX x1 x2 x3 x4 x5 u + (1 - m) * deltaX x1 x2 x3 x4 x5 v
        + x3 * m * (1 - m) * (u - v) * (u - v) := by
  simp only [deltaX]
  ring

/-! ## 2. One-coordinate segment lemma: the min is at an endpoint -/

/-- Slot 0 (partner `x4`). -/
theorem deltaX_hseg0 (x2 x3 x4 x5 x6 u v t : ℝ) (hx4 : 0 ≤ x4)
    (hut : u ≤ t) (htv : t ≤ v) :
    min (deltaX u x2 x3 x4 x5 x6) (deltaX v x2 x3 x4 x5 x6)
      ≤ deltaX t x2 x3 x4 x5 x6 := by
  rcases eq_or_lt_of_le hut with huv | hult
  · rw [← huv]
    exact min_le_left _ _
  · have hvu : u < v := lt_of_lt_of_le hult htv
    have hvu0 : (0 : ℝ) < v - u := by linarith
    set m := (v - t) / (v - u) with hmdef
    have hpos0 : 0 ≤ m := div_nonneg (by linarith) (by linarith)
    have hpos1 : 0 ≤ 1 - m := by
      have hsplit : 1 - m = (t - u) / (v - u) := by
        rw [hmdef]
        field_simp
        ring
      rw [hsplit]
      exact div_nonneg (by linarith) (le_of_lt hvu0)
    have hteq : t = m * u + (1 - m) * v := by
      rw [hmdef]
      field_simp
      ring
    have h1 := min_le_left (deltaX u x2 x3 x4 x5 x6) (deltaX v x2 x3 x4 x5 x6)
    have h2 := min_le_right (deltaX u x2 x3 x4 x5 x6) (deltaX v x2 x3 x4 x5 x6)
    have e1 : m * min (deltaX u x2 x3 x4 x5 x6) (deltaX v x2 x3 x4 x5 x6)
        ≤ m * deltaX u x2 x3 x4 x5 x6 := mul_le_mul_of_nonneg_left h1 hpos0
    have e2 : (1 - m) * min (deltaX u x2 x3 x4 x5 x6) (deltaX v x2 x3 x4 x5 x6)
        ≤ (1 - m) * deltaX v x2 x3 x4 x5 x6 := mul_le_mul_of_nonneg_left h2 hpos1
    rw [hteq, deltaX_interp0]
    nlinarith [mul_nonneg hx4 (mul_nonneg hpos0 hpos1), sq_nonneg (u - v)]

/-- Slot 1 (partner `x5`). -/
theorem deltaX_hseg1 (x1 x3 x4 x5 x6 u v t : ℝ) (hx5 : 0 ≤ x5)
    (hut : u ≤ t) (htv : t ≤ v) :
    min (deltaX x1 u x3 x4 x5 x6) (deltaX x1 v x3 x4 x5 x6)
      ≤ deltaX x1 t x3 x4 x5 x6 := by
  rcases eq_or_lt_of_le hut with huv | hult
  · rw [← huv]
    exact min_le_left _ _
  · have hvu : u < v := lt_of_lt_of_le hult htv
    have hvu0 : (0 : ℝ) < v - u := by linarith
    set m := (v - t) / (v - u) with hmdef
    have hpos0 : 0 ≤ m := div_nonneg (by linarith) (by linarith)
    have hpos1 : 0 ≤ 1 - m := by
      have hsplit : 1 - m = (t - u) / (v - u) := by
        rw [hmdef]
        field_simp
        ring
      rw [hsplit]
      exact div_nonneg (by linarith) (le_of_lt hvu0)
    have hteq : t = m * u + (1 - m) * v := by
      rw [hmdef]
      field_simp
      ring
    have h1 := min_le_left (deltaX x1 u x3 x4 x5 x6) (deltaX x1 v x3 x4 x5 x6)
    have h2 := min_le_right (deltaX x1 u x3 x4 x5 x6) (deltaX x1 v x3 x4 x5 x6)
    have e1 : m * min (deltaX x1 u x3 x4 x5 x6) (deltaX x1 v x3 x4 x5 x6)
        ≤ m * deltaX x1 u x3 x4 x5 x6 := mul_le_mul_of_nonneg_left h1 hpos0
    have e2 : (1 - m) * min (deltaX x1 u x3 x4 x5 x6) (deltaX x1 v x3 x4 x5 x6)
        ≤ (1 - m) * deltaX x1 v x3 x4 x5 x6 := mul_le_mul_of_nonneg_left h2 hpos1
    rw [hteq, deltaX_interp1]
    nlinarith [mul_nonneg hx5 (mul_nonneg hpos0 hpos1), sq_nonneg (u - v)]

/-- Slot 2 (partner `x6`). -/
theorem deltaX_hseg2 (x1 x2 x4 x5 x6 u v t : ℝ) (hx6 : 0 ≤ x6)
    (hut : u ≤ t) (htv : t ≤ v) :
    min (deltaX x1 x2 u x4 x5 x6) (deltaX x1 x2 v x4 x5 x6)
      ≤ deltaX x1 x2 t x4 x5 x6 := by
  rcases eq_or_lt_of_le hut with huv | hult
  · rw [← huv]
    exact min_le_left _ _
  · have hvu : u < v := lt_of_lt_of_le hult htv
    have hvu0 : (0 : ℝ) < v - u := by linarith
    set m := (v - t) / (v - u) with hmdef
    have hpos0 : 0 ≤ m := div_nonneg (by linarith) (by linarith)
    have hpos1 : 0 ≤ 1 - m := by
      have hsplit : 1 - m = (t - u) / (v - u) := by
        rw [hmdef]
        field_simp
        ring
      rw [hsplit]
      exact div_nonneg (by linarith) (le_of_lt hvu0)
    have hteq : t = m * u + (1 - m) * v := by
      rw [hmdef]
      field_simp
      ring
    have h1 := min_le_left (deltaX x1 x2 u x4 x5 x6) (deltaX x1 x2 v x4 x5 x6)
    have h2 := min_le_right (deltaX x1 x2 u x4 x5 x6) (deltaX x1 x2 v x4 x5 x6)
    have e1 : m * min (deltaX x1 x2 u x4 x5 x6) (deltaX x1 x2 v x4 x5 x6)
        ≤ m * deltaX x1 x2 u x4 x5 x6 := mul_le_mul_of_nonneg_left h1 hpos0
    have e2 : (1 - m) * min (deltaX x1 x2 u x4 x5 x6) (deltaX x1 x2 v x4 x5 x6)
        ≤ (1 - m) * deltaX x1 x2 v x4 x5 x6 := mul_le_mul_of_nonneg_left h2 hpos1
    rw [hteq, deltaX_interp2]
    nlinarith [mul_nonneg hx6 (mul_nonneg hpos0 hpos1), sq_nonneg (u - v)]

/-- Slot 3 (partner `x1`). -/
theorem deltaX_hseg3 (x1 x2 x3 x5 x6 u v t : ℝ) (hx1 : 0 ≤ x1)
    (hut : u ≤ t) (htv : t ≤ v) :
    min (deltaX x1 x2 x3 u x5 x6) (deltaX x1 x2 x3 v x5 x6)
      ≤ deltaX x1 x2 x3 t x5 x6 := by
  rcases eq_or_lt_of_le hut with huv | hult
  · rw [← huv]
    exact min_le_left _ _
  · have hvu : u < v := lt_of_lt_of_le hult htv
    have hvu0 : (0 : ℝ) < v - u := by linarith
    set m := (v - t) / (v - u) with hmdef
    have hpos0 : 0 ≤ m := div_nonneg (by linarith) (by linarith)
    have hpos1 : 0 ≤ 1 - m := by
      have hsplit : 1 - m = (t - u) / (v - u) := by
        rw [hmdef]
        field_simp
        ring
      rw [hsplit]
      exact div_nonneg (by linarith) (le_of_lt hvu0)
    have hteq : t = m * u + (1 - m) * v := by
      rw [hmdef]
      field_simp
      ring
    have h1 := min_le_left (deltaX x1 x2 x3 u x5 x6) (deltaX x1 x2 x3 v x5 x6)
    have h2 := min_le_right (deltaX x1 x2 x3 u x5 x6) (deltaX x1 x2 x3 v x5 x6)
    have e1 : m * min (deltaX x1 x2 x3 u x5 x6) (deltaX x1 x2 x3 v x5 x6)
        ≤ m * deltaX x1 x2 x3 u x5 x6 := mul_le_mul_of_nonneg_left h1 hpos0
    have e2 : (1 - m) * min (deltaX x1 x2 x3 u x5 x6) (deltaX x1 x2 x3 v x5 x6)
        ≤ (1 - m) * deltaX x1 x2 x3 v x5 x6 := mul_le_mul_of_nonneg_left h2 hpos1
    rw [hteq, deltaX_interp3]
    nlinarith [mul_nonneg hx1 (mul_nonneg hpos0 hpos1), sq_nonneg (u - v)]

/-- Slot 4 (partner `x2`). -/
theorem deltaX_hseg4 (x1 x2 x3 x4 x6 u v t : ℝ) (hx2 : 0 ≤ x2)
    (hut : u ≤ t) (htv : t ≤ v) :
    min (deltaX x1 x2 x3 x4 u x6) (deltaX x1 x2 x3 x4 v x6)
      ≤ deltaX x1 x2 x3 x4 t x6 := by
  rcases eq_or_lt_of_le hut with huv | hult
  · rw [← huv]
    exact min_le_left _ _
  · have hvu : u < v := lt_of_lt_of_le hult htv
    have hvu0 : (0 : ℝ) < v - u := by linarith
    set m := (v - t) / (v - u) with hmdef
    have hpos0 : 0 ≤ m := div_nonneg (by linarith) (by linarith)
    have hpos1 : 0 ≤ 1 - m := by
      have hsplit : 1 - m = (t - u) / (v - u) := by
        rw [hmdef]
        field_simp
        ring
      rw [hsplit]
      exact div_nonneg (by linarith) (le_of_lt hvu0)
    have hteq : t = m * u + (1 - m) * v := by
      rw [hmdef]
      field_simp
      ring
    have h1 := min_le_left (deltaX x1 x2 x3 x4 u x6) (deltaX x1 x2 x3 x4 v x6)
    have h2 := min_le_right (deltaX x1 x2 x3 x4 u x6) (deltaX x1 x2 x3 x4 v x6)
    have e1 : m * min (deltaX x1 x2 x3 x4 u x6) (deltaX x1 x2 x3 x4 v x6)
        ≤ m * deltaX x1 x2 x3 x4 u x6 := mul_le_mul_of_nonneg_left h1 hpos0
    have e2 : (1 - m) * min (deltaX x1 x2 x3 x4 u x6) (deltaX x1 x2 x3 x4 v x6)
        ≤ (1 - m) * deltaX x1 x2 x3 x4 v x6 := mul_le_mul_of_nonneg_left h2 hpos1
    rw [hteq, deltaX_interp4]
    nlinarith [mul_nonneg hx2 (mul_nonneg hpos0 hpos1), sq_nonneg (u - v)]

/-- Slot 5 (partner `x3`). -/
theorem deltaX_hseg5 (x1 x2 x3 x4 x5 u v t : ℝ) (hx3 : 0 ≤ x3)
    (hut : u ≤ t) (htv : t ≤ v) :
    min (deltaX x1 x2 x3 x4 x5 u) (deltaX x1 x2 x3 x4 x5 v)
      ≤ deltaX x1 x2 x3 x4 x5 t := by
  rcases eq_or_lt_of_le hut with huv | hult
  · rw [← huv]
    exact min_le_left _ _
  · have hvu : u < v := lt_of_lt_of_le hult htv
    have hvu0 : (0 : ℝ) < v - u := by linarith
    set m := (v - t) / (v - u) with hmdef
    have hpos0 : 0 ≤ m := div_nonneg (by linarith) (by linarith)
    have hpos1 : 0 ≤ 1 - m := by
      have hsplit : 1 - m = (t - u) / (v - u) := by
        rw [hmdef]
        field_simp
        ring
      rw [hsplit]
      exact div_nonneg (by linarith) (le_of_lt hvu0)
    have hteq : t = m * u + (1 - m) * v := by
      rw [hmdef]
      field_simp
      ring
    have h1 := min_le_left (deltaX x1 x2 x3 x4 x5 u) (deltaX x1 x2 x3 x4 x5 v)
    have h2 := min_le_right (deltaX x1 x2 x3 x4 x5 u) (deltaX x1 x2 x3 x4 x5 v)
    have e1 : m * min (deltaX x1 x2 x3 x4 x5 u) (deltaX x1 x2 x3 x4 x5 v)
        ≤ m * deltaX x1 x2 x3 x4 x5 u := mul_le_mul_of_nonneg_left h1 hpos0
    have e2 : (1 - m) * min (deltaX x1 x2 x3 x4 x5 u) (deltaX x1 x2 x3 x4 x5 v)
        ≤ (1 - m) * deltaX x1 x2 x3 x4 x5 v := mul_le_mul_of_nonneg_left h2 hpos1
    rw [hteq, deltaX_interp5]
    nlinarith [mul_nonneg hx3 (mul_nonneg hpos0 hpos1), sq_nonneg (u - v)]

/-! ## 3. Segment lemma on `Fin 6 → ℝ` via `Function.update` -/

theorem deltaX_hseg (w : Fin 6 → ℝ) (hwnn : ∀ j, 0 ≤ w j) (i : Fin 6) (u v t : ℝ)
    (hut : u ≤ t) (htv : t ≤ v) :
    min (deltaX (Function.update w i u ⟨0, by omega⟩) (Function.update w i u ⟨1, by omega⟩)
        (Function.update w i u ⟨2, by omega⟩) (Function.update w i u ⟨3, by omega⟩)
        (Function.update w i u ⟨4, by omega⟩) (Function.update w i u ⟨5, by omega⟩))
      (deltaX (Function.update w i v ⟨0, by omega⟩) (Function.update w i v ⟨1, by omega⟩)
        (Function.update w i v ⟨2, by omega⟩) (Function.update w i v ⟨3, by omega⟩)
        (Function.update w i v ⟨4, by omega⟩) (Function.update w i v ⟨5, by omega⟩))
      ≤ deltaX (Function.update w i t ⟨0, by omega⟩) (Function.update w i t ⟨1, by omega⟩)
        (Function.update w i t ⟨2, by omega⟩) (Function.update w i t ⟨3, by omega⟩)
        (Function.update w i t ⟨4, by omega⟩) (Function.update w i t ⟨5, by omega⟩) := by
  fin_cases i
  · have e0 : ∀ r : ℝ, Function.update w ⟨0, by omega⟩ r ⟨0, by omega⟩ = r :=
      fun r => Function.update_self _ _ _
    have e1 : ∀ r : ℝ, Function.update w ⟨0, by omega⟩ r ⟨1, by omega⟩ = w ⟨1, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e2 : ∀ r : ℝ, Function.update w ⟨0, by omega⟩ r ⟨2, by omega⟩ = w ⟨2, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e3 : ∀ r : ℝ, Function.update w ⟨0, by omega⟩ r ⟨3, by omega⟩ = w ⟨3, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e4 : ∀ r : ℝ, Function.update w ⟨0, by omega⟩ r ⟨4, by omega⟩ = w ⟨4, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e5 : ∀ r : ℝ, Function.update w ⟨0, by omega⟩ r ⟨5, by omega⟩ = w ⟨5, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    simp only [e0, e1, e2, e3, e4, e5]
    exact deltaX_hseg0 (w ⟨1, by omega⟩) (w ⟨2, by omega⟩) (w ⟨3, by omega⟩)
      (w ⟨4, by omega⟩) (w ⟨5, by omega⟩) u v t (hwnn ⟨3, by omega⟩) hut htv
  · have e0 : ∀ r : ℝ, Function.update w ⟨1, by omega⟩ r ⟨0, by omega⟩ = w ⟨0, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e1 : ∀ r : ℝ, Function.update w ⟨1, by omega⟩ r ⟨1, by omega⟩ = r :=
      fun r => Function.update_self _ _ _
    have e2 : ∀ r : ℝ, Function.update w ⟨1, by omega⟩ r ⟨2, by omega⟩ = w ⟨2, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e3 : ∀ r : ℝ, Function.update w ⟨1, by omega⟩ r ⟨3, by omega⟩ = w ⟨3, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e4 : ∀ r : ℝ, Function.update w ⟨1, by omega⟩ r ⟨4, by omega⟩ = w ⟨4, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e5 : ∀ r : ℝ, Function.update w ⟨1, by omega⟩ r ⟨5, by omega⟩ = w ⟨5, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    simp only [e0, e1, e2, e3, e4, e5]
    exact deltaX_hseg1 (w ⟨0, by omega⟩) (w ⟨2, by omega⟩) (w ⟨3, by omega⟩)
      (w ⟨4, by omega⟩) (w ⟨5, by omega⟩) u v t (hwnn ⟨4, by omega⟩) hut htv
  · have e0 : ∀ r : ℝ, Function.update w ⟨2, by omega⟩ r ⟨0, by omega⟩ = w ⟨0, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e1 : ∀ r : ℝ, Function.update w ⟨2, by omega⟩ r ⟨1, by omega⟩ = w ⟨1, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e2 : ∀ r : ℝ, Function.update w ⟨2, by omega⟩ r ⟨2, by omega⟩ = r :=
      fun r => Function.update_self _ _ _
    have e3 : ∀ r : ℝ, Function.update w ⟨2, by omega⟩ r ⟨3, by omega⟩ = w ⟨3, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e4 : ∀ r : ℝ, Function.update w ⟨2, by omega⟩ r ⟨4, by omega⟩ = w ⟨4, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e5 : ∀ r : ℝ, Function.update w ⟨2, by omega⟩ r ⟨5, by omega⟩ = w ⟨5, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    simp only [e0, e1, e2, e3, e4, e5]
    exact deltaX_hseg2 (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) (w ⟨3, by omega⟩)
      (w ⟨4, by omega⟩) (w ⟨5, by omega⟩) u v t (hwnn ⟨5, by omega⟩) hut htv
  · have e0 : ∀ r : ℝ, Function.update w ⟨3, by omega⟩ r ⟨0, by omega⟩ = w ⟨0, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e1 : ∀ r : ℝ, Function.update w ⟨3, by omega⟩ r ⟨1, by omega⟩ = w ⟨1, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e2 : ∀ r : ℝ, Function.update w ⟨3, by omega⟩ r ⟨2, by omega⟩ = w ⟨2, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e3 : ∀ r : ℝ, Function.update w ⟨3, by omega⟩ r ⟨3, by omega⟩ = r :=
      fun r => Function.update_self _ _ _
    have e4 : ∀ r : ℝ, Function.update w ⟨3, by omega⟩ r ⟨4, by omega⟩ = w ⟨4, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e5 : ∀ r : ℝ, Function.update w ⟨3, by omega⟩ r ⟨5, by omega⟩ = w ⟨5, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    simp only [e0, e1, e2, e3, e4, e5]
    exact deltaX_hseg3 (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) (w ⟨2, by omega⟩)
      (w ⟨4, by omega⟩) (w ⟨5, by omega⟩) u v t (hwnn ⟨0, by omega⟩) hut htv
  · have e0 : ∀ r : ℝ, Function.update w ⟨4, by omega⟩ r ⟨0, by omega⟩ = w ⟨0, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e1 : ∀ r : ℝ, Function.update w ⟨4, by omega⟩ r ⟨1, by omega⟩ = w ⟨1, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e2 : ∀ r : ℝ, Function.update w ⟨4, by omega⟩ r ⟨2, by omega⟩ = w ⟨2, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e3 : ∀ r : ℝ, Function.update w ⟨4, by omega⟩ r ⟨3, by omega⟩ = w ⟨3, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e4 : ∀ r : ℝ, Function.update w ⟨4, by omega⟩ r ⟨4, by omega⟩ = r :=
      fun r => Function.update_self _ _ _
    have e5 : ∀ r : ℝ, Function.update w ⟨4, by omega⟩ r ⟨5, by omega⟩ = w ⟨5, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    simp only [e0, e1, e2, e3, e4, e5]
    exact deltaX_hseg4 (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) (w ⟨2, by omega⟩)
      (w ⟨3, by omega⟩) (w ⟨5, by omega⟩) u v t (hwnn ⟨1, by omega⟩) hut htv
  · have e0 : ∀ r : ℝ, Function.update w ⟨5, by omega⟩ r ⟨0, by omega⟩ = w ⟨0, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e1 : ∀ r : ℝ, Function.update w ⟨5, by omega⟩ r ⟨1, by omega⟩ = w ⟨1, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e2 : ∀ r : ℝ, Function.update w ⟨5, by omega⟩ r ⟨2, by omega⟩ = w ⟨2, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e3 : ∀ r : ℝ, Function.update w ⟨5, by omega⟩ r ⟨3, by omega⟩ = w ⟨3, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e4 : ∀ r : ℝ, Function.update w ⟨5, by omega⟩ r ⟨4, by omega⟩ = w ⟨4, by omega⟩ :=
      fun r => Function.update_of_ne (by decide) r w
    have e5 : ∀ r : ℝ, Function.update w ⟨5, by omega⟩ r ⟨5, by omega⟩ = r :=
      fun r => Function.update_self _ _ _
    simp only [e0, e1, e2, e3, e4, e5]
    exact deltaX_hseg5 (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) (w ⟨2, by omega⟩)
      (w ⟨3, by omega⟩) (w ⟨4, by omega⟩) u v t (hwnn ⟨2, by omega⟩) hut htv

/-! ## 4. Greedy vertex descent -/

theorem vertex_min {f : (Fin 6 → ℝ) → ℝ} {lo hi : Fin 6 → ℝ}
    (hseg : ∀ (x : Fin 6 → ℝ), (∀ i, lo i ≤ x i ∧ x i ≤ hi i) →
      ∀ (i : Fin 6) (u v t : ℝ), u ≤ t → t ≤ v →
        min (f (Function.update x i u)) (f (Function.update x i v))
          ≤ f (Function.update x i t))
    (x : Fin 6 → ℝ) (hx : ∀ i, lo i ≤ x i ∧ x i ≤ hi i) :
    ∃ v : Fin 6 → ℝ, (∀ i, v i = lo i ∨ v i = hi i) ∧ f v ≤ f x := by
  have key : ∀ d k : Nat, k + d = 6 → ∀ x : Fin 6 → ℝ,
      (∀ i, lo i ≤ x i ∧ x i ≤ hi i) →
      (∀ i : Fin 6, (i : Nat) < k → x i = lo i ∨ x i = hi i) →
      ∃ v, (∀ i, v i = lo i ∨ v i = hi i) ∧ f v ≤ f x := by
    intro d
    induction d with
    | zero =>
      intro k hk6 x _ hround
      refine ⟨x, fun i => hround i (by have := i.isLt; omega), le_refl _⟩
    | succ d ih =>
      intro k hk6 x hin hround
      have hk : k < 6 := by omega
      have hmin := hseg x hin ⟨k, hk⟩ (lo ⟨k, hk⟩) (hi ⟨k, hk⟩) (x ⟨k, hk⟩)
        (hin ⟨k, hk⟩).1 (hin ⟨k, hk⟩).2
      have hupd : Function.update x ⟨k, hk⟩ (x ⟨k, hk⟩) = x := by
        funext j
        by_cases hj : j = ⟨k, hk⟩
        · subst hj; simp [Function.update_self]
        · simp [Function.update_of_ne hj]
      rw [hupd] at hmin
      rcases le_total (f (Function.update x ⟨k, hk⟩ (lo ⟨k, hk⟩)))
          (f (Function.update x ⟨k, hk⟩ (hi ⟨k, hk⟩))) with hc | hc
      · have hstep : f (Function.update x ⟨k, hk⟩ (lo ⟨k, hk⟩)) ≤ f x :=
          le_trans (le_of_eq (min_eq_left hc).symm) hmin
        obtain ⟨v, hv1, hv2⟩ := ih (k + 1) (by omega)
          (Function.update x ⟨k, hk⟩ (lo ⟨k, hk⟩)) (by
            intro i
            by_cases hik : i = ⟨k, hk⟩
            · subst hik; simp [Function.update_self]
              exact le_trans (hin ⟨k, hk⟩).1 (hin ⟨k, hk⟩).2
            · refine ⟨?_, ?_⟩
              · rw [Function.update_of_ne hik]; exact (hin i).1
              · rw [Function.update_of_ne hik]; exact (hin i).2)
          (by
            intro i hi_lt
            by_cases hik : i = ⟨k, hk⟩
            · subst hik; simp [Function.update_self]
            · have hik' : (i : Nat) ≠ k := by
                intro hcon; exact hik (Fin.ext hcon)
              rw [Function.update_of_ne hik]
              exact hround i (by omega))
        exact ⟨v, hv1, le_trans hv2 hstep⟩
      · have hstep : f (Function.update x ⟨k, hk⟩ (hi ⟨k, hk⟩)) ≤ f x :=
          le_trans (le_of_eq (min_eq_right hc).symm) hmin
        obtain ⟨v, hv1, hv2⟩ := ih (k + 1) (by omega)
          (Function.update x ⟨k, hk⟩ (hi ⟨k, hk⟩)) (by
            intro i
            by_cases hik : i = ⟨k, hk⟩
            · subst hik; simp [Function.update_self]
              exact le_trans (hin ⟨k, hk⟩).1 (hin ⟨k, hk⟩).2
            · refine ⟨?_, ?_⟩
              · rw [Function.update_of_ne hik]; exact (hin i).1
              · rw [Function.update_of_ne hik]; exact (hin i).2)
          (by
            intro i hi_lt
            by_cases hik : i = ⟨k, hk⟩
            · subst hik; simp [Function.update_self]
            · have hik' : (i : Nat) ≠ k := by
                intro hcon; exact hik (Fin.ext hcon)
              rw [Function.update_of_ne hik]
              exact hround i (by omega))
        exact ⟨v, hv1, le_trans hv2 hstep⟩
  obtain ⟨v, hv1, hv2⟩ := key 6 0 (by omega) x hx (by intro i hi0; omega)
  exact ⟨v, hv1, hv2⟩

/-- `deltaX` over the rationals (mirror of `Kepler.Text.deltaX`). -/
def deltaXQ (x1 x2 x3 x4 x5 x6 : ℚ) : ℚ :=
  x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) +
    x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6) +
    x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) -
    x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6

theorem deltaXQ_cast (x1 x2 x3 x4 x5 x6 : ℚ) :
    ((deltaXQ x1 x2 x3 x4 x5 x6 : ℚ) : ℝ) =
      deltaX (x1 : ℝ) (x2 : ℝ) (x3 : ℝ) (x4 : ℝ) (x5 : ℝ) (x6 : ℝ) := by
  unfold deltaXQ
  push_cast [deltaX]
  ring

/-- Corner value of the x-image of the QR box selected by `s` (in ℚ). -/
def cornerPtQ (LO HI : Fin 6 → QR) (s : Fin 6 → Bool) (i : Fin 6) : ℚ :=
  cond (s i) ((HI i).toQ * (HI i).toQ) ((LO i).toQ * (LO i).toQ)

/-- All 64 corners of the x-image have `deltaX > 0` (exact, kernel-checked). -/
def corner64OK (LO HI : Fin 6 → QR) : Prop :=
  ∀ s : Fin 6 → Bool, (0 : ℚ) < deltaXQ (cornerPtQ LO HI s 0)
      (cornerPtQ LO HI s 1) (cornerPtQ LO HI s 2)
      (cornerPtQ LO HI s 3) (cornerPtQ LO HI s 4)
      (cornerPtQ LO HI s 5)

theorem corner64OK_sound {LO HI : Fin 6 → QR} (h : corner64OK LO HI)
    {u : Fin 6 → ℝ}
    (hu : ∀ i, u i = ((LO i).toQ : ℝ) * ((LO i).toQ : ℝ) ∨
      u i = ((HI i).toQ : ℝ) * ((HI i).toQ : ℝ)) :
    0 < deltaX (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) := by
  set s : Fin 6 → Bool :=
    fun i => if ((HI i).toQ : ℝ) * ((HI i).toQ : ℝ) = u i then true else false with hs
  have hsel := h s
  have hcomp : ∀ i, ((cornerPtQ LO HI s i : ℚ) : ℝ) = u i := by
    intro i
    by_cases hci : ((HI i).toQ : ℝ) * ((HI i).toQ : ℝ) = u i
    · have hc2 : cornerPtQ LO HI s i = ((HI i).toQ * (HI i).toQ : ℚ) := by
        simp only [cornerPtQ, hs, if_pos hci, cond_true]
      rw [hc2]
      push_cast
      exact hci
    · have hc2 : cornerPtQ LO HI s i = ((LO i).toQ * (LO i).toQ : ℚ) := by
        simp only [cornerPtQ, hs, if_neg hci, cond_false]
      rw [hc2]
      push_cast
      rcases hu i with h1 | h1
      · rw [h1]
      · exact absurd h1.symm hci

  have step := deltaXQ_cast (cornerPtQ LO HI s 0)
    (cornerPtQ LO HI s 1) (cornerPtQ LO HI s 2)
    (cornerPtQ LO HI s 3) (cornerPtQ LO HI s 4)
    (cornerPtQ LO HI s 5)
  rw [hcomp 0, hcomp 1, hcomp 2, hcomp 3, hcomp 4, hcomp 5] at step
  rw [← step]
  show (0 : ℝ) < ((deltaXQ (cornerPtQ LO HI s 0)
      (cornerPtQ LO HI s 1) (cornerPtQ LO HI s 2)
      (cornerPtQ LO HI s 3) (cornerPtQ LO HI s 4)
      (cornerPtQ LO HI s 5) : ℚ) : ℝ)
  exact_mod_cast hsel

/-- QR box side condition: lower bound strictly positive and below upper (ℚ). -/
def qrBoxOK (LO HI : Fin 6 → QR) : Prop :=
  ∀ i, (0 : ℚ) < (LO i).toQ ∧ (LO i).toQ ≤ (HI i).toQ

/-! ## 6. Corner-certificate theorem used by the emitted leaves -/

theorem deltaX_pos_of_corners {lo hi : Fin 6 → ℝ}
    (hlo : ∀ i, 0 < lo i)
    (hcorners : ∀ u : Fin 6 → ℝ, (∀ i, u i = lo i ∨ u i = hi i) →
      0 < deltaX (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)
        (u ⟨3, by omega⟩) (u ⟨4, by omega⟩) (u ⟨5, by omega⟩))
    {x : Fin 6 → ℝ} (hx : ∀ i, lo i ≤ x i ∧ x i ≤ hi i) :
    0 < deltaX (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
      (x ⟨3, by omega⟩) (x ⟨4, by omega⟩) (x ⟨5, by omega⟩) := by
  obtain ⟨v, hv, hfv⟩ := vertex_min
    (f := fun w => deltaX (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) (w ⟨2, by omega⟩)
      (w ⟨3, by omega⟩) (w ⟨4, by omega⟩) (w ⟨5, by omega⟩))
    (hseg := fun w hin i u t v hut htv =>
      deltaX_hseg w (fun j => le_trans (le_of_lt (hlo j)) (hin j).1) i u t v hut htv)
    (lo := lo) (hi := hi) x hx
  exact lt_of_lt_of_le (hcorners v hv) hfv

theorem targetDX_of_corners64 (LO HI : Fin 6 → QR) (x : Fin 6 → ℝ)
    (hbox : qrBoxOK LO HI) (hc : corner64OK LO HI)
    (hx : (BoxN.mk LO HI).mem x) : 0 < targetDX x := by
  have hxv : x = ![(x ⟨0, by omega⟩), (x ⟨1, by omega⟩), (x ⟨2, by omega⟩),
      (x ⟨3, by omega⟩), (x ⟨4, by omega⟩), (x ⟨5, by omega⟩)] := by
    ext i
    fin_cases i <;> simp
  have hge : ∀ i, ((LO i).toQ : ℝ) ≤ x i := fun i => (hx i).1
  have hle : ∀ i, x i ≤ ((HI i).toQ : ℝ) := fun i => (hx i).2
  have hnn : ∀ i, (0 : ℝ) ≤ x i := by
    intro i
    have hb := hbox i
    exact le_trans (le_of_lt (by exact_mod_cast hb.1)) (hge i)
  have hlo : ∀ i, 0 < ((LO i).toQ : ℝ) * ((LO i).toQ : ℝ) := by
    intro i
    have hb := hbox i
    have h1 : (0 : ℝ) < ((LO i).toQ : ℝ) := by exact_mod_cast hb.1
    exact mul_pos h1 h1
  have hpt : ∀ i, ((LO i).toQ : ℝ) * ((LO i).toQ : ℝ) ≤ x i * x i ∧
      x i * x i ≤ ((HI i).toQ : ℝ) * ((HI i).toQ : ℝ) := by
    intro i
    have hxi : (0 : ℝ) ≤ x i := hnn i
    have hli : (0 : ℝ) < ((LO i).toQ : ℝ) := by
      have hb := hbox i
      exact_mod_cast hb.1
    constructor
    · nlinarith [hli, hge i, hnn i]
    · nlinarith [hle i, hnn i]
  rw [hxv, targetDX_eq]
  refine deltaX_pos_of_corners
    (lo := fun i => ((LO i).toQ : ℝ) * ((LO i).toQ : ℝ))
    (hi := fun i => ((HI i).toQ : ℝ) * ((HI i).toQ : ℝ)) hlo ?_ hpt
  intro u hu
  exact corner64OK_sound hc hu

/-! ## 7. EA lo-face lift (targetEA is increasing in the long slots) -/

theorem targetEA_of_face {LO HI FH : Fin 6 → QR}
    (hf0 : ((FH ⟨0, by omega⟩).toQ : ℝ) = ((HI ⟨0, by omega⟩).toQ : ℝ))
    (hf1 : ((FH ⟨1, by omega⟩).toQ : ℝ) = ((HI ⟨1, by omega⟩).toQ : ℝ))
    (hf2 : ((FH ⟨2, by omega⟩).toQ : ℝ) = ((HI ⟨2, by omega⟩).toQ : ℝ))
    (hf3 : ((FH ⟨3, by omega⟩).toQ : ℝ) = ((LO ⟨3, by omega⟩).toQ : ℝ))
    (hf4 : ((FH ⟨4, by omega⟩).toQ : ℝ) = ((LO ⟨4, by omega⟩).toQ : ℝ))
    (hf5 : ((FH ⟨5, by omega⟩).toQ : ℝ) = ((LO ⟨5, by omega⟩).toQ : ℝ))
    (p0 : (0 : ℝ) ≤ ((LO ⟨0, by omega⟩).toQ : ℝ))
    (p1 : (0 : ℝ) ≤ ((LO ⟨1, by omega⟩).toQ : ℝ))
    (p2 : (0 : ℝ) ≤ ((LO ⟨2, by omega⟩).toQ : ℝ))
    (p3 : (0 : ℝ) ≤ ((LO ⟨3, by omega⟩).toQ : ℝ))
    (p4 : (0 : ℝ) ≤ ((LO ⟨4, by omega⟩).toQ : ℝ))
    (p5 : (0 : ℝ) ≤ ((LO ⟨5, by omega⟩).toQ : ℝ))
    (hface : ∀ z : Fin 6 → ℝ, (BoxN.mk LO FH).mem z → 0 < targetEA z)
    {x : Fin 6 → ℝ} (hx : (BoxN.mk LO HI).mem x)
    (m3 : ((LO ⟨3, by omega⟩).toQ : ℝ) ≤ (x ⟨3, by omega⟩) * (x ⟨3, by omega⟩))
    (m4 : ((LO ⟨4, by omega⟩).toQ : ℝ) ≤ (x ⟨4, by omega⟩) * (x ⟨4, by omega⟩))
    (m5 : ((LO ⟨5, by omega⟩).toQ : ℝ) ≤ (x ⟨5, by omega⟩) * (x ⟨5, by omega⟩)) : 0 < targetEA x := by
  have hge : ∀ i, ((LO i).toQ : ℝ) ≤ x i := fun i => (hx i).1
  have hxnn : ∀ i, (0 : ℝ) ≤ x i := by
    intro i
    fin_cases i
    · exact le_trans p0 (hge ⟨0, by omega⟩)
    · exact le_trans p1 (hge ⟨1, by omega⟩)
    · exact le_trans p2 (hge ⟨2, by omega⟩)
    · exact le_trans p3 (hge ⟨3, by omega⟩)
    · exact le_trans p4 (hge ⟨4, by omega⟩)
    · exact le_trans p5 (hge ⟨5, by omega⟩)
  set L3 := (((LO ⟨3, by omega⟩).toQ : ℚ) : ℝ) with hL3
  set L4 := (((LO ⟨4, by omega⟩).toQ : ℚ) : ℝ) with hL4
  set L5 := (((LO ⟨5, by omega⟩).toQ : ℚ) : ℝ) with hL5
  -- the face point as a literal vector
  have hxf_mem : (BoxN.mk LO FH).mem
      ![(x ⟨0, by omega⟩), (x ⟨1, by omega⟩), (x ⟨2, by omega⟩), L3, L4, L5] := by
    intro i
    fin_cases i
    · fin6
      exact ⟨(hx ⟨0, by omega⟩).1, le_trans (hx ⟨0, by omega⟩).2 (le_of_eq hf0.symm)⟩
    · fin6
      exact ⟨(hx ⟨1, by omega⟩).1, le_trans (hx ⟨1, by omega⟩).2 (le_of_eq hf1.symm)⟩
    · fin6
      exact ⟨(hx ⟨2, by omega⟩).1, le_trans (hx ⟨2, by omega⟩).2 (le_of_eq hf2.symm)⟩
    · fin6
      exact ⟨le_of_eq hL3.symm, le_of_eq hf3.symm⟩
    · fin6
      exact ⟨le_of_eq hL4.symm, le_of_eq hf4.symm⟩
    · fin6
      exact ⟨le_of_eq hL5.symm, le_of_eq hf5.symm⟩
  have hfacev := hface _ hxf_mem
  -- targetEA at the face point = -eulerAX_t11 at the face coordinates
  have hxfv : targetEA ![(x ⟨0, by omega⟩), (x ⟨1, by omega⟩), (x ⟨2, by omega⟩), L3, L4, L5]
      = (-eulerAX_t11 ((x ⟨0, by omega⟩) * (x ⟨0, by omega⟩)) ((x ⟨1, by omega⟩) * (x ⟨1, by omega⟩))
        ((x ⟨2, by omega⟩) * (x ⟨2, by omega⟩)) (L3 * L3) (L4 * L4) (L5 * L5)) := by
    rw [targetEA_eq (le_trans p0 (hge ⟨0, by omega⟩)) (le_trans p1 (hge ⟨1, by omega⟩))
      (le_trans p2 (hge ⟨2, by omega⟩)) (by rw [hL3]; exact p3)
      (by rw [hL4]; exact p4) (by rw [hL5]; exact p5)]
  -- eulerAX at the squared point ≤ eulerAX at the squared face point
  -- (anti-monotone chain in the three long slots)
  have hch : eulerAX_t11 ((x ⟨0, by omega⟩) * (x ⟨0, by omega⟩))
      ((x ⟨1, by omega⟩) * (x ⟨1, by omega⟩)) ((x ⟨2, by omega⟩) * (x ⟨2, by omega⟩))
      ((x ⟨3, by omega⟩) * (x ⟨3, by omega⟩)) ((x ⟨4, by omega⟩) * (x ⟨4, by omega⟩))
      ((x ⟨5, by omega⟩) * (x ⟨5, by omega⟩))
      ≤ eulerAX_t11 ((x ⟨0, by omega⟩) * (x ⟨0, by omega⟩))
        ((x ⟨1, by omega⟩) * (x ⟨1, by omega⟩)) ((x ⟨2, by omega⟩) * (x ⟨2, by omega⟩))
        (L3 * L3) (L4 * L4) (L5 * L5) := by
    have hx3nn : (0 : ℝ) ≤ x ⟨3, by omega⟩ := le_trans p3 (hge ⟨3, by omega⟩)
    have hx4nn : (0 : ℝ) ≤ x ⟨4, by omega⟩ := le_trans p4 (hge ⟨4, by omega⟩)
    have hx5nn : (0 : ℝ) ≤ x ⟨5, by omega⟩ := le_trans p5 (hge ⟨5, by omega⟩)
    have hs3 : L3 * L3 ≤ (x ⟨3, by omega⟩) * (x ⟨3, by omega⟩) :=
      calc L3 * L3 ≤ (x ⟨3, by omega⟩) * L3 :=
        mul_le_mul_of_nonneg_right (hge ⟨3, by omega⟩) p3
        _ ≤ (x ⟨3, by omega⟩) * (x ⟨3, by omega⟩) :=
        mul_le_mul_of_nonneg_left (hge ⟨3, by omega⟩) hx3nn
    have hs4 : L4 * L4 ≤ (x ⟨4, by omega⟩) * (x ⟨4, by omega⟩) :=
      calc L4 * L4 ≤ (x ⟨4, by omega⟩) * L4 :=
        mul_le_mul_of_nonneg_right (hge ⟨4, by omega⟩) p4
        _ ≤ (x ⟨4, by omega⟩) * (x ⟨4, by omega⟩) :=
        mul_le_mul_of_nonneg_left (hge ⟨4, by omega⟩) hx4nn
    have hs5 : L5 * L5 ≤ (x ⟨5, by omega⟩) * (x ⟨5, by omega⟩) :=
      calc L5 * L5 ≤ (x ⟨5, by omega⟩) * L5 :=
        mul_le_mul_of_nonneg_right (hge ⟨5, by omega⟩) p5
        _ ≤ (x ⟨5, by omega⟩) * (x ⟨5, by omega⟩) :=
        mul_le_mul_of_nonneg_left (hge ⟨5, by omega⟩) hx5nn
    have e1 := eulerAX_anti_y4 ((x ⟨0, by omega⟩) * (x ⟨0, by omega⟩))
      ((x ⟨1, by omega⟩) * (x ⟨1, by omega⟩)) ((x ⟨2, by omega⟩) * (x ⟨2, by omega⟩))
      ((x ⟨4, by omega⟩) * (x ⟨4, by omega⟩)) ((x ⟨5, by omega⟩) * (x ⟨5, by omega⟩))
      (mul_self_nonneg _) (u := L3 * L3) (v := (x ⟨3, by omega⟩) * (x ⟨3, by omega⟩)) hs3
    have e2 := eulerAX_anti_y5 ((x ⟨0, by omega⟩) * (x ⟨0, by omega⟩))
      ((x ⟨1, by omega⟩) * (x ⟨1, by omega⟩)) ((x ⟨2, by omega⟩) * (x ⟨2, by omega⟩))
      (L3 * L3) ((x ⟨5, by omega⟩) * (x ⟨5, by omega⟩))
      (mul_self_nonneg _) (u := L4 * L4) (v := (x ⟨4, by omega⟩) * (x ⟨4, by omega⟩)) hs4
    have e3 := eulerAX_anti_y6 ((x ⟨0, by omega⟩) * (x ⟨0, by omega⟩))
      ((x ⟨1, by omega⟩) * (x ⟨1, by omega⟩)) ((x ⟨2, by omega⟩) * (x ⟨2, by omega⟩))
      (L3 * L3) (L4 * L4) (mul_self_nonneg _)
      (u := L5 * L5) (v := (x ⟨5, by omega⟩) * (x ⟨5, by omega⟩)) hs5
    linarith
  have hfacev2 : -eulerAX_t11 ((x ⟨0, by omega⟩) * (x ⟨0, by omega⟩))
      ((x ⟨1, by omega⟩) * (x ⟨1, by omega⟩)) ((x ⟨2, by omega⟩) * (x ⟨2, by omega⟩))
      (L3 * L3) (L4 * L4) (L5 * L5) > 0 := by rw [← hxfv]; exact hfacev
  have hxv : x = ![(x ⟨0, by omega⟩), (x ⟨1, by omega⟩), (x ⟨2, by omega⟩),
      (x ⟨3, by omega⟩), (x ⟨4, by omega⟩), (x ⟨5, by omega⟩)] := by
    ext i
    fin_cases i <;> simp
  rw [hxv, targetEA_eq (le_trans p0 (hge ⟨0, by omega⟩)) (le_trans p1 (hge ⟨1, by omega⟩))
    (le_trans p2 (hge ⟨2, by omega⟩)) (le_trans p3 (hge ⟨3, by omega⟩))
    (le_trans p4 (hge ⟨4, by omega⟩)) (le_trans p5 (hge ⟨5, by omega⟩))]
  have hfacev3 : eulerAX_t11 ((x ⟨0, by omega⟩) * (x ⟨0, by omega⟩))
      ((x ⟨1, by omega⟩) * (x ⟨1, by omega⟩)) ((x ⟨2, by omega⟩) * (x ⟨2, by omega⟩))
      (L3 * L3) (L4 * L4) (L5 * L5) < 0 := by linarith
  linarith

#print axioms targetDX_of_corners64
#print axioms targetEA_of_face

end Kepler.Text.TaylorSecond.NLI6.Has1Family
