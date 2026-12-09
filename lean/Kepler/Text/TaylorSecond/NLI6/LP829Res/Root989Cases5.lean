/-
Root989Cases5 — lane `lp-v10-989-refine-w1` (2026-12-09).
Case C5 for the 9893763499 bridge: root-coupling contradiction, restructured as
small step lemmas (each closed by linarith/nlinarith on few atoms) + an
assembling theorem. Radical terms stay opaque atoms; no sqrt is computed.
Trust: no axiom/sorry/admit/native_decide.
-/
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Root989Cases

namespace Kepler.Text.TaylorSecond.NLI6.LP829Res

open Kepler.Text
open Kepler.Text.TaylorSecond.NLI6.LP829Family

set_option autoImplicit false
set_option maxHeartbeats 100000000

/-! ## Scalar form definitions (mirroring Align989Defs bodies) -/

noncomputable def E989 (x2 x3 : ℝ) : ℝ :=
  (3969 / 625 : ℝ) * (-(3969 / 625) + x2 + x3 + 8) + 4 * x2 + 4 * x3 - x2 * x3 - 16

noncomputable def F989 (x2 x3 : ℝ) : ℝ :=
  (4 : ℝ) * x2 * ((3969 / 625) - x2 + x3)
    + (4 : ℝ) * x3 * ((3969 / 625) + x2 - x3)
    - (3969 / 625 : ℝ) * 4 * (x2 + x3)

noncomputable def D0989 (x1 x2 x3 x5 x6 : ℝ) : ℝ :=
  -x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6)

noncomputable def U989 (x1 x2 x3 x5 x6 : ℝ) : ℝ :=
  (-x1 * x1 - x2 * x2 - x6 * x6 + 2 * x1 * x6 + 2 * x1 * x2 + 2 * x2 * x6) *
    (-x1 * x1 - x3 * x3 - x5 * x5 + 2 * x1 * x5 + 2 * x1 * x3 + 2 * x3 * x5)

noncomputable def A989 (x1 x2 x3 x5 x6 : ℝ) : ℝ :=
  x1 * E989 x2 x3 - (3969 / 625 : ℝ) * D0989 x1 x2 x3 x5 x6

noncomputable def DG989 (x1 x2 x3 x5 x6 : ℝ) : ℝ :=
  E989 x2 x3 ^ 2 - (3969 / 625 : ℝ) * 4 * (98 - F989 x2 x3)

noncomputable def P989 (x1 x2 x3 x5 x6 : ℝ) : ℝ :=
  x1 * x1 * DG989 x1 x2 x3 x5 x6
    - ((3969 / 625 : ℝ) * (3969 / 625) / (39709 / 100)) * U989 x1 x2 x3 x5 x6
    - A989 x1 x2 x3 x5 x6 ^ 2

noncomputable def Psq989 (x1 x2 x3 x5 x6 : ℝ) : ℝ :=
  P989 x1 x2 x3 x5 x6 ^ 2
    - ((3969 / 625 : ℝ) * (3969 / 625) * 4 / (39709 / 100))
      * U989 x1 x2 x3 x5 x6 * (A989 x1 x2 x3 x5 x6 ^ 2)

/-- phi at pin `t` over scalars (x2, x3). -/
noncomputable def phi989at (t x2 x3 : ℝ) : ℝ :=
  (-(3969 / 625 : ℝ) * (t * t)
    + t * ((3969 / 625 : ℝ) * (-(3969 / 625) + x2 + x3 + 8)
           + 4 * x2 + 4 * x3 - x2 * x3 - 16)
    + (4 : ℝ) * x2 * ((3969 / 625) - x2 + x3)
    + (4 : ℝ) * x3 * ((3969 / 625) + x2 - x3)
    - (3969 / 625 : ℝ) * 4 * (x2 + x3))

theorem phi989at_eq (t x2 x3 : ℝ) :
    phi989at t x2 x3
      = -(3969 / 625 : ℝ) * (t * t) + t * E989 x2 x3 + F989 x2 x3 := by
  unfold phi989at E989 F989
  ring

theorem delta234_eq_phi989at (t x2 x3 : ℝ) :
    deltaX (3969 / 625) x2 x3 t 4 4 = phi989at t x2 x3 := by
  rw [d989_phi_form x2 x3 t, phi989at_eq]
  unfold E989 F989
  ring

/-- G(t) = s·t² − E·t + (98−F) equals 98 − delta234(t). -/
theorem c5_G_phi (t x2 x3 : ℝ) :
    (3969 / 625 : ℝ) * t * t - E989 x2 x3 * t + (98 - F989 x2 x3)
      = 98 - deltaX (3969 / 625) x2 x3 t 4 4 := by
  rw [delta234_eq_phi989at, phi989at_eq]
  ring

/-- `(2s·t−E)² − DG = 4s·G(t)`. -/
theorem c5_4sG (t x2 x3 : ℝ) :
    (2 * (3969 / 625) * t - E989 x2 x3) ^ 2
      - (E989 x2 x3 ^ 2 - (3969 / 625) * 4 * (98 - F989 x2 x3))
      = 4 * (3969 / 625) * ((3969 / 625) * t * t - E989 x2 x3 * t
          + (98 - F989 x2 x3)) := by
  unfold E989 F989
  ring

/-! ## Step 1: band-above-box bound -/

/-- `W² = U/k`, `0 ≤ W`, `k·(D0−2x1x4)² ≤ U` (k := 39709/100) ⟹ `2x1x4 ≤ D0+W`. -/
theorem c5_step_I {x1 x4 D0 U W : ℝ} {k : ℝ}
    (hWnn : (0 : ℝ) ≤ W)
    (hWsq : W * W = U / k)
    (hdiv : (0 : ℝ) < k)
    (hUge : k * (D0 - 2 * x1 * x4) ^ 2 ≤ U) :
    2 * x1 * x4 ≤ D0 + W := by
  have h2 : (D0 - 2 * x1 * x4) ^ 2 ≤ U / k := by
    by_contra hc
    push_neg at hc
    have h3 : U / k < (D0 - 2 * x1 * x4) ^ 2 := hc
    have h4 : U < (D0 - 2 * x1 * x4) ^ 2 * k := by
      rw [div_lt_iff₀ hdiv] at h3
      exact h3
    linarith [hUge, h4]
  have hd4W : (D0 - 2 * x1 * x4) ^ 2 ≤ W * W := by
    rw [hWsq]; exact h2
  by_cases hsign : 0 ≤ D0 - 2 * x1 * x4
  · have hle : D0 - 2 * x1 * x4 ≤ W := by
      by_contra hc
      push_neg at hc
      have h3 : W * W < (D0 - 2 * x1 * x4) * (D0 - 2 * x1 * x4) := by
        nlinarith [hWnn, hc]
      linarith [hd4W, h3]
    linarith
  · have hsn : D0 - 2 * x1 * x4 < 0 := lt_of_not_ge hsign
    have hneg : -(D0 - 2 * x1 * x4) ≤ W := by
      have h1 : (D0 - 2 * x1 * x4) ^ 2
          = (-(D0 - 2 * x1 * x4)) * (-(D0 - 2 * x1 * x4)) := by ring
      have h2 := hd4W
      rw [h1] at h2
      have h3 : (0 : ℝ) ≤ -(D0 - 2 * x1 * x4) := by linarith
      nlinarith [h2, h3, hWnn]
    linarith [hsn, hWnn, hneg]

/-! ## Step 2: root location -/

/-- `(2sB−E)² < DG`, `DG ≤ (2sx4−E)²`, `0 < DG`, `B ≤ x4`, `0 < s`
⟹ `E + sqrt(DG) ≤ 2s*x4`. -/
theorem c5_step_root {x4 B E DG : ℝ} {s : ℝ}
    (hs : (0 : ℝ) < s) (hDG : (0 : ℝ) < DG)
    (hBsq : (2 * s * B - E) ^ 2 < DG)
    (hGx4 : DG ≤ (2 * s * x4 - E) ^ 2)
    (hB4 : B ≤ x4) :
    E + Real.sqrt DG ≤ 2 * s * x4 := by
  set sqDG := Real.sqrt DG with hsq
  have hsqnn : (0 : ℝ) ≤ sqDG := Real.sqrt_nonneg _
  have hsqsq : sqDG * sqDG = DG := Real.mul_self_sqrt (le_of_lt hDG)
  have hBabs : |2 * s * B - E| < Real.sqrt DG := by
    have h1 : Real.sqrt ((2 * s * B - E) ^ 2) < Real.sqrt DG :=
      Real.sqrt_lt_sqrt (by positivity) hBsq
    rw [Real.sqrt_sq_eq_abs] at h1
    exact h1
  have hBlo : -(Real.sqrt DG) < 2 * s * B - E := by
    rw [abs_lt] at hBabs
    linarith
  have hGabs : Real.sqrt DG ≤ |2 * s * x4 - E| := by
    have h1 : Real.sqrt DG ≤ Real.sqrt ((2 * s * x4 - E) ^ 2) :=
      Real.sqrt_le_sqrt hGx4
    rw [Real.sqrt_sq_eq_abs] at h1
    exact h1
  have hx4r : Real.sqrt DG ≤ 2 * s * x4 - E := by
    by_cases hz : 0 ≤ 2 * s * x4 - E
    · have h2 : |2 * s * x4 - E| = 2 * s * x4 - E := abs_of_nonneg hz
      rw [h2] at hGabs
      exact hGabs
    · have h2 : |2 * s * x4 - E| = -(2 * s * x4 - E) := abs_of_neg (lt_of_not_ge hz)
      rw [h2] at hGabs
      have h3 : 2 * s * x4 - E < 2 * s * B - E := by
        linarith [hGabs, hBlo]
      have h4 : x4 < B := by
        by_contra hc
        push_neg at hc
        have h5 : 2 * s * B ≤ 2 * s * x4 :=
          mul_le_mul_of_nonneg_left hc (by positivity)
        linarith
      exact absurd h4 (not_lt.mpr hB4)
  linarith

/-! ## Step 3: combination -/

/-- `0 ≤ x1`, `0 < s`, `E + sqrt(DG) ≤ 2sx4`, `2x1x4 ≤ D0+W`
⟹ `x1E − sD0 + x1·sqrtDG ≤ sW`. -/
theorem c5_step_comb {x1 x4 D0 E W DG : ℝ} {s : ℝ}
    (hx1 : (0 : ℝ) ≤ x1) (hs : (0 : ℝ) < s)
    (hroot : E + Real.sqrt DG ≤ 2 * s * x4)
    (hI : 2 * x1 * x4 ≤ D0 + W) :
    x1 * E - s * D0 + x1 * Real.sqrt DG ≤ s * W := by
  have hsqnn : (0 : ℝ) ≤ Real.sqrt DG := Real.sqrt_nonneg _
  have h1 : 2 * s * x1 * x4 ≥ x1 * E + x1 * Real.sqrt DG := by
    nlinarith [hx1, hroot]
  have h2 : 2 * s * x1 * x4 ≤ s * D0 + s * W := by
    nlinarith [hs, hI]
  linarith

/-! ## Step 4: the two contradiction cases (division-free forms) -/

/-- Case A ≥ 0: `A + x1·sqrtDG ≤ sW`, `P = x1²DG − s²W² − A²`,
`0 ≤ x1`, `0 ≤ A`, `0 ≤ W`, `0 < s` ⟹ `P ≤ 0`. -/
theorem c5_final_A {x1 W A DG P : ℝ} {s : ℝ}
    (hx1 : (0 : ℝ) ≤ x1) (hs : (0 : ℝ) < s)
    (hWnn : (0 : ℝ) ≤ W) (hA : (0 : ℝ) ≤ A)
    (hDGnn : (0 : ℝ) ≤ DG)
    (hsqDGnn : (0 : ℝ) ≤ Real.sqrt DG)
    (hchain : A + x1 * Real.sqrt DG ≤ s * W)
    (hPdef : P = x1 * x1 * DG - s * s * (W * W) - A ^ 2) :
    P ≤ 0 := by
  rw [pow_two] at hPdef
  have h2 : (0 : ℝ) ≤ x1 * Real.sqrt DG := by nlinarith [hx1, hsqDGnn]
  have h3 : (0 : ℝ) ≤ s * W - A := by linarith
  have h1 : x1 * Real.sqrt DG ≤ s * W - A := by linarith
  have h4 : (x1 * Real.sqrt DG) * (x1 * Real.sqrt DG)
      ≤ (s * W - A) * (s * W - A) := by
    nlinarith [h2, h3, h1]
  have h5 : (x1 * Real.sqrt DG) * (x1 * Real.sqrt DG)
      = x1 * x1 * (Real.sqrt DG * Real.sqrt DG) := by ring
  have h5b : x1 * x1 * (Real.sqrt DG * Real.sqrt DG) = x1 * x1 * DG := by
    rw [Real.mul_self_sqrt hDGnn]
  have h6 : (s * W - A) * (s * W - A)
      = (s * W) * (s * W) - 2 * (s * W) * A + A * A := by ring
  have h7 : (s * W) * (s * W) = s * s * (W * W) := by ring
  rw [h5, h5b, h6, h7] at h4
  have h10 : P ≤ -2 * (s * W) * A := by
    have h11 : x1 * x1 * DG
        ≤ s * s * (W * W) - 2 * (s * W) * A + A * A := by
      linarith [h4]
    linarith [h11, hPdef]
  have h13 : (0 : ℝ) ≤ s * W := by nlinarith [hs, hWnn]
  have h14 : (0 : ℝ) ≤ (s * W) * A := by nlinarith [h13, hA]
  linarith

/-- Case A < 0: `A + x1·sqrtDG ≤ sW`, `0 < P`,
`0 < P² − 4s²W²A²` ⟹ False. -/
theorem c5_final_B {x1 W A DG P : ℝ} {s : ℝ}
    (hx1 : (0 : ℝ) ≤ x1) (hs : (0 : ℝ) < s)
    (hWnn : (0 : ℝ) ≤ W)
    (hAn : A < 0)
    (hPP : (0 : ℝ) < P)
    (hDGnn : (0 : ℝ) ≤ DG)
    (hsqDGnn : (0 : ℝ) ≤ Real.sqrt DG)
    (hchain : A + x1 * Real.sqrt DG ≤ s * W)
    (hPPsq : (0 : ℝ) < P ^ 2 - 4 * s * s * (W * W) * (A ^ 2))
    (hPdef : P = x1 * x1 * DG - s * s * (W * W) - A ^ 2) : False := by
  rw [pow_two] at hPdef
  rw [pow_two P, pow_two A] at hPPsq
  have h2 : (0 : ℝ) ≤ x1 * Real.sqrt DG := by nlinarith [hx1, hsqDGnn]
  have h3 : (0 : ℝ) ≤ s * W - A := by linarith
  have h1 : x1 * Real.sqrt DG ≤ s * W - A := by linarith
  have h4 : (x1 * Real.sqrt DG) * (x1 * Real.sqrt DG)
      ≤ (s * W - A) * (s * W - A) := by
    nlinarith [h2, h3, h1]
  have h5 : (x1 * Real.sqrt DG) * (x1 * Real.sqrt DG)
      = x1 * x1 * (Real.sqrt DG * Real.sqrt DG) := by ring
  have h5b : x1 * x1 * (Real.sqrt DG * Real.sqrt DG) = x1 * x1 * DG := by
    rw [Real.mul_self_sqrt hDGnn]
  have h6 : (s * W - A) * (s * W - A)
      = (s * W) * (s * W) - 2 * (s * W) * A + A * A := by ring
  have h7 : (s * W) * (s * W) = s * s * (W * W) := by ring
  rw [h5, h5b, h6, h7] at h4
  have h10 : P ≤ 2 * s * W * (-A) := by
    have h11 : x1 * x1 * DG
        ≤ s * s * (W * W) - 2 * (s * W) * A + A * A := by
      linarith [h4]
    have h13 : (0 : ℝ) ≤ s * W := by nlinarith [hs, hWnn]
    linarith [h11, hPdef]
  have hW0 : (0 : ℝ) ≤ s * W := by nlinarith [hs, hWnn]
  have hP2 : P * P ≤ (2 * s * W * (-A)) * (2 * s * W * (-A)) := by
    nlinarith [hPP, h10, hW0]
  have hPsqT : (2 * s * W * (-A)) * (2 * s * W * (-A))
      = 4 * s * s * (W * W) * (A * A) := by ring
  rw [hPsqT] at hP2
  linarith [hPPsq, hP2]

/-- Psq989 unfold (for the C5 bridge). -/
theorem unfold_Psq989_eq (x1 x2 x3 x5 x6 : ℝ) :
    Psq989 x1 x2 x3 x5 x6
      = P989 x1 x2 x3 x5 x6 ^ 2
        - ((3969 / 625) * (3969 / 625) * 4 / (39709 / 100)) * U989 x1 x2 x3 x5 x6
          * (A989 x1 x2 x3 x5 x6 ^ 2) := rfl

/-! ## Assembling case989C5 -/

theorem case989C5 (x1 x2 x3 x4 x5 x6 : ℝ)
    (hx1 : (0 : ℝ) ≤ x1)
    (hB : (90601 : ℝ) / 10000 ≤ x4 ∧ x4 ≤ 7056 / 625)
    (hP0 : 0 < phi989at (90601 / 10000) x2 x3 - 98)
    (hPP : 0 < P989 x1 x2 x3 x5 x6)
    (hPPsq : 0 < Psq989 x1 x2 x3 x5 x6)
    (hL : ¬ ((4 : ℝ) * x1 * deltaX x1 x2 x3 x4 x5 x6
        < (39609 / 100 : ℝ) * (deltaX4 x1 x2 x3 x4 x5 x6) ^ 2))
    (hR : ¬ ((98 : ℝ) < deltaX (3969 / 625) x2 x3 x4 4 4)) : False := by
  have hs : (0 : ℝ) < 3969 / 625 := by positivity
  have hUdef : U989 x1 x2 x3 x5 x6
      = (-x1 * x1 - x2 * x2 - x6 * x6 + 2 * x1 * x6 + 2 * x1 * x2 + 2 * x2 * x6) *
        (-x1 * x1 - x3 * x3 - x5 * x5 + 2 * x1 * x5 + 2 * x1 * x3 + 2 * x3 * x5) := rfl
  -- Step 1: U ≥ k·(D0−2x1x4)² via the identity + hL  (k = 39709/100)
  have hd4 : deltaX4 x1 x2 x3 x4 x5 x6 = D0989 x1 x2 x3 x5 x6 - 2 * x1 * x4 := by
    rw [d989_deltaX4]; unfold D0989; ring
  rw [hd4] at hL
  have hdisc := d989_idisc x1 x2 x3 x4 x5 x6
  rw [hd4, ← hUdef] at hdisc
  have hUge : (39709 / 100 : ℝ) * (D0989 x1 x2 x3 x5 x6 - 2 * x1 * x4) ^ 2
      ≤ U989 x1 x2 x3 x5 x6 := by
    have h1 : (39609 / 100 : ℝ) * (D0989 x1 x2 x3 x5 x6 - 2 * x1 * x4) ^ 2
        ≤ 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := not_lt.mp hL
    linarith [h1, hdisc]
  -- W (as the explicit sqrt term; kept unfolded everywhere)
  have hWnn : (0 : ℝ) ≤ Real.sqrt (U989 x1 x2 x3 x5 x6 / (39709 / 100)) :=
    Real.sqrt_nonneg _
  have hU989nn : (0 : ℝ) ≤ U989 x1 x2 x3 x5 x6 := by
    have hsq0 : (0 : ℝ) ≤ (D0989 x1 x2 x3 x5 x6 - 2 * x1 * x4) ^ 2 := sq_nonneg _
    have hk0 : (0 : ℝ) ≤ (39709 / 100) * (D0989 x1 x2 x3 x5 x6 - 2 * x1 * x4) ^ 2 := by
      nlinarith [hsq0]
    linarith [hUge, hk0]
  have hWsq : Real.sqrt (U989 x1 x2 x3 x5 x6 / (39709 / 100))
      * Real.sqrt (U989 x1 x2 x3 x5 x6 / (39709 / 100))
      = U989 x1 x2 x3 x5 x6 / (39709 / 100) :=
    Real.mul_self_sqrt (div_nonneg hU989nn (by norm_num))
  -- Step 1 → hI
  have hI : 2 * x1 * x4 ≤ D0989 x1 x2 x3 x5 x6
      + Real.sqrt (U989 x1 x2 x3 x5 x6 / (39709 / 100)) :=
    c5_step_I hWnn hWsq (by positivity) hUge
  -- G(B) < 0 from hP0 (via c5_G_phi + the delta234 translation)
  have hGB : (3969 / 625 : ℝ) * ((90601 : ℝ) / 10000) * ((90601 : ℝ) / 10000)
      - E989 x2 x3 * ((90601 : ℝ) / 10000) + (98 - F989 x2 x3) < 0 := by
    have h1 := c5_G_phi ((90601 : ℝ) / 10000) x2 x3
    rw [delta234_eq_phi989at] at h1
    linarith [h1, hP0]
  -- (2sB−E)² < DG989 (via c5_4sG at B + hGB)
  have hBsq : (2 * (3969 / 625) * ((90601 : ℝ) / 10000) - E989 x2 x3) ^ 2
      < DG989 x1 x2 x3 x5 x6 := by
    have hDGd : DG989 x1 x2 x3 x5 x6
        = E989 x2 x3 ^ 2 - (3969 / 625 : ℝ) * 4 * (98 - F989 x2 x3) := rfl
    have h1 := c5_4sG ((90601 : ℝ) / 10000) x2 x3
    rw [c5_G_phi ((90601 : ℝ) / 10000) x2 x3] at h1
    rw [delta234_eq_phi989at, ← hDGd] at h1
    have h5 : (0 : ℝ) < 3969 / 625 := by positivity
    have h6 : (0 : ℝ) > 4 * (3969 / 625) * (98 - phi989at ((90601 : ℝ) / 10000) x2 x3) := by
      have h7 : 0 < phi989at ((90601 : ℝ) / 10000) x2 x3 - 98 := hP0
      have h8 : 0 < phi989at ((90601 : ℝ) / 10000) x2 x3 := by linarith
      have h9 : (0 : ℝ) ≤ 4 * (3969 / 625) := by positivity
      have h10 : 98 - phi989at ((90601 : ℝ) / 10000) x2 x3 < 0 := by linarith
      nlinarith [h9, h10]
    have h11 : (98 - phi989at ((90601 : ℝ) / 10000) x2 x3)
        = (3969 / 625 : ℝ) * ((90601 : ℝ) / 10000) * ((90601 : ℝ) / 10000)
          - E989 x2 x3 * ((90601 : ℝ) / 10000) + (98 - F989 x2 x3) := by
      rw [c5_G_phi ((90601 : ℝ) / 10000) x2 x3, delta234_eq_phi989at]
    rw [h11] at h1 h6
    linarith [h1, h6]
  -- DG989 > 0
  have hDGpos : (0 : ℝ) < DG989 x1 x2 x3 x5 x6 := by
    have hsq : (0 : ℝ) ≤ (2 * (3969 / 625) * ((90601 : ℝ) / 10000) - E989 x2 x3) ^ 2 :=
      sq_nonneg _
    linarith
  -- φ(x4) ≤ 98 from hR; G(x4) ≥ 0; DG989 ≤ (2sx4−E)²
  have hGx4 : DG989 x1 x2 x3 x5 x6
      ≤ (2 * (3969 / 625) * x4 - E989 x2 x3) ^ 2 := by
    have h4 : deltaX (3969 / 625) x2 x3 x4 4 4 ≤ 98 := not_lt.mp hR
    have h3 : (3969 / 625 : ℝ) * x4 * x4 - E989 x2 x3 * x4 + (98 - F989 x2 x3) ≥ 0 := by
      rw [c5_G_phi x4 x2 x3]
      linarith [h4]
    have h5' : (0 : ℝ) ≤ 4 * (3969 / 625) := by positivity
    have h6 : (0 : ℝ) ≤ 4 * (3969 / 625) * ((3969 / 625) * x4 * x4
        - E989 x2 x3 * x4 + (98 - F989 x2 x3)) := mul_nonneg h5' h3
    have h1 := c5_4sG x4 x2 x3
    have hDGd : DG989 x1 x2 x3 x5 x6
        = E989 x2 x3 ^ 2 - (3969 / 625 : ℝ) * 4 * (98 - F989 x2 x3) := rfl
    rw [← hDGd] at h1
    linarith [h1, h6]
  -- Step 2 → root location
  have hroot : E989 x2 x3 + Real.sqrt (DG989 x1 x2 x3 x5 x6)
      ≤ 2 * (3969 / 625) * x4 :=
    c5_step_root hs hDGpos hBsq hGx4 hB.1
  -- the chain (via c5_step_comb; A989 unfolds definitionally)
  have hcomb : A989 x1 x2 x3 x5 x6
      + x1 * Real.sqrt (DG989 x1 x2 x3 x5 x6)
      ≤ (3969 / 625) * Real.sqrt (U989 x1 x2 x3 x5 x6 / (39709 / 100)) :=
    c5_step_comb (x1 := x1) (D0 := D0989 x1 x2 x3 x5 x6) (E := E989 x2 x3)
      (W := Real.sqrt (U989 x1 x2 x3 x5 x6 / (39709 / 100)))
      (DG := DG989 x1 x2 x3 x5 x6) (s := (3969 / 625 : ℝ)) hx1 hs hroot hI
  -- P989's shape in terms of W (W² = U/k):
  have hsWK : ((3969 / 625) * (3969 / 625) / (39709 / 100)) * U989 x1 x2 x3 x5 x6
      = (3969 / 625) * (3969 / 625)
        * (Real.sqrt (U989 x1 x2 x3 x5 x6 / (39709 / 100))
          * Real.sqrt (U989 x1 x2 x3 x5 x6 / (39709 / 100))) := by
    rw [hWsq]
    field_simp
  have hPdef : P989 x1 x2 x3 x5 x6
      = x1 * x1 * DG989 x1 x2 x3 x5 x6
        - (3969 / 625) * (3969 / 625)
          * (Real.sqrt (U989 x1 x2 x3 x5 x6 / (39709 / 100))
            * Real.sqrt (U989 x1 x2 x3 x5 x6 / (39709 / 100)))
        - A989 x1 x2 x3 x5 x6 ^ 2 := by
    unfold P989
    rw [hsWK]
  -- A sign case split
  by_cases hA : 0 ≤ A989 x1 x2 x3 x5 x6
  · have hPle : P989 x1 x2 x3 x5 x6 ≤ 0 :=
      c5_final_A (s := (3969 / 625 : ℝ)) hx1 hs
        (Real.sqrt_nonneg _) hA (le_of_lt hDGpos)
        (Real.sqrt_nonneg _) hcomb hPdef
    linarith [hPP, hPle]
  · have hAn : A989 x1 x2 x3 x5 x6 < 0 := by linarith
    have hconv4 : ((3969 / 625) * (3969 / 625) * 4 / (39709 / 100))
        * U989 x1 x2 x3 x5 x6
        = 4 * (3969 / 625) * (3969 / 625)
          * (Real.sqrt (U989 x1 x2 x3 x5 x6 / (39709 / 100))
            * Real.sqrt (U989 x1 x2 x3 x5 x6 / (39709 / 100))) := by
      rw [hWsq]
      ring
    have hPPsq' : 0 < P989 x1 x2 x3 x5 x6 ^ 2
        - 4 * (3969 / 625) * (3969 / 625)
          * (Real.sqrt (U989 x1 x2 x3 x5 x6 / (39709 / 100))
            * Real.sqrt (U989 x1 x2 x3 x5 x6 / (39709 / 100)))
          * (A989 x1 x2 x3 x5 x6 ^ 2) := by
      have hPPsq0 : 0 < Psq989 x1 x2 x3 x5 x6 := hPPsq
      unfold Psq989 at hPPsq0
      rw [hconv4] at hPPsq0
      exact hPPsq0
    exact c5_final_B (s := (3969 / 625 : ℝ)) hx1 hs
      (Real.sqrt_nonneg _) hAn hPP (le_of_lt hDGpos)
      (Real.sqrt_nonneg _) hcomb hPPsq' hPdef

end Kepler.Text.TaylorSecond.NLI6.LP829Res
