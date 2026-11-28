/-
Kepler.Nli.Kernels.Gamma4.Gamma4SignWindow — lane `signcert-curv6-centered-w1`:
the **full-window sign certificate** for the V4 `y6` sample curvature
obligation `hcurv` of `g4cp_piece_6`.

## Target

`∀ t ∈ (2, 2.4635), g4cpCurv6 (5/2) (9/4) (5/2) (11/4) 2 t (−50/13) ≤ 0`

## Method (measured, see the lane `DELIVERY.md`)

The *centered / mean-value* (Taylor-model) route was probed first and is
**structurally infeasible on this shadow**: `evalTMHullD2` / `tmHullLeafProbe`
gives `err ≈ 1.6e4` already on a `w = 1/256` box (`fB.lo = 0.3275` is tight but
the remainder is destroyed by the `(A·u)²`-scale intermediates `≈ 2.5e11`
multiplying every propagated error), and the symbolic derivative
(`IExpr.derivExpr curv6SGoal 0`) is 344,189 nodes with an interval
overestimation constant `K ≈ 1.6e3` (measured on `w = 1/256 … 1/64`) — both
worse than the plain interval route.  So the certificate below is the plain
interval route, with the box partition **optimized** (greedy dyadic sweep,
`w = 15/4096 … 40/4096`) down to **51 boxes** (the predecessor lane measured
119 boxes at the uniform `w = 1/256`; `w = 1/128` fails at `t = 2`).

Each box is a kernel `checkPos` certificate on the joint shadow (`sBox`-style,
constants `mm1/π/mm2` boxed as in `Gamma4SignAtomEval`), chained with
`SignCertIcc.glue` (closed boxes, zero overlap, no continuity obligation).

No `axiom` / `sorry` / `admit` / `native_decide`; the `checkPos` leaves are
kernel `decide` (`[propext, Quot.sound]`).  Audited at the tail.
-/
import Kepler.Nli.Kernels.Gamma4.Gamma4SignAtomEval

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Kepler.Text

open Kepler.Interval

/-! ## 1. Generic window box and membership -/

/-- Window box `t ∈ [m/4096, n/4096]` (dyadic endpoints, `t` in slot 0),
with the constant boxes of `sBox` (`mm1`, `π`, `mm2`). -/
abbrev wBox (m n : ℤ) : Fin 9 → DInterval :=
  ![⟨⟨m, -12⟩, ⟨n, -12⟩⟩,
    ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩,
    ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩,
    ⟨⟨1053399, -20⟩, ⟨1063257, -20⟩⟩,
    ⟨⟨3294197, -20⟩, ⟨3294207, -20⟩⟩,
    ⟨⟨26004, -20⟩, ⟨26813, -20⟩⟩]

/-- Membership of the real assignment `curvRho t` in `wBox m n`. -/
theorem wBox_mem (m n : ℤ) {t : ℝ}
    (ht : t ∈ Set.Icc ((m : ℝ) / 4096) ((n : ℝ) / 4096)) :
    ∀ i, (wBox m n i).mem (curvRho t i) := by
  intro i
  obtain ⟨ht1, ht2⟩ := ht
  fin_cases i
  · constructor
    · show (cvDy m (-12)).toReal ≤ t
      rw [cvDy, Dyadic.toReal_def]
      have h2 : ((m : ℤ) : ℝ) * (2 : ℝ) ^ ((-12 : ℤ)) = (m : ℝ) / 4096 := by
        push_cast; ring
      rw [h2]; exact ht1
    · show t ≤ (cvDy n (-12)).toReal
      rw [cvDy, Dyadic.toReal_def]
      have h2 : ((n : ℤ) : ℝ) * (2 : ℝ) ^ ((-12 : ℤ)) = (n : ℝ) / 4096 := by
        push_cast; ring
      rw [h2]; exact ht2
  · constructor <;> simp [curvRho, wBox, cvDy, Dyadic.toReal_def]
  · constructor <;> simp [curvRho, wBox, cvDy, Dyadic.toReal_def]
  · constructor <;> simp [curvRho, wBox, cvDy, Dyadic.toReal_def]
  · constructor <;> simp [curvRho, wBox, cvDy, Dyadic.toReal_def]
  · constructor <;> simp [curvRho, wBox, cvDy, Dyadic.toReal_def]
  · obtain ⟨h1, h2⟩ := g4d_mm1_bounds
    constructor
    · show (cvDy 1053399 (-20)).toReal ≤ mm1
      rw [cvDy, Dyadic.toReal_def]
      have h3 : ((1053399 : ℤ) : ℝ) * (2 : ℝ) ^ ((-20 : ℤ)) = 1053399 / 1048576 := by norm_num
      rw [h3]
      have h4 : ((1053399 : ℝ) / 1048576) ≤ 5023 / 5000 := by norm_num
      linarith
    · show mm1 ≤ (cvDy 1063257 (-20)).toReal
      rw [cvDy, Dyadic.toReal_def]
      have h3 : ((1063257 : ℤ) : ℝ) * (2 : ℝ) ^ ((-20 : ℤ)) = 1063257 / 1048576 := by norm_num
      rw [h3]
      have h4 : (507 / 500 : ℝ) ≤ 1063257 / 1048576 := by norm_num
      linarith
  · obtain ⟨h1, h2⟩ := g4d_pi_bounds
    constructor
    · show (cvDy 3294197 (-20)).toReal ≤ Real.pi
      rw [cvDy, Dyadic.toReal_def]
      have h3 : ((3294197 : ℤ) : ℝ) * (2 : ℝ) ^ ((-20 : ℤ)) = 3294197 / 1048576 := by norm_num
      rw [h3]
      have h4 : ((3294197 : ℝ) / 1048576) ≤ 3.141592 := by norm_num
      linarith
    · show Real.pi ≤ (cvDy 3294207 (-20)).toReal
      rw [cvDy, Dyadic.toReal_def]
      have h3 : ((3294207 : ℤ) : ℝ) * (2 : ℝ) ^ ((-20 : ℤ)) = 3294207 / 1048576 := by norm_num
      rw [h3]
      have h4 : (3.1416 : ℝ) ≤ 3294207 / 1048576 := by norm_num
      linarith
  · obtain ⟨h1, h2⟩ := g4d_mm2_bounds
    constructor
    · show (cvDy 26004 (-20)).toReal ≤ mm2
      rw [cvDy, Dyadic.toReal_def]
      have h3 : ((26004 : ℤ) : ℝ) * (2 : ℝ) ^ ((-20 : ℤ)) = 26004 / 1048576 := by norm_num
      rw [h3]
      have h4 : ((26004 : ℝ) / 1048576) ≤ 0.0248 := by norm_num
      linarith
    · show mm2 ≤ (cvDy 26813 (-20)).toReal
      rw [cvDy, Dyadic.toReal_def]
      have h3 : ((26813 : ℤ) : ℝ) * (2 : ℝ) ^ ((-20 : ℤ)) = 26813 / 1048576 := by norm_num
      rw [h3]
      have h4 : (0.02557 : ℝ) ≤ 26813 / 1048576 := by norm_num
      linarith

/-! ## 2. Generic box certificate -/

/-- The sample curvature slice. -/
noncomputable abbrev curv6Sample (t : ℝ) : ℝ :=
  g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13)

/-- A passing kernel certificate on `wBox m n` gives the sign on the closed box. -/
theorem nonpos_of_check (m n : ℤ)
    (h : checkPos (fillSqrt (wBox m n) curv6SGoal) (wBox m n) = true)
    {t : ℝ} (ht : t ∈ Set.Icc ((m : ℝ) / 4096) ((n : ℝ) / 4096)) :
    curv6Sample t ≤ 0 := by
  have hmem := wBox_mem m n ht
  have hpos := checkPos_sound (fillSqrt (wBox m n) curv6SGoal) (wBox m n) h (curvRho t) hmem
  rw [evalReal_fillSqrt] at hpos
  have hgoal : curv6SGoal.evalReal (curvRho t) = -curv6Sample t := by
    rw [curv6SGoal_eval, curv6S_eval_sample t]
  rw [hgoal] at hpos
  linarith

/-- Closed-box sign certificate `[m/4096, n/4096]` from a passing kernel check. -/
theorem icc_of_check (m n : ℤ)
    (h : checkPos (fillSqrt (wBox m n) curv6SGoal) (wBox m n) = true) :
    SignCertIcc curv6Sample ((m : ℝ) / 4096) ((n : ℝ) / 4096) :=
  fun _ ht => nonpos_of_check m n h ht

/-! ## 3. Kernel certificates, one per box (greedy dyadic partition) -/

/-- Box 0: `t ∈ [8192/4096, 8221/4096]` (width 29/4096). -/
theorem w_pass_0 : checkPos (fillSqrt (wBox 8192 8221) curv6SGoal) (wBox 8192 8221) = true := by
  decide

/-- Box 1: `t ∈ [8221/4096, 8250/4096]` (width 29/4096). -/
theorem w_pass_1 : checkPos (fillSqrt (wBox 8221 8250) curv6SGoal) (wBox 8221 8250) = true := by
  decide

/-- Box 2: `t ∈ [8250/4096, 8279/4096]` (width 29/4096). -/
theorem w_pass_2 : checkPos (fillSqrt (wBox 8250 8279) curv6SGoal) (wBox 8250 8279) = true := by
  decide

/-- Box 3: `t ∈ [8279/4096, 8310/4096]` (width 31/4096). -/
theorem w_pass_3 : checkPos (fillSqrt (wBox 8279 8310) curv6SGoal) (wBox 8279 8310) = true := by
  decide

/-- Box 4: `t ∈ [8310/4096, 8341/4096]` (width 31/4096). -/
theorem w_pass_4 : checkPos (fillSqrt (wBox 8310 8341) curv6SGoal) (wBox 8310 8341) = true := by
  decide

/-- Box 5: `t ∈ [8341/4096, 8372/4096]` (width 31/4096). -/
theorem w_pass_5 : checkPos (fillSqrt (wBox 8341 8372) curv6SGoal) (wBox 8341 8372) = true := by
  decide

/-- Box 6: `t ∈ [8372/4096, 8403/4096]` (width 31/4096). -/
theorem w_pass_6 : checkPos (fillSqrt (wBox 8372 8403) curv6SGoal) (wBox 8372 8403) = true := by
  decide

/-- Box 7: `t ∈ [8403/4096, 8434/4096]` (width 31/4096). -/
theorem w_pass_7 : checkPos (fillSqrt (wBox 8403 8434) curv6SGoal) (wBox 8403 8434) = true := by
  decide

/-- Box 8: `t ∈ [8434/4096, 8468/4096]` (width 34/4096). -/
theorem w_pass_8 : checkPos (fillSqrt (wBox 8434 8468) curv6SGoal) (wBox 8434 8468) = true := by
  decide

/-- Box 9: `t ∈ [8468/4096, 8502/4096]` (width 34/4096). -/
theorem w_pass_9 : checkPos (fillSqrt (wBox 8468 8502) curv6SGoal) (wBox 8468 8502) = true := by
  decide

/-- Box 10: `t ∈ [8502/4096, 8536/4096]` (width 34/4096). -/
theorem w_pass_10 : checkPos (fillSqrt (wBox 8502 8536) curv6SGoal) (wBox 8502 8536) = true := by
  decide

/-- Box 11: `t ∈ [8536/4096, 8570/4096]` (width 34/4096). -/
theorem w_pass_11 : checkPos (fillSqrt (wBox 8536 8570) curv6SGoal) (wBox 8536 8570) = true := by
  decide

/-- Box 12: `t ∈ [8570/4096, 8607/4096]` (width 37/4096). -/
theorem w_pass_12 : checkPos (fillSqrt (wBox 8570 8607) curv6SGoal) (wBox 8570 8607) = true := by
  decide

/-- Box 13: `t ∈ [8607/4096, 8644/4096]` (width 37/4096). -/
theorem w_pass_13 : checkPos (fillSqrt (wBox 8607 8644) curv6SGoal) (wBox 8607 8644) = true := by
  decide

/-- Box 14: `t ∈ [8644/4096, 8681/4096]` (width 37/4096). -/
theorem w_pass_14 : checkPos (fillSqrt (wBox 8644 8681) curv6SGoal) (wBox 8644 8681) = true := by
  decide

/-- Box 15: `t ∈ [8681/4096, 8721/4096]` (width 40/4096). -/
theorem w_pass_15 : checkPos (fillSqrt (wBox 8681 8721) curv6SGoal) (wBox 8681 8721) = true := by
  decide

/-- Box 16: `t ∈ [8721/4096, 8761/4096]` (width 40/4096). -/
theorem w_pass_16 : checkPos (fillSqrt (wBox 8721 8761) curv6SGoal) (wBox 8721 8761) = true := by
  decide

/-- Box 17: `t ∈ [8761/4096, 8801/4096]` (width 40/4096). -/
theorem w_pass_17 : checkPos (fillSqrt (wBox 8761 8801) curv6SGoal) (wBox 8761 8801) = true := by
  decide

/-- Box 18: `t ∈ [8801/4096, 8841/4096]` (width 40/4096). -/
theorem w_pass_18 : checkPos (fillSqrt (wBox 8801 8841) curv6SGoal) (wBox 8801 8841) = true := by
  decide

/-- Box 19: `t ∈ [8841/4096, 8881/4096]` (width 40/4096). -/
theorem w_pass_19 : checkPos (fillSqrt (wBox 8841 8881) curv6SGoal) (wBox 8841 8881) = true := by
  decide

/-- Box 20: `t ∈ [8881/4096, 8921/4096]` (width 40/4096). -/
theorem w_pass_20 : checkPos (fillSqrt (wBox 8881 8921) curv6SGoal) (wBox 8881 8921) = true := by
  decide

/-- Box 21: `t ∈ [8921/4096, 8961/4096]` (width 40/4096). -/
theorem w_pass_21 : checkPos (fillSqrt (wBox 8921 8961) curv6SGoal) (wBox 8921 8961) = true := by
  decide

/-- Box 22: `t ∈ [8961/4096, 9001/4096]` (width 40/4096). -/
theorem w_pass_22 : checkPos (fillSqrt (wBox 8961 9001) curv6SGoal) (wBox 8961 9001) = true := by
  decide

/-- Box 23: `t ∈ [9001/4096, 9041/4096]` (width 40/4096). -/
theorem w_pass_23 : checkPos (fillSqrt (wBox 9001 9041) curv6SGoal) (wBox 9001 9041) = true := by
  decide

/-- Box 24: `t ∈ [9041/4096, 9081/4096]` (width 40/4096). -/
theorem w_pass_24 : checkPos (fillSqrt (wBox 9041 9081) curv6SGoal) (wBox 9041 9081) = true := by
  decide

/-- Box 25: `t ∈ [9081/4096, 9121/4096]` (width 40/4096). -/
theorem w_pass_25 : checkPos (fillSqrt (wBox 9081 9121) curv6SGoal) (wBox 9081 9121) = true := by
  decide

/-- Box 26: `t ∈ [9121/4096, 9161/4096]` (width 40/4096). -/
theorem w_pass_26 : checkPos (fillSqrt (wBox 9121 9161) curv6SGoal) (wBox 9121 9161) = true := by
  decide

/-- Box 27: `t ∈ [9161/4096, 9201/4096]` (width 40/4096). -/
theorem w_pass_27 : checkPos (fillSqrt (wBox 9161 9201) curv6SGoal) (wBox 9161 9201) = true := by
  decide

/-- Box 28: `t ∈ [9201/4096, 9241/4096]` (width 40/4096). -/
theorem w_pass_28 : checkPos (fillSqrt (wBox 9201 9241) curv6SGoal) (wBox 9201 9241) = true := by
  decide

/-- Box 29: `t ∈ [9241/4096, 9281/4096]` (width 40/4096). -/
theorem w_pass_29 : checkPos (fillSqrt (wBox 9241 9281) curv6SGoal) (wBox 9241 9281) = true := by
  decide

/-- Box 30: `t ∈ [9281/4096, 9321/4096]` (width 40/4096). -/
theorem w_pass_30 : checkPos (fillSqrt (wBox 9281 9321) curv6SGoal) (wBox 9281 9321) = true := by
  decide

/-- Box 31: `t ∈ [9321/4096, 9361/4096]` (width 40/4096). -/
theorem w_pass_31 : checkPos (fillSqrt (wBox 9321 9361) curv6SGoal) (wBox 9321 9361) = true := by
  decide

/-- Box 32: `t ∈ [9361/4096, 9401/4096]` (width 40/4096). -/
theorem w_pass_32 : checkPos (fillSqrt (wBox 9361 9401) curv6SGoal) (wBox 9361 9401) = true := by
  decide

/-- Box 33: `t ∈ [9401/4096, 9441/4096]` (width 40/4096). -/
theorem w_pass_33 : checkPos (fillSqrt (wBox 9401 9441) curv6SGoal) (wBox 9401 9441) = true := by
  decide

/-- Box 34: `t ∈ [9441/4096, 9481/4096]` (width 40/4096). -/
theorem w_pass_34 : checkPos (fillSqrt (wBox 9441 9481) curv6SGoal) (wBox 9441 9481) = true := by
  decide

/-- Box 35: `t ∈ [9481/4096, 9521/4096]` (width 40/4096). -/
theorem w_pass_35 : checkPos (fillSqrt (wBox 9481 9521) curv6SGoal) (wBox 9481 9521) = true := by
  decide

/-- Box 36: `t ∈ [9521/4096, 9561/4096]` (width 40/4096). -/
theorem w_pass_36 : checkPos (fillSqrt (wBox 9521 9561) curv6SGoal) (wBox 9521 9561) = true := by
  decide

/-- Box 37: `t ∈ [9561/4096, 9601/4096]` (width 40/4096). -/
theorem w_pass_37 : checkPos (fillSqrt (wBox 9561 9601) curv6SGoal) (wBox 9561 9601) = true := by
  decide

/-- Box 38: `t ∈ [9601/4096, 9641/4096]` (width 40/4096). -/
theorem w_pass_38 : checkPos (fillSqrt (wBox 9601 9641) curv6SGoal) (wBox 9601 9641) = true := by
  decide

/-- Box 39: `t ∈ [9641/4096, 9681/4096]` (width 40/4096). -/
theorem w_pass_39 : checkPos (fillSqrt (wBox 9641 9681) curv6SGoal) (wBox 9641 9681) = true := by
  decide

/-- Box 40: `t ∈ [9681/4096, 9721/4096]` (width 40/4096). -/
theorem w_pass_40 : checkPos (fillSqrt (wBox 9681 9721) curv6SGoal) (wBox 9681 9721) = true := by
  decide

/-- Box 41: `t ∈ [9721/4096, 9761/4096]` (width 40/4096). -/
theorem w_pass_41 : checkPos (fillSqrt (wBox 9721 9761) curv6SGoal) (wBox 9721 9761) = true := by
  decide

/-- Box 42: `t ∈ [9761/4096, 9801/4096]` (width 40/4096). -/
theorem w_pass_42 : checkPos (fillSqrt (wBox 9761 9801) curv6SGoal) (wBox 9761 9801) = true := by
  decide

/-- Box 43: `t ∈ [9801/4096, 9841/4096]` (width 40/4096). -/
theorem w_pass_43 : checkPos (fillSqrt (wBox 9801 9841) curv6SGoal) (wBox 9801 9841) = true := by
  decide

/-- Box 44: `t ∈ [9841/4096, 9881/4096]` (width 40/4096). -/
theorem w_pass_44 : checkPos (fillSqrt (wBox 9841 9881) curv6SGoal) (wBox 9841 9881) = true := by
  decide

/-- Box 45: `t ∈ [9881/4096, 9921/4096]` (width 40/4096). -/
theorem w_pass_45 : checkPos (fillSqrt (wBox 9881 9921) curv6SGoal) (wBox 9881 9921) = true := by
  decide

/-- Box 46: `t ∈ [9921/4096, 9961/4096]` (width 40/4096). -/
theorem w_pass_46 : checkPos (fillSqrt (wBox 9921 9961) curv6SGoal) (wBox 9921 9961) = true := by
  decide

/-- Box 47: `t ∈ [9961/4096, 10001/4096]` (width 40/4096). -/
theorem w_pass_47 : checkPos (fillSqrt (wBox 9961 10001) curv6SGoal) (wBox 9961 10001) = true := by
  decide

/-- Box 48: `t ∈ [10001/4096, 10041/4096]` (width 40/4096). -/
theorem w_pass_48 : checkPos (fillSqrt (wBox 10001 10041) curv6SGoal) (wBox 10001 10041) = true := by
  decide

/-- Box 49: `t ∈ [10041/4096, 10081/4096]` (width 40/4096). -/
theorem w_pass_49 : checkPos (fillSqrt (wBox 10041 10081) curv6SGoal) (wBox 10041 10081) = true := by
  decide

/-- Box 50: `t ∈ [10081/4096, 10096/4096]` (width 15/4096). -/
theorem w_pass_50 : checkPos (fillSqrt (wBox 10081 10096) curv6SGoal) (wBox 10081 10096) = true := by
  decide


/-! ## 4. Chain: contiguous closed boxes ⇒ whole window -/

/-- The chained window `[8192/4096, 10096/4096]`. -/
theorem w_chain : SignCertIcc curv6Sample ((8192 : ℝ) / 4096) ((10096 : ℝ) / 4096) := by
  have h0 := icc_of_check 8192 8221 w_pass_0
  have h1 := SignCertIcc.glue h0 (icc_of_check 8221 8250 w_pass_1)
  have h2 := SignCertIcc.glue h1 (icc_of_check 8250 8279 w_pass_2)
  have h3 := SignCertIcc.glue h2 (icc_of_check 8279 8310 w_pass_3)
  have h4 := SignCertIcc.glue h3 (icc_of_check 8310 8341 w_pass_4)
  have h5 := SignCertIcc.glue h4 (icc_of_check 8341 8372 w_pass_5)
  have h6 := SignCertIcc.glue h5 (icc_of_check 8372 8403 w_pass_6)
  have h7 := SignCertIcc.glue h6 (icc_of_check 8403 8434 w_pass_7)
  have h8 := SignCertIcc.glue h7 (icc_of_check 8434 8468 w_pass_8)
  have h9 := SignCertIcc.glue h8 (icc_of_check 8468 8502 w_pass_9)
  have h10 := SignCertIcc.glue h9 (icc_of_check 8502 8536 w_pass_10)
  have h11 := SignCertIcc.glue h10 (icc_of_check 8536 8570 w_pass_11)
  have h12 := SignCertIcc.glue h11 (icc_of_check 8570 8607 w_pass_12)
  have h13 := SignCertIcc.glue h12 (icc_of_check 8607 8644 w_pass_13)
  have h14 := SignCertIcc.glue h13 (icc_of_check 8644 8681 w_pass_14)
  have h15 := SignCertIcc.glue h14 (icc_of_check 8681 8721 w_pass_15)
  have h16 := SignCertIcc.glue h15 (icc_of_check 8721 8761 w_pass_16)
  have h17 := SignCertIcc.glue h16 (icc_of_check 8761 8801 w_pass_17)
  have h18 := SignCertIcc.glue h17 (icc_of_check 8801 8841 w_pass_18)
  have h19 := SignCertIcc.glue h18 (icc_of_check 8841 8881 w_pass_19)
  have h20 := SignCertIcc.glue h19 (icc_of_check 8881 8921 w_pass_20)
  have h21 := SignCertIcc.glue h20 (icc_of_check 8921 8961 w_pass_21)
  have h22 := SignCertIcc.glue h21 (icc_of_check 8961 9001 w_pass_22)
  have h23 := SignCertIcc.glue h22 (icc_of_check 9001 9041 w_pass_23)
  have h24 := SignCertIcc.glue h23 (icc_of_check 9041 9081 w_pass_24)
  have h25 := SignCertIcc.glue h24 (icc_of_check 9081 9121 w_pass_25)
  have h26 := SignCertIcc.glue h25 (icc_of_check 9121 9161 w_pass_26)
  have h27 := SignCertIcc.glue h26 (icc_of_check 9161 9201 w_pass_27)
  have h28 := SignCertIcc.glue h27 (icc_of_check 9201 9241 w_pass_28)
  have h29 := SignCertIcc.glue h28 (icc_of_check 9241 9281 w_pass_29)
  have h30 := SignCertIcc.glue h29 (icc_of_check 9281 9321 w_pass_30)
  have h31 := SignCertIcc.glue h30 (icc_of_check 9321 9361 w_pass_31)
  have h32 := SignCertIcc.glue h31 (icc_of_check 9361 9401 w_pass_32)
  have h33 := SignCertIcc.glue h32 (icc_of_check 9401 9441 w_pass_33)
  have h34 := SignCertIcc.glue h33 (icc_of_check 9441 9481 w_pass_34)
  have h35 := SignCertIcc.glue h34 (icc_of_check 9481 9521 w_pass_35)
  have h36 := SignCertIcc.glue h35 (icc_of_check 9521 9561 w_pass_36)
  have h37 := SignCertIcc.glue h36 (icc_of_check 9561 9601 w_pass_37)
  have h38 := SignCertIcc.glue h37 (icc_of_check 9601 9641 w_pass_38)
  have h39 := SignCertIcc.glue h38 (icc_of_check 9641 9681 w_pass_39)
  have h40 := SignCertIcc.glue h39 (icc_of_check 9681 9721 w_pass_40)
  have h41 := SignCertIcc.glue h40 (icc_of_check 9721 9761 w_pass_41)
  have h42 := SignCertIcc.glue h41 (icc_of_check 9761 9801 w_pass_42)
  have h43 := SignCertIcc.glue h42 (icc_of_check 9801 9841 w_pass_43)
  have h44 := SignCertIcc.glue h43 (icc_of_check 9841 9881 w_pass_44)
  have h45 := SignCertIcc.glue h44 (icc_of_check 9881 9921 w_pass_45)
  have h46 := SignCertIcc.glue h45 (icc_of_check 9921 9961 w_pass_46)
  have h47 := SignCertIcc.glue h46 (icc_of_check 9961 10001 w_pass_47)
  have h48 := SignCertIcc.glue h47 (icc_of_check 10001 10041 w_pass_48)
  have h49 := SignCertIcc.glue h48 (icc_of_check 10041 10081 w_pass_49)
  have h50 := SignCertIcc.glue h49 (icc_of_check 10081 10096 w_pass_50)
  exact h50


/-! ## 5. The obligation on the open interval `(2, 2.4635)` -/

/-- **`hcurv` of the V4 `y6` piece at the sample**: the curvature function is
nonpositive on the whole window `(2, 2.4635)`. -/
theorem curv6_hcurv_sample :
    Kepler.Nli.Core.SignCert curv6Sample 2 2.4635 :=
  (SignCertIcc.toSignCert (f := curv6Sample) w_chain).weaken (by norm_num) (by norm_num)

/-- The plain `∀ t ∈ Ioo` form of `hcurv`. -/
theorem curv6_nonpos_window {t : ℝ} (ht : t ∈ Set.Ioo (2 : ℝ) 2.4635) :
    g4cpCurv6 (5 / 2) (9 / 4) (5 / 2) (11 / 4) 2 t (-50 / 13) ≤ 0 :=
  curv6_hcurv_sample.nonpos t ht

/-! ## Audit -/

#print axioms Kepler.Text.wBox_mem
#print axioms Kepler.Text.nonpos_of_check
#print axioms Kepler.Text.icc_of_check
#print axioms Kepler.Text.w_chain
#print axioms Kepler.Text.curv6_hcurv_sample
#print axioms Kepler.Text.curv6_nonpos_window

end Kepler.Text
