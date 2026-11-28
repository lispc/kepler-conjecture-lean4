/-
Kepler.Nli.Kernels.Gamma4.Gamma4ConcavePieces — lane `qitnpea-v4-concave-w1`:
the V4 concavity pieces of the QITNPEA single-table route.

## What this file contains

1. **Explicit second-derivative closed forms** for every `yᵢ`-slice of
   `gamma4fgcy · lmfun`, assembled *only* from on-disk atoms
   (`volY_hasDerivAt2_y*`, `ztgDihY2_y*`, `g4dDDihY*`) plus `lmfun`'s slope.
   These are the `g4cpCurv*` definitions.
2. **Correctness of the closed forms**: `g4cpCurv*` really is the second
   derivative of the slice (`g4cp_hasDerivAt2_*`), proved from the on-disk
   first/second-derivative lemmas.  This is the "C.2 real-valued identity"
   that the y6 pilot never reached.
3. **The concavity pieces**: for each (slot, interval) pair of the first wave,
   `ConcaveOn ℝ (Icc lo hi)` of the slice, *conditional on* the pointwise
   curvature inequality `g4cpCurv* ≤ 0` on the open interval.  That inequality
   is the residual mathematical obligation (a certified numeric sign, not an
   algebraic identity); see `DELIVERY.md`.

## Roster (see DELIVERY.md §1 and the ERRATA there)

`holparity-qitnpea-corner-w1` counts **11** pieces (`y1:2 + y2:1 + y3:3 +
y4:3 + y5:1 + y6:1`).  The first wave (`QITNPEA1_1_2`, `1_2_0`, `1_1_1`) needs
**12** `(slot, interval)` pairs: `1_2_0` has `y4 ∈ [2, 2hmin]`, so `y4`
contributes **four** intervals (`[2,2hmin]`, `[2hmin,2.52]`, `[2.52,2hplus]`,
`[2hplus,√8]`), not three.  The card's `y4:3` is the undercount; the roster
proved here is `2 + 1 + 3 + 4 + 1 + 1 = 12`.

No `sorry`/`axiom`/`admit`/`native_decide`; audited at the tail.
-/
import Kepler.Nli.Kernels.Gamma4.Gamma4Concave
import Kepler.Text.ZTGJoint0000DihSecond
import Kepler.Text.Gamma4ConcaveBridge
import Kepler.Text.Gamma4Deriv8
import Kepler.Text.LocalAuto19
import Kepler.Nli.Banks.Rest.NliBanks9

set_option maxHeartbeats 4000000

namespace Kepler.Text

open Set

/-! ## 0. Shared toolbox -/

/-- `upsX (a²) (b²) (c²) > 0` for triangle side lengths `a,b,c` in `[2, 2.8285]`.
Heron's factorization makes the sign algebraic; the rational bound `2.8285`
(rationalised `√8`) keeps the triangle inequality strict: `a ≤ 2.8285 < 4 ≤ b+c`. -/
theorem g4cp_upsX_sq_pos {a b c : ℝ}
    (ha : 2 ≤ a) (ha' : a ≤ 2.8285) (hb : 2 ≤ b) (hb' : b ≤ 2.8285)
    (hc : 2 ≤ c) (hc' : c ≤ 2.8285) :
    0 < upsX (a * a) (b * b) (c * c) := by
  have hfac : upsX (a * a) (b * b) (c * c)
      = (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) := by
    unfold upsX; ring
  rw [hfac]
  have h1 : 0 < a + b + c := by linarith
  have h2 : 0 < -a + b + c := by linarith
  have h3 : 0 < a - b + c := by linarith
  have h4 : 0 < a + b - c := by linarith
  positivity

/-! ## 1. The `y6` slot -/

/-- `∂²volY/∂y6²` (value of `volY_hasDerivAt2_y6`). -/
noncomputable def g4cpV2_6 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  (((g4dDX6 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      - 4 * (y6 * y6) * (y3 * y3)) * deltaY y1 y2 y3 y4 y5 y6
    - (y6 * y6) * (g4dDX6 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5)
        (y6 * y6)) ^ 2)
    / (12 * (Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)) ^ 3))

/-- The `solY`-sum second derivative in the `y6` slot (12 `dihY` atoms). -/
noncomputable def g4cpS2_6 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  -- solY (y1 y2 y3 y4 y5 y6)
  ztgDihY2_y6 y1 y2 y3 y4 y5 y6
    + ztgDihY2_y5 y2 y3 y1 y5 y6 y4
    + ztgDihY2_y4 y3 y1 y2 y6 y4 y5
  -- solY (y1 y5 y6 y4 y2 y3)
    + ztgDihY2_y3 y1 y5 y6 y4 y2 y3
    + ztgDihY2_y2 y5 y6 y1 y2 y3 y4
    + ztgDihY2_y1 y6 y1 y5 y3 y4 y2
  -- solY (y4 y5 y3 y1 y2 y6)
    + ztgDihY2_y6 y4 y5 y3 y1 y2 y6
    + ztgDihY2_y5 y5 y3 y4 y2 y6 y1
    + ztgDihY2_y4 y3 y4 y5 y6 y1 y2
  -- solY (y4 y2 y6 y1 y5 y3)
    + ztgDihY2_y3 y4 y2 y6 y1 y5 y3
    + ztgDihY2_y2 y2 y6 y4 y5 y3 y1
    + ztgDihY2_y1 y6 y4 y2 y3 y1 y5

/-- The `lmfun·dihY`-sum second derivative in the `y6` slot (6 atoms plus the
`L`-slope term).  `L` is the slope of `lmfun` at the slice point (constant on a
kink piece). -/
noncomputable def g4cpD2_6 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  lmfun (y1 / 2) * ztgDihY2_y6 y1 y2 y3 y4 y5 y6
    + lmfun (y2 / 2) * ztgDihY2_y5 y2 y3 y1 y5 y6 y4
    + lmfun (y3 / 2) * ztgDihY2_y4 y3 y1 y2 y6 y4 y5
    + lmfun (y4 / 2) * ztgDihY2_y5 y4 y3 y5 y1 y6 y2
    + lmfun (y5 / 2) * ztgDihY2_y3 y5 y1 y6 y2 y4 y3
    + lmfun (y6 / 2) * ztgDihY2_y1 y6 y1 y5 y3 y4 y2
    + L * g4dDDihY1 y6 y1 y5 y3 y4 y2

/-- Second derivative of the `y6` slice of `gamma4fgcy · lmfun`, in closed form. -/
noncomputable def g4cpCurv6 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  g4cpV2_6 y1 y2 y3 y4 y5 y6
    - (2 * mm1 / Real.pi) * g4cpS2_6 y1 y2 y3 y4 y5 y6
    + (8 * mm2 / Real.pi) * g4cpD2_6 y1 y2 y3 y4 y5 y6 L

/-- **Second-derivative identity, `y6` slot.**  The closed form `g4cpCurv6`
is the derivative of the proven first derivative
`g4dDVolY6 − g4dDVol4f6` in the `y6` variable. -/
theorem g4cp_hasDerivAt2_y6 (y1 y2 y3 y4 y5 y6 L : ℝ)
    (h1 : 2 ≤ y1) (h1' : y1 ≤ 2.8285)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2.8285)
    (h3 : 2 ≤ y3) (h3' : y3 ≤ 2.8285)
    (h4 : 2 ≤ y4) (h4' : y4 ≤ 2.8285)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2.8285)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2.8285)
    (hΔ : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hL : HasDerivAt lmfun L (y6 / 2)) :
    HasDerivAt
      (fun t => g4dDVolY6 y1 y2 y3 y4 y5 t - g4dDVol4f6 y1 y2 y3 y4 y5 t L)
      (g4cpCurv6 y1 y2 y3 y4 y5 y6 L) y6 := by
  -- ### the twelve `solY` atoms (variable in slot 6)
  have hA1 : HasDerivAt (fun t => g4dDDihY6 y1 y2 y3 y4 y5 t)
      (ztgDihY2_y6 y1 y2 y3 y4 y5 y6) y6 :=
    ztg_dihY_hasDerivAt2_y6 _ _ _ _ _ _ (by linarith) hΔ
      (g4cp_upsX_sq_pos (b := y2) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y3) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA2 : HasDerivAt (fun t => g4dDDihY5 y2 y3 y1 y5 t y4)
      (ztgDihY2_y5 y2 y3 y1 y5 y6 y4) y6 :=
    ztg_dihY_hasDerivAt2_y5 _ _ _ _ _ _ (by linarith)
      (by rw [g4d_deltaY_p231564]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y3) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y1) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA3 : HasDerivAt (fun t => g4dDDihY4 y3 y1 y2 t y4 y5)
      (ztgDihY2_y4 y3 y1 y2 y6 y4 y5) y6 :=
    ztg_dihY_hasDerivAt2_y4 _ _ _ _ _ _ (by linarith)
      (by rw [g4d_deltaY_p312645]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y1) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y2) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA4 : HasDerivAt (fun t => g4dDDihY3 y1 y5 t y4 y2 y3)
      (ztgDihY2_y3 y1 y5 y6 y4 y2 y3) y6 :=
    ztg_dihY_hasDerivAt2_y3 _ _ _ _ _ _ (by linarith)
      (by rw [g4d_deltaY_p156423]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y5) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y6) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA5 : HasDerivAt (fun t => g4dDDihY2 y5 t y1 y2 y3 y4)
      (ztgDihY2_y2 y5 y6 y1 y2 y3 y4) y6 :=
    ztg_dihY_hasDerivAt2_y2 _ _ _ _ _ _ (by linarith)
      (by rw [g4d_deltaY_p561234]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y6) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y1) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA6 : HasDerivAt (fun t => g4dDDihY1 t y1 y5 y3 y4 y2)
      (ztgDihY2_y1 y6 y1 y5 y3 y4 y2) y6 :=
    ztg_dihY_hasDerivAt2_y1 _ _ _ _ _ _ (by linarith)
      (by rw [g4d_deltaY_p615342]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y1) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y5) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA7 : HasDerivAt (fun t => g4dDDihY6 y4 y5 y3 y1 y2 t)
      (ztgDihY2_y6 y4 y5 y3 y1 y2 y6) y6 :=
    ztg_dihY_hasDerivAt2_y6 _ _ _ _ _ _ (by linarith)
      (by rw [g4d_deltaY_p453126]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y5) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y3) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA8 : HasDerivAt (fun t => g4dDDihY5 y5 y3 y4 y2 t y1)
      (ztgDihY2_y5 y5 y3 y4 y2 y6 y1) y6 :=
    ztg_dihY_hasDerivAt2_y5 _ _ _ _ _ _ (by linarith)
      (by rw [g4d_deltaY_p534261]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y3) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y4) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA9 : HasDerivAt (fun t => g4dDDihY4 y3 y4 y5 t y1 y2)
      (ztgDihY2_y4 y3 y4 y5 y6 y1 y2) y6 :=
    ztg_dihY_hasDerivAt2_y4 _ _ _ _ _ _ (by linarith)
      (by rw [g4d_deltaY_p345612]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y4) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y5) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA10 : HasDerivAt (fun t => g4dDDihY3 y4 y2 t y1 y5 y3)
      (ztgDihY2_y3 y4 y2 y6 y1 y5 y3) y6 :=
    ztg_dihY_hasDerivAt2_y3 _ _ _ _ _ _ (by linarith)
      (by rw [g4d_deltaY_p426153]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y2) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y6) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA11 : HasDerivAt (fun t => g4dDDihY2 y2 t y4 y5 y3 y1)
      (ztgDihY2_y2 y2 y6 y4 y5 y3 y1) y6 :=
    ztg_dihY_hasDerivAt2_y2 _ _ _ _ _ _ (by linarith)
      (by rw [g4d_deltaY_p264531]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y6) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y4) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA12 : HasDerivAt (fun t => g4dDDihY1 t y4 y2 y3 y1 y5)
      (ztgDihY2_y1 y6 y4 y2 y3 y1 y5) y6 :=
    ztg_dihY_hasDerivAt2_y1 _ _ _ _ _ _ (by linarith)
      (by rw [g4d_deltaY_p642315]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y4) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y2) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  -- ### the `dihY` atom of the `(L/2)·dihY` term
  have hA13 : HasDerivAt (fun t => dihY t y1 y5 y3 y4 y2)
      (g4dDDihY1 y6 y1 y5 y3 y4 y2) y6 :=
    dihY_hasDerivAt_y1 _ _ _ _ _ _ (by linarith)
      (by rw [g4d_deltaY_p615342]; exact hΔ)
  -- ### the two extra `lmfun·dihY` atoms
  have hB4 : HasDerivAt (fun t => g4dDDihY5 y4 y3 y5 y1 t y2)
      (ztgDihY2_y5 y4 y3 y5 y1 y6 y2) y6 :=
    ztg_dihY_hasDerivAt2_y5 _ _ _ _ _ _ (by linarith)
      (by rw [g4d_deltaY_p435162]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y3) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y5) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hB5 : HasDerivAt (fun t => g4dDDihY3 y5 y1 t y2 y4 y3)
      (ztgDihY2_y3 y5 y1 y6 y2 y4 y3) y6 :=
    ztg_dihY_hasDerivAt2_y3 _ _ _ _ _ _ (by linarith)
      (by rw [g4d_deltaY_p516243]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y1) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y6) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  -- ### assemble the `solY` part (grouping mirrors `g4dDSolY*`)
  have hS1 : HasDerivAt (fun t => g4dDSolY6 y1 y2 y3 y4 y5 t)
      (ztgDihY2_y6 y1 y2 y3 y4 y5 y6 + ztgDihY2_y5 y2 y3 y1 y5 y6 y4
        + ztgDihY2_y4 y3 y1 y2 y6 y4 y5) y6 := by
    simp only [g4dDSolY6]
    exact (hA1.add hA2).add hA3
  have hS2 : HasDerivAt (fun t => g4dDSolY3 y1 y5 t y4 y2 y3)
      (ztgDihY2_y3 y1 y5 y6 y4 y2 y3 + ztgDihY2_y2 y5 y6 y1 y2 y3 y4
        + ztgDihY2_y1 y6 y1 y5 y3 y4 y2) y6 := by
    simp only [g4dDSolY3]
    exact (hA4.add hA5).add hA6
  have hS3 : HasDerivAt (fun t => g4dDSolY6 y4 y5 y3 y1 y2 t)
      (ztgDihY2_y6 y4 y5 y3 y1 y2 y6 + ztgDihY2_y5 y5 y3 y4 y2 y6 y1
        + ztgDihY2_y4 y3 y4 y5 y6 y1 y2) y6 := by
    simp only [g4dDSolY6]
    exact (hA7.add hA8).add hA9
  have hS4 : HasDerivAt (fun t => g4dDSolY3 y4 y2 t y1 y5 y3)
      (ztgDihY2_y3 y4 y2 y6 y1 y5 y3 + ztgDihY2_y2 y2 y6 y4 y5 y3 y1
        + ztgDihY2_y1 y6 y4 y2 y3 y1 y5) y6 := by
    simp only [g4dDSolY3]
    exact (hA10.add hA11).add hA12
  have hS : HasDerivAt
      (fun t => g4dDSolY6 y1 y2 y3 y4 y5 t + g4dDSolY3 y1 y5 t y4 y2 y3
        + g4dDSolY6 y4 y5 y3 y1 y2 t + g4dDSolY3 y4 y2 t y1 y5 y3)
      (g4cpS2_6 y1 y2 y3 y4 y5 y6) y6 := by
    refine (((hS1.add hS2).add hS3).add hS4).congr_deriv ?_
    simp only [g4cpS2_6]; ring
  -- ### assemble the `lmfun·dihY` part
  have hB6 : HasDerivAt (fun t => lmfun (t / 2) * g4dDDihY1 t y1 y5 y3 y4 y2)
      ((L * (1 / 2)) * g4dDDihY1 y6 y1 y5 y3 y4 y2
        + lmfun (y6 / 2) * ztgDihY2_y1 y6 y1 y5 y3 y4 y2) y6 :=
    (g4d_hasDerivAt_lmfun_div2 hL).mul hA6
  have hB7 : HasDerivAt (fun t => (L / 2) * dihY t y1 y5 y3 y4 y2)
      ((L / 2) * g4dDDihY1 y6 y1 y5 y3 y4 y2) y6 := hA13.const_mul _
  have hD1 : HasDerivAt (fun t => lmfun (y1 / 2) * g4dDDihY6 y1 y2 y3 y4 y5 t)
      (lmfun (y1 / 2) * ztgDihY2_y6 y1 y2 y3 y4 y5 y6) y6 :=
    hA1.const_mul _
  have hD2 : HasDerivAt (fun t => lmfun (y2 / 2) * g4dDDihY5 y2 y3 y1 y5 t y4)
      (lmfun (y2 / 2) * ztgDihY2_y5 y2 y3 y1 y5 y6 y4) y6 :=
    hA2.const_mul _
  have hD3 : HasDerivAt (fun t => lmfun (y3 / 2) * g4dDDihY4 y3 y1 y2 t y4 y5)
      (lmfun (y3 / 2) * ztgDihY2_y4 y3 y1 y2 y6 y4 y5) y6 :=
    hA3.const_mul _
  have hD4 : HasDerivAt (fun t => lmfun (y4 / 2) * g4dDDihY5 y4 y3 y5 y1 t y2)
      (lmfun (y4 / 2) * ztgDihY2_y5 y4 y3 y5 y1 y6 y2) y6 :=
    hB4.const_mul _
  have hD5 : HasDerivAt (fun t => lmfun (y5 / 2) * g4dDDihY3 y5 y1 t y2 y4 y3)
      (lmfun (y5 / 2) * ztgDihY2_y3 y5 y1 y6 y2 y4 y3) y6 :=
    hB5.const_mul _
  have hD : HasDerivAt
      (fun t => lmfun (y1 / 2) * g4dDDihY6 y1 y2 y3 y4 y5 t
        + lmfun (y2 / 2) * g4dDDihY5 y2 y3 y1 y5 t y4
        + lmfun (y3 / 2) * g4dDDihY4 y3 y1 y2 t y4 y5
        + lmfun (y4 / 2) * g4dDDihY5 y4 y3 y5 y1 t y2
        + lmfun (y5 / 2) * g4dDDihY3 y5 y1 t y2 y4 y3
        + lmfun (t / 2) * g4dDDihY1 t y1 y5 y3 y4 y2
        + (L / 2) * dihY t y1 y5 y3 y4 y2)
      (lmfun (y1 / 2) * ztgDihY2_y6 y1 y2 y3 y4 y5 y6
        + lmfun (y2 / 2) * ztgDihY2_y5 y2 y3 y1 y5 y6 y4
        + lmfun (y3 / 2) * ztgDihY2_y4 y3 y1 y2 y6 y4 y5
        + lmfun (y4 / 2) * ztgDihY2_y5 y4 y3 y5 y1 y6 y2
        + lmfun (y5 / 2) * ztgDihY2_y3 y5 y1 y6 y2 y4 y3
        + (L * (1 / 2)) * g4dDDihY1 y6 y1 y5 y3 y4 y2
        + lmfun (y6 / 2) * ztgDihY2_y1 y6 y1 y5 y3 y4 y2
        + (L / 2) * g4dDDihY1 y6 y1 y5 y3 y4 y2) y6 := by
    refine ((((((hD1.add hD2).add hD3).add hD4).add hD5).add hB6).add hB7).congr_deriv ?_
    ring
  -- ### the whole `vol4f` derivative
  have hW : HasDerivAt (fun t => g4dDVol4f6 y1 y2 y3 y4 y5 t L)
      ((2 * mm1 / Real.pi) * g4cpS2_6 y1 y2 y3 y4 y5 y6
        - (8 * mm2 / Real.pi) * (lmfun (y1 / 2) * ztgDihY2_y6 y1 y2 y3 y4 y5 y6
        + lmfun (y2 / 2) * ztgDihY2_y5 y2 y3 y1 y5 y6 y4
        + lmfun (y3 / 2) * ztgDihY2_y4 y3 y1 y2 y6 y4 y5
        + lmfun (y4 / 2) * ztgDihY2_y5 y4 y3 y5 y1 y6 y2
        + lmfun (y5 / 2) * ztgDihY2_y3 y5 y1 y6 y2 y4 y3
        + lmfun (y6 / 2) * ztgDihY2_y1 y6 y1 y5 y3 y4 y2
        + (L / 2) * g4dDDihY1 y6 y1 y5 y3 y4 y2
        + (L / 2) * g4dDDihY1 y6 y1 y5 y3 y4 y2)) y6 := by
    unfold g4dDVol4f6
    refine (hS.const_mul (2 * mm1 / Real.pi) |>.sub
      (hD.const_mul (8 * mm2 / Real.pi))).congr_deriv ?_
    ring
  -- ### combine with the `volY` second derivative
  have hV := volY_hasDerivAt2_y6 y1 y2 y3 y4 y5 y6 hΔ
  exact (hV.sub hW).congr_deriv (by
    simp only [g4cpCurv6, g4cpV2_6, g4cpD2_6]
    ring)

/-- `∂²volY/∂y1²` (value of `volY_hasDerivAt2_y1`). -/
noncomputable def g4cpV2_1 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  (((g4dDX1 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      - 4 * (y1 * y1) * (y4 * y4)) * deltaY y1 y2 y3 y4 y5 y6
    - (y1 * y1) * (g4dDX1 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5)
        (y6 * y6)) ^ 2)
    / (12 * (Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)) ^ 3))

/-- The `solY`-sum second derivative in the `y1` slot (12 `dihY` atoms). -/
noncomputable def g4cpS2_1 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  -- solY 0
  ztgDihY2_y1 y1 y2 y3 y4 y5 y6 + ztgDihY2_y3 y2 y3 y1 y5 y6 y4 + ztgDihY2_y2 y3 y1 y2 y6 y4 y5
  -- solY 1
    + ztgDihY2_y1 y1 y5 y6 y4 y2 y3 + ztgDihY2_y3 y5 y6 y1 y2 y3 y4 + ztgDihY2_y2 y6 y1 y5 y3 y4 y2
  -- solY 2
    + ztgDihY2_y4 y4 y5 y3 y1 y2 y6 + ztgDihY2_y6 y5 y3 y4 y2 y6 y1 + ztgDihY2_y5 y3 y4 y5 y6 y1 y2
  -- solY 3
    + ztgDihY2_y4 y4 y2 y6 y1 y5 y3 + ztgDihY2_y6 y2 y6 y4 y5 y3 y1 + ztgDihY2_y5 y6 y4 y2 y3 y1 y5

/-- The `lmfun·dihY`-sum second derivative in the `y1` slot (6 atoms plus the
`L`-slope term).  `L` is the slope of `lmfun` at the slice point. -/
noncomputable def g4cpD2_1 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  (L * (1 / 2)) * g4dDDihY1 y1 y2 y3 y4 y5 y6 + lmfun (y1 / 2) * ztgDihY2_y1 y1 y2 y3 y4 y5 y6
    + lmfun (y2 / 2) * ztgDihY2_y3 y2 y3 y1 y5 y6 y4
    + lmfun (y3 / 2) * ztgDihY2_y2 y3 y1 y2 y6 y4 y5
    + lmfun (y4 / 2) * ztgDihY2_y4 y4 y3 y5 y1 y6 y2
    + lmfun (y5 / 2) * ztgDihY2_y2 y5 y1 y6 y2 y4 y3
    + lmfun (y6 / 2) * ztgDihY2_y2 y6 y1 y5 y3 y4 y2
    + (L / 2) * g4dDDihY1 y1 y2 y3 y4 y5 y6

/-- Second derivative of the `y1` slice of `gamma4fgcy · lmfun`, in closed form. -/
noncomputable def g4cpCurv1 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  g4cpV2_1 y1 y2 y3 y4 y5 y6
    - (2 * mm1 / Real.pi) * g4cpS2_1 y1 y2 y3 y4 y5 y6
    + (8 * mm2 / Real.pi) * g4cpD2_1 y1 y2 y3 y4 y5 y6 L

/-- **Second-derivative identity, `y1` slot.** -/
theorem g4cp_hasDerivAt2_y1 (y1 y2 y3 y4 y5 y6 L : ℝ)
    (h1 : 2 ≤ y1) (h1' : y1 ≤ 2.8285)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2.8285)
    (h3 : 2 ≤ y3) (h3' : y3 ≤ 2.8285)
    (h4 : 2 ≤ y4) (h4' : y4 ≤ 2.8285)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2.8285)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2.8285)
    (hΔ : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hL : HasDerivAt lmfun L (y1 / 2)) :
    HasDerivAt
      (fun t => g4dDVolY1 t y2 y3 y4 y5 y6 - g4dDVol4f1 t y2 y3 y4 y5 y6 L)
      (g4cpCurv1 y1 y2 y3 y4 y5 y6 L) y1 := by
  have hA1 : HasDerivAt (fun t => g4dDDihY1 t y2 y3 y4 y5 y6)
      (ztgDihY2_y1 y1 y2 y3 y4 y5 y6) y1 :=
    ztg_dihY_hasDerivAt2_y1 _ _ _ _ _ _ (by linarith) hΔ
      (g4cp_upsX_sq_pos (b := y2) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y3) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA2 : HasDerivAt (fun t => g4dDDihY3 y2 y3 t y5 y6 y4)
      (ztgDihY2_y3 y2 y3 y1 y5 y6 y4) y1 :=
    ztg_dihY_hasDerivAt2_y3 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p231564]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y3) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y1) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA3 : HasDerivAt (fun t => g4dDDihY2 y3 t y2 y6 y4 y5)
      (ztgDihY2_y2 y3 y1 y2 y6 y4 y5) y1 :=
    ztg_dihY_hasDerivAt2_y2 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p312645]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y1) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y2) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA4 : HasDerivAt (fun t => g4dDDihY1 t y5 y6 y4 y2 y3)
      (ztgDihY2_y1 y1 y5 y6 y4 y2 y3) y1 :=
    ztg_dihY_hasDerivAt2_y1 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p156423]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y5) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y6) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA5 : HasDerivAt (fun t => g4dDDihY3 y5 y6 t y2 y3 y4)
      (ztgDihY2_y3 y5 y6 y1 y2 y3 y4) y1 :=
    ztg_dihY_hasDerivAt2_y3 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p561234]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y6) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y1) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA6 : HasDerivAt (fun t => g4dDDihY2 y6 t y5 y3 y4 y2)
      (ztgDihY2_y2 y6 y1 y5 y3 y4 y2) y1 :=
    ztg_dihY_hasDerivAt2_y2 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p615342]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y1) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y5) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA7 : HasDerivAt (fun t => g4dDDihY4 y4 y5 y3 t y2 y6)
      (ztgDihY2_y4 y4 y5 y3 y1 y2 y6) y1 :=
    ztg_dihY_hasDerivAt2_y4 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p453126]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y5) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y3) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA8 : HasDerivAt (fun t => g4dDDihY6 y5 y3 y4 y2 y6 t)
      (ztgDihY2_y6 y5 y3 y4 y2 y6 y1) y1 :=
    ztg_dihY_hasDerivAt2_y6 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p534261]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y3) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y4) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA9 : HasDerivAt (fun t => g4dDDihY5 y3 y4 y5 y6 t y2)
      (ztgDihY2_y5 y3 y4 y5 y6 y1 y2) y1 :=
    ztg_dihY_hasDerivAt2_y5 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p345612]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y4) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y5) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA10 : HasDerivAt (fun t => g4dDDihY4 y4 y2 y6 t y5 y3)
      (ztgDihY2_y4 y4 y2 y6 y1 y5 y3) y1 :=
    ztg_dihY_hasDerivAt2_y4 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p426153]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y2) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y6) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA11 : HasDerivAt (fun t => g4dDDihY6 y2 y6 y4 y5 y3 t)
      (ztgDihY2_y6 y2 y6 y4 y5 y3 y1) y1 :=
    ztg_dihY_hasDerivAt2_y6 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p264531]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y6) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y4) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA12 : HasDerivAt (fun t => g4dDDihY5 y6 y4 y2 y3 t y5)
      (ztgDihY2_y5 y6 y4 y2 y3 y1 y5) y1 :=
    ztg_dihY_hasDerivAt2_y5 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p642315]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y4) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y2) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA13 : HasDerivAt (fun t => dihY t y2 y3 y4 y5 y6)
      (g4dDDihY1 y1 y2 y3 y4 y5 y6) y1 :=
    dihY_hasDerivAt_y1 _ _ _ _ _ _ (by linarith) hΔ
  have hS1 : HasDerivAt (fun t => g4dDSolY1 t y2 y3 y4 y5 y6)
      (ztgDihY2_y1 y1 y2 y3 y4 y5 y6 + ztgDihY2_y3 y2 y3 y1 y5 y6 y4 + ztgDihY2_y2 y3 y1 y2 y6 y4 y5) y1 := by
    simp only [g4dDSolY1]
    exact ((hA1.add hA2).add hA3)
  have hS2 : HasDerivAt (fun t => g4dDSolY1 t y5 y6 y4 y2 y3)
      (ztgDihY2_y1 y1 y5 y6 y4 y2 y3 + ztgDihY2_y3 y5 y6 y1 y2 y3 y4 + ztgDihY2_y2 y6 y1 y5 y3 y4 y2) y1 := by
    simp only [g4dDSolY1]
    exact ((hA4.add hA5).add hA6)
  have hS3 : HasDerivAt (fun t => g4dDSolY4 y4 y5 y3 t y2 y6)
      (ztgDihY2_y4 y4 y5 y3 y1 y2 y6 + ztgDihY2_y6 y5 y3 y4 y2 y6 y1 + ztgDihY2_y5 y3 y4 y5 y6 y1 y2) y1 := by
    simp only [g4dDSolY4]
    exact ((hA7.add hA8).add hA9)
  have hS4 : HasDerivAt (fun t => g4dDSolY4 y4 y2 y6 t y5 y3)
      (ztgDihY2_y4 y4 y2 y6 y1 y5 y3 + ztgDihY2_y6 y2 y6 y4 y5 y3 y1 + ztgDihY2_y5 y6 y4 y2 y3 y1 y5) y1 := by
    simp only [g4dDSolY4]
    exact ((hA10.add hA11).add hA12)
  have hS : HasDerivAt
      (fun t => g4dDSolY1 t y2 y3 y4 y5 y6 + g4dDSolY1 t y5 y6 y4 y2 y3 + g4dDSolY4 y4 y5 y3 t y2 y6 + g4dDSolY4 y4 y2 y6 t y5 y3)
      (g4cpS2_1 y1 y2 y3 y4 y5 y6) y1 := by
    refine (((hS1.add hS2).add hS3).add hS4).congr_deriv ?_
    simp only [g4cpS2_1]; ring
  have hB1 : HasDerivAt (fun t => g4dDDihY4 y4 y3 y5 t y6 y2)
      (ztgDihY2_y4 y4 y3 y5 y1 y6 y2) y1 :=
    ztg_dihY_hasDerivAt2_y4 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p435162]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y3) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y5) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hB2 : HasDerivAt (fun t => g4dDDihY2 y5 t y6 y2 y4 y3)
      (ztgDihY2_y2 y5 y1 y6 y2 y4 y3) y1 :=
    ztg_dihY_hasDerivAt2_y2 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p516243]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y1) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y6) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hBK : HasDerivAt (fun t => lmfun (t / 2) * g4dDDihY1 t y2 y3 y4 y5 y6)
      ((L * (1 / 2)) * g4dDDihY1 y1 y2 y3 y4 y5 y6
        + lmfun (y1 / 2) * ztgDihY2_y1 y1 y2 y3 y4 y5 y6) y1 :=
    (g4d_hasDerivAt_lmfun_div2 hL).mul hA1
  have hBZ : HasDerivAt (fun t => (L / 2) * dihY t y2 y3 y4 y5 y6)
      ((L / 2) * g4dDDihY1 y1 y2 y3 y4 y5 y6) y1 := hA13.const_mul _
  have hD : HasDerivAt
      (fun t => lmfun (t / 2) * g4dDDihY1 t y2 y3 y4 y5 y6 + lmfun (y2 / 2) * g4dDDihY3 y2 y3 t y5 y6 y4 + lmfun (y3 / 2) * g4dDDihY2 y3 t y2 y6 y4 y5 + lmfun (y4 / 2) * g4dDDihY4 y4 y3 y5 t y6 y2 + lmfun (y5 / 2) * g4dDDihY2 y5 t y6 y2 y4 y3 + lmfun (y6 / 2) * g4dDDihY2 y6 t y5 y3 y4 y2 + (L / 2) * dihY t y2 y3 y4 y5 y6)
      ((L * (1 / 2)) * g4dDDihY1 y1 y2 y3 y4 y5 y6 + lmfun (y1 / 2) * ztgDihY2_y1 y1 y2 y3 y4 y5 y6 + lmfun (y2 / 2) * ztgDihY2_y3 y2 y3 y1 y5 y6 y4 + lmfun (y3 / 2) * ztgDihY2_y2 y3 y1 y2 y6 y4 y5 + lmfun (y4 / 2) * ztgDihY2_y4 y4 y3 y5 y1 y6 y2 + lmfun (y5 / 2) * ztgDihY2_y2 y5 y1 y6 y2 y4 y3 + lmfun (y6 / 2) * ztgDihY2_y2 y6 y1 y5 y3 y4 y2 + (L / 2) * g4dDDihY1 y1 y2 y3 y4 y5 y6) y1 := by
    refine ((((((hBK.add (hA2.const_mul (lmfun (y2 / 2)))).add (hA3.const_mul (lmfun (y3 / 2)))).add (hB1.const_mul (lmfun (y4 / 2)))).add (hB2.const_mul (lmfun (y5 / 2)))).add (hA6.const_mul (lmfun (y6 / 2)))).add hBZ).congr_deriv ?_
    ring
  have hW : HasDerivAt (fun t => g4dDVol4f1 t y2 y3 y4 y5 y6 L)
      ((2 * mm1 / Real.pi) * g4cpS2_1 y1 y2 y3 y4 y5 y6
        - (8 * mm2 / Real.pi) * ((L * (1 / 2)) * g4dDDihY1 y1 y2 y3 y4 y5 y6 + lmfun (y1 / 2) * ztgDihY2_y1 y1 y2 y3 y4 y5 y6 + lmfun (y2 / 2) * ztgDihY2_y3 y2 y3 y1 y5 y6 y4 + lmfun (y3 / 2) * ztgDihY2_y2 y3 y1 y2 y6 y4 y5 + lmfun (y4 / 2) * ztgDihY2_y4 y4 y3 y5 y1 y6 y2 + lmfun (y5 / 2) * ztgDihY2_y2 y5 y1 y6 y2 y4 y3 + lmfun (y6 / 2) * ztgDihY2_y2 y6 y1 y5 y3 y4 y2 + (L / 2) * g4dDDihY1 y1 y2 y3 y4 y5 y6)) y1 := by
    unfold g4dDVol4f1
    refine (hS.const_mul (2 * mm1 / Real.pi) |>.sub
      (hD.const_mul (8 * mm2 / Real.pi))).congr_deriv ?_
    ring
  have hV := volY_hasDerivAt2_y1 y1 y2 y3 y4 y5 y6 hΔ
  exact (hV.sub hW).congr_deriv (by
    simp only [g4cpCurv1, g4cpV2_1, g4cpD2_1]
    ring)

/-- `∂²volY/∂y2²` (value of `volY_hasDerivAt2_y2`). -/
noncomputable def g4cpV2_2 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  (((g4dDX2 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      - 4 * (y2 * y2) * (y5 * y5)) * deltaY y1 y2 y3 y4 y5 y6
    - (y2 * y2) * (g4dDX2 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5)
        (y6 * y6)) ^ 2)
    / (12 * (Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)) ^ 3))

/-- The `solY`-sum second derivative in the `y2` slot (12 `dihY` atoms). -/
noncomputable def g4cpS2_2 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  -- solY 0
  ztgDihY2_y2 y1 y2 y3 y4 y5 y6 + ztgDihY2_y1 y2 y3 y1 y5 y6 y4 + ztgDihY2_y3 y3 y1 y2 y6 y4 y5
  -- solY 1
    + ztgDihY2_y5 y1 y5 y6 y4 y2 y3 + ztgDihY2_y4 y5 y6 y1 y2 y3 y4 + ztgDihY2_y6 y6 y1 y5 y3 y4 y2
  -- solY 2
    + ztgDihY2_y5 y4 y5 y3 y1 y2 y6 + ztgDihY2_y4 y5 y3 y4 y2 y6 y1 + ztgDihY2_y6 y3 y4 y5 y6 y1 y2
  -- solY 3
    + ztgDihY2_y2 y4 y2 y6 y1 y5 y3 + ztgDihY2_y1 y2 y6 y4 y5 y3 y1 + ztgDihY2_y3 y6 y4 y2 y3 y1 y5

/-- The `lmfun·dihY`-sum second derivative in the `y2` slot (6 atoms plus the
`L`-slope term).  `L` is the slope of `lmfun` at the slice point. -/
noncomputable def g4cpD2_2 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  lmfun (y1 / 2) * ztgDihY2_y2 y1 y2 y3 y4 y5 y6
    + (L * (1 / 2)) * g4dDDihY1 y2 y3 y1 y5 y6 y4 + lmfun (y2 / 2) * ztgDihY2_y1 y2 y3 y1 y5 y6 y4
    + lmfun (y3 / 2) * ztgDihY2_y3 y3 y1 y2 y6 y4 y5
    + lmfun (y4 / 2) * ztgDihY2_y6 y4 y3 y5 y1 y6 y2
    + lmfun (y5 / 2) * ztgDihY2_y4 y5 y1 y6 y2 y4 y3
    + lmfun (y6 / 2) * ztgDihY2_y6 y6 y1 y5 y3 y4 y2
    + (L / 2) * g4dDDihY1 y2 y3 y1 y5 y6 y4

/-- Second derivative of the `y2` slice of `gamma4fgcy · lmfun`, in closed form. -/
noncomputable def g4cpCurv2 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  g4cpV2_2 y1 y2 y3 y4 y5 y6
    - (2 * mm1 / Real.pi) * g4cpS2_2 y1 y2 y3 y4 y5 y6
    + (8 * mm2 / Real.pi) * g4cpD2_2 y1 y2 y3 y4 y5 y6 L

/-- **Second-derivative identity, `y2` slot.** -/
theorem g4cp_hasDerivAt2_y2 (y1 y2 y3 y4 y5 y6 L : ℝ)
    (h1 : 2 ≤ y1) (h1' : y1 ≤ 2.8285)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2.8285)
    (h3 : 2 ≤ y3) (h3' : y3 ≤ 2.8285)
    (h4 : 2 ≤ y4) (h4' : y4 ≤ 2.8285)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2.8285)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2.8285)
    (hΔ : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hL : HasDerivAt lmfun L (y2 / 2)) :
    HasDerivAt
      (fun t => g4dDVolY2 y1 t y3 y4 y5 y6 - g4dDVol4f2 y1 t y3 y4 y5 y6 L)
      (g4cpCurv2 y1 y2 y3 y4 y5 y6 L) y2 := by
  have hA1 : HasDerivAt (fun t => g4dDDihY2 y1 t y3 y4 y5 y6)
      (ztgDihY2_y2 y1 y2 y3 y4 y5 y6) y2 :=
    ztg_dihY_hasDerivAt2_y2 _ _ _ _ _ _ (by linarith) hΔ
      (g4cp_upsX_sq_pos (b := y2) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y3) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA2 : HasDerivAt (fun t => g4dDDihY1 t y3 y1 y5 y6 y4)
      (ztgDihY2_y1 y2 y3 y1 y5 y6 y4) y2 :=
    ztg_dihY_hasDerivAt2_y1 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p231564]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y3) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y1) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA3 : HasDerivAt (fun t => g4dDDihY3 y3 y1 t y6 y4 y5)
      (ztgDihY2_y3 y3 y1 y2 y6 y4 y5) y2 :=
    ztg_dihY_hasDerivAt2_y3 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p312645]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y1) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y2) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA4 : HasDerivAt (fun t => g4dDDihY5 y1 y5 y6 y4 t y3)
      (ztgDihY2_y5 y1 y5 y6 y4 y2 y3) y2 :=
    ztg_dihY_hasDerivAt2_y5 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p156423]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y5) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y6) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA5 : HasDerivAt (fun t => g4dDDihY4 y5 y6 y1 t y3 y4)
      (ztgDihY2_y4 y5 y6 y1 y2 y3 y4) y2 :=
    ztg_dihY_hasDerivAt2_y4 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p561234]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y6) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y1) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA6 : HasDerivAt (fun t => g4dDDihY6 y6 y1 y5 y3 y4 t)
      (ztgDihY2_y6 y6 y1 y5 y3 y4 y2) y2 :=
    ztg_dihY_hasDerivAt2_y6 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p615342]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y1) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y5) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA7 : HasDerivAt (fun t => g4dDDihY5 y4 y5 y3 y1 t y6)
      (ztgDihY2_y5 y4 y5 y3 y1 y2 y6) y2 :=
    ztg_dihY_hasDerivAt2_y5 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p453126]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y5) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y3) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA8 : HasDerivAt (fun t => g4dDDihY4 y5 y3 y4 t y6 y1)
      (ztgDihY2_y4 y5 y3 y4 y2 y6 y1) y2 :=
    ztg_dihY_hasDerivAt2_y4 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p534261]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y3) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y4) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA9 : HasDerivAt (fun t => g4dDDihY6 y3 y4 y5 y6 y1 t)
      (ztgDihY2_y6 y3 y4 y5 y6 y1 y2) y2 :=
    ztg_dihY_hasDerivAt2_y6 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p345612]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y4) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y5) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA10 : HasDerivAt (fun t => g4dDDihY2 y4 t y6 y1 y5 y3)
      (ztgDihY2_y2 y4 y2 y6 y1 y5 y3) y2 :=
    ztg_dihY_hasDerivAt2_y2 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p426153]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y2) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y6) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA11 : HasDerivAt (fun t => g4dDDihY1 t y6 y4 y5 y3 y1)
      (ztgDihY2_y1 y2 y6 y4 y5 y3 y1) y2 :=
    ztg_dihY_hasDerivAt2_y1 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p264531]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y6) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y4) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA12 : HasDerivAt (fun t => g4dDDihY3 y6 y4 t y3 y1 y5)
      (ztgDihY2_y3 y6 y4 y2 y3 y1 y5) y2 :=
    ztg_dihY_hasDerivAt2_y3 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p642315]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y4) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y2) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA13 : HasDerivAt (fun t => dihY t y3 y1 y5 y6 y4)
      (g4dDDihY1 y2 y3 y1 y5 y6 y4) y2 :=
    dihY_hasDerivAt_y1 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p231564]; exact hΔ)
  have hS1 : HasDerivAt (fun t => g4dDSolY2 y1 t y3 y4 y5 y6)
      (ztgDihY2_y2 y1 y2 y3 y4 y5 y6 + ztgDihY2_y1 y2 y3 y1 y5 y6 y4 + ztgDihY2_y3 y3 y1 y2 y6 y4 y5) y2 := by
    simp only [g4dDSolY2]
    exact ((hA1.add hA2).add hA3)
  have hS2 : HasDerivAt (fun t => g4dDSolY5 y1 y5 y6 y4 t y3)
      (ztgDihY2_y5 y1 y5 y6 y4 y2 y3 + ztgDihY2_y4 y5 y6 y1 y2 y3 y4 + ztgDihY2_y6 y6 y1 y5 y3 y4 y2) y2 := by
    simp only [g4dDSolY5]
    exact ((hA4.add hA5).add hA6)
  have hS3 : HasDerivAt (fun t => g4dDSolY5 y4 y5 y3 y1 t y6)
      (ztgDihY2_y5 y4 y5 y3 y1 y2 y6 + ztgDihY2_y4 y5 y3 y4 y2 y6 y1 + ztgDihY2_y6 y3 y4 y5 y6 y1 y2) y2 := by
    simp only [g4dDSolY5]
    exact ((hA7.add hA8).add hA9)
  have hS4 : HasDerivAt (fun t => g4dDSolY2 y4 t y6 y1 y5 y3)
      (ztgDihY2_y2 y4 y2 y6 y1 y5 y3 + ztgDihY2_y1 y2 y6 y4 y5 y3 y1 + ztgDihY2_y3 y6 y4 y2 y3 y1 y5) y2 := by
    simp only [g4dDSolY2]
    exact ((hA10.add hA11).add hA12)
  have hS : HasDerivAt
      (fun t => g4dDSolY2 y1 t y3 y4 y5 y6 + g4dDSolY5 y1 y5 y6 y4 t y3 + g4dDSolY5 y4 y5 y3 y1 t y6 + g4dDSolY2 y4 t y6 y1 y5 y3)
      (g4cpS2_2 y1 y2 y3 y4 y5 y6) y2 := by
    refine (((hS1.add hS2).add hS3).add hS4).congr_deriv ?_
    simp only [g4cpS2_2]; ring
  have hB1 : HasDerivAt (fun t => g4dDDihY6 y4 y3 y5 y1 y6 t)
      (ztgDihY2_y6 y4 y3 y5 y1 y6 y2) y2 :=
    ztg_dihY_hasDerivAt2_y6 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p435162]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y3) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y5) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hB2 : HasDerivAt (fun t => g4dDDihY4 y5 y1 y6 t y4 y3)
      (ztgDihY2_y4 y5 y1 y6 y2 y4 y3) y2 :=
    ztg_dihY_hasDerivAt2_y4 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p516243]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y1) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y6) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hBK : HasDerivAt (fun t => lmfun (t / 2) * g4dDDihY1 t y3 y1 y5 y6 y4)
      ((L * (1 / 2)) * g4dDDihY1 y2 y3 y1 y5 y6 y4
        + lmfun (y2 / 2) * ztgDihY2_y1 y2 y3 y1 y5 y6 y4) y2 :=
    (g4d_hasDerivAt_lmfun_div2 hL).mul hA2
  have hBZ : HasDerivAt (fun t => (L / 2) * dihY t y3 y1 y5 y6 y4)
      ((L / 2) * g4dDDihY1 y2 y3 y1 y5 y6 y4) y2 := hA13.const_mul _
  have hD : HasDerivAt
      (fun t => lmfun (y1 / 2) * g4dDDihY2 y1 t y3 y4 y5 y6 + lmfun (t / 2) * g4dDDihY1 t y3 y1 y5 y6 y4 + lmfun (y3 / 2) * g4dDDihY3 y3 y1 t y6 y4 y5 + lmfun (y4 / 2) * g4dDDihY6 y4 y3 y5 y1 y6 t + lmfun (y5 / 2) * g4dDDihY4 y5 y1 y6 t y4 y3 + lmfun (y6 / 2) * g4dDDihY6 y6 y1 y5 y3 y4 t + (L / 2) * dihY t y3 y1 y5 y6 y4)
      (lmfun (y1 / 2) * ztgDihY2_y2 y1 y2 y3 y4 y5 y6 + (L * (1 / 2)) * g4dDDihY1 y2 y3 y1 y5 y6 y4 + lmfun (y2 / 2) * ztgDihY2_y1 y2 y3 y1 y5 y6 y4 + lmfun (y3 / 2) * ztgDihY2_y3 y3 y1 y2 y6 y4 y5 + lmfun (y4 / 2) * ztgDihY2_y6 y4 y3 y5 y1 y6 y2 + lmfun (y5 / 2) * ztgDihY2_y4 y5 y1 y6 y2 y4 y3 + lmfun (y6 / 2) * ztgDihY2_y6 y6 y1 y5 y3 y4 y2 + (L / 2) * g4dDDihY1 y2 y3 y1 y5 y6 y4) y2 := by
    refine (((((((hA1.const_mul (lmfun (y1 / 2))).add hBK).add (hA3.const_mul (lmfun (y3 / 2)))).add (hB1.const_mul (lmfun (y4 / 2)))).add (hB2.const_mul (lmfun (y5 / 2)))).add (hA6.const_mul (lmfun (y6 / 2)))).add hBZ).congr_deriv ?_
    ring
  have hW : HasDerivAt (fun t => g4dDVol4f2 y1 t y3 y4 y5 y6 L)
      ((2 * mm1 / Real.pi) * g4cpS2_2 y1 y2 y3 y4 y5 y6
        - (8 * mm2 / Real.pi) * (lmfun (y1 / 2) * ztgDihY2_y2 y1 y2 y3 y4 y5 y6 + (L * (1 / 2)) * g4dDDihY1 y2 y3 y1 y5 y6 y4 + lmfun (y2 / 2) * ztgDihY2_y1 y2 y3 y1 y5 y6 y4 + lmfun (y3 / 2) * ztgDihY2_y3 y3 y1 y2 y6 y4 y5 + lmfun (y4 / 2) * ztgDihY2_y6 y4 y3 y5 y1 y6 y2 + lmfun (y5 / 2) * ztgDihY2_y4 y5 y1 y6 y2 y4 y3 + lmfun (y6 / 2) * ztgDihY2_y6 y6 y1 y5 y3 y4 y2 + (L / 2) * g4dDDihY1 y2 y3 y1 y5 y6 y4)) y2 := by
    unfold g4dDVol4f2
    refine (hS.const_mul (2 * mm1 / Real.pi) |>.sub
      (hD.const_mul (8 * mm2 / Real.pi))).congr_deriv ?_
    ring
  have hV := volY_hasDerivAt2_y2 y1 y2 y3 y4 y5 y6 hΔ
  exact (hV.sub hW).congr_deriv (by
    simp only [g4cpCurv2, g4cpV2_2, g4cpD2_2]
    ring)

/-- `∂²volY/∂y3²` (value of `volY_hasDerivAt2_y3`). -/
noncomputable def g4cpV2_3 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  (((g4dDX3 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      - 4 * (y3 * y3) * (y6 * y6)) * deltaY y1 y2 y3 y4 y5 y6
    - (y3 * y3) * (g4dDX3 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5)
        (y6 * y6)) ^ 2)
    / (12 * (Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)) ^ 3))

/-- The `solY`-sum second derivative in the `y3` slot (12 `dihY` atoms). -/
noncomputable def g4cpS2_3 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  -- solY 0
  ztgDihY2_y3 y1 y2 y3 y4 y5 y6 + ztgDihY2_y2 y2 y3 y1 y5 y6 y4 + ztgDihY2_y1 y3 y1 y2 y6 y4 y5
  -- solY 1
    + ztgDihY2_y6 y1 y5 y6 y4 y2 y3 + ztgDihY2_y5 y5 y6 y1 y2 y3 y4 + ztgDihY2_y4 y6 y1 y5 y3 y4 y2
  -- solY 2
    + ztgDihY2_y3 y4 y5 y3 y1 y2 y6 + ztgDihY2_y2 y5 y3 y4 y2 y6 y1 + ztgDihY2_y1 y3 y4 y5 y6 y1 y2
  -- solY 3
    + ztgDihY2_y6 y4 y2 y6 y1 y5 y3 + ztgDihY2_y5 y2 y6 y4 y5 y3 y1 + ztgDihY2_y4 y6 y4 y2 y3 y1 y5

/-- The `lmfun·dihY`-sum second derivative in the `y3` slot (6 atoms plus the
`L`-slope term).  `L` is the slope of `lmfun` at the slice point. -/
noncomputable def g4cpD2_3 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  lmfun (y1 / 2) * ztgDihY2_y3 y1 y2 y3 y4 y5 y6
    + lmfun (y2 / 2) * ztgDihY2_y2 y2 y3 y1 y5 y6 y4
    + (L * (1 / 2)) * g4dDDihY1 y3 y1 y2 y6 y4 y5 + lmfun (y3 / 2) * ztgDihY2_y1 y3 y1 y2 y6 y4 y5
    + lmfun (y4 / 2) * ztgDihY2_y2 y4 y3 y5 y1 y6 y2
    + lmfun (y5 / 2) * ztgDihY2_y6 y5 y1 y6 y2 y4 y3
    + lmfun (y6 / 2) * ztgDihY2_y4 y6 y1 y5 y3 y4 y2
    + (L / 2) * g4dDDihY1 y3 y1 y2 y6 y4 y5

/-- Second derivative of the `y3` slice of `gamma4fgcy · lmfun`, in closed form. -/
noncomputable def g4cpCurv3 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  g4cpV2_3 y1 y2 y3 y4 y5 y6
    - (2 * mm1 / Real.pi) * g4cpS2_3 y1 y2 y3 y4 y5 y6
    + (8 * mm2 / Real.pi) * g4cpD2_3 y1 y2 y3 y4 y5 y6 L

/-- **Second-derivative identity, `y3` slot.** -/
theorem g4cp_hasDerivAt2_y3 (y1 y2 y3 y4 y5 y6 L : ℝ)
    (h1 : 2 ≤ y1) (h1' : y1 ≤ 2.8285)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2.8285)
    (h3 : 2 ≤ y3) (h3' : y3 ≤ 2.8285)
    (h4 : 2 ≤ y4) (h4' : y4 ≤ 2.8285)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2.8285)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2.8285)
    (hΔ : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hL : HasDerivAt lmfun L (y3 / 2)) :
    HasDerivAt
      (fun t => g4dDVolY3 y1 y2 t y4 y5 y6 - g4dDVol4f3 y1 y2 t y4 y5 y6 L)
      (g4cpCurv3 y1 y2 y3 y4 y5 y6 L) y3 := by
  have hA1 : HasDerivAt (fun t => g4dDDihY3 y1 y2 t y4 y5 y6)
      (ztgDihY2_y3 y1 y2 y3 y4 y5 y6) y3 :=
    ztg_dihY_hasDerivAt2_y3 _ _ _ _ _ _ (by linarith) hΔ
      (g4cp_upsX_sq_pos (b := y2) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y3) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA2 : HasDerivAt (fun t => g4dDDihY2 y2 t y1 y5 y6 y4)
      (ztgDihY2_y2 y2 y3 y1 y5 y6 y4) y3 :=
    ztg_dihY_hasDerivAt2_y2 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p231564]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y3) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y1) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA3 : HasDerivAt (fun t => g4dDDihY1 t y1 y2 y6 y4 y5)
      (ztgDihY2_y1 y3 y1 y2 y6 y4 y5) y3 :=
    ztg_dihY_hasDerivAt2_y1 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p312645]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y1) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y2) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA4 : HasDerivAt (fun t => g4dDDihY6 y1 y5 y6 y4 y2 t)
      (ztgDihY2_y6 y1 y5 y6 y4 y2 y3) y3 :=
    ztg_dihY_hasDerivAt2_y6 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p156423]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y5) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y6) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA5 : HasDerivAt (fun t => g4dDDihY5 y5 y6 y1 y2 t y4)
      (ztgDihY2_y5 y5 y6 y1 y2 y3 y4) y3 :=
    ztg_dihY_hasDerivAt2_y5 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p561234]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y6) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y1) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA6 : HasDerivAt (fun t => g4dDDihY4 y6 y1 y5 t y4 y2)
      (ztgDihY2_y4 y6 y1 y5 y3 y4 y2) y3 :=
    ztg_dihY_hasDerivAt2_y4 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p615342]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y1) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y5) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA7 : HasDerivAt (fun t => g4dDDihY3 y4 y5 t y1 y2 y6)
      (ztgDihY2_y3 y4 y5 y3 y1 y2 y6) y3 :=
    ztg_dihY_hasDerivAt2_y3 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p453126]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y5) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y3) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA8 : HasDerivAt (fun t => g4dDDihY2 y5 t y4 y2 y6 y1)
      (ztgDihY2_y2 y5 y3 y4 y2 y6 y1) y3 :=
    ztg_dihY_hasDerivAt2_y2 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p534261]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y3) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y4) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA9 : HasDerivAt (fun t => g4dDDihY1 t y4 y5 y6 y1 y2)
      (ztgDihY2_y1 y3 y4 y5 y6 y1 y2) y3 :=
    ztg_dihY_hasDerivAt2_y1 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p345612]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y4) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y5) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA10 : HasDerivAt (fun t => g4dDDihY6 y4 y2 y6 y1 y5 t)
      (ztgDihY2_y6 y4 y2 y6 y1 y5 y3) y3 :=
    ztg_dihY_hasDerivAt2_y6 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p426153]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y2) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y6) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA11 : HasDerivAt (fun t => g4dDDihY5 y2 y6 y4 y5 t y1)
      (ztgDihY2_y5 y2 y6 y4 y5 y3 y1) y3 :=
    ztg_dihY_hasDerivAt2_y5 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p264531]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y6) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y4) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA12 : HasDerivAt (fun t => g4dDDihY4 y6 y4 y2 t y1 y5)
      (ztgDihY2_y4 y6 y4 y2 y3 y1 y5) y3 :=
    ztg_dihY_hasDerivAt2_y4 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p642315]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y4) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y2) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA13 : HasDerivAt (fun t => dihY t y1 y2 y6 y4 y5)
      (g4dDDihY1 y3 y1 y2 y6 y4 y5) y3 :=
    dihY_hasDerivAt_y1 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p312645]; exact hΔ)
  have hS1 : HasDerivAt (fun t => g4dDSolY3 y1 y2 t y4 y5 y6)
      (ztgDihY2_y3 y1 y2 y3 y4 y5 y6 + ztgDihY2_y2 y2 y3 y1 y5 y6 y4 + ztgDihY2_y1 y3 y1 y2 y6 y4 y5) y3 := by
    simp only [g4dDSolY3]
    exact ((hA1.add hA2).add hA3)
  have hS2 : HasDerivAt (fun t => g4dDSolY6 y1 y5 y6 y4 y2 t)
      (ztgDihY2_y6 y1 y5 y6 y4 y2 y3 + ztgDihY2_y5 y5 y6 y1 y2 y3 y4 + ztgDihY2_y4 y6 y1 y5 y3 y4 y2) y3 := by
    simp only [g4dDSolY6]
    exact ((hA4.add hA5).add hA6)
  have hS3 : HasDerivAt (fun t => g4dDSolY3 y4 y5 t y1 y2 y6)
      (ztgDihY2_y3 y4 y5 y3 y1 y2 y6 + ztgDihY2_y2 y5 y3 y4 y2 y6 y1 + ztgDihY2_y1 y3 y4 y5 y6 y1 y2) y3 := by
    simp only [g4dDSolY3]
    exact ((hA7.add hA8).add hA9)
  have hS4 : HasDerivAt (fun t => g4dDSolY6 y4 y2 y6 y1 y5 t)
      (ztgDihY2_y6 y4 y2 y6 y1 y5 y3 + ztgDihY2_y5 y2 y6 y4 y5 y3 y1 + ztgDihY2_y4 y6 y4 y2 y3 y1 y5) y3 := by
    simp only [g4dDSolY6]
    exact ((hA10.add hA11).add hA12)
  have hS : HasDerivAt
      (fun t => g4dDSolY3 y1 y2 t y4 y5 y6 + g4dDSolY6 y1 y5 y6 y4 y2 t + g4dDSolY3 y4 y5 t y1 y2 y6 + g4dDSolY6 y4 y2 y6 y1 y5 t)
      (g4cpS2_3 y1 y2 y3 y4 y5 y6) y3 := by
    refine (((hS1.add hS2).add hS3).add hS4).congr_deriv ?_
    simp only [g4cpS2_3]; ring
  have hB1 : HasDerivAt (fun t => g4dDDihY2 y4 t y5 y1 y6 y2)
      (ztgDihY2_y2 y4 y3 y5 y1 y6 y2) y3 :=
    ztg_dihY_hasDerivAt2_y2 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p435162]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y3) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y5) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hB2 : HasDerivAt (fun t => g4dDDihY6 y5 y1 y6 y2 y4 t)
      (ztgDihY2_y6 y5 y1 y6 y2 y4 y3) y3 :=
    ztg_dihY_hasDerivAt2_y6 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p516243]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y1) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y6) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hBK : HasDerivAt (fun t => lmfun (t / 2) * g4dDDihY1 t y1 y2 y6 y4 y5)
      ((L * (1 / 2)) * g4dDDihY1 y3 y1 y2 y6 y4 y5
        + lmfun (y3 / 2) * ztgDihY2_y1 y3 y1 y2 y6 y4 y5) y3 :=
    (g4d_hasDerivAt_lmfun_div2 hL).mul hA3
  have hBZ : HasDerivAt (fun t => (L / 2) * dihY t y1 y2 y6 y4 y5)
      ((L / 2) * g4dDDihY1 y3 y1 y2 y6 y4 y5) y3 := hA13.const_mul _
  have hD : HasDerivAt
      (fun t => lmfun (y1 / 2) * g4dDDihY3 y1 y2 t y4 y5 y6 + lmfun (y2 / 2) * g4dDDihY2 y2 t y1 y5 y6 y4 + lmfun (t / 2) * g4dDDihY1 t y1 y2 y6 y4 y5 + lmfun (y4 / 2) * g4dDDihY2 y4 t y5 y1 y6 y2 + lmfun (y5 / 2) * g4dDDihY6 y5 y1 y6 y2 y4 t + lmfun (y6 / 2) * g4dDDihY4 y6 y1 y5 t y4 y2 + (L / 2) * dihY t y1 y2 y6 y4 y5)
      (lmfun (y1 / 2) * ztgDihY2_y3 y1 y2 y3 y4 y5 y6 + lmfun (y2 / 2) * ztgDihY2_y2 y2 y3 y1 y5 y6 y4 + (L * (1 / 2)) * g4dDDihY1 y3 y1 y2 y6 y4 y5 + lmfun (y3 / 2) * ztgDihY2_y1 y3 y1 y2 y6 y4 y5 + lmfun (y4 / 2) * ztgDihY2_y2 y4 y3 y5 y1 y6 y2 + lmfun (y5 / 2) * ztgDihY2_y6 y5 y1 y6 y2 y4 y3 + lmfun (y6 / 2) * ztgDihY2_y4 y6 y1 y5 y3 y4 y2 + (L / 2) * g4dDDihY1 y3 y1 y2 y6 y4 y5) y3 := by
    refine (((((((hA1.const_mul (lmfun (y1 / 2))).add (hA2.const_mul (lmfun (y2 / 2)))).add hBK).add (hB1.const_mul (lmfun (y4 / 2)))).add (hB2.const_mul (lmfun (y5 / 2)))).add (hA6.const_mul (lmfun (y6 / 2)))).add hBZ).congr_deriv ?_
    ring
  have hW : HasDerivAt (fun t => g4dDVol4f3 y1 y2 t y4 y5 y6 L)
      ((2 * mm1 / Real.pi) * g4cpS2_3 y1 y2 y3 y4 y5 y6
        - (8 * mm2 / Real.pi) * (lmfun (y1 / 2) * ztgDihY2_y3 y1 y2 y3 y4 y5 y6 + lmfun (y2 / 2) * ztgDihY2_y2 y2 y3 y1 y5 y6 y4 + (L * (1 / 2)) * g4dDDihY1 y3 y1 y2 y6 y4 y5 + lmfun (y3 / 2) * ztgDihY2_y1 y3 y1 y2 y6 y4 y5 + lmfun (y4 / 2) * ztgDihY2_y2 y4 y3 y5 y1 y6 y2 + lmfun (y5 / 2) * ztgDihY2_y6 y5 y1 y6 y2 y4 y3 + lmfun (y6 / 2) * ztgDihY2_y4 y6 y1 y5 y3 y4 y2 + (L / 2) * g4dDDihY1 y3 y1 y2 y6 y4 y5)) y3 := by
    unfold g4dDVol4f3
    refine (hS.const_mul (2 * mm1 / Real.pi) |>.sub
      (hD.const_mul (8 * mm2 / Real.pi))).congr_deriv ?_
    ring
  have hV := volY_hasDerivAt2_y3 y1 y2 y3 y4 y5 y6 hΔ
  exact (hV.sub hW).congr_deriv (by
    simp only [g4cpCurv3, g4cpV2_3, g4cpD2_3]
    ring)

/-- `∂²volY/∂y4²` (value of `volY_hasDerivAt2_y4`). -/
noncomputable def g4cpV2_4 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  (((deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      - 4 * (y4 * y4) * (y1 * y1)) * deltaY y1 y2 y3 y4 y5 y6
    - (y4 * y4) * (deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5)
        (y6 * y6)) ^ 2)
    / (12 * (Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)) ^ 3))

/-- The `solY`-sum second derivative in the `y4` slot (12 `dihY` atoms). -/
noncomputable def g4cpS2_4 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  -- solY 0
  ztgDihY2_y4 y1 y2 y3 y4 y5 y6 + ztgDihY2_y6 y2 y3 y1 y5 y6 y4 + ztgDihY2_y5 y3 y1 y2 y6 y4 y5
  -- solY 1
    + ztgDihY2_y4 y1 y5 y6 y4 y2 y3 + ztgDihY2_y6 y5 y6 y1 y2 y3 y4 + ztgDihY2_y5 y6 y1 y5 y3 y4 y2
  -- solY 2
    + ztgDihY2_y1 y4 y5 y3 y1 y2 y6 + ztgDihY2_y3 y5 y3 y4 y2 y6 y1 + ztgDihY2_y2 y3 y4 y5 y6 y1 y2
  -- solY 3
    + ztgDihY2_y1 y4 y2 y6 y1 y5 y3 + ztgDihY2_y3 y2 y6 y4 y5 y3 y1 + ztgDihY2_y2 y6 y4 y2 y3 y1 y5

/-- The `lmfun·dihY`-sum second derivative in the `y4` slot (6 atoms plus the
`L`-slope term).  `L` is the slope of `lmfun` at the slice point. -/
noncomputable def g4cpD2_4 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  lmfun (y1 / 2) * ztgDihY2_y4 y1 y2 y3 y4 y5 y6
    + lmfun (y2 / 2) * ztgDihY2_y6 y2 y3 y1 y5 y6 y4
    + lmfun (y3 / 2) * ztgDihY2_y5 y3 y1 y2 y6 y4 y5
    + (L * (1 / 2)) * g4dDDihY1 y4 y3 y5 y1 y6 y2 + lmfun (y4 / 2) * ztgDihY2_y1 y4 y3 y5 y1 y6 y2
    + lmfun (y5 / 2) * ztgDihY2_y5 y5 y1 y6 y2 y4 y3
    + lmfun (y6 / 2) * ztgDihY2_y5 y6 y1 y5 y3 y4 y2
    + (L / 2) * g4dDDihY1 y4 y3 y5 y1 y6 y2

/-- Second derivative of the `y4` slice of `gamma4fgcy · lmfun`, in closed form. -/
noncomputable def g4cpCurv4 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  g4cpV2_4 y1 y2 y3 y4 y5 y6
    - (2 * mm1 / Real.pi) * g4cpS2_4 y1 y2 y3 y4 y5 y6
    + (8 * mm2 / Real.pi) * g4cpD2_4 y1 y2 y3 y4 y5 y6 L

/-- **Second-derivative identity, `y4` slot.** -/
theorem g4cp_hasDerivAt2_y4 (y1 y2 y3 y4 y5 y6 L : ℝ)
    (h1 : 2 ≤ y1) (h1' : y1 ≤ 2.8285)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2.8285)
    (h3 : 2 ≤ y3) (h3' : y3 ≤ 2.8285)
    (h4 : 2 ≤ y4) (h4' : y4 ≤ 2.8285)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2.8285)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2.8285)
    (hΔ : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hL : HasDerivAt lmfun L (y4 / 2)) :
    HasDerivAt
      (fun t => g4dDVolY4 y1 y2 y3 t y5 y6 - g4dDVol4f4 y1 y2 y3 t y5 y6 L)
      (g4cpCurv4 y1 y2 y3 y4 y5 y6 L) y4 := by
  have hA1 : HasDerivAt (fun t => g4dDDihY4 y1 y2 y3 t y5 y6)
      (ztgDihY2_y4 y1 y2 y3 y4 y5 y6) y4 :=
    ztg_dihY_hasDerivAt2_y4 _ _ _ _ _ _ (by linarith) hΔ
      (g4cp_upsX_sq_pos (b := y2) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y3) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA2 : HasDerivAt (fun t => g4dDDihY6 y2 y3 y1 y5 y6 t)
      (ztgDihY2_y6 y2 y3 y1 y5 y6 y4) y4 :=
    ztg_dihY_hasDerivAt2_y6 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p231564]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y3) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y1) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA3 : HasDerivAt (fun t => g4dDDihY5 y3 y1 y2 y6 t y5)
      (ztgDihY2_y5 y3 y1 y2 y6 y4 y5) y4 :=
    ztg_dihY_hasDerivAt2_y5 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p312645]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y1) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y2) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA4 : HasDerivAt (fun t => g4dDDihY4 y1 y5 y6 t y2 y3)
      (ztgDihY2_y4 y1 y5 y6 y4 y2 y3) y4 :=
    ztg_dihY_hasDerivAt2_y4 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p156423]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y5) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y6) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA5 : HasDerivAt (fun t => g4dDDihY6 y5 y6 y1 y2 y3 t)
      (ztgDihY2_y6 y5 y6 y1 y2 y3 y4) y4 :=
    ztg_dihY_hasDerivAt2_y6 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p561234]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y6) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y1) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA6 : HasDerivAt (fun t => g4dDDihY5 y6 y1 y5 y3 t y2)
      (ztgDihY2_y5 y6 y1 y5 y3 y4 y2) y4 :=
    ztg_dihY_hasDerivAt2_y5 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p615342]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y1) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y5) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA7 : HasDerivAt (fun t => g4dDDihY1 t y5 y3 y1 y2 y6)
      (ztgDihY2_y1 y4 y5 y3 y1 y2 y6) y4 :=
    ztg_dihY_hasDerivAt2_y1 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p453126]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y5) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y3) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA8 : HasDerivAt (fun t => g4dDDihY3 y5 y3 t y2 y6 y1)
      (ztgDihY2_y3 y5 y3 y4 y2 y6 y1) y4 :=
    ztg_dihY_hasDerivAt2_y3 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p534261]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y3) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y4) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA9 : HasDerivAt (fun t => g4dDDihY2 y3 t y5 y6 y1 y2)
      (ztgDihY2_y2 y3 y4 y5 y6 y1 y2) y4 :=
    ztg_dihY_hasDerivAt2_y2 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p345612]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y4) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y5) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA10 : HasDerivAt (fun t => g4dDDihY1 t y2 y6 y1 y5 y3)
      (ztgDihY2_y1 y4 y2 y6 y1 y5 y3) y4 :=
    ztg_dihY_hasDerivAt2_y1 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p426153]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y2) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y6) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA11 : HasDerivAt (fun t => g4dDDihY3 y2 y6 t y5 y3 y1)
      (ztgDihY2_y3 y2 y6 y4 y5 y3 y1) y4 :=
    ztg_dihY_hasDerivAt2_y3 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p264531]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y6) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y4) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA12 : HasDerivAt (fun t => g4dDDihY2 y6 t y2 y3 y1 y5)
      (ztgDihY2_y2 y6 y4 y2 y3 y1 y5) y4 :=
    ztg_dihY_hasDerivAt2_y2 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p642315]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y4) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y2) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA13 : HasDerivAt (fun t => dihY t y3 y5 y1 y6 y2)
      (g4dDDihY1 y4 y3 y5 y1 y6 y2) y4 :=
    dihY_hasDerivAt_y1 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p435162]; exact hΔ)
  have hS1 : HasDerivAt (fun t => g4dDSolY4 y1 y2 y3 t y5 y6)
      (ztgDihY2_y4 y1 y2 y3 y4 y5 y6 + ztgDihY2_y6 y2 y3 y1 y5 y6 y4 + ztgDihY2_y5 y3 y1 y2 y6 y4 y5) y4 := by
    simp only [g4dDSolY4]
    exact ((hA1.add hA2).add hA3)
  have hS2 : HasDerivAt (fun t => g4dDSolY4 y1 y5 y6 t y2 y3)
      (ztgDihY2_y4 y1 y5 y6 y4 y2 y3 + ztgDihY2_y6 y5 y6 y1 y2 y3 y4 + ztgDihY2_y5 y6 y1 y5 y3 y4 y2) y4 := by
    simp only [g4dDSolY4]
    exact ((hA4.add hA5).add hA6)
  have hS3 : HasDerivAt (fun t => g4dDSolY1 t y5 y3 y1 y2 y6)
      (ztgDihY2_y1 y4 y5 y3 y1 y2 y6 + ztgDihY2_y3 y5 y3 y4 y2 y6 y1 + ztgDihY2_y2 y3 y4 y5 y6 y1 y2) y4 := by
    simp only [g4dDSolY1]
    exact ((hA7.add hA8).add hA9)
  have hS4 : HasDerivAt (fun t => g4dDSolY1 t y2 y6 y1 y5 y3)
      (ztgDihY2_y1 y4 y2 y6 y1 y5 y3 + ztgDihY2_y3 y2 y6 y4 y5 y3 y1 + ztgDihY2_y2 y6 y4 y2 y3 y1 y5) y4 := by
    simp only [g4dDSolY1]
    exact ((hA10.add hA11).add hA12)
  have hS : HasDerivAt
      (fun t => g4dDSolY4 y1 y2 y3 t y5 y6 + g4dDSolY4 y1 y5 y6 t y2 y3 + g4dDSolY1 t y5 y3 y1 y2 y6 + g4dDSolY1 t y2 y6 y1 y5 y3)
      (g4cpS2_4 y1 y2 y3 y4 y5 y6) y4 := by
    refine (((hS1.add hS2).add hS3).add hS4).congr_deriv ?_
    simp only [g4cpS2_4]; ring
  have hB1 : HasDerivAt (fun t => g4dDDihY1 t y3 y5 y1 y6 y2)
      (ztgDihY2_y1 y4 y3 y5 y1 y6 y2) y4 :=
    ztg_dihY_hasDerivAt2_y1 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p435162]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y3) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y5) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hB2 : HasDerivAt (fun t => g4dDDihY5 y5 y1 y6 y2 t y3)
      (ztgDihY2_y5 y5 y1 y6 y2 y4 y3) y4 :=
    ztg_dihY_hasDerivAt2_y5 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p516243]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y1) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y6) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hBK : HasDerivAt (fun t => lmfun (t / 2) * g4dDDihY1 t y3 y5 y1 y6 y2)
      ((L * (1 / 2)) * g4dDDihY1 y4 y3 y5 y1 y6 y2
        + lmfun (y4 / 2) * ztgDihY2_y1 y4 y3 y5 y1 y6 y2) y4 :=
    (g4d_hasDerivAt_lmfun_div2 hL).mul hB1
  have hBZ : HasDerivAt (fun t => (L / 2) * dihY t y3 y5 y1 y6 y2)
      ((L / 2) * g4dDDihY1 y4 y3 y5 y1 y6 y2) y4 := hA13.const_mul _
  have hD : HasDerivAt
      (fun t => lmfun (y1 / 2) * g4dDDihY4 y1 y2 y3 t y5 y6 + lmfun (y2 / 2) * g4dDDihY6 y2 y3 y1 y5 y6 t + lmfun (y3 / 2) * g4dDDihY5 y3 y1 y2 y6 t y5 + lmfun (t / 2) * g4dDDihY1 t y3 y5 y1 y6 y2 + lmfun (y5 / 2) * g4dDDihY5 y5 y1 y6 y2 t y3 + lmfun (y6 / 2) * g4dDDihY5 y6 y1 y5 y3 t y2 + (L / 2) * dihY t y3 y5 y1 y6 y2)
      (lmfun (y1 / 2) * ztgDihY2_y4 y1 y2 y3 y4 y5 y6 + lmfun (y2 / 2) * ztgDihY2_y6 y2 y3 y1 y5 y6 y4 + lmfun (y3 / 2) * ztgDihY2_y5 y3 y1 y2 y6 y4 y5 + (L * (1 / 2)) * g4dDDihY1 y4 y3 y5 y1 y6 y2 + lmfun (y4 / 2) * ztgDihY2_y1 y4 y3 y5 y1 y6 y2 + lmfun (y5 / 2) * ztgDihY2_y5 y5 y1 y6 y2 y4 y3 + lmfun (y6 / 2) * ztgDihY2_y5 y6 y1 y5 y3 y4 y2 + (L / 2) * g4dDDihY1 y4 y3 y5 y1 y6 y2) y4 := by
    refine (((((((hA1.const_mul (lmfun (y1 / 2))).add (hA2.const_mul (lmfun (y2 / 2)))).add (hA3.const_mul (lmfun (y3 / 2)))).add hBK).add (hB2.const_mul (lmfun (y5 / 2)))).add (hA6.const_mul (lmfun (y6 / 2)))).add hBZ).congr_deriv ?_
    ring
  have hW : HasDerivAt (fun t => g4dDVol4f4 y1 y2 y3 t y5 y6 L)
      ((2 * mm1 / Real.pi) * g4cpS2_4 y1 y2 y3 y4 y5 y6
        - (8 * mm2 / Real.pi) * (lmfun (y1 / 2) * ztgDihY2_y4 y1 y2 y3 y4 y5 y6 + lmfun (y2 / 2) * ztgDihY2_y6 y2 y3 y1 y5 y6 y4 + lmfun (y3 / 2) * ztgDihY2_y5 y3 y1 y2 y6 y4 y5 + (L * (1 / 2)) * g4dDDihY1 y4 y3 y5 y1 y6 y2 + lmfun (y4 / 2) * ztgDihY2_y1 y4 y3 y5 y1 y6 y2 + lmfun (y5 / 2) * ztgDihY2_y5 y5 y1 y6 y2 y4 y3 + lmfun (y6 / 2) * ztgDihY2_y5 y6 y1 y5 y3 y4 y2 + (L / 2) * g4dDDihY1 y4 y3 y5 y1 y6 y2)) y4 := by
    unfold g4dDVol4f4
    refine (hS.const_mul (2 * mm1 / Real.pi) |>.sub
      (hD.const_mul (8 * mm2 / Real.pi))).congr_deriv ?_
    ring
  have hV := volY_hasDerivAt2_y4 y1 y2 y3 y4 y5 y6 hΔ
  exact (hV.sub hW).congr_deriv (by
    simp only [g4cpCurv4, g4cpV2_4, g4cpD2_4]
    ring)

/-- `∂²volY/∂y5²` (value of `volY_hasDerivAt2_y5`). -/
noncomputable def g4cpV2_5 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  (((deltaX5 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      - 4 * (y5 * y5) * (y2 * y2)) * deltaY y1 y2 y3 y4 y5 y6
    - (y5 * y5) * (deltaX5 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5)
        (y6 * y6)) ^ 2)
    / (12 * (Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)) ^ 3))

/-- The `solY`-sum second derivative in the `y5` slot (12 `dihY` atoms). -/
noncomputable def g4cpS2_5 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  -- solY 0
  ztgDihY2_y5 y1 y2 y3 y4 y5 y6 + ztgDihY2_y4 y2 y3 y1 y5 y6 y4 + ztgDihY2_y6 y3 y1 y2 y6 y4 y5
  -- solY 1
    + ztgDihY2_y2 y1 y5 y6 y4 y2 y3 + ztgDihY2_y1 y5 y6 y1 y2 y3 y4 + ztgDihY2_y3 y6 y1 y5 y3 y4 y2
  -- solY 2
    + ztgDihY2_y2 y4 y5 y3 y1 y2 y6 + ztgDihY2_y1 y5 y3 y4 y2 y6 y1 + ztgDihY2_y3 y3 y4 y5 y6 y1 y2
  -- solY 3
    + ztgDihY2_y5 y4 y2 y6 y1 y5 y3 + ztgDihY2_y4 y2 y6 y4 y5 y3 y1 + ztgDihY2_y6 y6 y4 y2 y3 y1 y5

/-- The `lmfun·dihY`-sum second derivative in the `y5` slot (6 atoms plus the
`L`-slope term).  `L` is the slope of `lmfun` at the slice point. -/
noncomputable def g4cpD2_5 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  lmfun (y1 / 2) * ztgDihY2_y5 y1 y2 y3 y4 y5 y6
    + lmfun (y2 / 2) * ztgDihY2_y4 y2 y3 y1 y5 y6 y4
    + lmfun (y3 / 2) * ztgDihY2_y6 y3 y1 y2 y6 y4 y5
    + lmfun (y4 / 2) * ztgDihY2_y3 y4 y3 y5 y1 y6 y2
    + (L * (1 / 2)) * g4dDDihY1 y5 y1 y6 y2 y4 y3 + lmfun (y5 / 2) * ztgDihY2_y1 y5 y1 y6 y2 y4 y3
    + lmfun (y6 / 2) * ztgDihY2_y3 y6 y1 y5 y3 y4 y2
    + (L / 2) * g4dDDihY1 y5 y1 y6 y2 y4 y3

/-- Second derivative of the `y5` slice of `gamma4fgcy · lmfun`, in closed form. -/
noncomputable def g4cpCurv5 (y1 y2 y3 y4 y5 y6 L : ℝ) : ℝ :=
  g4cpV2_5 y1 y2 y3 y4 y5 y6
    - (2 * mm1 / Real.pi) * g4cpS2_5 y1 y2 y3 y4 y5 y6
    + (8 * mm2 / Real.pi) * g4cpD2_5 y1 y2 y3 y4 y5 y6 L

/-- **Second-derivative identity, `y5` slot.** -/
theorem g4cp_hasDerivAt2_y5 (y1 y2 y3 y4 y5 y6 L : ℝ)
    (h1 : 2 ≤ y1) (h1' : y1 ≤ 2.8285)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2.8285)
    (h3 : 2 ≤ y3) (h3' : y3 ≤ 2.8285)
    (h4 : 2 ≤ y4) (h4' : y4 ≤ 2.8285)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2.8285)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2.8285)
    (hΔ : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hL : HasDerivAt lmfun L (y5 / 2)) :
    HasDerivAt
      (fun t => g4dDVolY5 y1 y2 y3 y4 t y6 - g4dDVol4f5 y1 y2 y3 y4 t y6 L)
      (g4cpCurv5 y1 y2 y3 y4 y5 y6 L) y5 := by
  have hA1 : HasDerivAt (fun t => g4dDDihY5 y1 y2 y3 y4 t y6)
      (ztgDihY2_y5 y1 y2 y3 y4 y5 y6) y5 :=
    ztg_dihY_hasDerivAt2_y5 _ _ _ _ _ _ (by linarith) hΔ
      (g4cp_upsX_sq_pos (b := y2) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y3) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA2 : HasDerivAt (fun t => g4dDDihY4 y2 y3 y1 t y6 y4)
      (ztgDihY2_y4 y2 y3 y1 y5 y6 y4) y5 :=
    ztg_dihY_hasDerivAt2_y4 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p231564]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y3) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y1) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA3 : HasDerivAt (fun t => g4dDDihY6 y3 y1 y2 y6 y4 t)
      (ztgDihY2_y6 y3 y1 y2 y6 y4 y5) y5 :=
    ztg_dihY_hasDerivAt2_y6 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p312645]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y1) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y2) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA4 : HasDerivAt (fun t => g4dDDihY2 y1 t y6 y4 y2 y3)
      (ztgDihY2_y2 y1 y5 y6 y4 y2 y3) y5 :=
    ztg_dihY_hasDerivAt2_y2 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p156423]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y5) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y6) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA5 : HasDerivAt (fun t => g4dDDihY1 t y6 y1 y2 y3 y4)
      (ztgDihY2_y1 y5 y6 y1 y2 y3 y4) y5 :=
    ztg_dihY_hasDerivAt2_y1 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p561234]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y6) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y1) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA6 : HasDerivAt (fun t => g4dDDihY3 y6 y1 t y3 y4 y2)
      (ztgDihY2_y3 y6 y1 y5 y3 y4 y2) y5 :=
    ztg_dihY_hasDerivAt2_y3 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p615342]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y1) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y5) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA7 : HasDerivAt (fun t => g4dDDihY2 y4 t y3 y1 y2 y6)
      (ztgDihY2_y2 y4 y5 y3 y1 y2 y6) y5 :=
    ztg_dihY_hasDerivAt2_y2 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p453126]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y5) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y3) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA8 : HasDerivAt (fun t => g4dDDihY1 t y3 y4 y2 y6 y1)
      (ztgDihY2_y1 y5 y3 y4 y2 y6 y1) y5 :=
    ztg_dihY_hasDerivAt2_y1 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p534261]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y3) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y4) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA9 : HasDerivAt (fun t => g4dDDihY3 y3 y4 t y6 y1 y2)
      (ztgDihY2_y3 y3 y4 y5 y6 y1 y2) y5 :=
    ztg_dihY_hasDerivAt2_y3 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p345612]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y4) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y5) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA10 : HasDerivAt (fun t => g4dDDihY5 y4 y2 y6 y1 t y3)
      (ztgDihY2_y5 y4 y2 y6 y1 y5 y3) y5 :=
    ztg_dihY_hasDerivAt2_y5 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p426153]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y2) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y6) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA11 : HasDerivAt (fun t => g4dDDihY4 y2 y6 y4 t y3 y1)
      (ztgDihY2_y4 y2 y6 y4 y5 y3 y1) y5 :=
    ztg_dihY_hasDerivAt2_y4 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p264531]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y6) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y4) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA12 : HasDerivAt (fun t => g4dDDihY6 y6 y4 y2 y3 y1 t)
      (ztgDihY2_y6 y6 y4 y2 y3 y1 y5) y5 :=
    ztg_dihY_hasDerivAt2_y6 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p642315]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y4) (c := y5) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y2) (c := y1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hA13 : HasDerivAt (fun t => dihY t y1 y6 y2 y4 y3)
      (g4dDDihY1 y5 y1 y6 y2 y4 y3) y5 :=
    dihY_hasDerivAt_y1 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p516243]; exact hΔ)
  have hS1 : HasDerivAt (fun t => g4dDSolY5 y1 y2 y3 y4 t y6)
      (ztgDihY2_y5 y1 y2 y3 y4 y5 y6 + ztgDihY2_y4 y2 y3 y1 y5 y6 y4 + ztgDihY2_y6 y3 y1 y2 y6 y4 y5) y5 := by
    simp only [g4dDSolY5]
    exact ((hA1.add hA2).add hA3)
  have hS2 : HasDerivAt (fun t => g4dDSolY2 y1 t y6 y4 y2 y3)
      (ztgDihY2_y2 y1 y5 y6 y4 y2 y3 + ztgDihY2_y1 y5 y6 y1 y2 y3 y4 + ztgDihY2_y3 y6 y1 y5 y3 y4 y2) y5 := by
    simp only [g4dDSolY2]
    exact ((hA4.add hA5).add hA6)
  have hS3 : HasDerivAt (fun t => g4dDSolY2 y4 t y3 y1 y2 y6)
      (ztgDihY2_y2 y4 y5 y3 y1 y2 y6 + ztgDihY2_y1 y5 y3 y4 y2 y6 y1 + ztgDihY2_y3 y3 y4 y5 y6 y1 y2) y5 := by
    simp only [g4dDSolY2]
    exact ((hA7.add hA8).add hA9)
  have hS4 : HasDerivAt (fun t => g4dDSolY5 y4 y2 y6 y1 t y3)
      (ztgDihY2_y5 y4 y2 y6 y1 y5 y3 + ztgDihY2_y4 y2 y6 y4 y5 y3 y1 + ztgDihY2_y6 y6 y4 y2 y3 y1 y5) y5 := by
    simp only [g4dDSolY5]
    exact ((hA10.add hA11).add hA12)
  have hS : HasDerivAt
      (fun t => g4dDSolY5 y1 y2 y3 y4 t y6 + g4dDSolY2 y1 t y6 y4 y2 y3 + g4dDSolY2 y4 t y3 y1 y2 y6 + g4dDSolY5 y4 y2 y6 y1 t y3)
      (g4cpS2_5 y1 y2 y3 y4 y5 y6) y5 := by
    refine (((hS1.add hS2).add hS3).add hS4).congr_deriv ?_
    simp only [g4cpS2_5]; ring
  have hB1 : HasDerivAt (fun t => g4dDDihY3 y4 y3 t y1 y6 y2)
      (ztgDihY2_y3 y4 y3 y5 y1 y6 y2) y5 :=
    ztg_dihY_hasDerivAt2_y3 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p435162]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y3) (c := y2) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y5) (c := y6) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hB2 : HasDerivAt (fun t => g4dDDihY1 t y1 y6 y2 y4 y3)
      (ztgDihY2_y1 y5 y1 y6 y2 y4 y3) y5 :=
    ztg_dihY_hasDerivAt2_y1 _ _ _ _ _ _ (by linarith) (by rw [g4d_deltaY_p516243]; exact hΔ)
      (g4cp_upsX_sq_pos (b := y1) (c := y3) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
      (g4cp_upsX_sq_pos (b := y6) (c := y4) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  have hBK : HasDerivAt (fun t => lmfun (t / 2) * g4dDDihY1 t y1 y6 y2 y4 y3)
      ((L * (1 / 2)) * g4dDDihY1 y5 y1 y6 y2 y4 y3
        + lmfun (y5 / 2) * ztgDihY2_y1 y5 y1 y6 y2 y4 y3) y5 :=
    (g4d_hasDerivAt_lmfun_div2 hL).mul hB2
  have hBZ : HasDerivAt (fun t => (L / 2) * dihY t y1 y6 y2 y4 y3)
      ((L / 2) * g4dDDihY1 y5 y1 y6 y2 y4 y3) y5 := hA13.const_mul _
  have hD : HasDerivAt
      (fun t => lmfun (y1 / 2) * g4dDDihY5 y1 y2 y3 y4 t y6 + lmfun (y2 / 2) * g4dDDihY4 y2 y3 y1 t y6 y4 + lmfun (y3 / 2) * g4dDDihY6 y3 y1 y2 y6 y4 t + lmfun (y4 / 2) * g4dDDihY3 y4 y3 t y1 y6 y2 + lmfun (t / 2) * g4dDDihY1 t y1 y6 y2 y4 y3 + lmfun (y6 / 2) * g4dDDihY3 y6 y1 t y3 y4 y2 + (L / 2) * dihY t y1 y6 y2 y4 y3)
      (lmfun (y1 / 2) * ztgDihY2_y5 y1 y2 y3 y4 y5 y6 + lmfun (y2 / 2) * ztgDihY2_y4 y2 y3 y1 y5 y6 y4 + lmfun (y3 / 2) * ztgDihY2_y6 y3 y1 y2 y6 y4 y5 + lmfun (y4 / 2) * ztgDihY2_y3 y4 y3 y5 y1 y6 y2 + (L * (1 / 2)) * g4dDDihY1 y5 y1 y6 y2 y4 y3 + lmfun (y5 / 2) * ztgDihY2_y1 y5 y1 y6 y2 y4 y3 + lmfun (y6 / 2) * ztgDihY2_y3 y6 y1 y5 y3 y4 y2 + (L / 2) * g4dDDihY1 y5 y1 y6 y2 y4 y3) y5 := by
    refine (((((((hA1.const_mul (lmfun (y1 / 2))).add (hA2.const_mul (lmfun (y2 / 2)))).add (hA3.const_mul (lmfun (y3 / 2)))).add (hB1.const_mul (lmfun (y4 / 2)))).add hBK).add (hA6.const_mul (lmfun (y6 / 2)))).add hBZ).congr_deriv ?_
    ring
  have hW : HasDerivAt (fun t => g4dDVol4f5 y1 y2 y3 y4 t y6 L)
      ((2 * mm1 / Real.pi) * g4cpS2_5 y1 y2 y3 y4 y5 y6
        - (8 * mm2 / Real.pi) * (lmfun (y1 / 2) * ztgDihY2_y5 y1 y2 y3 y4 y5 y6 + lmfun (y2 / 2) * ztgDihY2_y4 y2 y3 y1 y5 y6 y4 + lmfun (y3 / 2) * ztgDihY2_y6 y3 y1 y2 y6 y4 y5 + lmfun (y4 / 2) * ztgDihY2_y3 y4 y3 y5 y1 y6 y2 + (L * (1 / 2)) * g4dDDihY1 y5 y1 y6 y2 y4 y3 + lmfun (y5 / 2) * ztgDihY2_y1 y5 y1 y6 y2 y4 y3 + lmfun (y6 / 2) * ztgDihY2_y3 y6 y1 y5 y3 y4 y2 + (L / 2) * g4dDDihY1 y5 y1 y6 y2 y4 y3)) y5 := by
    unfold g4dDVol4f5
    refine (hS.const_mul (2 * mm1 / Real.pi) |>.sub
      (hD.const_mul (8 * mm2 / Real.pi))).congr_deriv ?_
    ring
  have hV := volY_hasDerivAt2_y5 y1 y2 y3 y4 y5 y6 hΔ
  exact (hV.sub hW).congr_deriv (by
    simp only [g4cpCurv5, g4cpV2_5, g4cpD2_5]
    ring)

/-! ## 2. Concavity of the slices (conditional on the curvature certificate) -/

/-- **Concavity of the `y1` slice** on an interval inside a single `lmfun`
branch, from the pointwise curvature certificate `g4cpCurv1 ≤ 0`.

`hcont` is continuity of the slice on the *closed* interval (used only to
reach a kink endpoint); it is not implied by the other hypotheses here. -/
theorem g4cp_concaveOn_y1 {y2 y3 y4 y5 y6 : ℝ} {lo hi L : ℝ}
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2.8285)
    (h3 : 2 ≤ y3) (h3' : y3 ≤ 2.8285)
    (h4 : 2 ≤ y4) (h4' : y4 ≤ 2.8285)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2.8285)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2.8285)
    (hlo : 2 ≤ lo) (hhi : hi ≤ 2.8285) (hlohi : lo ≤ hi)
    (hcont : ContinuousOn (fun t => gamma4fgcy t y2 y3 y4 y5 y6 lmfun) (Set.Icc lo hi))
    (hΔ : ∀ t ∈ Set.Ioo lo hi, 0 < deltaY t y2 y3 y4 y5 y6)
    (hL : ∀ t ∈ Set.Ioo lo hi, HasDerivAt lmfun L (t / 2))
    (hcurv : ∀ t ∈ Set.Ioo lo hi, g4cpCurv1 t y2 y3 y4 y5 y6 L ≤ 0) :
    ConcaveOn ℝ (Set.Icc lo hi) (fun t => gamma4fgcy t y2 y3 y4 y5 y6 lmfun) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc lo hi) hcont
    (f' := fun t => g4dDVolY1 t y2 y3 y4 y5 y6 - g4dDVol4f1 t y2 y3 y4 y5 y6 L)
    (f'' := fun t => g4cpCurv1 t y2 y3 y4 y5 y6 L) ?_ ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    have ht1 := ht.1
    have ht2 := ht.2
    exact (gamma4fgcy_hasDerivAt_y1 t y2 y3 y4 y5 y6 L (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (hΔ t ht) (hL t ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht1 := ht.1
    have ht2 := ht.2
    exact (g4cp_hasDerivAt2_y1 t y2 y3 y4 y5 y6 L (by linarith) (by linarith) h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
      (hΔ t ht) (hL t ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht1 := ht.1
    have ht2 := ht.2
    exact hcurv t ht

/-- **Concavity of the `y2` slice** on an interval inside a single `lmfun`
branch, from the pointwise curvature certificate `g4cpCurv2 ≤ 0`.

`hcont` is continuity of the slice on the *closed* interval (used only to
reach a kink endpoint); it is not implied by the other hypotheses here. -/
theorem g4cp_concaveOn_y2 {y1 y3 y4 y5 y6 : ℝ} {lo hi L : ℝ}
    (h1 : 2 ≤ y1) (h1' : y1 ≤ 2.8285)
    (h3 : 2 ≤ y3) (h3' : y3 ≤ 2.8285)
    (h4 : 2 ≤ y4) (h4' : y4 ≤ 2.8285)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2.8285)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2.8285)
    (hlo : 2 ≤ lo) (hhi : hi ≤ 2.8285) (hlohi : lo ≤ hi)
    (hcont : ContinuousOn (fun t => gamma4fgcy y1 t y3 y4 y5 y6 lmfun) (Set.Icc lo hi))
    (hΔ : ∀ t ∈ Set.Ioo lo hi, 0 < deltaY y1 t y3 y4 y5 y6)
    (hL : ∀ t ∈ Set.Ioo lo hi, HasDerivAt lmfun L (t / 2))
    (hcurv : ∀ t ∈ Set.Ioo lo hi, g4cpCurv2 y1 t y3 y4 y5 y6 L ≤ 0) :
    ConcaveOn ℝ (Set.Icc lo hi) (fun t => gamma4fgcy y1 t y3 y4 y5 y6 lmfun) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc lo hi) hcont
    (f' := fun t => g4dDVolY2 y1 t y3 y4 y5 y6 - g4dDVol4f2 y1 t y3 y4 y5 y6 L)
    (f'' := fun t => g4cpCurv2 y1 t y3 y4 y5 y6 L) ?_ ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    have ht1 := ht.1
    have ht2 := ht.2
    exact (gamma4fgcy_hasDerivAt_y2 y1 t y3 y4 y5 y6 L (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (hΔ t ht) (hL t ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht1 := ht.1
    have ht2 := ht.2
    exact (g4cp_hasDerivAt2_y2 y1 t y3 y4 y5 y6 L h1 h1' (by linarith) (by linarith) h3 h3' h4 h4' h5 h5' h6 h6'
      (hΔ t ht) (hL t ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht1 := ht.1
    have ht2 := ht.2
    exact hcurv t ht

/-- **Concavity of the `y3` slice** on an interval inside a single `lmfun`
branch, from the pointwise curvature certificate `g4cpCurv3 ≤ 0`.

`hcont` is continuity of the slice on the *closed* interval (used only to
reach a kink endpoint); it is not implied by the other hypotheses here. -/
theorem g4cp_concaveOn_y3 {y1 y2 y4 y5 y6 : ℝ} {lo hi L : ℝ}
    (h1 : 2 ≤ y1) (h1' : y1 ≤ 2.8285)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2.8285)
    (h4 : 2 ≤ y4) (h4' : y4 ≤ 2.8285)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2.8285)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2.8285)
    (hlo : 2 ≤ lo) (hhi : hi ≤ 2.8285) (hlohi : lo ≤ hi)
    (hcont : ContinuousOn (fun t => gamma4fgcy y1 y2 t y4 y5 y6 lmfun) (Set.Icc lo hi))
    (hΔ : ∀ t ∈ Set.Ioo lo hi, 0 < deltaY y1 y2 t y4 y5 y6)
    (hL : ∀ t ∈ Set.Ioo lo hi, HasDerivAt lmfun L (t / 2))
    (hcurv : ∀ t ∈ Set.Ioo lo hi, g4cpCurv3 y1 y2 t y4 y5 y6 L ≤ 0) :
    ConcaveOn ℝ (Set.Icc lo hi) (fun t => gamma4fgcy y1 y2 t y4 y5 y6 lmfun) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc lo hi) hcont
    (f' := fun t => g4dDVolY3 y1 y2 t y4 y5 y6 - g4dDVol4f3 y1 y2 t y4 y5 y6 L)
    (f'' := fun t => g4cpCurv3 y1 y2 t y4 y5 y6 L) ?_ ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    have ht1 := ht.1
    have ht2 := ht.2
    exact (gamma4fgcy_hasDerivAt_y3 y1 y2 t y4 y5 y6 L (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (hΔ t ht) (hL t ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht1 := ht.1
    have ht2 := ht.2
    exact (g4cp_hasDerivAt2_y3 y1 y2 t y4 y5 y6 L h1 h1' h2 h2' (by linarith) (by linarith) h4 h4' h5 h5' h6 h6'
      (hΔ t ht) (hL t ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht1 := ht.1
    have ht2 := ht.2
    exact hcurv t ht

/-- **Concavity of the `y4` slice** on an interval inside a single `lmfun`
branch, from the pointwise curvature certificate `g4cpCurv4 ≤ 0`.

`hcont` is continuity of the slice on the *closed* interval (used only to
reach a kink endpoint); it is not implied by the other hypotheses here. -/
theorem g4cp_concaveOn_y4 {y1 y2 y3 y5 y6 : ℝ} {lo hi L : ℝ}
    (h1 : 2 ≤ y1) (h1' : y1 ≤ 2.8285)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2.8285)
    (h3 : 2 ≤ y3) (h3' : y3 ≤ 2.8285)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2.8285)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2.8285)
    (hlo : 2 ≤ lo) (hhi : hi ≤ 2.8285) (hlohi : lo ≤ hi)
    (hcont : ContinuousOn (fun t => gamma4fgcy y1 y2 y3 t y5 y6 lmfun) (Set.Icc lo hi))
    (hΔ : ∀ t ∈ Set.Ioo lo hi, 0 < deltaY y1 y2 y3 t y5 y6)
    (hL : ∀ t ∈ Set.Ioo lo hi, HasDerivAt lmfun L (t / 2))
    (hcurv : ∀ t ∈ Set.Ioo lo hi, g4cpCurv4 y1 y2 y3 t y5 y6 L ≤ 0) :
    ConcaveOn ℝ (Set.Icc lo hi) (fun t => gamma4fgcy y1 y2 y3 t y5 y6 lmfun) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc lo hi) hcont
    (f' := fun t => g4dDVolY4 y1 y2 y3 t y5 y6 - g4dDVol4f4 y1 y2 y3 t y5 y6 L)
    (f'' := fun t => g4cpCurv4 y1 y2 y3 t y5 y6 L) ?_ ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    have ht1 := ht.1
    have ht2 := ht.2
    exact (gamma4fgcy_hasDerivAt_y4 y1 y2 y3 t y5 y6 L (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (hΔ t ht) (hL t ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht1 := ht.1
    have ht2 := ht.2
    exact (g4cp_hasDerivAt2_y4 y1 y2 y3 t y5 y6 L h1 h1' h2 h2' h3 h3' (by linarith) (by linarith) h5 h5' h6 h6'
      (hΔ t ht) (hL t ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht1 := ht.1
    have ht2 := ht.2
    exact hcurv t ht

/-- **Concavity of the `y5` slice** on an interval inside a single `lmfun`
branch, from the pointwise curvature certificate `g4cpCurv5 ≤ 0`.

`hcont` is continuity of the slice on the *closed* interval (used only to
reach a kink endpoint); it is not implied by the other hypotheses here. -/
theorem g4cp_concaveOn_y5 {y1 y2 y3 y4 y6 : ℝ} {lo hi L : ℝ}
    (h1 : 2 ≤ y1) (h1' : y1 ≤ 2.8285)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2.8285)
    (h3 : 2 ≤ y3) (h3' : y3 ≤ 2.8285)
    (h4 : 2 ≤ y4) (h4' : y4 ≤ 2.8285)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2.8285)
    (hlo : 2 ≤ lo) (hhi : hi ≤ 2.8285) (hlohi : lo ≤ hi)
    (hcont : ContinuousOn (fun t => gamma4fgcy y1 y2 y3 y4 t y6 lmfun) (Set.Icc lo hi))
    (hΔ : ∀ t ∈ Set.Ioo lo hi, 0 < deltaY y1 y2 y3 y4 t y6)
    (hL : ∀ t ∈ Set.Ioo lo hi, HasDerivAt lmfun L (t / 2))
    (hcurv : ∀ t ∈ Set.Ioo lo hi, g4cpCurv5 y1 y2 y3 y4 t y6 L ≤ 0) :
    ConcaveOn ℝ (Set.Icc lo hi) (fun t => gamma4fgcy y1 y2 y3 y4 t y6 lmfun) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc lo hi) hcont
    (f' := fun t => g4dDVolY5 y1 y2 y3 y4 t y6 - g4dDVol4f5 y1 y2 y3 y4 t y6 L)
    (f'' := fun t => g4cpCurv5 y1 y2 y3 y4 t y6 L) ?_ ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    have ht1 := ht.1
    have ht2 := ht.2
    exact (gamma4fgcy_hasDerivAt_y5 y1 y2 y3 y4 t y6 L (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (hΔ t ht) (hL t ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht1 := ht.1
    have ht2 := ht.2
    exact (g4cp_hasDerivAt2_y5 y1 y2 y3 y4 t y6 L h1 h1' h2 h2' h3 h3' h4 h4' (by linarith) (by linarith) h6 h6'
      (hΔ t ht) (hL t ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht1 := ht.1
    have ht2 := ht.2
    exact hcurv t ht

/-- **Concavity of the `y6` slice** on an interval inside a single `lmfun`
branch, from the pointwise curvature certificate `g4cpCurv6 ≤ 0`.

`hcont` is continuity of the slice on the *closed* interval (used only to
reach a kink endpoint); it is not implied by the other hypotheses here. -/
theorem g4cp_concaveOn_y6 {y1 y2 y3 y4 y5 : ℝ} {lo hi L : ℝ}
    (h1 : 2 ≤ y1) (h1' : y1 ≤ 2.8285)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2.8285)
    (h3 : 2 ≤ y3) (h3' : y3 ≤ 2.8285)
    (h4 : 2 ≤ y4) (h4' : y4 ≤ 2.8285)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2.8285)
    (hlo : 2 ≤ lo) (hhi : hi ≤ 2.8285) (hlohi : lo ≤ hi)
    (hcont : ContinuousOn (fun t => gamma4fgcy y1 y2 y3 y4 y5 t lmfun) (Set.Icc lo hi))
    (hΔ : ∀ t ∈ Set.Ioo lo hi, 0 < deltaY y1 y2 y3 y4 y5 t)
    (hL : ∀ t ∈ Set.Ioo lo hi, HasDerivAt lmfun L (t / 2))
    (hcurv : ∀ t ∈ Set.Ioo lo hi, g4cpCurv6 y1 y2 y3 y4 y5 t L ≤ 0) :
    ConcaveOn ℝ (Set.Icc lo hi) (fun t => gamma4fgcy y1 y2 y3 y4 y5 t lmfun) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc lo hi) hcont
    (f' := fun t => g4dDVolY6 y1 y2 y3 y4 y5 t - g4dDVol4f6 y1 y2 y3 y4 y5 t L)
    (f'' := fun t => g4cpCurv6 y1 y2 y3 y4 y5 t L) ?_ ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    have ht1 := ht.1
    have ht2 := ht.2
    exact (gamma4fgcy_hasDerivAt_y6 y1 y2 y3 y4 y5 t L (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (hΔ t ht) (hL t ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht1 := ht.1
    have ht2 := ht.2
    exact (g4cp_hasDerivAt2_y6 y1 y2 y3 y4 y5 t L h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' (by linarith) (by linarith)
      (hΔ t ht) (hL t ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht1 := ht.1
    have ht2 := ht.2
    exact hcurv t ht

/-! ## 3. The twelve `(slot, interval)` pieces of the first wave -/

/-- Piece `y1 ∈ [2.4635, 2.52]` (left branch). -/
theorem g4cp_piece_y1_L1a {y2 y3 y4 y5 y6 : ℝ}
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2.8285)
    (h3 : 2 ≤ y3) (h3' : y3 ≤ 2.8285)
    (h4 : 2 ≤ y4) (h4' : y4 ≤ 2.8285)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2.8285)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2.8285)
    (hcont : ContinuousOn (fun t => gamma4fgcy t y2 y3 y4 y5 y6 lmfun) (Set.Icc 2.4635 2.52))
    (hΔ : ∀ t ∈ Set.Ioo (2.4635 : ℝ) 2.52, 0 < deltaY t y2 y3 y4 y5 y6)
    (hcurv : ∀ t ∈ Set.Ioo (2.4635 : ℝ) 2.52, g4cpCurv1 t y2 y3 y4 y5 y6 (-1 / (h0 - 1)) ≤ 0) :
    ConcaveOn ℝ (Set.Icc (2.4635 : ℝ) 2.52) (fun t => gamma4fgcy t y2 y3 y4 y5 y6 lmfun) :=
  g4cp_concaveOn_y1 (L := -1 / (h0 - 1)) h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
    (by norm_num) (by norm_num) (by norm_num) hcont hΔ
    (fun t ht => g4d_lmfun_hasDerivAt_of_lt
      (by rw [show h0 = 1.26 from rfl]; linarith [ht.2])) hcurv

/-- Piece `y1 ∈ [2.52, 2.6508]` (right branch). -/
theorem g4cp_piece_y1_L1b {y2 y3 y4 y5 y6 : ℝ}
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2.8285)
    (h3 : 2 ≤ y3) (h3' : y3 ≤ 2.8285)
    (h4 : 2 ≤ y4) (h4' : y4 ≤ 2.8285)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2.8285)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2.8285)
    (hcont : ContinuousOn (fun t => gamma4fgcy t y2 y3 y4 y5 y6 lmfun) (Set.Icc 2.52 2.6508))
    (hΔ : ∀ t ∈ Set.Ioo (2.52 : ℝ) 2.6508, 0 < deltaY t y2 y3 y4 y5 y6)
    (hcurv : ∀ t ∈ Set.Ioo (2.52 : ℝ) 2.6508, g4cpCurv1 t y2 y3 y4 y5 y6 0 ≤ 0) :
    ConcaveOn ℝ (Set.Icc (2.52 : ℝ) 2.6508) (fun t => gamma4fgcy t y2 y3 y4 y5 y6 lmfun) :=
  g4cp_concaveOn_y1 (L := 0) h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
    (by norm_num) (by norm_num) (by norm_num) hcont hΔ
    (fun t ht => g4d_lmfun_hasDerivAt_of_gt
      (by rw [show h0 = 1.26 from rfl]; linarith [ht.1])) hcurv

/-- Piece `y2 ∈ [2, 2.4635]` (left branch). -/
theorem g4cp_piece_y2_L2 {y1 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1) (h1' : y1 ≤ 2.8285)
    (h3 : 2 ≤ y3) (h3' : y3 ≤ 2.8285)
    (h4 : 2 ≤ y4) (h4' : y4 ≤ 2.8285)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2.8285)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2.8285)
    (hcont : ContinuousOn (fun t => gamma4fgcy y1 t y3 y4 y5 y6 lmfun) (Set.Icc 2 2.4635))
    (hΔ : ∀ t ∈ Set.Ioo (2 : ℝ) 2.4635, 0 < deltaY y1 t y3 y4 y5 y6)
    (hcurv : ∀ t ∈ Set.Ioo (2 : ℝ) 2.4635, g4cpCurv2 y1 t y3 y4 y5 y6 (-1 / (h0 - 1)) ≤ 0) :
    ConcaveOn ℝ (Set.Icc (2 : ℝ) 2.4635) (fun t => gamma4fgcy y1 t y3 y4 y5 y6 lmfun) :=
  g4cp_concaveOn_y2 (L := -1 / (h0 - 1)) h1 h1' h3 h3' h4 h4' h5 h5' h6 h6'
    (by norm_num) (by norm_num) (by norm_num) hcont hΔ
    (fun t ht => g4d_lmfun_hasDerivAt_of_lt
      (by rw [show h0 = 1.26 from rfl]; linarith [ht.2])) hcurv

/-- Piece `y3 ∈ [2.4635, 2.52]` (left branch). -/
theorem g4cp_piece_y3_L1a {y1 y2 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1) (h1' : y1 ≤ 2.8285)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2.8285)
    (h4 : 2 ≤ y4) (h4' : y4 ≤ 2.8285)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2.8285)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2.8285)
    (hcont : ContinuousOn (fun t => gamma4fgcy y1 y2 t y4 y5 y6 lmfun) (Set.Icc 2.4635 2.52))
    (hΔ : ∀ t ∈ Set.Ioo (2.4635 : ℝ) 2.52, 0 < deltaY y1 y2 t y4 y5 y6)
    (hcurv : ∀ t ∈ Set.Ioo (2.4635 : ℝ) 2.52, g4cpCurv3 y1 y2 t y4 y5 y6 (-1 / (h0 - 1)) ≤ 0) :
    ConcaveOn ℝ (Set.Icc (2.4635 : ℝ) 2.52) (fun t => gamma4fgcy y1 y2 t y4 y5 y6 lmfun) :=
  g4cp_concaveOn_y3 (L := -1 / (h0 - 1)) h1 h1' h2 h2' h4 h4' h5 h5' h6 h6'
    (by norm_num) (by norm_num) (by norm_num) hcont hΔ
    (fun t ht => g4d_lmfun_hasDerivAt_of_lt
      (by rw [show h0 = 1.26 from rfl]; linarith [ht.2])) hcurv

/-- Piece `y3 ∈ [2.52, 2.6508]` (right branch). -/
theorem g4cp_piece_y3_L1b {y1 y2 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1) (h1' : y1 ≤ 2.8285)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2.8285)
    (h4 : 2 ≤ y4) (h4' : y4 ≤ 2.8285)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2.8285)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2.8285)
    (hcont : ContinuousOn (fun t => gamma4fgcy y1 y2 t y4 y5 y6 lmfun) (Set.Icc 2.52 2.6508))
    (hΔ : ∀ t ∈ Set.Ioo (2.52 : ℝ) 2.6508, 0 < deltaY y1 y2 t y4 y5 y6)
    (hcurv : ∀ t ∈ Set.Ioo (2.52 : ℝ) 2.6508, g4cpCurv3 y1 y2 t y4 y5 y6 0 ≤ 0) :
    ConcaveOn ℝ (Set.Icc (2.52 : ℝ) 2.6508) (fun t => gamma4fgcy y1 y2 t y4 y5 y6 lmfun) :=
  g4cp_concaveOn_y3 (L := 0) h1 h1' h2 h2' h4 h4' h5 h5' h6 h6'
    (by norm_num) (by norm_num) (by norm_num) hcont hΔ
    (fun t ht => g4d_lmfun_hasDerivAt_of_gt
      (by rw [show h0 = 1.26 from rfl]; linarith [ht.1])) hcurv

/-- Piece `y3 ∈ [2.6508, 2.8285]` (right branch). -/
theorem g4cp_piece_y3_HPL {y1 y2 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1) (h1' : y1 ≤ 2.8285)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2.8285)
    (h4 : 2 ≤ y4) (h4' : y4 ≤ 2.8285)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2.8285)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2.8285)
    (hcont : ContinuousOn (fun t => gamma4fgcy y1 y2 t y4 y5 y6 lmfun) (Set.Icc 2.6508 2.8285))
    (hΔ : ∀ t ∈ Set.Ioo (2.6508 : ℝ) 2.8285, 0 < deltaY y1 y2 t y4 y5 y6)
    (hcurv : ∀ t ∈ Set.Ioo (2.6508 : ℝ) 2.8285, g4cpCurv3 y1 y2 t y4 y5 y6 0 ≤ 0) :
    ConcaveOn ℝ (Set.Icc (2.6508 : ℝ) 2.8285) (fun t => gamma4fgcy y1 y2 t y4 y5 y6 lmfun) :=
  g4cp_concaveOn_y3 (L := 0) h1 h1' h2 h2' h4 h4' h5 h5' h6 h6'
    (by norm_num) (by norm_num) (by norm_num) hcont hΔ
    (fun t ht => g4d_lmfun_hasDerivAt_of_gt
      (by rw [show h0 = 1.26 from rfl]; linarith [ht.1])) hcurv

/-- Piece `y4 ∈ [2, 2.4635]` (left branch). -/
theorem g4cp_piece_y4_L2 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1) (h1' : y1 ≤ 2.8285)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2.8285)
    (h3 : 2 ≤ y3) (h3' : y3 ≤ 2.8285)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2.8285)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2.8285)
    (hcont : ContinuousOn (fun t => gamma4fgcy y1 y2 y3 t y5 y6 lmfun) (Set.Icc 2 2.4635))
    (hΔ : ∀ t ∈ Set.Ioo (2 : ℝ) 2.4635, 0 < deltaY y1 y2 y3 t y5 y6)
    (hcurv : ∀ t ∈ Set.Ioo (2 : ℝ) 2.4635, g4cpCurv4 y1 y2 y3 t y5 y6 (-1 / (h0 - 1)) ≤ 0) :
    ConcaveOn ℝ (Set.Icc (2 : ℝ) 2.4635) (fun t => gamma4fgcy y1 y2 y3 t y5 y6 lmfun) :=
  g4cp_concaveOn_y4 (L := -1 / (h0 - 1)) h1 h1' h2 h2' h3 h3' h5 h5' h6 h6'
    (by norm_num) (by norm_num) (by norm_num) hcont hΔ
    (fun t ht => g4d_lmfun_hasDerivAt_of_lt
      (by rw [show h0 = 1.26 from rfl]; linarith [ht.2])) hcurv

/-- Piece `y4 ∈ [2.4635, 2.52]` (left branch). -/
theorem g4cp_piece_y4_L1a {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1) (h1' : y1 ≤ 2.8285)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2.8285)
    (h3 : 2 ≤ y3) (h3' : y3 ≤ 2.8285)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2.8285)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2.8285)
    (hcont : ContinuousOn (fun t => gamma4fgcy y1 y2 y3 t y5 y6 lmfun) (Set.Icc 2.4635 2.52))
    (hΔ : ∀ t ∈ Set.Ioo (2.4635 : ℝ) 2.52, 0 < deltaY y1 y2 y3 t y5 y6)
    (hcurv : ∀ t ∈ Set.Ioo (2.4635 : ℝ) 2.52, g4cpCurv4 y1 y2 y3 t y5 y6 (-1 / (h0 - 1)) ≤ 0) :
    ConcaveOn ℝ (Set.Icc (2.4635 : ℝ) 2.52) (fun t => gamma4fgcy y1 y2 y3 t y5 y6 lmfun) :=
  g4cp_concaveOn_y4 (L := -1 / (h0 - 1)) h1 h1' h2 h2' h3 h3' h5 h5' h6 h6'
    (by norm_num) (by norm_num) (by norm_num) hcont hΔ
    (fun t ht => g4d_lmfun_hasDerivAt_of_lt
      (by rw [show h0 = 1.26 from rfl]; linarith [ht.2])) hcurv

/-- Piece `y4 ∈ [2.52, 2.6508]` (right branch). -/
theorem g4cp_piece_y4_L1b {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1) (h1' : y1 ≤ 2.8285)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2.8285)
    (h3 : 2 ≤ y3) (h3' : y3 ≤ 2.8285)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2.8285)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2.8285)
    (hcont : ContinuousOn (fun t => gamma4fgcy y1 y2 y3 t y5 y6 lmfun) (Set.Icc 2.52 2.6508))
    (hΔ : ∀ t ∈ Set.Ioo (2.52 : ℝ) 2.6508, 0 < deltaY y1 y2 y3 t y5 y6)
    (hcurv : ∀ t ∈ Set.Ioo (2.52 : ℝ) 2.6508, g4cpCurv4 y1 y2 y3 t y5 y6 0 ≤ 0) :
    ConcaveOn ℝ (Set.Icc (2.52 : ℝ) 2.6508) (fun t => gamma4fgcy y1 y2 y3 t y5 y6 lmfun) :=
  g4cp_concaveOn_y4 (L := 0) h1 h1' h2 h2' h3 h3' h5 h5' h6 h6'
    (by norm_num) (by norm_num) (by norm_num) hcont hΔ
    (fun t ht => g4d_lmfun_hasDerivAt_of_gt
      (by rw [show h0 = 1.26 from rfl]; linarith [ht.1])) hcurv

/-- Piece `y4 ∈ [2.6508, 2.8285]` (right branch). -/
theorem g4cp_piece_y4_HPL {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1) (h1' : y1 ≤ 2.8285)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2.8285)
    (h3 : 2 ≤ y3) (h3' : y3 ≤ 2.8285)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2.8285)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2.8285)
    (hcont : ContinuousOn (fun t => gamma4fgcy y1 y2 y3 t y5 y6 lmfun) (Set.Icc 2.6508 2.8285))
    (hΔ : ∀ t ∈ Set.Ioo (2.6508 : ℝ) 2.8285, 0 < deltaY y1 y2 y3 t y5 y6)
    (hcurv : ∀ t ∈ Set.Ioo (2.6508 : ℝ) 2.8285, g4cpCurv4 y1 y2 y3 t y5 y6 0 ≤ 0) :
    ConcaveOn ℝ (Set.Icc (2.6508 : ℝ) 2.8285) (fun t => gamma4fgcy y1 y2 y3 t y5 y6 lmfun) :=
  g4cp_concaveOn_y4 (L := 0) h1 h1' h2 h2' h3 h3' h5 h5' h6 h6'
    (by norm_num) (by norm_num) (by norm_num) hcont hΔ
    (fun t ht => g4d_lmfun_hasDerivAt_of_gt
      (by rw [show h0 = 1.26 from rfl]; linarith [ht.1])) hcurv

/-- Piece `y5 ∈ [2, 2.4635]` (left branch). -/
theorem g4cp_piece_y5_L2 {y1 y2 y3 y4 y6 : ℝ}
    (h1 : 2 ≤ y1) (h1' : y1 ≤ 2.8285)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2.8285)
    (h3 : 2 ≤ y3) (h3' : y3 ≤ 2.8285)
    (h4 : 2 ≤ y4) (h4' : y4 ≤ 2.8285)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2.8285)
    (hcont : ContinuousOn (fun t => gamma4fgcy y1 y2 y3 y4 t y6 lmfun) (Set.Icc 2 2.4635))
    (hΔ : ∀ t ∈ Set.Ioo (2 : ℝ) 2.4635, 0 < deltaY y1 y2 y3 y4 t y6)
    (hcurv : ∀ t ∈ Set.Ioo (2 : ℝ) 2.4635, g4cpCurv5 y1 y2 y3 y4 t y6 (-1 / (h0 - 1)) ≤ 0) :
    ConcaveOn ℝ (Set.Icc (2 : ℝ) 2.4635) (fun t => gamma4fgcy y1 y2 y3 y4 t y6 lmfun) :=
  g4cp_concaveOn_y5 (L := -1 / (h0 - 1)) h1 h1' h2 h2' h3 h3' h4 h4' h6 h6'
    (by norm_num) (by norm_num) (by norm_num) hcont hΔ
    (fun t ht => g4d_lmfun_hasDerivAt_of_lt
      (by rw [show h0 = 1.26 from rfl]; linarith [ht.2])) hcurv

/-- Piece `y6 ∈ [2, 2.4635]` (left branch). -/
theorem g4cp_piece_y6_L2 {y1 y2 y3 y4 y5 : ℝ}
    (h1 : 2 ≤ y1) (h1' : y1 ≤ 2.8285)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2.8285)
    (h3 : 2 ≤ y3) (h3' : y3 ≤ 2.8285)
    (h4 : 2 ≤ y4) (h4' : y4 ≤ 2.8285)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ 2.8285)
    (hcont : ContinuousOn (fun t => gamma4fgcy y1 y2 y3 y4 y5 t lmfun) (Set.Icc 2 2.4635))
    (hΔ : ∀ t ∈ Set.Ioo (2 : ℝ) 2.4635, 0 < deltaY y1 y2 y3 y4 y5 t)
    (hcurv : ∀ t ∈ Set.Ioo (2 : ℝ) 2.4635, g4cpCurv6 y1 y2 y3 y4 y5 t (-1 / (h0 - 1)) ≤ 0) :
    ConcaveOn ℝ (Set.Icc (2 : ℝ) 2.4635) (fun t => gamma4fgcy y1 y2 y3 y4 y5 t lmfun) :=
  g4cp_concaveOn_y6 (L := -1 / (h0 - 1)) h1 h1' h2 h2' h3 h3' h4 h4' h5 h5'
    (by norm_num) (by norm_num) (by norm_num) hcont hΔ
    (fun t ht => g4d_lmfun_hasDerivAt_of_lt
      (by rw [show h0 = 1.26 from rfl]; linarith [ht.2])) hcurv

/-! ## 4. Axiom audit -/

#print axioms g4cp_upsX_sq_pos
#print axioms g4cp_hasDerivAt2_y1
#print axioms g4cp_hasDerivAt2_y4
#print axioms g4cp_hasDerivAt2_y6
#print axioms g4cp_concaveOn_y6
#print axioms g4cp_piece_y6_L2
#print axioms g4cp_piece_y4_HPL

end Kepler.Text
