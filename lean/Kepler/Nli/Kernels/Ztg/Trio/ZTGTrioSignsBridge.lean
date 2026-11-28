/-
`Kepler.Nli.Kernels.Ztg.Trio.ZTGTrioSignsBridge` -- the **scaled (sqrt-free)**
form of the eight `ZtgTrioSigns` sign obligations, and the conditional bridge
from it to `ZtgTrioSigns` (lane `ztg-trio-signs-w2`).

## Why this shape

Every term of `ztgDTrioSecond_y*` is an **odd** power of `sqrt (deltaY)`
(structural theorem, lane `ztg-trio-signs-w1`: all 106 radical nodes have
radicand `deltaY` or `4*y_i^2*deltaY`), so multiplying the curvature by
`sqrt (deltaY)` clears every radical:

    f'' = sqrt (deltaY) * V,      V  = polynomial/positive-denominator.

`deltaY > 0` on the `1 0 0 0` box (`ZTGTrioWide.ztgTrio1000_deltaY_pos`), hence

    f'' <= 0   <=>   f'' * sqrt (deltaY) <= 0 .

The right-hand side is exactly what a kernel certificate can produce -- a
polynomial inequality (see `ZTGTrioSignsCert` for the vol component, closed with
a `HullTreeC` full-coverage Taylor-model tree).  This module performs the
"scaled -> unscaled" conversion for all eight fields, so a future lane only has
to discharge the eight *scaled* obligations, which are collected in
`ZtgTrioScaledSigns`.

No `sorry`/`axiom`/`native_decide`; audited at the tail.
-/
import Kepler.Nli.Kernels.Ztg.Trio.ZTGTrioConcave

set_option maxHeartbeats 8000000

namespace Kepler.Text

open Kepler.NliBanksZTGIJCF4Route

/-! ## 1. The two generic reductions -/

/-- `f * sqrt D <= 0` with `D > 0` gives `f <= 0` (`sqrt D > 0`). -/
theorem nonpos_of_mul_sqrt_nonpos {f D : ℝ} (hD : 0 < D)
    (h : f * Real.sqrt D ≤ 0) : f ≤ 0 :=
  nonpos_of_mul_nonpos_right (by simpa only [mul_comm] using h) (Real.sqrt_pos.mpr hD)

/-- `0 <= f * sqrt D` with `D > 0` gives `0 <= f`. -/
theorem nonneg_of_mul_sqrt_nonneg {f D : ℝ} (hD : 0 < D)
    (h : 0 ≤ f * Real.sqrt D) : 0 ≤ f :=
  nonneg_of_mul_nonneg_right (by simpa only [mul_comm] using h) (Real.sqrt_pos.mpr hD)

/-! ## 2. The eight scaled obligations

This is the *whole* remaining mathematical content of the three
`nliRestZTGIJCF4_*` debts, in the sqrt-free form that kernel certificates
produce directly.  Each field is one polynomial sign obligation on a box. -/
structure ZtgTrioScaledSigns : Prop where
  /-- `y1` in `(2hm, 2.52)`: `f'' * sqrt deltaY <= 0`. -/
  y1left : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
    y1 ∈ Set.Ioo (2 * hminus) 2.52 →
    ztgDTrioSecond_y1 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) *
      Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) ≤ 0
  /-- `y1` in `(2.52, 2*hplus)`: `f'' * sqrt deltaY <= 0`. -/
  y1right : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
    y1 ∈ Set.Ioo 2.52 (2 * hplus) →
    ztgDTrioSecond_y1 y1 y2 y3 y4 y5 y6 0 *
      Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) ≤ 0
  /-- `y2` in `(2, 2hm)`: `0 <= f' * sqrt deltaY`. -/
  y2mono : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
    y2 ∈ Set.Ioo (2 : ℝ) (2 * hminus) →
    0 ≤ ztgDTrioFirst_y2 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) *
      Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)
  /-- `y3` in `(2hm, 2.52)`: `f'' * sqrt deltaY <= 0`. -/
  y3left : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
    y3 ∈ Set.Ioo (2 * hminus) 2.52 →
    ztgDTrioSecond_y3 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) *
      Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) ≤ 0
  /-- `y3` in `(2.52, sqrt 8)`: `f'' * sqrt deltaY <= 0`. -/
  y3right : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
    y3 ∈ Set.Ioo 2.52 (Real.sqrt 8) →
    ztgDTrioSecond_y3 y1 y2 y3 y4 y5 y6 0 *
      Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) ≤ 0
  /-- `y4` in `(2, 2hm)`: `0 <= f' * sqrt deltaY`. -/
  y4mono : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
    y4 ∈ Set.Ioo (2 : ℝ) (2 * hminus) →
    0 ≤ ztgDTrioFirst_y4 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) *
      Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)
  /-- `y5` in `(2, 2hm)`: `f'' * sqrt deltaY <= 0`. -/
  y5whole : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
    y5 ∈ Set.Ioo (2 : ℝ) (2 * hminus) →
    ztgDTrioSecond_y5 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) *
      Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) ≤ 0
  /-- `y6` in `(2, 2hm)`: `f'' * sqrt deltaY <= 0`. -/
  y6whole : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ztgBox 1 0 0 0 y1 y2 y3 y4 y5 y6 →
    y6 ∈ Set.Ioo (2 : ℝ) (2 * hminus) →
    ztgDTrioSecond_y6 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) *
      Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) ≤ 0

/-! ## 3. The bridge -/

/-- **The eight scaled sign obligations give `ZtgTrioSigns`** (hence, by
`ZTGTrioConcave.nliRestZTGIJCF4_*_of_signs`, all three debts). -/
theorem ztgTrioSigns_of_scaled (S : ZtgTrioScaledSigns) : ZtgTrioSigns where
  y1left y1 y2 y3 y4 y5 y6 hy hy1 :=
    nonpos_of_mul_sqrt_nonpos (ztgTrio1000_deltaY_pos hy) (S.y1left _ _ _ _ _ _ hy hy1)
  y1right y1 y2 y3 y4 y5 y6 hy hy1 :=
    nonpos_of_mul_sqrt_nonpos (ztgTrio1000_deltaY_pos hy) (S.y1right _ _ _ _ _ _ hy hy1)
  y2mono y1 y2 y3 y4 y5 y6 hy hy1 :=
    nonneg_of_mul_sqrt_nonneg (ztgTrio1000_deltaY_pos hy) (S.y2mono _ _ _ _ _ _ hy hy1)
  y3left y1 y2 y3 y4 y5 y6 hy hy1 :=
    nonpos_of_mul_sqrt_nonpos (ztgTrio1000_deltaY_pos hy) (S.y3left _ _ _ _ _ _ hy hy1)
  y3right y1 y2 y3 y4 y5 y6 hy hy1 :=
    nonpos_of_mul_sqrt_nonpos (ztgTrio1000_deltaY_pos hy) (S.y3right _ _ _ _ _ _ hy hy1)
  y4mono y1 y2 y3 y4 y5 y6 hy hy1 :=
    nonneg_of_mul_sqrt_nonneg (ztgTrio1000_deltaY_pos hy) (S.y4mono _ _ _ _ _ _ hy hy1)
  y5whole y1 y2 y3 y4 y5 y6 hy hy1 :=
    nonpos_of_mul_sqrt_nonpos (ztgTrio1000_deltaY_pos hy) (S.y5whole _ _ _ _ _ _ hy hy1)
  y6whole y1 y2 y3 y4 y5 y6 hy hy1 :=
    nonpos_of_mul_sqrt_nonpos (ztgTrio1000_deltaY_pos hy) (S.y6whole _ _ _ _ _ _ hy hy1)

/-- **The three debts, conditional on the eight scaled obligations.** -/
theorem nliRestZTGIJCF4_1_0_0_0_of_scaled (S : ZtgTrioScaledSigns) :
    bank_ZTGIJCF4_1_0_0_0 :=
  nliRestZTGIJCF4_1_0_0_0_of_signs (ztgTrioSigns_of_scaled S)

theorem nliRestZTGIJCF4_0_0_1_0_of_scaled (S : ZtgTrioScaledSigns) :
    bank_ZTGIJCF4_0_0_1_0 :=
  nliRestZTGIJCF4_0_0_1_0_of_signs (ztgTrioSigns_of_scaled S)

theorem nliRestZTGIJCF4_0_0_0_1_of_scaled (S : ZtgTrioScaledSigns) :
    bank_ZTGIJCF4_0_0_0_1 :=
  nliRestZTGIJCF4_0_0_0_1_of_signs (ztgTrioSigns_of_scaled S)

/-! ## 4. Axiom audit -/

#print axioms nonpos_of_mul_sqrt_nonpos
#print axioms nonneg_of_mul_sqrt_nonneg
#print axioms ztgTrioSigns_of_scaled
#print axioms nliRestZTGIJCF4_1_0_0_0_of_scaled
#print axioms nliRestZTGIJCF4_0_0_1_0_of_scaled
#print axioms nliRestZTGIJCF4_0_0_0_1_of_scaled

end Kepler.Text
