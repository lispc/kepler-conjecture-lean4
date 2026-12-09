/-
Kepler.Text.TaylorSecond.NLI6.LP829Res.Align989Defs — lane `lp-v10-989-refine-w1`
(2026-12-09). Target definitions for the LP #113 (`9893763499`) 5D reduction.
5-var targets over (y1,y2,y3,y5,y6); 6-var S-targets with xi = var 5; 2-var aux.
Pure definitions; trust: no axiom/sorry/admit/native_decide.
-/
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Kit829

namespace Kepler
namespace Text
namespace TaylorSecond
namespace NLI6
namespace LP829Res

set_option autoImplicit false

/-! ## 5-var targets (order y1 y2 y3 y5 y6) -/

noncomputable def res989SignB (x : Fin 5 → ℝ) : ℝ :=
  let y1 := x 0; let y2 := x 1; let y3 := x 2; let y5 := x 3; let y6 := x 4
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
  2 * x1 * (90601 / 10000) -
    (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6))

noncomputable def res989ValB (x : Fin 5 → ℝ) : ℝ :=
  let y1 := x 0; let y2 := x 1; let y3 := x 2; let y5 := x 3; let y6 := x 4
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
  (39709 / 100 : ℝ) * (2 * x1 * (90601 / 10000) -
    (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6))) ^ 2 -
    ((-x1 * x1 - x2 * x2 - x6 * x6 + 2 * x1 * x6 + 2 * x1 * x2 + 2 * x2 * x6) *
     (-x1 * x1 - x3 * x3 - x5 * x5 + 2 * x1 * x5 + 2 * x1 * x3 + 2 * x3 * x5))

/-- `phi t = delta234(x4 := t)` = `-s*t^2 + E*t + F` (E, F from x2, x3). -/
noncomputable def res989Phi (t : ℝ) (x : Fin 5 → ℝ) : ℝ :=
  let y2 := x 1; let y3 := x 2
  let x2 := y2 * y2; let x3 := y3 * y3
  (-(3969 / 625 : ℝ) * (t * t)
    + t * ((3969 / 625 : ℝ) * (-(3969 / 625) + x2 + x3 + 8)
           + 4 * x2 + 4 * x3 - x2 * x3 - 16)
    + (4 : ℝ) * x2 * ((3969 / 625) - x2 + x3)
    + (4 : ℝ) * x3 * ((3969 / 625) + x2 - x3)
    - (3969 / 625 : ℝ) * 4 * (x2 + x3))

noncomputable def res989PhiT (x : Fin 5 → ℝ) : ℝ := res989Phi (7056 / 625) x - 98
noncomputable def res989PhiB (x : Fin 5 → ℝ) : ℝ := res989Phi (90601 / 10000) x - 98

/-- `P = x1^2*dG - (s^2/397.09)*U - A^2` with `dG = E^2 - 4s(98-F)`, `A = x1*E - s*D0`. -/
noncomputable def res989PP (x : Fin 5 → ℝ) : ℝ :=
  let y1 := x 0; let y2 := x 1; let y3 := x 2; let y5 := x 3; let y6 := x 4
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
  let E := (3969 / 625 : ℝ) * (-(3969 / 625) + x2 + x3 + 8) + 4 * x2 + 4 * x3 - x2 * x3 - 16
  let Fv := (4 : ℝ) * x2 * ((3969 / 625) - x2 + x3)
            + (4 : ℝ) * x3 * ((3969 / 625) + x2 - x3)
            - (3969 / 625 : ℝ) * 4 * (x2 + x3)
  let D0 := -x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6)
  let U := (-x1 * x1 - x2 * x2 - x6 * x6 + 2 * x1 * x6 + 2 * x1 * x2 + 2 * x2 * x6) *
           (-x1 * x1 - x3 * x3 - x5 * x5 + 2 * x1 * x5 + 2 * x1 * x3 + 2 * x3 * x5)
  let A := x1 * E - (3969 / 625 : ℝ) * D0
  x1 * x1 * (E * E - (3969 / 625 : ℝ) * 4 * (98 - Fv))
    - ((3969 / 625 : ℝ) * (3969 / 625) / (39709 / 100)) * U - A * A

/-- `Psq = P^2 - (4s^2/397.09)*U*A^2` (same P). -/
noncomputable def res989PPsq (x : Fin 5 → ℝ) : ℝ :=
  let y1 := x 0; let y2 := x 1; let y3 := x 2; let y5 := x 3; let y6 := x 4
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
  let E := (3969 / 625 : ℝ) * (-(3969 / 625) + x2 + x3 + 8) + 4 * x2 + 4 * x3 - x2 * x3 - 16
  let Fv := (4 : ℝ) * x2 * ((3969 / 625) - x2 + x3)
            + (4 : ℝ) * x3 * ((3969 / 625) + x2 - x3)
            - (3969 / 625 : ℝ) * 4 * (x2 + x3)
  let D0 := -x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6)
  let U := (-x1 * x1 - x2 * x2 - x6 * x6 + 2 * x1 * x6 + 2 * x1 * x2 + 2 * x2 * x6) *
           (-x1 * x1 - x3 * x3 - x5 * x5 + 2 * x1 * x5 + 2 * x1 * x3 + 2 * x3 * x5)
  let A := x1 * E - (3969 / 625 : ℝ) * D0
  let P := x1 * x1 * (E * E - (3969 / 625 : ℝ) * 4 * (98 - Fv))
           - ((3969 / 625 : ℝ) * (3969 / 625) / (39709 / 100)) * U - A * A
  P * P - ((3969 / 625 : ℝ) * (3969 / 625) * 4 / (39709 / 100)) * U * (A * A)

/-! ## 6-var S-targets (order y1 y2 y3 y5 y6 xi; xi = var 5) -/

noncomputable def res989S1 (z : Fin 6 → ℝ) : ℝ :=
  let y1 := z 0; let y2 := z 1; let y3 := z 2; let y5 := z 3; let y6 := z 4
  let xi := z 5
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
  2 * x1 * xi -
    (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6))

noncomputable def res989S2 (z : Fin 6 → ℝ) : ℝ :=
  let y1 := z 0; let y2 := z 1; let y3 := z 2; let y5 := z 3; let y6 := z 4
  let xi := z 5
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
  (39709 / 100 : ℝ) * (2 * x1 * xi -
    (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6))) ^ 2 -
    ((-x1 * x1 - x2 * x2 - x6 * x6 + 2 * x1 * x6 + 2 * x1 * x2 + 2 * x2 * x6) *
     (-x1 * x1 - x3 * x3 - x5 * x5 + 2 * x1 * x5 + 2 * x1 * x3 + 2 * x3 * x5))

noncomputable def res989S3 (z : Fin 6 → ℝ) : ℝ :=
  let y2 := z 1; let y3 := z 2; let xi := z 5
  let x2 := y2 * y2; let x3 := y3 * y3
  (-(3969 / 625 : ℝ) * (xi * xi)
    + xi * ((3969 / 625 : ℝ) * (-(3969 / 625) + x2 + x3 + 8)
            + 4 * x2 + 4 * x3 - x2 * x3 - 16)
    + (4 : ℝ) * x2 * ((3969 / 625) - x2 + x3)
    + (4 : ℝ) * x3 * ((3969 / 625) + x2 - x3)
    - (3969 / 625 : ℝ) * 4 * (x2 + x3)
    - 98)

/-! ## 2-var aux target (order y2 y3) -/

noncomputable def res989Aux (x : Fin 2 → ℝ) : ℝ :=
  let y2 := x 0; let y3 := x 1
  let x2 := y2 * y2; let x3 := y3 * y3
  (3969 / 625 : ℝ) * ((90601 / 10000) + (90601 / 10000))
    - ((3969 / 625 : ℝ) * (-(3969 / 625) + x2 + x3 + 8) + 4 * x2 + 4 * x3 - x2 * x3 - 16)

end LP829Res
end NLI6
end Kepler.Text.TaylorSecond
