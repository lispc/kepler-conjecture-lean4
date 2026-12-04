/-
Kepler.Text.TaylorSecond.Hess829.NegCtlF1 — lane `829-f1-checker-w1` (2026-12-04).

Negative controls for the f1 checker (`CheckF1.lean`).  Every control is a
real box of the 829 channel; the engine (`bb_m4.f1_hi`) and the exact mirror
(`scripts/f1mirror.py`) both agree the box must be rejected, and the kernel
`decide` replays the rejection.

(a) `negctlF1_f2leaf`: the f2-closed leaf 0 of sub 0 (`Leaf0.leafBox`) —
    engine `f1_hi = +7.615e+03`, `f1(centre) = +4.899e+03`; rejected.
(b) `negctlF1_rawleaf`: the raw engine f1-closed leaf that `LeafF1_0` refines
    (sub 3, depth 13, path `LLLLLFFF`) — engine `f1_hi = -1.954e+02` but the
    prescribed Taylor-1 checker gives `v.hi = +2.806e+01` (dependency of
    `x₁·Δ`); rejected.  This is the documented reason for the one bisection.
(c) `negctlF1_positive`: the certified box shifted +1 along x4 — a genuine
    f1-positive region (engine `f1_hi = +1.370e+03`, `f1(centre) = +6.091e+02`);
    rejected.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.Hess829.LeafF1_0
import Kepler.Text.TaylorSecond.Hess829.Leaf0

namespace Kepler.Text.TaylorSecond
namespace Hess829

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet

set_option autoImplicit false
set_option maxRecDepth 64000

/-- (b) The raw engine f1-closed leaf (parent of `leafF1Box`; engine
`f1_hi = -1.954e+02`, but `checkF1` must reject — Taylor-1 dependency). -/
def leafF1WideBox : QBox :=
  ⟨![⟨2665286554473201, 562949953421311⟩, ⟨2830681250788383, 562949953421311⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨2928857083837153, 281474976710655⟩, ⟨4, 0⟩],
    ![⟨343497987828849, 70368744177663⟩, ⟨1456689299472987, 281474976710655⟩, ⟨4834389020000859, 1125899906842623⟩, ⟨4834389020000859, 1125899906842623⟩, ⟨5965904352628861, 562949953421311⟩, ⟨4834389020000859, 1125899906842623⟩]⟩

/-- (c) The certified box shifted +1 along x4 (f1-positive region). -/
def leafF1PosBox : QBox :=
  ⟨![⟨2665286554473201, 562949953421311⟩, ⟨2830681250788383, 562949953421311⟩, ⟨4, 0⟩, ⟨5, 0⟩, ⟨2928857083837153, 281474976710655⟩, ⟨4, 0⟩],
    ![⟨343497987828849, 70368744177663⟩, ⟨1456689299472987, 281474976710655⟩, ⟨4834389020000859, 1125899906842623⟩, ⟨11589788461056603, 2251799813685247⟩, ⟨5965904352628861, 562949953421311⟩, ⟨4834389020000859, 1125899906842623⟩]⟩

/-- **Negative control (a)**: an f2-closed leaf box is rejected by `checkF1`
(engine `f1_hi = +7.615e+03`). -/
theorem negctlF1_f2leaf : checkF1 leafBox = none := by
  decide +kernel

/-- **Negative control (b)**: the raw engine f1 leaf is rejected by the
prescribed Taylor-1 checker (dependency `x₁·Δ`; mirror `v.hi = +2.806e+01`). -/
theorem negctlF1_rawleaf : checkF1 leafF1WideBox = none := by
  decide +kernel

/-- **Negative control (c)**: a box shifted into the f1-positive region is
rejected (engine `f1_hi = +1.370e+03`, `f1(centre) = +6.091e+02`). -/
theorem negctlF1_positive : checkF1 leafF1PosBox = none := by
  decide +kernel

/-- A concrete point of the shifted box (`negctlF1_positive_pt`). -/
noncomputable def leafF1PosPt : Fin 6 → ℝ
  | 0 => 481/100
  | 1 => 51/10
  | 2 => 415/100
  | 3 => 51/10
  | 4 => 21/2
  | 5 => 415/100

/-- The point lies in the shifted box. -/
theorem negctlF1_positive_pt : leafF1PosPt ∈ leafF1PosBox.set := by
  intro j
  fin_cases j <;>
    simp [QBox.set, leafF1PosBox, leafF1PosPt, QR.toQ] <;>
    norm_num

/-- **Sign-change witness**: f1 is genuinely positive at that point of the
box (`f1 = 16692112939863/25000000000 > 0`), so control (c) is a true
sign-change region, not merely an unprovable box. -/
theorem negctlF1_positive_witness : 0 < f1F leafF1PosPt := by
  simp (config := { decide := true }) [f1F, Df, d4f, Poly6.eval, mval, deltaT, d4T,
    d4T0, e6, qR, QR.toQ, leafF1PosPt]
  norm_num

#print axioms negctlF1_f2leaf
#print axioms negctlF1_rawleaf
#print axioms negctlF1_positive
#print axioms negctlF1_positive_pt
#print axioms negctlF1_positive_witness

end Hess829
end Kepler.Text.TaylorSecond
