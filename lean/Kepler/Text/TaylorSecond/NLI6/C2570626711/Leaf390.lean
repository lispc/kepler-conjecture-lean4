/-
Kc 2570626711 NLI6 leaf `Leaf390` (lane `kc-wave-a-w1`, 2026-12-01).
Box depth=16, nodes=92 (template-shared; per-leaf sqrt value brackets).
Python-side slack: 294349336646007683324922207275111410258793893017095578436171581410053151818392188249/92633671389852956338856788006950326282615987732512451231566067206330503711948800000000.
-/
import Kepler.Text.TaylorSecond.NLI6.C2570626711.AlignP257
import Kepler.Text.TaylorSecond.NLI6.C2570626711.CoverTree257

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C2570626711
namespace Leaf390

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)
open Kepler.Text.TaylorSecond.NLI6.T11Pilot (nodeShape)

set_option autoImplicit false

def leafLo : Fin 6 → QR := ![⟨(41469 : Int), 9999⟩, ⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(3969 : Int), 624⟩, ⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩]

def leafHi : Fin 6 → QR := ![⟨(21469 : Int), 4999⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩]

def leafCq : Fin 6 → QR := ![⟨(84407 : Int), 19999⟩, ⟨(12407 : Int), 1999⟩, ⟨(12407 : Int), 1999⟩, ⟨(3969 : Int), 624⟩, ⟨(12407 : Int), 1999⟩, ⟨(12407 : Int), 1999⟩]

def leafWq : Fin 6 → QR := ![⟨(1469 : Int), 19999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(0 : Int), 0⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩]

def cert : NLICert6 where
  lo := leafLo
  hi := leafHi
  cq := leafCq
  wq := leafWq
  nodes := [
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dCst (⟨⟨(157079632679489661923 : Int), 49999999999999999999⟩, ⟨(314159265358979323847 : Int), 99999999999999999999⟩⟩ : QI)⟩,
    ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 1, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 7, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 8, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 5, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 13, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 16, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 14, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 20, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 19, 21, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 23, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 24, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 25, 26, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 27, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 28, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 22, 30, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 31, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 33, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 9, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 37, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 38, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 39, 40, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 41, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 42, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 36, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 5, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 9, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 47, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 48, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 49, 50, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 51, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 45, 52, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 44, 53, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 9, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 56, 57, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 58, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 59, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 60, 61, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 55, 62, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 54, 63, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 65, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 66, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 64, 67, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 69, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 70, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 68, 71, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 9, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 73, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 74, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 72, 75, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 10, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 77, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 78, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 76, 79, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 35, 80, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 81, 0, ⟨(40137799436709 : Int), 499999999999⟩, ⟨(80275598873419 : Int), 999999999999⟩, ⟨(77158260432329 : Int), 999999999999⟩, ⟨(83276325543511 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨5, 82, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 32, 83, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨10, 84, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 4, 85, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(1 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(23 : Int), 19⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 88, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 87, 89, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 86, 90, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ]

theorem cq_low (i : Fin 6) : ((cert.lo i).toQ : ℝ) ≤ ((cert.cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert, leafLo, leafCq, QR.toQ]

theorem cq_high (i : Fin 6) : ((cert.cq i).toQ : ℝ) ≤ ((cert.hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert, leafHi, leafCq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    ((cert.cq i).toQ : ℝ) - ((cert.lo i).toQ : ℝ) ≤ ((cert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert, leafLo, leafCq, leafWq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    ((cert.hi i).toQ : ℝ) - ((cert.cq i).toQ : ℝ) ≤ ((cert.wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [cert, leafHi, leafCq, leafWq, QR.toQ]

noncomputable def ctxC : NLCtx cert := T11Pilot.mkCtx cert cq_low cq_high w_ge_lo w_ge_hi

theorem leafCheck : checkNLI6 T11Pilot.preC cert = true := by
  decide +kernel

theorem leafShape : cert.nodes.map nodeShape = templateShapes := by
  decide +kernel

theorem target_pos :
    ∀ x, (leafB ⟨390, by decide⟩).mem x → 0 < targetFun257 x := by
  intro x hx
  exact leaf_target_pos257 cert ctxC leafCheck leafShape x hx

#print axioms leafCheck
#print axioms leafShape
#print axioms target_pos

end Leaf390
end C2570626711
end NLI6
end Kepler.Text.TaylorSecond
