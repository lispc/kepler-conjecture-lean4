/-
T11 B-farm entry `6789182745` NLI6 leaf `Leaf270` (lane `t11-fastwin-sliceB-w1`,
2026-12-01). Disjunct 0, atan pattern 10, box depth 8,
nodes 90. Python-side slack: 0.0307295439.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.AlignP6789182745
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.CT6789182745

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace L6789182745
namespace Leaf270

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)

set_option autoImplicit false

def leafLo : Fin 6 → QR := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(4 : Int), 0⟩, ⟨(19538269 : Int), 1999999⟩, ⟨(19538269 : Int), 1999999⟩]

def leafHi : Fin 6 → QR := ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(10478169 : Int), 999999⟩, ⟨(10478169 : Int), 999999⟩]

def leafCq : Fin 6 → QR := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(4 : Int), 0⟩, ⟨(40494607 : Int), 3999999⟩, ⟨(40494607 : Int), 3999999⟩]

def leafWq : Fin 6 → QR := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(0 : Int), 0⟩, ⟨(1418069 : Int), 3999999⟩, ⟨(1418069 : Int), 3999999⟩]

def cert : NLICert6 where
  lo := leafLo
  hi := leafHi
  cq := leafCq
  wq := leafWq
  nodes := [
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨7, 0, 0, dZero, dZero, dZero, dZero, 0, 0, piLit⟩,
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
    ⟨6, 81, 0, ⟨(19217424237391 : Int), 249999999999⟩, ⟨(15373939389913 : Int), 199999999999⟩, ⟨(33144914427651 : Int), 499999999999⟩, ⟨(86160078972633 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨5, 82, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 32, 83, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨10, 84, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 4, 85, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(1109 : Int), 999⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 86, 87, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 88, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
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

noncomputable def ctxC : NLCtx cert := mkCtx cert cq_low cq_high w_ge_lo w_ge_hi

theorem leafCheck : checkNLI6 preC cert = true := by
  decide +kernel

theorem leafShape : cert.nodes.map nodeShape = AlignP6789182745.templateShapes0_10 := by
  decide +kernel

theorem mem_root {x : Fin 6 → ℝ} (hx : (CT6789182745.leafB ⟨270, by decide⟩).mem x) : SB6789182745.rootBox.mem x := by
  intro i
  fin_cases i
  · have hb := hx ⟨0, by decide⟩
    have hb' : ((leafLo ⟨0, by decide⟩).toQ : ℝ) ≤ x ⟨0, by decide⟩ ∧
        x ⟨0, by decide⟩ ≤ ((leafHi ⟨0, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB6789182745.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB6789182745.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨1, by decide⟩
    have hb' : ((leafLo ⟨1, by decide⟩).toQ : ℝ) ≤ x ⟨1, by decide⟩ ∧
        x ⟨1, by decide⟩ ≤ ((leafHi ⟨1, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB6789182745.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB6789182745.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨2, by decide⟩
    have hb' : ((leafLo ⟨2, by decide⟩).toQ : ℝ) ≤ x ⟨2, by decide⟩ ∧
        x ⟨2, by decide⟩ ≤ ((leafHi ⟨2, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB6789182745.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB6789182745.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨3, by decide⟩
    have hb' : ((leafLo ⟨3, by decide⟩).toQ : ℝ) ≤ x ⟨3, by decide⟩ ∧
        x ⟨3, by decide⟩ ≤ ((leafHi ⟨3, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB6789182745.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB6789182745.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨4, by decide⟩
    have hb' : ((leafLo ⟨4, by decide⟩).toQ : ℝ) ≤ x ⟨4, by decide⟩ ∧
        x ⟨4, by decide⟩ ≤ ((leafHi ⟨4, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB6789182745.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB6789182745.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨5, by decide⟩
    have hb' : ((leafLo ⟨5, by decide⟩).toQ : ℝ) ≤ x ⟨5, by decide⟩ ∧
        x ⟨5, by decide⟩ ≤ ((leafHi ⟨5, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB6789182745.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB6789182745.rootBox, leafHi, QR.toQ]; norm_num

theorem target_pos (x : Fin 6 → ℝ) (hx : (CT6789182745.leafB ⟨270, by decide⟩).mem x) : SB6789182745.bankP x := by
  have hm := mem_root hx
  refine  (SB6789182745.disj_ok_0 hm ?_)
  exact AlignP6789182745.leaf_target_pos0_10 cert ctxC leafCheck leafShape x hx

#print axioms leafCheck
#print axioms leafShape
#print axioms target_pos

end Leaf270
end L6789182745
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
