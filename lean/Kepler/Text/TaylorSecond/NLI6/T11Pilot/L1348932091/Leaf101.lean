/-
T11 B-farm entry `1348932091` NLI6 leaf `Leaf101` (lane `t11-fastwin-fleet-w1`,
2026-12-01). Disjunct 0, atan pattern 10, box depth 6,
nodes 90. Python-side slack: 0.0892017999.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.AlignP1348932091
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.CT1348932091

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace L1348932091
namespace Leaf101

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)

set_option autoImplicit false

def leafLo : Fin 6 → QR := ![⟨(4 : Int), 0⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3969 : Int), 624⟩, ⟨(90601 : Int), 9999⟩, ⟨(6469 : Int), 1249⟩]

def leafHi : Fin 6 → QR := ![⟨(4 : Int), 0⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(3969 : Int), 624⟩, ⟨(199501 : Int), 19999⟩, ⟨(3969 : Int), 624⟩]

def leafCq : Fin 6 → QR := ![⟨(4 : Int), 0⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(3969 : Int), 624⟩, ⟨(380703 : Int), 39999⟩, ⟨(14407 : Int), 2499⟩]

def leafWq : Fin 6 → QR := ![⟨(0 : Int), 0⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(0 : Int), 0⟩, ⟨(18299 : Int), 39999⟩, ⟨(1469 : Int), 2499⟩]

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
    ⟨6, 81, 0, ⟨(66747354521709 : Int), 999999999999⟩, ⟨(6674735452171 : Int), 99999999999⟩, ⟨(59187045216951 : Int), 999999999999⟩, ⟨(18383607422409 : Int), 249999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨5, 82, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 32, 83, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨10, 84, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 4, 85, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(7 : Int), 4⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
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

theorem leafShape : cert.nodes.map nodeShape = AlignP1348932091.templateShapes0_10 := by
  decide +kernel

theorem mem_root {x : Fin 6 → ℝ} (hx : (CT1348932091.leafB ⟨101, by decide⟩).mem x) : SB1348932091.rootBox.mem x := by
  intro i
  fin_cases i
  · have hb := hx ⟨0, by decide⟩
    simp only [CT1348932091.leafB, CT1348932091.chunk0, CT1348932091.chunk1, CT1348932091.chunk2, CT1348932091.chunk3, CT1348932091.chunk4, CT1348932091.chunk5, CT1348932091.chunk6, CT1348932091.chunk7, CT1348932091.mkBox, leafLo, leafHi, QR.toQ, SB1348932091.rootBox] at hb ⊢
    norm_num at hb ⊢
    exact ⟨le_trans (by norm_num) hb.1, le_trans hb.2 (by norm_num)⟩
  · have hb := hx ⟨1, by decide⟩
    simp only [CT1348932091.leafB, CT1348932091.chunk0, CT1348932091.chunk1, CT1348932091.chunk2, CT1348932091.chunk3, CT1348932091.chunk4, CT1348932091.chunk5, CT1348932091.chunk6, CT1348932091.chunk7, CT1348932091.mkBox, leafLo, leafHi, QR.toQ, SB1348932091.rootBox] at hb ⊢
    norm_num at hb ⊢
    exact ⟨le_trans (by norm_num) hb.1, le_trans hb.2 (by norm_num)⟩
  · have hb := hx ⟨2, by decide⟩
    simp only [CT1348932091.leafB, CT1348932091.chunk0, CT1348932091.chunk1, CT1348932091.chunk2, CT1348932091.chunk3, CT1348932091.chunk4, CT1348932091.chunk5, CT1348932091.chunk6, CT1348932091.chunk7, CT1348932091.mkBox, leafLo, leafHi, QR.toQ, SB1348932091.rootBox] at hb ⊢
    norm_num at hb ⊢
    exact ⟨le_trans (by norm_num) hb.1, le_trans hb.2 (by norm_num)⟩
  · have hb := hx ⟨3, by decide⟩
    simp only [CT1348932091.leafB, CT1348932091.chunk0, CT1348932091.chunk1, CT1348932091.chunk2, CT1348932091.chunk3, CT1348932091.chunk4, CT1348932091.chunk5, CT1348932091.chunk6, CT1348932091.chunk7, CT1348932091.mkBox, leafLo, leafHi, QR.toQ, SB1348932091.rootBox] at hb ⊢
    norm_num at hb ⊢
    exact ⟨le_trans (by norm_num) hb.1, le_trans hb.2 (by norm_num)⟩
  · have hb := hx ⟨4, by decide⟩
    simp only [CT1348932091.leafB, CT1348932091.chunk0, CT1348932091.chunk1, CT1348932091.chunk2, CT1348932091.chunk3, CT1348932091.chunk4, CT1348932091.chunk5, CT1348932091.chunk6, CT1348932091.chunk7, CT1348932091.mkBox, leafLo, leafHi, QR.toQ, SB1348932091.rootBox] at hb ⊢
    norm_num at hb ⊢
    exact ⟨le_trans (by norm_num) hb.1, le_trans hb.2 (by norm_num)⟩
  · have hb := hx ⟨5, by decide⟩
    simp only [CT1348932091.leafB, CT1348932091.chunk0, CT1348932091.chunk1, CT1348932091.chunk2, CT1348932091.chunk3, CT1348932091.chunk4, CT1348932091.chunk5, CT1348932091.chunk6, CT1348932091.chunk7, CT1348932091.mkBox, leafLo, leafHi, QR.toQ, SB1348932091.rootBox] at hb ⊢
    norm_num at hb ⊢
    exact ⟨le_trans (by norm_num) hb.1, le_trans hb.2 (by norm_num)⟩

theorem target_pos (x : Fin 6 → ℝ) (hx : (CT1348932091.leafB ⟨101, by decide⟩).mem x) : SB1348932091.bankP x := by
  have hm := mem_root hx
  refine  (SB1348932091.disj_ok_0 hm ?_)
  exact AlignP1348932091.leaf_target_pos0_10 cert ctxC leafCheck leafShape x hx

#print axioms leafCheck
#print axioms leafShape
#print axioms target_pos

end Leaf101
end L1348932091
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
