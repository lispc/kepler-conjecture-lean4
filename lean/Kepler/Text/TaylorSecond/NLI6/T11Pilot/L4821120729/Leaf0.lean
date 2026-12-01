/-
T11 B-farm entry `4821120729` NLI6 leaf `Leaf0` (lane `t11-fastwin-fleet-w1`,
2026-12-01). Disjunct 0, atan pattern , box depth 0,
nodes 45. Python-side slack: 4.23295963.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.AlignP4821120729
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.CT4821120729

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace L4821120729
namespace Leaf0

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)

set_option autoImplicit false

def leafLo : Fin 6 → QR := ![⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩, ⟨(90601 : Int), 9999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]

def leafHi : Fin 6 → QR := ![⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(3969 : Int), 624⟩, ⟨(613089 : Int), 39999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]

def leafCq : Fin 6 → QR := ![⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(6469 : Int), 1249⟩, ⟨(975493 : Int), 79999⟩, ⟨(4 : Int), 0⟩, ⟨(4 : Int), 0⟩]

def leafWq : Fin 6 → QR := ![⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(1469 : Int), 1249⟩, ⟨(50137 : Int), 15999⟩, ⟨(0 : Int), 0⟩, ⟨(0 : Int), 0⟩]

def cert : NLICert6 where
  lo := leafLo
  hi := leafHi
  cq := leafCq
  wq := leafWq
  nodes := [
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 2, 0, ⟨(8886353873 : Int), 3906249999⟩, ⟨(2274906591489 : Int), 999999999999⟩, ⟨(1999999999999 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 4, 0, ⟨(8886353873 : Int), 3906249999⟩, ⟨(2274906591489 : Int), 999999999999⟩, ⟨(1999999999999 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨4, 3, 5, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨6, 7, 0, ⟨(8886353873 : Int), 3906249999⟩, ⟨(2274906591489 : Int), 999999999999⟩, ⟨(1999999999999 : Int), 999999999999⟩, ⟨(2520000000001 : Int), 999999999999⟩, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 10, 11, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 3, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 13, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 12, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 16, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 15, 17, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 3, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 9, 19, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 2, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 21, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 4, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 24, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 23, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 27, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 26, 28, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 5, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 20, 30, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 32, 33, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 34, 36, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(2 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨5, 38, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 37, 39, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 40, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 31, 41, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 1, 42, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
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

theorem leafShape : cert.nodes.map nodeShape = AlignP4821120729.templateShapes0_ := by
  decide +kernel

theorem mem_root {x : Fin 6 → ℝ} (hx : (CT4821120729.leafB ⟨0, by decide⟩).mem x) : SB4821120729.rootBox.mem x := by
  intro i
  fin_cases i
  · have hb := hx ⟨0, by decide⟩
    simp only [CT4821120729.leafB, CT4821120729.chunk0, CT4821120729.mkBox, leafLo, leafHi, QR.toQ, SB4821120729.rootBox] at hb ⊢
    norm_num at hb ⊢
    exact ⟨hb.1, hb.2⟩
  · have hb := hx ⟨1, by decide⟩
    simp only [CT4821120729.leafB, CT4821120729.chunk0, CT4821120729.mkBox, leafLo, leafHi, QR.toQ, SB4821120729.rootBox] at hb ⊢
    norm_num at hb ⊢
    exact ⟨hb.1, hb.2⟩
  · have hb := hx ⟨2, by decide⟩
    simp only [CT4821120729.leafB, CT4821120729.chunk0, CT4821120729.mkBox, leafLo, leafHi, QR.toQ, SB4821120729.rootBox] at hb ⊢
    norm_num at hb ⊢
    exact ⟨hb.1, hb.2⟩
  · have hb := hx ⟨3, by decide⟩
    simp only [CT4821120729.leafB, CT4821120729.chunk0, CT4821120729.mkBox, leafLo, leafHi, QR.toQ, SB4821120729.rootBox] at hb ⊢
    norm_num at hb ⊢
    exact ⟨hb.1, hb.2⟩
  · have hb := hx ⟨4, by decide⟩
    simp only [CT4821120729.leafB, CT4821120729.chunk0, CT4821120729.mkBox, leafLo, leafHi, QR.toQ, SB4821120729.rootBox] at hb ⊢
    norm_num at hb ⊢
    exact ⟨hb.1, hb.2⟩
  · have hb := hx ⟨5, by decide⟩
    simp only [CT4821120729.leafB, CT4821120729.chunk0, CT4821120729.mkBox, leafLo, leafHi, QR.toQ, SB4821120729.rootBox] at hb ⊢
    norm_num at hb ⊢
    exact ⟨hb.1, hb.2⟩

theorem target_pos (x : Fin 6 → ℝ) (hx : (CT4821120729.leafB ⟨0, by decide⟩).mem x) : SB4821120729.bankP x := by
  have hm := mem_root hx
  refine  (SB4821120729.disj_ok_0 hm ?_)
  exact AlignP4821120729.leaf_target_pos0_ cert ctxC leafCheck leafShape x hx

#print axioms leafCheck
#print axioms leafShape
#print axioms target_pos

end Leaf0
end L4821120729
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
