/-
T11 B-farm entry `5546286427` NLI6 leaf `Leaf310` (lane `t11-boxb-emitter-w1` (pipeline inherited from t11-fastwin-fleet-w1),
2026-12-01). Disjunct 1, atan pattern , box depth 10,
nodes 55. Python-side slack: 5.88823406.
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.AlignP5546286427
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.CT5546286427

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace T11Pilot
namespace L5546286427
namespace Leaf310

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def leafLo : Fin 6 → QR := ![⟨(11469 : Int), 2499⟩, ⟨(4 : Int), 0⟩, ⟨(11469 : Int), 2499⟩, ⟨(4 : Int), 0⟩, ⟨(37658469 : Int), 3999999⟩, ⟨(19538269 : Int), 1999999⟩]

def leafHi : Fin 6 → QR := ![⟨(6469 : Int), 1249⟩, ⟨(11469 : Int), 2499⟩, ⟨(6469 : Int), 1249⟩, ⟨(4 : Int), 0⟩, ⟨(19538269 : Int), 1999999⟩, ⟨(40494607 : Int), 3999999⟩]

def leafCq : Fin 6 → QR := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(4 : Int), 0⟩, ⟨(76735007 : Int), 7999999⟩, ⟨(15914229 : Int), 1599999⟩]

def leafWq : Fin 6 → QR := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(0 : Int), 0⟩, ⟨(1418069 : Int), 7999999⟩, ⟨(1418069 : Int), 7999999⟩]

def cert : NLICert6 where
  lo := leafLo
  hi := leafHi
  cq := leafCq
  wq := leafWq
  nodes := [
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(0 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 0, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 2, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 1, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 5, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(3969 : Int), 624⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 7, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 9, 10, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨0, 0, 0, ⟨(4 : Int), 0⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 11, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨1, 5, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 13, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 4, 15, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 2, 18, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 19, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 20, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 21, 22, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 23, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 17, 24, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 16, 25, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 8, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 2, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 28, 29, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 30, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 31, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 32, 33, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 27, 34, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 26, 35, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 6, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 37, 3, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 38, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 36, 39, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 8, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 41, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 42, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 40, 43, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 2, 6, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 45, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 46, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 44, 47, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 3, 12, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨4, 49, 14, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 50, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨2, 48, 51, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 1, 52, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
    ⟨3, 0, 53, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩,
  ]

theorem cq_low (i : Fin 6) : ((leafLo i).toQ : ℝ) ≤ ((leafCq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [leafLo, leafCq, QR.toQ]

theorem cq_high (i : Fin 6) : ((leafCq i).toQ : ℝ) ≤ ((leafHi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [leafHi, leafCq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    ((leafCq i).toQ : ℝ) - ((leafLo i).toQ : ℝ) ≤ ((leafWq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [leafLo, leafCq, leafWq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    ((leafHi i).toQ : ℝ) - ((leafCq i).toQ : ℝ) ≤ ((leafWq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [leafHi, leafCq, leafWq, QR.toQ]

noncomputable def ctxC : NLCtx cert :=
  mkCtx cert (fun i => cq_low i) (fun i => cq_high i) (fun i => w_ge_lo i) (fun i => w_ge_hi i)

theorem leafCheck : checkNLI6 preC cert = true := by
  decide +kernel

theorem leafShape : cert.nodes.map nodeShape = AlignP5546286427.templateShapes1_ := by
  decide +kernel

theorem mem_root {x : Fin 6 → ℝ} (hx : (CT5546286427.leafB ⟨310, by decide⟩).mem x) : SB5546286427.rootBox.mem x := by
  intro i
  fin_cases i
  · have hb := hx ⟨0, by decide⟩
    have hb' : ((leafLo ⟨0, by decide⟩).toQ : ℝ) ≤ x ⟨0, by decide⟩ ∧
        x ⟨0, by decide⟩ ≤ ((leafHi ⟨0, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB5546286427.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB5546286427.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨1, by decide⟩
    have hb' : ((leafLo ⟨1, by decide⟩).toQ : ℝ) ≤ x ⟨1, by decide⟩ ∧
        x ⟨1, by decide⟩ ≤ ((leafHi ⟨1, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB5546286427.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB5546286427.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨2, by decide⟩
    have hb' : ((leafLo ⟨2, by decide⟩).toQ : ℝ) ≤ x ⟨2, by decide⟩ ∧
        x ⟨2, by decide⟩ ≤ ((leafHi ⟨2, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB5546286427.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB5546286427.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨3, by decide⟩
    have hb' : ((leafLo ⟨3, by decide⟩).toQ : ℝ) ≤ x ⟨3, by decide⟩ ∧
        x ⟨3, by decide⟩ ≤ ((leafHi ⟨3, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB5546286427.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB5546286427.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨4, by decide⟩
    have hb' : ((leafLo ⟨4, by decide⟩).toQ : ℝ) ≤ x ⟨4, by decide⟩ ∧
        x ⟨4, by decide⟩ ≤ ((leafHi ⟨4, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB5546286427.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB5546286427.rootBox, leafHi, QR.toQ]; norm_num
  · have hb := hx ⟨5, by decide⟩
    have hb' : ((leafLo ⟨5, by decide⟩).toQ : ℝ) ≤ x ⟨5, by decide⟩ ∧
        x ⟨5, by decide⟩ ≤ ((leafHi ⟨5, by decide⟩).toQ : ℝ) := hb
    simp only [leafLo, leafHi, QR.toQ] at hb'
    refine ⟨le_trans ?_ hb'.1, le_trans hb'.2 ?_⟩
    · simp only [SB5546286427.rootBox, leafLo, QR.toQ]; norm_num
    · simp only [SB5546286427.rootBox, leafHi, QR.toQ]; norm_num

theorem target_pos (x : Fin 6 → ℝ) (hx : (CT5546286427.leafB ⟨310, by decide⟩).mem x) : SB5546286427.bankP x := by
  have hm := mem_root hx
  refine Or.inr ( (SB5546286427.disj_ok_1 hm ?_))
  exact AlignP5546286427.leaf_target_pos1_ cert ctxC leafCheck leafShape x hx

#print axioms leafCheck
#print axioms leafShape
#print axioms target_pos

end Leaf310
end L5546286427
end T11Pilot
end NLI6
end Kepler.Text.TaylorSecond
