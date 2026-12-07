/-
P2Lc135B1 — lane `t11-222-land-w1` (2026-12-06).

Branch `c135` leaf batch 1: 100 leaves (global indices 680–886),
cells [3].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT3

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Lc135B1

open Kepler.Text
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.Packed.T755
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero)
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
  (PShape6 nodeShape preC mkCtx piLit const1Lit sol0Lit)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

namespace L680

/-- Leaf 680 (`c135`, depth 12), cell 3 position 44. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨44, by decide⟩
  hi := CT755Cell3.leafHi ⟨44, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(111036153 : Int), 7999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 39999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨44, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L680

namespace L683

/-- Leaf 683 (`c135`, depth 12), cell 3 position 47. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨47, by decide⟩
  hi := CT755Cell3.leafHi ⟨47, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(111036153 : Int), 7999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 39999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨47, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L683

namespace L688

/-- Leaf 688 (`c135`, depth 11), cell 3 position 52. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨52, by decide⟩
  hi := CT755Cell3.leafHi ⟨52, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨52, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L688

namespace L690

/-- Leaf 690 (`c135`, depth 12), cell 3 position 54. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨54, by decide⟩
  hi := CT755Cell3.leafHi ⟨54, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(111036153 : Int), 7999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 39999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨54, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L690

namespace L693

/-- Leaf 693 (`c135`, depth 12), cell 3 position 57. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨57, by decide⟩
  hi := CT755Cell3.leafHi ⟨57, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(111036153 : Int), 7999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 39999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨57, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L693

namespace L696

/-- Leaf 696 (`c135`, depth 12), cell 3 position 60. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨60, by decide⟩
  hi := CT755Cell3.leafHi ⟨60, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(111036153 : Int), 7999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 39999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨60, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L696

namespace L700

/-- Leaf 700 (`c135`, depth 6), cell 3 position 64. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨64, by decide⟩
  hi := CT755Cell3.leafHi ⟨64, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3149917 : Int), 319999⟩, ⟨(294962853 : Int), 19999999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨64, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L700

namespace L701

/-- Leaf 701 (`c135`, depth 9), cell 3 position 65. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨65, by decide⟩
  hi := CT755Cell3.leafHi ⟨65, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨65, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L701

namespace L702

/-- Leaf 702 (`c135`, depth 11), cell 3 position 66. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨66, by decide⟩
  hi := CT755Cell3.leafHi ⟨66, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨66, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L702

namespace L703

/-- Leaf 703 (`c135`, depth 11), cell 3 position 67. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨67, by decide⟩
  hi := CT755Cell3.leafHi ⟨67, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨67, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L703

namespace L704

/-- Leaf 704 (`c135`, depth 11), cell 3 position 68. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨68, by decide⟩
  hi := CT755Cell3.leafHi ⟨68, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨68, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L704

namespace L705

/-- Leaf 705 (`c135`, depth 11), cell 3 position 69. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨69, by decide⟩
  hi := CT755Cell3.leafHi ⟨69, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨69, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L705

namespace L706

/-- Leaf 706 (`c135`, depth 9), cell 3 position 70. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨70, by decide⟩
  hi := CT755Cell3.leafHi ⟨70, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨70, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L706

namespace L707

/-- Leaf 707 (`c135`, depth 11), cell 3 position 71. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨71, by decide⟩
  hi := CT755Cell3.leafHi ⟨71, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨71, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L707

namespace L708

/-- Leaf 708 (`c135`, depth 11), cell 3 position 72. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨72, by decide⟩
  hi := CT755Cell3.leafHi ⟨72, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨72, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L708

namespace L709

/-- Leaf 709 (`c135`, depth 11), cell 3 position 73. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨73, by decide⟩
  hi := CT755Cell3.leafHi ⟨73, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨73, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L709

namespace L710

/-- Leaf 710 (`c135`, depth 11), cell 3 position 74. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨74, by decide⟩
  hi := CT755Cell3.leafHi ⟨74, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨74, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L710

namespace L711

/-- Leaf 711 (`c135`, depth 9), cell 3 position 75. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨75, by decide⟩
  hi := CT755Cell3.leafHi ⟨75, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨75, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L711

namespace L712

/-- Leaf 712 (`c135`, depth 11), cell 3 position 76. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨76, by decide⟩
  hi := CT755Cell3.leafHi ⟨76, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨76, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L712

namespace L713

/-- Leaf 713 (`c135`, depth 11), cell 3 position 77. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨77, by decide⟩
  hi := CT755Cell3.leafHi ⟨77, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨77, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L713

namespace L714

/-- Leaf 714 (`c135`, depth 11), cell 3 position 78. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨78, by decide⟩
  hi := CT755Cell3.leafHi ⟨78, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨78, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L714

namespace L715

/-- Leaf 715 (`c135`, depth 11), cell 3 position 79. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨79, by decide⟩
  hi := CT755Cell3.leafHi ⟨79, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨79, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L715

namespace L716

/-- Leaf 716 (`c135`, depth 9), cell 3 position 80. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨80, by decide⟩
  hi := CT755Cell3.leafHi ⟨80, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨80, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L716

namespace L717

/-- Leaf 717 (`c135`, depth 11), cell 3 position 81. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨81, by decide⟩
  hi := CT755Cell3.leafHi ⟨81, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨81, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L717

namespace L718

/-- Leaf 718 (`c135`, depth 11), cell 3 position 82. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨82, by decide⟩
  hi := CT755Cell3.leafHi ⟨82, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨82, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L718

namespace L719

/-- Leaf 719 (`c135`, depth 11), cell 3 position 83. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨83, by decide⟩
  hi := CT755Cell3.leafHi ⟨83, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨83, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L719

namespace L720

/-- Leaf 720 (`c135`, depth 11), cell 3 position 84. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨84, by decide⟩
  hi := CT755Cell3.leafHi ⟨84, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨84, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L720

namespace L721

/-- Leaf 721 (`c135`, depth 6), cell 3 position 85. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨85, by decide⟩
  hi := CT755Cell3.leafHi ⟨85, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3149917 : Int), 319999⟩, ⟨(294962853 : Int), 19999999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨85, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L721

namespace L722

/-- Leaf 722 (`c135`, depth 11), cell 3 position 86. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨86, by decide⟩
  hi := CT755Cell3.leafHi ⟨86, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨86, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L722

namespace L724

/-- Leaf 724 (`c135`, depth 11), cell 3 position 88. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨88, by decide⟩
  hi := CT755Cell3.leafHi ⟨88, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨88, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L724

namespace L731

/-- Leaf 731 (`c135`, depth 11), cell 3 position 95. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨95, by decide⟩
  hi := CT755Cell3.leafHi ⟨95, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨95, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L731

namespace L737

/-- Leaf 737 (`c135`, depth 11), cell 3 position 101. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨101, by decide⟩
  hi := CT755Cell3.leafHi ⟨101, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨101, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L737

namespace L739

/-- Leaf 739 (`c135`, depth 11), cell 3 position 103. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨103, by decide⟩
  hi := CT755Cell3.leafHi ⟨103, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨103, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L739

namespace L746

/-- Leaf 746 (`c135`, depth 11), cell 3 position 110. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨110, by decide⟩
  hi := CT755Cell3.leafHi ⟨110, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨110, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L746

namespace L752

/-- Leaf 752 (`c135`, depth 6), cell 3 position 116. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨116, by decide⟩
  hi := CT755Cell3.leafHi ⟨116, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3149917 : Int), 319999⟩, ⟨(294962853 : Int), 19999999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨116, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L752

namespace L759

/-- Leaf 759 (`c135`, depth 6), cell 3 position 123. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨123, by decide⟩
  hi := CT755Cell3.leafHi ⟨123, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3149917 : Int), 319999⟩, ⟨(294962853 : Int), 19999999⟩, ⟨(4654027 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨123, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L759

namespace L764

/-- Leaf 764 (`c135`, depth 6), cell 3 position 128. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨128, by decide⟩
  hi := CT755Cell3.leafHi ⟨128, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3149917 : Int), 319999⟩, ⟨(294962853 : Int), 19999999⟩, ⟨(4654027 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨128, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L764

namespace L765

/-- Leaf 765 (`c135`, depth 5), cell 3 position 129. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨129, by decide⟩
  hi := CT755Cell3.leafHi ⟨129, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(141690603 : Int), 9999999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(11581647 : Int), 9999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨129, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L765

namespace L772

/-- Leaf 772 (`c135`, depth 6), cell 3 position 136. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨136, by decide⟩
  hi := CT755Cell3.leafHi ⟨136, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(294962853 : Int), 19999999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨136, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L772

namespace L773

/-- Leaf 773 (`c135`, depth 5), cell 3 position 137. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨137, by decide⟩
  hi := CT755Cell3.leafHi ⟨137, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(141690603 : Int), 9999999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(11581647 : Int), 9999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨137, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L773

namespace L774

/-- Leaf 774 (`c135`, depth 9), cell 3 position 138. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨138, by decide⟩
  hi := CT755Cell3.leafHi ⟨138, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨138, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L774

namespace L775

/-- Leaf 775 (`c135`, depth 11), cell 3 position 139. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨139, by decide⟩
  hi := CT755Cell3.leafHi ⟨139, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨139, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L775

namespace L776

/-- Leaf 776 (`c135`, depth 11), cell 3 position 140. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨140, by decide⟩
  hi := CT755Cell3.leafHi ⟨140, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨140, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L776

namespace L777

/-- Leaf 777 (`c135`, depth 11), cell 3 position 141. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨141, by decide⟩
  hi := CT755Cell3.leafHi ⟨141, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨141, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L777

namespace L778

/-- Leaf 778 (`c135`, depth 11), cell 3 position 142. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨142, by decide⟩
  hi := CT755Cell3.leafHi ⟨142, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨142, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L778

namespace L781

/-- Leaf 781 (`c135`, depth 9), cell 3 position 145. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨145, by decide⟩
  hi := CT755Cell3.leafHi ⟨145, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨145, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L781

namespace L782

/-- Leaf 782 (`c135`, depth 11), cell 3 position 146. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨146, by decide⟩
  hi := CT755Cell3.leafHi ⟨146, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨146, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L782

namespace L783

/-- Leaf 783 (`c135`, depth 11), cell 3 position 147. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨147, by decide⟩
  hi := CT755Cell3.leafHi ⟨147, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨147, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L783

namespace L784

/-- Leaf 784 (`c135`, depth 11), cell 3 position 148. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨148, by decide⟩
  hi := CT755Cell3.leafHi ⟨148, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨148, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L784

namespace L785

/-- Leaf 785 (`c135`, depth 11), cell 3 position 149. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨149, by decide⟩
  hi := CT755Cell3.leafHi ⟨149, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨149, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L785

namespace L788

/-- Leaf 788 (`c135`, depth 6), cell 3 position 152. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨152, by decide⟩
  hi := CT755Cell3.leafHi ⟨152, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(294962853 : Int), 19999999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨152, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L788

namespace L789

/-- Leaf 789 (`c135`, depth 9), cell 3 position 153. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨153, by decide⟩
  hi := CT755Cell3.leafHi ⟨153, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨153, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L789

namespace L790

/-- Leaf 790 (`c135`, depth 11), cell 3 position 154. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨154, by decide⟩
  hi := CT755Cell3.leafHi ⟨154, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨154, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L790

namespace L791

/-- Leaf 791 (`c135`, depth 11), cell 3 position 155. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨155, by decide⟩
  hi := CT755Cell3.leafHi ⟨155, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨155, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L791

namespace L792

/-- Leaf 792 (`c135`, depth 11), cell 3 position 156. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨156, by decide⟩
  hi := CT755Cell3.leafHi ⟨156, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨156, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L792

namespace L793

/-- Leaf 793 (`c135`, depth 11), cell 3 position 157. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨157, by decide⟩
  hi := CT755Cell3.leafHi ⟨157, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨157, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L793

namespace L796

/-- Leaf 796 (`c135`, depth 9), cell 3 position 160. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨160, by decide⟩
  hi := CT755Cell3.leafHi ⟨160, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨160, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L796

namespace L798

/-- Leaf 798 (`c135`, depth 11), cell 3 position 162. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨162, by decide⟩
  hi := CT755Cell3.leafHi ⟨162, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨162, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L798

namespace L799

/-- Leaf 799 (`c135`, depth 11), cell 3 position 163. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨163, by decide⟩
  hi := CT755Cell3.leafHi ⟨163, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨163, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L799

namespace L800

/-- Leaf 800 (`c135`, depth 11), cell 3 position 164. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨164, by decide⟩
  hi := CT755Cell3.leafHi ⟨164, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨164, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L800

namespace L803

/-- Leaf 803 (`c135`, depth 6), cell 3 position 167. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨167, by decide⟩
  hi := CT755Cell3.leafHi ⟨167, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(294962853 : Int), 19999999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨167, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L803

namespace L805

/-- Leaf 805 (`c135`, depth 11), cell 3 position 169. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨169, by decide⟩
  hi := CT755Cell3.leafHi ⟨169, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨169, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L805

namespace L807

/-- Leaf 807 (`c135`, depth 12), cell 3 position 171. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨171, by decide⟩
  hi := CT755Cell3.leafHi ⟨171, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(111036153 : Int), 7999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 39999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨171, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L807

namespace L812

/-- Leaf 812 (`c135`, depth 12), cell 3 position 176. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨176, by decide⟩
  hi := CT755Cell3.leafHi ⟨176, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(111036153 : Int), 7999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 39999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨176, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L812

namespace L814

/-- Leaf 814 (`c135`, depth 12), cell 3 position 178. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨178, by decide⟩
  hi := CT755Cell3.leafHi ⟨178, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(111036153 : Int), 7999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 39999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨178, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L814

namespace L816

/-- Leaf 816 (`c135`, depth 12), cell 3 position 180. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨180, by decide⟩
  hi := CT755Cell3.leafHi ⟨180, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(111036153 : Int), 7999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 39999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨180, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L816

namespace L821

/-- Leaf 821 (`c135`, depth 11), cell 3 position 185. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨185, by decide⟩
  hi := CT755Cell3.leafHi ⟨185, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨185, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L821

namespace L823

/-- Leaf 823 (`c135`, depth 12), cell 3 position 187. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨187, by decide⟩
  hi := CT755Cell3.leafHi ⟨187, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(111036153 : Int), 7999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 39999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨187, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L823

namespace L829

/-- Leaf 829 (`c135`, depth 12), cell 3 position 193. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨193, by decide⟩
  hi := CT755Cell3.leafHi ⟨193, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(111036153 : Int), 7999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 39999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨193, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L829

namespace L831

/-- Leaf 831 (`c135`, depth 12), cell 3 position 195. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨195, by decide⟩
  hi := CT755Cell3.leafHi ⟨195, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(111036153 : Int), 7999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 39999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨195, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L831

namespace L833

/-- Leaf 833 (`c135`, depth 12), cell 3 position 197. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨197, by decide⟩
  hi := CT755Cell3.leafHi ⟨197, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(111036153 : Int), 7999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 39999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨197, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L833

namespace L837

/-- Leaf 837 (`c135`, depth 6), cell 3 position 201. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨201, by decide⟩
  hi := CT755Cell3.leafHi ⟨201, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(294962853 : Int), 19999999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨201, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L837

namespace L838

/-- Leaf 838 (`c135`, depth 9), cell 3 position 202. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨202, by decide⟩
  hi := CT755Cell3.leafHi ⟨202, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨202, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L838

namespace L839

/-- Leaf 839 (`c135`, depth 11), cell 3 position 203. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨203, by decide⟩
  hi := CT755Cell3.leafHi ⟨203, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨203, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L839

namespace L840

/-- Leaf 840 (`c135`, depth 11), cell 3 position 204. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨204, by decide⟩
  hi := CT755Cell3.leafHi ⟨204, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨204, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L840

namespace L841

/-- Leaf 841 (`c135`, depth 11), cell 3 position 205. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨205, by decide⟩
  hi := CT755Cell3.leafHi ⟨205, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨205, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L841

namespace L842

/-- Leaf 842 (`c135`, depth 11), cell 3 position 206. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨206, by decide⟩
  hi := CT755Cell3.leafHi ⟨206, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨206, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L842

namespace L843

/-- Leaf 843 (`c135`, depth 9), cell 3 position 207. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨207, by decide⟩
  hi := CT755Cell3.leafHi ⟨207, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨207, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L843

namespace L844

/-- Leaf 844 (`c135`, depth 11), cell 3 position 208. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨208, by decide⟩
  hi := CT755Cell3.leafHi ⟨208, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨208, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L844

namespace L845

/-- Leaf 845 (`c135`, depth 11), cell 3 position 209. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨209, by decide⟩
  hi := CT755Cell3.leafHi ⟨209, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨209, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L845

namespace L846

/-- Leaf 846 (`c135`, depth 11), cell 3 position 210. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨210, by decide⟩
  hi := CT755Cell3.leafHi ⟨210, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨210, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L846

namespace L847

/-- Leaf 847 (`c135`, depth 11), cell 3 position 211. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨211, by decide⟩
  hi := CT755Cell3.leafHi ⟨211, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨211, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L847

namespace L848

/-- Leaf 848 (`c135`, depth 9), cell 3 position 212. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨212, by decide⟩
  hi := CT755Cell3.leafHi ⟨212, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨212, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L848

namespace L849

/-- Leaf 849 (`c135`, depth 11), cell 3 position 213. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨213, by decide⟩
  hi := CT755Cell3.leafHi ⟨213, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨213, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L849

namespace L850

/-- Leaf 850 (`c135`, depth 11), cell 3 position 214. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨214, by decide⟩
  hi := CT755Cell3.leafHi ⟨214, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨214, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L850

namespace L851

/-- Leaf 851 (`c135`, depth 11), cell 3 position 215. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨215, by decide⟩
  hi := CT755Cell3.leafHi ⟨215, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨215, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L851

namespace L852

/-- Leaf 852 (`c135`, depth 11), cell 3 position 216. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨216, by decide⟩
  hi := CT755Cell3.leafHi ⟨216, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨216, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L852

namespace L853

/-- Leaf 853 (`c135`, depth 9), cell 3 position 217. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨217, by decide⟩
  hi := CT755Cell3.leafHi ⟨217, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨217, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L853

namespace L854

/-- Leaf 854 (`c135`, depth 11), cell 3 position 218. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨218, by decide⟩
  hi := CT755Cell3.leafHi ⟨218, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨218, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L854

namespace L855

/-- Leaf 855 (`c135`, depth 11), cell 3 position 219. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨219, by decide⟩
  hi := CT755Cell3.leafHi ⟨219, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨219, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L855

namespace L856

/-- Leaf 856 (`c135`, depth 11), cell 3 position 220. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨220, by decide⟩
  hi := CT755Cell3.leafHi ⟨220, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨220, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L856

namespace L857

/-- Leaf 857 (`c135`, depth 11), cell 3 position 221. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨221, by decide⟩
  hi := CT755Cell3.leafHi ⟨221, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨221, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L857

namespace L858

/-- Leaf 858 (`c135`, depth 6), cell 3 position 222. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨222, by decide⟩
  hi := CT755Cell3.leafHi ⟨222, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(294962853 : Int), 19999999⟩, ⟨(4152657 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨222, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L858

namespace L859

/-- Leaf 859 (`c135`, depth 11), cell 3 position 223. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨223, by decide⟩
  hi := CT755Cell3.leafHi ⟨223, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨223, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L859

namespace L861

/-- Leaf 861 (`c135`, depth 11), cell 3 position 225. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨225, by decide⟩
  hi := CT755Cell3.leafHi ⟨225, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨225, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L861

namespace L868

/-- Leaf 868 (`c135`, depth 11), cell 3 position 232. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨232, by decide⟩
  hi := CT755Cell3.leafHi ⟨232, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨232, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L868

namespace L874

/-- Leaf 874 (`c135`, depth 11), cell 3 position 238. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨238, by decide⟩
  hi := CT755Cell3.leafHi ⟨238, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨238, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L874

namespace L876

/-- Leaf 876 (`c135`, depth 11), cell 3 position 240. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨240, by decide⟩
  hi := CT755Cell3.leafHi ⟨240, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8054629 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨240, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L876

namespace L883

/-- Leaf 883 (`c135`, depth 11), cell 3 position 247. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨247, by decide⟩
  hi := CT755Cell3.leafHi ⟨247, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(271799559 : Int), 19999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 19999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨247, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L883

namespace L886

/-- Leaf 886 (`c135`, depth 12), cell 3 position 250. -/
def p : Pc135 where
  lo := CT755Cell3.leafLo ⟨250, by decide⟩
  hi := CT755Cell3.leafHi ⟨250, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(111036153 : Int), 7999999⟩, ⟨(8555999 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(11581647 : Int), 39999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell3.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell3.leafB ⟨250, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L886

end

end P2Lc135B1
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
