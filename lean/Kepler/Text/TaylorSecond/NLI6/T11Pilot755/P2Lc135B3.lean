/-
P2Lc135B3 — lane `t11-222-land-w1` (2026-12-06).

Branch `c135` leaf batch 3: 100 leaves (global indices 1302–1479),
cells [6, 7].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT6
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT7

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Lc135B3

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

namespace L1302

/-- Leaf 1302 (`c135`, depth 5), cell 6 position 52. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨52, by decide⟩
  hi := CT755Cell6.leafHi ⟨52, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3149917 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨52, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1302

namespace L1303

/-- Leaf 1303 (`c135`, depth 9), cell 6 position 53. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨53, by decide⟩
  hi := CT755Cell6.leafHi ⟨53, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨53, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1303

namespace L1304

/-- Leaf 1304 (`c135`, depth 11), cell 6 position 54. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨54, by decide⟩
  hi := CT755Cell6.leafHi ⟨54, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨54, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1304

namespace L1306

/-- Leaf 1306 (`c135`, depth 11), cell 6 position 56. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨56, by decide⟩
  hi := CT755Cell6.leafHi ⟨56, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨56, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1306

namespace L1308

/-- Leaf 1308 (`c135`, depth 9), cell 6 position 58. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨58, by decide⟩
  hi := CT755Cell6.leafHi ⟨58, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨58, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1308

namespace L1309

/-- Leaf 1309 (`c135`, depth 11), cell 6 position 59. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨59, by decide⟩
  hi := CT755Cell6.leafHi ⟨59, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨59, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1309

namespace L1311

/-- Leaf 1311 (`c135`, depth 11), cell 6 position 61. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨61, by decide⟩
  hi := CT755Cell6.leafHi ⟨61, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨61, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1311

namespace L1313

/-- Leaf 1313 (`c135`, depth 9), cell 6 position 63. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨63, by decide⟩
  hi := CT755Cell6.leafHi ⟨63, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨63, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1313

namespace L1314

/-- Leaf 1314 (`c135`, depth 11), cell 6 position 64. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨64, by decide⟩
  hi := CT755Cell6.leafHi ⟨64, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨64, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1314

namespace L1316

/-- Leaf 1316 (`c135`, depth 11), cell 6 position 66. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨66, by decide⟩
  hi := CT755Cell6.leafHi ⟨66, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨66, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1316

namespace L1318

/-- Leaf 1318 (`c135`, depth 9), cell 6 position 68. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨68, by decide⟩
  hi := CT755Cell6.leafHi ⟨68, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨68, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1318

namespace L1319

/-- Leaf 1319 (`c135`, depth 11), cell 6 position 69. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨69, by decide⟩
  hi := CT755Cell6.leafHi ⟨69, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨69, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1319

namespace L1321

/-- Leaf 1321 (`c135`, depth 11), cell 6 position 71. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨71, by decide⟩
  hi := CT755Cell6.leafHi ⟨71, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨71, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1321

namespace L1323

/-- Leaf 1323 (`c135`, depth 6), cell 6 position 73. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨73, by decide⟩
  hi := CT755Cell6.leafHi ⟨73, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3149917 : Int), 319999⟩, ⟨(9510557343 : Int), 639999999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨73, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1323

namespace L1324

/-- Leaf 1324 (`c135`, depth 5), cell 6 position 74. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨74, by decide⟩
  hi := CT755Cell6.leafHi ⟨74, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3149917 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨74, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1324

namespace L1325

/-- Leaf 1325 (`c135`, depth 9), cell 6 position 75. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨75, by decide⟩
  hi := CT755Cell6.leafHi ⟨75, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨75, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1325

namespace L1326

/-- Leaf 1326 (`c135`, depth 11), cell 6 position 76. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨76, by decide⟩
  hi := CT755Cell6.leafHi ⟨76, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨76, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1326

namespace L1328

/-- Leaf 1328 (`c135`, depth 11), cell 6 position 78. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨78, by decide⟩
  hi := CT755Cell6.leafHi ⟨78, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨78, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1328

namespace L1330

/-- Leaf 1330 (`c135`, depth 9), cell 6 position 80. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨80, by decide⟩
  hi := CT755Cell6.leafHi ⟨80, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨80, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1330

namespace L1331

/-- Leaf 1331 (`c135`, depth 11), cell 6 position 81. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨81, by decide⟩
  hi := CT755Cell6.leafHi ⟨81, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨81, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1331

namespace L1333

/-- Leaf 1333 (`c135`, depth 11), cell 6 position 83. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨83, by decide⟩
  hi := CT755Cell6.leafHi ⟨83, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨83, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1333

namespace L1335

/-- Leaf 1335 (`c135`, depth 9), cell 6 position 85. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨85, by decide⟩
  hi := CT755Cell6.leafHi ⟨85, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨85, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1335

namespace L1336

/-- Leaf 1336 (`c135`, depth 11), cell 6 position 86. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨86, by decide⟩
  hi := CT755Cell6.leafHi ⟨86, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨86, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1336

namespace L1338

/-- Leaf 1338 (`c135`, depth 11), cell 6 position 88. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨88, by decide⟩
  hi := CT755Cell6.leafHi ⟨88, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨88, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1338

namespace L1340

/-- Leaf 1340 (`c135`, depth 9), cell 6 position 90. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨90, by decide⟩
  hi := CT755Cell6.leafHi ⟨90, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨90, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1340

namespace L1341

/-- Leaf 1341 (`c135`, depth 11), cell 6 position 91. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨91, by decide⟩
  hi := CT755Cell6.leafHi ⟨91, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨91, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1341

namespace L1343

/-- Leaf 1343 (`c135`, depth 11), cell 6 position 93. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨93, by decide⟩
  hi := CT755Cell6.leafHi ⟨93, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨93, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1343

namespace L1345

/-- Leaf 1345 (`c135`, depth 6), cell 6 position 95. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨95, by decide⟩
  hi := CT755Cell6.leafHi ⟨95, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3149917 : Int), 319999⟩, ⟨(9510557343 : Int), 639999999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨95, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1345

namespace L1346

/-- Leaf 1346 (`c135`, depth 5), cell 6 position 96. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨96, by decide⟩
  hi := CT755Cell6.leafHi ⟨96, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨96, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1346

namespace L1347

/-- Leaf 1347 (`c135`, depth 5), cell 6 position 97. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨97, by decide⟩
  hi := CT755Cell6.leafHi ⟨97, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨97, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1347

namespace L1348

/-- Leaf 1348 (`c135`, depth 5), cell 6 position 98. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨98, by decide⟩
  hi := CT755Cell6.leafHi ⟨98, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨98, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1348

namespace L1349

/-- Leaf 1349 (`c135`, depth 5), cell 6 position 99. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨99, by decide⟩
  hi := CT755Cell6.leafHi ⟨99, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨99, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1349

namespace L1350

/-- Leaf 1350 (`c135`, depth 5), cell 6 position 100. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨100, by decide⟩
  hi := CT755Cell6.leafHi ⟨100, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨100, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1350

namespace L1352

/-- Leaf 1352 (`c135`, depth 9), cell 6 position 102. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨102, by decide⟩
  hi := CT755Cell6.leafHi ⟨102, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨102, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1352

namespace L1353

/-- Leaf 1353 (`c135`, depth 11), cell 6 position 103. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨103, by decide⟩
  hi := CT755Cell6.leafHi ⟨103, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨103, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1353

namespace L1355

/-- Leaf 1355 (`c135`, depth 11), cell 6 position 105. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨105, by decide⟩
  hi := CT755Cell6.leafHi ⟨105, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨105, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1355

namespace L1358

/-- Leaf 1358 (`c135`, depth 6), cell 6 position 108. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨108, by decide⟩
  hi := CT755Cell6.leafHi ⟨108, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(9510557343 : Int), 639999999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨108, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1358

namespace L1359

/-- Leaf 1359 (`c135`, depth 5), cell 6 position 109. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨109, by decide⟩
  hi := CT755Cell6.leafHi ⟨109, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨109, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1359

namespace L1361

/-- Leaf 1361 (`c135`, depth 9), cell 6 position 111. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨111, by decide⟩
  hi := CT755Cell6.leafHi ⟨111, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨111, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1361

namespace L1362

/-- Leaf 1362 (`c135`, depth 11), cell 6 position 112. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨112, by decide⟩
  hi := CT755Cell6.leafHi ⟨112, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨112, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1362

namespace L1364

/-- Leaf 1364 (`c135`, depth 11), cell 6 position 114. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨114, by decide⟩
  hi := CT755Cell6.leafHi ⟨114, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨114, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1364

namespace L1367

/-- Leaf 1367 (`c135`, depth 6), cell 6 position 117. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨117, by decide⟩
  hi := CT755Cell6.leafHi ⟨117, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(9510557343 : Int), 639999999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨117, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1367

namespace L1368

/-- Leaf 1368 (`c135`, depth 5), cell 6 position 118. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨118, by decide⟩
  hi := CT755Cell6.leafHi ⟨118, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨118, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1368

namespace L1369

/-- Leaf 1369 (`c135`, depth 5), cell 6 position 119. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨119, by decide⟩
  hi := CT755Cell6.leafHi ⟨119, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨119, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1369

namespace L1370

/-- Leaf 1370 (`c135`, depth 5), cell 6 position 120. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨120, by decide⟩
  hi := CT755Cell6.leafHi ⟨120, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨120, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1370

namespace L1371

/-- Leaf 1371 (`c135`, depth 5), cell 6 position 121. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨121, by decide⟩
  hi := CT755Cell6.leafHi ⟨121, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨121, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1371

namespace L1372

/-- Leaf 1372 (`c135`, depth 5), cell 6 position 122. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨122, by decide⟩
  hi := CT755Cell6.leafHi ⟨122, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨122, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1372

namespace L1373

/-- Leaf 1373 (`c135`, depth 9), cell 6 position 123. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨123, by decide⟩
  hi := CT755Cell6.leafHi ⟨123, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨123, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1373

namespace L1374

/-- Leaf 1374 (`c135`, depth 11), cell 6 position 124. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨124, by decide⟩
  hi := CT755Cell6.leafHi ⟨124, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨124, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1374

namespace L1376

/-- Leaf 1376 (`c135`, depth 11), cell 6 position 126. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨126, by decide⟩
  hi := CT755Cell6.leafHi ⟨126, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨126, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1376

namespace L1378

/-- Leaf 1378 (`c135`, depth 9), cell 6 position 128. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨128, by decide⟩
  hi := CT755Cell6.leafHi ⟨128, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨128, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1378

namespace L1379

/-- Leaf 1379 (`c135`, depth 11), cell 6 position 129. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨129, by decide⟩
  hi := CT755Cell6.leafHi ⟨129, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨129, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1379

namespace L1381

/-- Leaf 1381 (`c135`, depth 11), cell 6 position 131. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨131, by decide⟩
  hi := CT755Cell6.leafHi ⟨131, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨131, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1381

namespace L1383

/-- Leaf 1383 (`c135`, depth 9), cell 6 position 133. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨133, by decide⟩
  hi := CT755Cell6.leafHi ⟨133, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨133, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1383

namespace L1384

/-- Leaf 1384 (`c135`, depth 11), cell 6 position 134. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨134, by decide⟩
  hi := CT755Cell6.leafHi ⟨134, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨134, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1384

namespace L1386

/-- Leaf 1386 (`c135`, depth 11), cell 6 position 136. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨136, by decide⟩
  hi := CT755Cell6.leafHi ⟨136, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨136, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1386

namespace L1388

/-- Leaf 1388 (`c135`, depth 9), cell 6 position 138. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨138, by decide⟩
  hi := CT755Cell6.leafHi ⟨138, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨138, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1388

namespace L1389

/-- Leaf 1389 (`c135`, depth 11), cell 6 position 139. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨139, by decide⟩
  hi := CT755Cell6.leafHi ⟨139, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨139, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1389

namespace L1391

/-- Leaf 1391 (`c135`, depth 12), cell 6 position 141. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨141, by decide⟩
  hi := CT755Cell6.leafHi ⟨141, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(3624902943 : Int), 255999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 1279999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨141, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1391

namespace L1392

/-- Leaf 1392 (`c135`, depth 11), cell 6 position 142. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨142, by decide⟩
  hi := CT755Cell6.leafHi ⟨142, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨142, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1392

namespace L1394

/-- Leaf 1394 (`c135`, depth 6), cell 6 position 144. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨144, by decide⟩
  hi := CT755Cell6.leafHi ⟨144, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(9510557343 : Int), 639999999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨144, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1394

namespace L1395

/-- Leaf 1395 (`c135`, depth 5), cell 6 position 145. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨145, by decide⟩
  hi := CT755Cell6.leafHi ⟨145, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(4605845343 : Int), 319999999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 319999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨145, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1395

namespace L1396

/-- Leaf 1396 (`c135`, depth 9), cell 6 position 146. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨146, by decide⟩
  hi := CT755Cell6.leafHi ⟨146, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨146, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1396

namespace L1397

/-- Leaf 1397 (`c135`, depth 11), cell 6 position 147. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨147, by decide⟩
  hi := CT755Cell6.leafHi ⟨147, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨147, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1397

namespace L1399

/-- Leaf 1399 (`c135`, depth 11), cell 6 position 149. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨149, by decide⟩
  hi := CT755Cell6.leafHi ⟨149, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨149, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1399

namespace L1401

/-- Leaf 1401 (`c135`, depth 9), cell 6 position 151. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨151, by decide⟩
  hi := CT755Cell6.leafHi ⟨151, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨151, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1401

namespace L1402

/-- Leaf 1402 (`c135`, depth 11), cell 6 position 152. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨152, by decide⟩
  hi := CT755Cell6.leafHi ⟨152, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨152, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1402

namespace L1404

/-- Leaf 1404 (`c135`, depth 11), cell 6 position 154. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨154, by decide⟩
  hi := CT755Cell6.leafHi ⟨154, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨154, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1404

namespace L1406

/-- Leaf 1406 (`c135`, depth 9), cell 6 position 156. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨156, by decide⟩
  hi := CT755Cell6.leafHi ⟨156, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨156, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1406

namespace L1407

/-- Leaf 1407 (`c135`, depth 11), cell 6 position 157. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨157, by decide⟩
  hi := CT755Cell6.leafHi ⟨157, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨157, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1407

namespace L1409

/-- Leaf 1409 (`c135`, depth 11), cell 6 position 159. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨159, by decide⟩
  hi := CT755Cell6.leafHi ⟨159, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨159, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1409

namespace L1411

/-- Leaf 1411 (`c135`, depth 9), cell 6 position 161. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨161, by decide⟩
  hi := CT755Cell6.leafHi ⟨161, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨161, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1411

namespace L1412

/-- Leaf 1412 (`c135`, depth 11), cell 6 position 162. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨162, by decide⟩
  hi := CT755Cell6.leafHi ⟨162, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨162, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1412

namespace L1414

/-- Leaf 1414 (`c135`, depth 11), cell 6 position 164. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨164, by decide⟩
  hi := CT755Cell6.leafHi ⟨164, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(8912824029 : Int), 639999999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨164, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1414

namespace L1416

/-- Leaf 1416 (`c135`, depth 6), cell 6 position 166. -/
def p : Pc135 where
  lo := CT755Cell6.leafLo ⟨166, by decide⟩
  hi := CT755Cell6.leafHi ⟨166, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(3651287 : Int), 319999⟩, ⟨(9510557343 : Int), 639999999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 63999⟩, ⟨(298866657 : Int), 639999999⟩, ⟨(50137 : Int), 63999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell6.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell6.leafB ⟨166, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1416

namespace L1418

/-- Leaf 1418 (`c135`, depth 7), cell 7 position 1. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨1, by decide⟩
  hi := CT755Cell7.leafHi ⟨1, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(135071477 : Int), 12799999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(6367399 : Int), 12799999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨1, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1418

namespace L1419

/-- Leaf 1419 (`c135`, depth 7), cell 7 position 2. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨2, by decide⟩
  hi := CT755Cell7.leafHi ⟨2, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(135071477 : Int), 12799999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(6367399 : Int), 12799999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨2, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1419

namespace L1420

/-- Leaf 1420 (`c135`, depth 6), cell 7 position 3. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨3, by decide⟩
  hi := CT755Cell7.leafHi ⟨3, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(135071477 : Int), 12799999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(6367399 : Int), 12799999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨3, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1420

namespace L1423

/-- Leaf 1423 (`c135`, depth 9), cell 7 position 6. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨6, by decide⟩
  hi := CT755Cell7.leafHi ⟨6, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(135071477 : Int), 12799999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(6367399 : Int), 12799999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨6, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1423

namespace L1427

/-- Leaf 1427 (`c135`, depth 12), cell 7 position 10. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨10, by decide⟩
  hi := CT755Cell7.leafHi ⟨10, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(16215398029 : Int), 1279999999⟩, ⟨(276510353 : Int), 25599999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(6367399 : Int), 25599999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨10, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1427

namespace L1430

/-- Leaf 1430 (`c135`, depth 12), cell 7 position 13. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨13, by decide⟩
  hi := CT755Cell7.leafHi ⟨13, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(16215398029 : Int), 1279999999⟩, ⟨(276510353 : Int), 25599999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(6367399 : Int), 25599999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨13, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1430

namespace L1431

/-- Leaf 1431 (`c135`, depth 9), cell 7 position 14. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨14, by decide⟩
  hi := CT755Cell7.leafHi ⟨14, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(135071477 : Int), 12799999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(6367399 : Int), 12799999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨14, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1431

namespace L1436

/-- Leaf 1436 (`c135`, depth 12), cell 7 position 19. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨19, by decide⟩
  hi := CT755Cell7.leafHi ⟨19, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(16215398029 : Int), 1279999999⟩, ⟨(276510353 : Int), 25599999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(6367399 : Int), 25599999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨19, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1436

namespace L1437

/-- Leaf 1437 (`c135`, depth 13), cell 7 position 20. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨20, by decide⟩
  hi := CT755Cell7.leafHi ⟨20, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15810391343 : Int), 1279999999⟩, ⟨(276510353 : Int), 25599999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(6367399 : Int), 25599999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨20, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1437

namespace L1439

/-- Leaf 1439 (`c135`, depth 12), cell 7 position 22. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨22, by decide⟩
  hi := CT755Cell7.leafHi ⟨22, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(16215398029 : Int), 1279999999⟩, ⟨(276510353 : Int), 25599999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(6367399 : Int), 25599999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨22, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1439

namespace L1445

/-- Leaf 1445 (`c135`, depth 7), cell 7 position 28. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨28, by decide⟩
  hi := CT755Cell7.leafHi ⟨28, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(135071477 : Int), 12799999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(6367399 : Int), 12799999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨28, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1445

namespace L1446

/-- Leaf 1446 (`c135`, depth 9), cell 7 position 29. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨29, by decide⟩
  hi := CT755Cell7.leafHi ⟨29, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(135071477 : Int), 12799999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(6367399 : Int), 12799999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨29, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1446

namespace L1450

/-- Leaf 1450 (`c135`, depth 12), cell 7 position 33. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨33, by decide⟩
  hi := CT755Cell7.leafHi ⟨33, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(17025411401 : Int), 1279999999⟩, ⟨(276510353 : Int), 25599999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(6367399 : Int), 25599999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨33, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1450

namespace L1451

/-- Leaf 1451 (`c135`, depth 9), cell 7 position 34. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨34, by decide⟩
  hi := CT755Cell7.leafHi ⟨34, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(135071477 : Int), 12799999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(6367399 : Int), 12799999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨34, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1451

namespace L1455

/-- Leaf 1455 (`c135`, depth 7), cell 7 position 38. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨38, by decide⟩
  hi := CT755Cell7.leafHi ⟨38, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(135071477 : Int), 12799999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(6367399 : Int), 12799999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨38, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1455

namespace L1456

/-- Leaf 1456 (`c135`, depth 7), cell 7 position 39. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨39, by decide⟩
  hi := CT755Cell7.leafHi ⟨39, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(135071477 : Int), 12799999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(6367399 : Int), 12799999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨39, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1456

namespace L1457

/-- Leaf 1457 (`c135`, depth 6), cell 7 position 40. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨40, by decide⟩
  hi := CT755Cell7.leafHi ⟨40, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(135071477 : Int), 12799999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(6367399 : Int), 12799999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨40, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1457

namespace L1460

/-- Leaf 1460 (`c135`, depth 9), cell 7 position 43. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨43, by decide⟩
  hi := CT755Cell7.leafHi ⟨43, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(135071477 : Int), 12799999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(6367399 : Int), 12799999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨43, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1460

namespace L1462

/-- Leaf 1462 (`c135`, depth 9), cell 7 position 45. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨45, by decide⟩
  hi := CT755Cell7.leafHi ⟨45, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(135071477 : Int), 12799999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(6367399 : Int), 12799999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨45, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1462

namespace L1468

/-- Leaf 1468 (`c135`, depth 7), cell 7 position 51. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨51, by decide⟩
  hi := CT755Cell7.leafHi ⟨51, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(135071477 : Int), 12799999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(6367399 : Int), 12799999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨51, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1468

namespace L1469

/-- Leaf 1469 (`c135`, depth 9), cell 7 position 52. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨52, by decide⟩
  hi := CT755Cell7.leafHi ⟨52, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(135071477 : Int), 12799999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(6367399 : Int), 12799999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨52, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1469

namespace L1471

/-- Leaf 1471 (`c135`, depth 9), cell 7 position 54. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨54, by decide⟩
  hi := CT755Cell7.leafHi ⟨54, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8411454029 : Int), 639999999⟩, ⟨(135071477 : Int), 12799999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(6367399 : Int), 12799999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨54, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1471

namespace L1475

/-- Leaf 1475 (`c135`, depth 9), cell 7 position 58. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨58, by decide⟩
  hi := CT755Cell7.leafHi ⟨58, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(8006447343 : Int), 639999999⟩, ⟨(135071477 : Int), 12799999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(202503343 : Int), 639999999⟩, ⟨(6367399 : Int), 12799999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨58, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1475

namespace L1478

/-- Leaf 1478 (`c135`, depth 12), cell 7 position 61. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨61, by decide⟩
  hi := CT755Cell7.leafHi ⟨61, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(16215398029 : Int), 1279999999⟩, ⟨(276510353 : Int), 25599999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(6367399 : Int), 25599999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨61, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1478

namespace L1479

/-- Leaf 1479 (`c135`, depth 13), cell 7 position 62. -/
def p : Pc135 where
  lo := CT755Cell7.leafLo ⟨62, by decide⟩
  hi := CT755Cell7.leafHi ⟨62, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15810391343 : Int), 1279999999⟩, ⟨(276510353 : Int), 25599999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(202503343 : Int), 1279999999⟩, ⟨(6367399 : Int), 25599999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell7.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell7.leafB ⟨62, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L1479

end

end P2Lc135B3
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
