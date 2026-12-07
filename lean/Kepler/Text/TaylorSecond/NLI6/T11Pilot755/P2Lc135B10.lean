/-
P2Lc135B10 — lane `t11-222-land-w1` (2026-12-06).

Branch `c135` leaf batch 10: 100 leaves (global indices 5037–6457),
cells [26, 31, 32, 33, 35].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT26
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT31
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT32
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT33
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT35

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Lc135B10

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

namespace L5037

/-- Leaf 5037 (`c135`, depth 10), cell 26 position 418. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨418, by decide⟩
  hi := CT755Cell26.leafHi ⟨418, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell26.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell26.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell26.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell26.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨418, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5037

namespace L5043

/-- Leaf 5043 (`c135`, depth 8), cell 26 position 424. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨424, by decide⟩
  hi := CT755Cell26.leafHi ⟨424, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell26.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell26.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell26.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell26.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨424, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5043

namespace L5049

/-- Leaf 5049 (`c135`, depth 10), cell 26 position 430. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨430, by decide⟩
  hi := CT755Cell26.leafHi ⟨430, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell26.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell26.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell26.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell26.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨430, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5049

namespace L5057

/-- Leaf 5057 (`c135`, depth 10), cell 26 position 438. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨438, by decide⟩
  hi := CT755Cell26.leafHi ⟨438, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell26.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell26.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell26.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell26.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨438, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5057

namespace L5682

/-- Leaf 5682 (`c135`, depth 9), cell 31 position 31. -/
def p : Pc135 where
  lo := CT755Cell31.leafLo ⟨31, by decide⟩
  hi := CT755Cell31.leafHi ⟨31, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell31.leafB ⟨31, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5682

namespace L5684

/-- Leaf 5684 (`c135`, depth 9), cell 31 position 33. -/
def p : Pc135 where
  lo := CT755Cell31.leafLo ⟨33, by decide⟩
  hi := CT755Cell31.leafHi ⟨33, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell31.leafB ⟨33, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5684

namespace L5689

/-- Leaf 5689 (`c135`, depth 9), cell 31 position 38. -/
def p : Pc135 where
  lo := CT755Cell31.leafLo ⟨38, by decide⟩
  hi := CT755Cell31.leafHi ⟨38, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell31.leafB ⟨38, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5689

namespace L5691

/-- Leaf 5691 (`c135`, depth 9), cell 31 position 40. -/
def p : Pc135 where
  lo := CT755Cell31.leafLo ⟨40, by decide⟩
  hi := CT755Cell31.leafHi ⟨40, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell31.leafB ⟨40, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5691

namespace L5707

/-- Leaf 5707 (`c135`, depth 9), cell 31 position 56. -/
def p : Pc135 where
  lo := CT755Cell31.leafLo ⟨56, by decide⟩
  hi := CT755Cell31.leafHi ⟨56, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell31.leafB ⟨56, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5707

namespace L5715

/-- Leaf 5715 (`c135`, depth 9), cell 31 position 64. -/
def p : Pc135 where
  lo := CT755Cell31.leafLo ⟨64, by decide⟩
  hi := CT755Cell31.leafHi ⟨64, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell31.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell31.leafB ⟨64, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5715

namespace L5792

/-- Leaf 5792 (`c135`, depth 9), cell 32 position 54. -/
def p : Pc135 where
  lo := CT755Cell32.leafLo ⟨54, by decide⟩
  hi := CT755Cell32.leafHi ⟨54, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨54, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5792

namespace L5794

/-- Leaf 5794 (`c135`, depth 9), cell 32 position 56. -/
def p : Pc135 where
  lo := CT755Cell32.leafLo ⟨56, by decide⟩
  hi := CT755Cell32.leafHi ⟨56, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨56, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5794

namespace L5801

/-- Leaf 5801 (`c135`, depth 9), cell 32 position 63. -/
def p : Pc135 where
  lo := CT755Cell32.leafLo ⟨63, by decide⟩
  hi := CT755Cell32.leafHi ⟨63, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨63, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5801

namespace L5803

/-- Leaf 5803 (`c135`, depth 9), cell 32 position 65. -/
def p : Pc135 where
  lo := CT755Cell32.leafLo ⟨65, by decide⟩
  hi := CT755Cell32.leafHi ⟨65, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨65, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5803

namespace L5827

/-- Leaf 5827 (`c135`, depth 9), cell 32 position 89. -/
def p : Pc135 where
  lo := CT755Cell32.leafLo ⟨89, by decide⟩
  hi := CT755Cell32.leafHi ⟨89, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨89, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5827

namespace L5838

/-- Leaf 5838 (`c135`, depth 9), cell 32 position 100. -/
def p : Pc135 where
  lo := CT755Cell32.leafLo ⟨100, by decide⟩
  hi := CT755Cell32.leafHi ⟨100, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨100, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5838

namespace L5857

/-- Leaf 5857 (`c135`, depth 9), cell 32 position 119. -/
def p : Pc135 where
  lo := CT755Cell32.leafLo ⟨119, by decide⟩
  hi := CT755Cell32.leafHi ⟨119, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨119, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5857

namespace L5861

/-- Leaf 5861 (`c135`, depth 9), cell 32 position 123. -/
def p : Pc135 where
  lo := CT755Cell32.leafLo ⟨123, by decide⟩
  hi := CT755Cell32.leafHi ⟨123, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨123, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5861

namespace L5863

/-- Leaf 5863 (`c135`, depth 9), cell 32 position 125. -/
def p : Pc135 where
  lo := CT755Cell32.leafLo ⟨125, by decide⟩
  hi := CT755Cell32.leafHi ⟨125, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell32.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨125, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5863

namespace L5883

/-- Leaf 5883 (`c135`, depth 9), cell 33 position 2. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨2, by decide⟩
  hi := CT755Cell33.leafHi ⟨2, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨2, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5883

namespace L5886

/-- Leaf 5886 (`c135`, depth 9), cell 33 position 5. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨5, by decide⟩
  hi := CT755Cell33.leafHi ⟨5, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨5, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5886

namespace L5890

/-- Leaf 5890 (`c135`, depth 9), cell 33 position 9. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨9, by decide⟩
  hi := CT755Cell33.leafHi ⟨9, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨9, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5890

namespace L5892

/-- Leaf 5892 (`c135`, depth 9), cell 33 position 11. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨11, by decide⟩
  hi := CT755Cell33.leafHi ⟨11, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨11, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5892

namespace L5899

/-- Leaf 5899 (`c135`, depth 9), cell 33 position 18. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨18, by decide⟩
  hi := CT755Cell33.leafHi ⟨18, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨18, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5899

namespace L5901

/-- Leaf 5901 (`c135`, depth 9), cell 33 position 20. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨20, by decide⟩
  hi := CT755Cell33.leafHi ⟨20, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨20, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5901

namespace L5907

/-- Leaf 5907 (`c135`, depth 9), cell 33 position 26. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨26, by decide⟩
  hi := CT755Cell33.leafHi ⟨26, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨26, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5907

namespace L5909

/-- Leaf 5909 (`c135`, depth 9), cell 33 position 28. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨28, by decide⟩
  hi := CT755Cell33.leafHi ⟨28, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨28, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5909

namespace L5916

/-- Leaf 5916 (`c135`, depth 7), cell 33 position 35. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨35, by decide⟩
  hi := CT755Cell33.leafHi ⟨35, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨35, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5916

namespace L5918

/-- Leaf 5918 (`c135`, depth 9), cell 33 position 37. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨37, by decide⟩
  hi := CT755Cell33.leafHi ⟨37, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨37, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5918

namespace L5920

/-- Leaf 5920 (`c135`, depth 9), cell 33 position 39. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨39, by decide⟩
  hi := CT755Cell33.leafHi ⟨39, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨39, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5920

namespace L5921

/-- Leaf 5921 (`c135`, depth 7), cell 33 position 40. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨40, by decide⟩
  hi := CT755Cell33.leafHi ⟨40, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨40, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5921

namespace L5925

/-- Leaf 5925 (`c135`, depth 9), cell 33 position 44. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨44, by decide⟩
  hi := CT755Cell33.leafHi ⟨44, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨44, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5925

namespace L5927

/-- Leaf 5927 (`c135`, depth 9), cell 33 position 46. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨46, by decide⟩
  hi := CT755Cell33.leafHi ⟨46, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨46, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5927

namespace L5932

/-- Leaf 5932 (`c135`, depth 7), cell 33 position 51. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨51, by decide⟩
  hi := CT755Cell33.leafHi ⟨51, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨51, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5932

namespace L5935

/-- Leaf 5935 (`c135`, depth 9), cell 33 position 54. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨54, by decide⟩
  hi := CT755Cell33.leafHi ⟨54, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨54, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5935

namespace L5938

/-- Leaf 5938 (`c135`, depth 9), cell 33 position 57. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨57, by decide⟩
  hi := CT755Cell33.leafHi ⟨57, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨57, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5938

namespace L5939

/-- Leaf 5939 (`c135`, depth 7), cell 33 position 58. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨58, by decide⟩
  hi := CT755Cell33.leafHi ⟨58, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨58, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5939

namespace L5941

/-- Leaf 5941 (`c135`, depth 9), cell 33 position 60. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨60, by decide⟩
  hi := CT755Cell33.leafHi ⟨60, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨60, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5941

namespace L5943

/-- Leaf 5943 (`c135`, depth 9), cell 33 position 62. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨62, by decide⟩
  hi := CT755Cell33.leafHi ⟨62, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨62, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5943

namespace L5945

/-- Leaf 5945 (`c135`, depth 9), cell 33 position 64. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨64, by decide⟩
  hi := CT755Cell33.leafHi ⟨64, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨64, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5945

namespace L5947

/-- Leaf 5947 (`c135`, depth 9), cell 33 position 66. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨66, by decide⟩
  hi := CT755Cell33.leafHi ⟨66, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨66, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5947

namespace L5953

/-- Leaf 5953 (`c135`, depth 11), cell 33 position 72. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨72, by decide⟩
  hi := CT755Cell33.leafHi ⟨72, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨72, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5953

namespace L5955

/-- Leaf 5955 (`c135`, depth 9), cell 33 position 74. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨74, by decide⟩
  hi := CT755Cell33.leafHi ⟨74, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨74, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5955

namespace L5956

/-- Leaf 5956 (`c135`, depth 11), cell 33 position 75. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨75, by decide⟩
  hi := CT755Cell33.leafHi ⟨75, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨75, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5956

namespace L5958

/-- Leaf 5958 (`c135`, depth 11), cell 33 position 77. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨77, by decide⟩
  hi := CT755Cell33.leafHi ⟨77, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨77, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5958

namespace L5960

/-- Leaf 5960 (`c135`, depth 9), cell 33 position 79. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨79, by decide⟩
  hi := CT755Cell33.leafHi ⟨79, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨79, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5960

namespace L5964

/-- Leaf 5964 (`c135`, depth 9), cell 33 position 83. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨83, by decide⟩
  hi := CT755Cell33.leafHi ⟨83, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨83, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5964

namespace L5966

/-- Leaf 5966 (`c135`, depth 9), cell 33 position 85. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨85, by decide⟩
  hi := CT755Cell33.leafHi ⟨85, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨85, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5966

namespace L5974

/-- Leaf 5974 (`c135`, depth 9), cell 33 position 93. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨93, by decide⟩
  hi := CT755Cell33.leafHi ⟨93, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨93, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5974

namespace L5976

/-- Leaf 5976 (`c135`, depth 9), cell 33 position 95. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨95, by decide⟩
  hi := CT755Cell33.leafHi ⟨95, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨95, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5976

namespace L5984

/-- Leaf 5984 (`c135`, depth 9), cell 33 position 103. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨103, by decide⟩
  hi := CT755Cell33.leafHi ⟨103, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨103, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5984

namespace L5986

/-- Leaf 5986 (`c135`, depth 9), cell 33 position 105. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨105, by decide⟩
  hi := CT755Cell33.leafHi ⟨105, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨105, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5986

namespace L5996

/-- Leaf 5996 (`c135`, depth 7), cell 33 position 115. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨115, by decide⟩
  hi := CT755Cell33.leafHi ⟨115, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨115, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5996

namespace L5998

/-- Leaf 5998 (`c135`, depth 9), cell 33 position 117. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨117, by decide⟩
  hi := CT755Cell33.leafHi ⟨117, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨117, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5998

namespace L6000

/-- Leaf 6000 (`c135`, depth 9), cell 33 position 119. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨119, by decide⟩
  hi := CT755Cell33.leafHi ⟨119, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨119, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6000

namespace L6001

/-- Leaf 6001 (`c135`, depth 7), cell 33 position 120. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨120, by decide⟩
  hi := CT755Cell33.leafHi ⟨120, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨120, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6001

namespace L6005

/-- Leaf 6005 (`c135`, depth 9), cell 33 position 124. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨124, by decide⟩
  hi := CT755Cell33.leafHi ⟨124, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨124, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6005

namespace L6007

/-- Leaf 6007 (`c135`, depth 9), cell 33 position 126. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨126, by decide⟩
  hi := CT755Cell33.leafHi ⟨126, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨126, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6007

namespace L6012

/-- Leaf 6012 (`c135`, depth 7), cell 33 position 131. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨131, by decide⟩
  hi := CT755Cell33.leafHi ⟨131, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨131, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6012

namespace L6016

/-- Leaf 6016 (`c135`, depth 9), cell 33 position 135. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨135, by decide⟩
  hi := CT755Cell33.leafHi ⟨135, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨135, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6016

namespace L6020

/-- Leaf 6020 (`c135`, depth 9), cell 33 position 139. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨139, by decide⟩
  hi := CT755Cell33.leafHi ⟨139, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨139, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6020

namespace L6021

/-- Leaf 6021 (`c135`, depth 7), cell 33 position 140. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨140, by decide⟩
  hi := CT755Cell33.leafHi ⟨140, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨140, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6021

namespace L6023

/-- Leaf 6023 (`c135`, depth 9), cell 33 position 142. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨142, by decide⟩
  hi := CT755Cell33.leafHi ⟨142, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨142, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6023

namespace L6025

/-- Leaf 6025 (`c135`, depth 9), cell 33 position 144. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨144, by decide⟩
  hi := CT755Cell33.leafHi ⟨144, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨144, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6025

namespace L6028

/-- Leaf 6028 (`c135`, depth 9), cell 33 position 147. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨147, by decide⟩
  hi := CT755Cell33.leafHi ⟨147, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨147, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6028

namespace L6030

/-- Leaf 6030 (`c135`, depth 11), cell 33 position 149. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨149, by decide⟩
  hi := CT755Cell33.leafHi ⟨149, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨149, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6030

namespace L6032

/-- Leaf 6032 (`c135`, depth 9), cell 33 position 151. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨151, by decide⟩
  hi := CT755Cell33.leafHi ⟨151, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨151, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6032

namespace L6036

/-- Leaf 6036 (`c135`, depth 9), cell 33 position 155. -/
def p : Pc135 where
  lo := CT755Cell33.leafLo ⟨155, by decide⟩
  hi := CT755Cell33.leafHi ⟨155, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell33.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨155, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6036

namespace L6299

/-- Leaf 6299 (`c135`, depth 7), cell 35 position 4. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨4, by decide⟩
  hi := CT755Cell35.leafHi ⟨4, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨4, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6299

namespace L6304

/-- Leaf 6304 (`c135`, depth 7), cell 35 position 9. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨9, by decide⟩
  hi := CT755Cell35.leafHi ⟨9, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨9, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6304

namespace L6317

/-- Leaf 6317 (`c135`, depth 9), cell 35 position 22. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨22, by decide⟩
  hi := CT755Cell35.leafHi ⟨22, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨22, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6317

namespace L6319

/-- Leaf 6319 (`c135`, depth 9), cell 35 position 24. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨24, by decide⟩
  hi := CT755Cell35.leafHi ⟨24, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨24, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6319

namespace L6321

/-- Leaf 6321 (`c135`, depth 7), cell 35 position 26. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨26, by decide⟩
  hi := CT755Cell35.leafHi ⟨26, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨26, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6321

namespace L6322

/-- Leaf 6322 (`c135`, depth 9), cell 35 position 27. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨27, by decide⟩
  hi := CT755Cell35.leafHi ⟨27, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨27, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6322

namespace L6324

/-- Leaf 6324 (`c135`, depth 9), cell 35 position 29. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨29, by decide⟩
  hi := CT755Cell35.leafHi ⟨29, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨29, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6324

namespace L6326

/-- Leaf 6326 (`c135`, depth 7), cell 35 position 31. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨31, by decide⟩
  hi := CT755Cell35.leafHi ⟨31, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨31, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6326

namespace L6371

/-- Leaf 6371 (`c135`, depth 7), cell 35 position 76. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨76, by decide⟩
  hi := CT755Cell35.leafHi ⟨76, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨76, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6371

namespace L6373

/-- Leaf 6373 (`c135`, depth 7), cell 35 position 78. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨78, by decide⟩
  hi := CT755Cell35.leafHi ⟨78, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨78, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6373

namespace L6409

/-- Leaf 6409 (`c135`, depth 5), cell 35 position 114. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨114, by decide⟩
  hi := CT755Cell35.leafHi ⟨114, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨114, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6409

namespace L6413

/-- Leaf 6413 (`c135`, depth 7), cell 35 position 118. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨118, by decide⟩
  hi := CT755Cell35.leafHi ⟨118, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨118, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6413

namespace L6417

/-- Leaf 6417 (`c135`, depth 7), cell 35 position 122. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨122, by decide⟩
  hi := CT755Cell35.leafHi ⟨122, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨122, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6417

namespace L6418

/-- Leaf 6418 (`c135`, depth 5), cell 35 position 123. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨123, by decide⟩
  hi := CT755Cell35.leafHi ⟨123, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨123, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6418

namespace L6420

/-- Leaf 6420 (`c135`, depth 9), cell 35 position 125. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨125, by decide⟩
  hi := CT755Cell35.leafHi ⟨125, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨125, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6420

namespace L6422

/-- Leaf 6422 (`c135`, depth 7), cell 35 position 127. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨127, by decide⟩
  hi := CT755Cell35.leafHi ⟨127, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨127, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6422

namespace L6423

/-- Leaf 6423 (`c135`, depth 9), cell 35 position 128. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨128, by decide⟩
  hi := CT755Cell35.leafHi ⟨128, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨128, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6423

namespace L6425

/-- Leaf 6425 (`c135`, depth 9), cell 35 position 130. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨130, by decide⟩
  hi := CT755Cell35.leafHi ⟨130, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨130, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6425

namespace L6427

/-- Leaf 6427 (`c135`, depth 7), cell 35 position 132. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨132, by decide⟩
  hi := CT755Cell35.leafHi ⟨132, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨132, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6427

namespace L6428

/-- Leaf 6428 (`c135`, depth 9), cell 35 position 133. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨133, by decide⟩
  hi := CT755Cell35.leafHi ⟨133, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨133, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6428

namespace L6430

/-- Leaf 6430 (`c135`, depth 9), cell 35 position 135. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨135, by decide⟩
  hi := CT755Cell35.leafHi ⟨135, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨135, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6430

namespace L6432

/-- Leaf 6432 (`c135`, depth 7), cell 35 position 137. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨137, by decide⟩
  hi := CT755Cell35.leafHi ⟨137, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨137, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6432

namespace L6433

/-- Leaf 6433 (`c135`, depth 9), cell 35 position 138. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨138, by decide⟩
  hi := CT755Cell35.leafHi ⟨138, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨138, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6433

namespace L6435

/-- Leaf 6435 (`c135`, depth 9), cell 35 position 140. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨140, by decide⟩
  hi := CT755Cell35.leafHi ⟨140, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨140, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6435

namespace L6438

/-- Leaf 6438 (`c135`, depth 7), cell 35 position 143. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨143, by decide⟩
  hi := CT755Cell35.leafHi ⟨143, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨143, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6438

namespace L6442

/-- Leaf 6442 (`c135`, depth 9), cell 35 position 147. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨147, by decide⟩
  hi := CT755Cell35.leafHi ⟨147, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨147, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6442

namespace L6444

/-- Leaf 6444 (`c135`, depth 9), cell 35 position 149. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨149, by decide⟩
  hi := CT755Cell35.leafHi ⟨149, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨149, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6444

namespace L6449

/-- Leaf 6449 (`c135`, depth 9), cell 35 position 154. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨154, by decide⟩
  hi := CT755Cell35.leafHi ⟨154, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨154, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6449

namespace L6451

/-- Leaf 6451 (`c135`, depth 9), cell 35 position 156. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨156, by decide⟩
  hi := CT755Cell35.leafHi ⟨156, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨156, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6451

namespace L6454

/-- Leaf 6454 (`c135`, depth 9), cell 35 position 159. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨159, by decide⟩
  hi := CT755Cell35.leafHi ⟨159, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨159, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6454

namespace L6456

/-- Leaf 6456 (`c135`, depth 7), cell 35 position 161. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨161, by decide⟩
  hi := CT755Cell35.leafHi ⟨161, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨161, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6456

namespace L6457

/-- Leaf 6457 (`c135`, depth 9), cell 35 position 162. -/
def p : Pc135 where
  lo := CT755Cell35.leafLo ⟨162, by decide⟩
  hi := CT755Cell35.leafHi ⟨162, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell35.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨162, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L6457

end

end P2Lc135B10
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
