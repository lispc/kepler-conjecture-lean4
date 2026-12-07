/-
P2Lc135B12 — lane `t11-222-land-w1` (2026-12-06).

Branch `c135` leaf batch 12: 100 leaves (global indices 7124–7618),
cells [40, 41, 42, 43].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT40
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT41
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT42
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT43

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Lc135B12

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

namespace L7124

/-- Leaf 7124 (`c135`, depth 9), cell 40 position 116. -/
def p : Pc135 where
  lo := CT755Cell40.leafLo ⟨116, by decide⟩
  hi := CT755Cell40.leafHi ⟨116, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell40.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell40.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell40.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell40.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨116, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7124

namespace L7126

/-- Leaf 7126 (`c135`, depth 9), cell 40 position 118. -/
def p : Pc135 where
  lo := CT755Cell40.leafLo ⟨118, by decide⟩
  hi := CT755Cell40.leafHi ⟨118, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell40.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell40.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell40.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell40.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨118, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7126

namespace L7209

/-- Leaf 7209 (`c135`, depth 10), cell 41 position 32. -/
def p : Pc135 where
  lo := CT755Cell41.leafLo ⟨32, by decide⟩
  hi := CT755Cell41.leafHi ⟨32, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell41.leafB ⟨32, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7209

namespace L7214

/-- Leaf 7214 (`c135`, depth 10), cell 41 position 37. -/
def p : Pc135 where
  lo := CT755Cell41.leafLo ⟨37, by decide⟩
  hi := CT755Cell41.leafHi ⟨37, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell41.leafB ⟨37, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7214

namespace L7261

/-- Leaf 7261 (`c135`, depth 10), cell 41 position 84. -/
def p : Pc135 where
  lo := CT755Cell41.leafLo ⟨84, by decide⟩
  hi := CT755Cell41.leafHi ⟨84, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell41.leafB ⟨84, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7261

namespace L7263

/-- Leaf 7263 (`c135`, depth 10), cell 41 position 86. -/
def p : Pc135 where
  lo := CT755Cell41.leafLo ⟨86, by decide⟩
  hi := CT755Cell41.leafHi ⟨86, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell41.leafB ⟨86, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7263

namespace L7269

/-- Leaf 7269 (`c135`, depth 10), cell 41 position 92. -/
def p : Pc135 where
  lo := CT755Cell41.leafLo ⟨92, by decide⟩
  hi := CT755Cell41.leafHi ⟨92, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell41.leafB ⟨92, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7269

namespace L7271

/-- Leaf 7271 (`c135`, depth 10), cell 41 position 94. -/
def p : Pc135 where
  lo := CT755Cell41.leafLo ⟨94, by decide⟩
  hi := CT755Cell41.leafHi ⟨94, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell41.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell41.leafB ⟨94, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7271

namespace L7285

/-- Leaf 7285 (`c135`, depth 9), cell 42 position 1. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨1, by decide⟩
  hi := CT755Cell42.leafHi ⟨1, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨1, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7285

namespace L7288

/-- Leaf 7288 (`c135`, depth 7), cell 42 position 4. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨4, by decide⟩
  hi := CT755Cell42.leafHi ⟨4, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨4, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7288

namespace L7298

/-- Leaf 7298 (`c135`, depth 9), cell 42 position 14. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨14, by decide⟩
  hi := CT755Cell42.leafHi ⟨14, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨14, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7298

namespace L7300

/-- Leaf 7300 (`c135`, depth 7), cell 42 position 16. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨16, by decide⟩
  hi := CT755Cell42.leafHi ⟨16, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨16, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7300

namespace L7316

/-- Leaf 7316 (`c135`, depth 9), cell 42 position 32. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨32, by decide⟩
  hi := CT755Cell42.leafHi ⟨32, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨32, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7316

namespace L7319

/-- Leaf 7319 (`c135`, depth 9), cell 42 position 35. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨35, by decide⟩
  hi := CT755Cell42.leafHi ⟨35, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨35, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7319

namespace L7322

/-- Leaf 7322 (`c135`, depth 7), cell 42 position 38. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨38, by decide⟩
  hi := CT755Cell42.leafHi ⟨38, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨38, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7322

namespace L7323

/-- Leaf 7323 (`c135`, depth 9), cell 42 position 39. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨39, by decide⟩
  hi := CT755Cell42.leafHi ⟨39, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨39, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7323

namespace L7326

/-- Leaf 7326 (`c135`, depth 9), cell 42 position 42. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨42, by decide⟩
  hi := CT755Cell42.leafHi ⟨42, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨42, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7326

namespace L7330

/-- Leaf 7330 (`c135`, depth 7), cell 42 position 46. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨46, by decide⟩
  hi := CT755Cell42.leafHi ⟨46, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨46, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7330

namespace L7351

/-- Leaf 7351 (`c135`, depth 9), cell 42 position 67. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨67, by decide⟩
  hi := CT755Cell42.leafHi ⟨67, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨67, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7351

namespace L7353

/-- Leaf 7353 (`c135`, depth 9), cell 42 position 69. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨69, by decide⟩
  hi := CT755Cell42.leafHi ⟨69, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨69, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7353

namespace L7355

/-- Leaf 7355 (`c135`, depth 7), cell 42 position 71. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨71, by decide⟩
  hi := CT755Cell42.leafHi ⟨71, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨71, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7355

namespace L7356

/-- Leaf 7356 (`c135`, depth 9), cell 42 position 72. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨72, by decide⟩
  hi := CT755Cell42.leafHi ⟨72, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨72, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7356

namespace L7358

/-- Leaf 7358 (`c135`, depth 9), cell 42 position 74. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨74, by decide⟩
  hi := CT755Cell42.leafHi ⟨74, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨74, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7358

namespace L7360

/-- Leaf 7360 (`c135`, depth 7), cell 42 position 76. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨76, by decide⟩
  hi := CT755Cell42.leafHi ⟨76, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨76, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7360

namespace L7399

/-- Leaf 7399 (`c135`, depth 5), cell 42 position 115. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨115, by decide⟩
  hi := CT755Cell42.leafHi ⟨115, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨115, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7399

namespace L7401

/-- Leaf 7401 (`c135`, depth 9), cell 42 position 117. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨117, by decide⟩
  hi := CT755Cell42.leafHi ⟨117, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨117, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7401

namespace L7403

/-- Leaf 7403 (`c135`, depth 7), cell 42 position 119. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨119, by decide⟩
  hi := CT755Cell42.leafHi ⟨119, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨119, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7403

namespace L7405

/-- Leaf 7405 (`c135`, depth 5), cell 42 position 121. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨121, by decide⟩
  hi := CT755Cell42.leafHi ⟨121, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨121, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7405

namespace L7407

/-- Leaf 7407 (`c135`, depth 7), cell 42 position 123. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨123, by decide⟩
  hi := CT755Cell42.leafHi ⟨123, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨123, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7407

namespace L7410

/-- Leaf 7410 (`c135`, depth 9), cell 42 position 126. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨126, by decide⟩
  hi := CT755Cell42.leafHi ⟨126, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨126, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7410

namespace L7412

/-- Leaf 7412 (`c135`, depth 7), cell 42 position 128. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨128, by decide⟩
  hi := CT755Cell42.leafHi ⟨128, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨128, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7412

namespace L7419

/-- Leaf 7419 (`c135`, depth 7), cell 42 position 135. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨135, by decide⟩
  hi := CT755Cell42.leafHi ⟨135, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨135, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7419

namespace L7422

/-- Leaf 7422 (`c135`, depth 5), cell 42 position 138. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨138, by decide⟩
  hi := CT755Cell42.leafHi ⟨138, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨138, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7422

namespace L7423

/-- Leaf 7423 (`c135`, depth 9), cell 42 position 139. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨139, by decide⟩
  hi := CT755Cell42.leafHi ⟨139, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨139, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7423

namespace L7425

/-- Leaf 7425 (`c135`, depth 9), cell 42 position 141. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨141, by decide⟩
  hi := CT755Cell42.leafHi ⟨141, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨141, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7425

namespace L7427

/-- Leaf 7427 (`c135`, depth 7), cell 42 position 143. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨143, by decide⟩
  hi := CT755Cell42.leafHi ⟨143, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨143, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7427

namespace L7428

/-- Leaf 7428 (`c135`, depth 9), cell 42 position 144. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨144, by decide⟩
  hi := CT755Cell42.leafHi ⟨144, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨144, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7428

namespace L7430

/-- Leaf 7430 (`c135`, depth 9), cell 42 position 146. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨146, by decide⟩
  hi := CT755Cell42.leafHi ⟨146, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨146, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7430

namespace L7433

/-- Leaf 7433 (`c135`, depth 7), cell 42 position 149. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨149, by decide⟩
  hi := CT755Cell42.leafHi ⟨149, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨149, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7433

namespace L7434

/-- Leaf 7434 (`c135`, depth 5), cell 42 position 150. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨150, by decide⟩
  hi := CT755Cell42.leafHi ⟨150, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨150, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7434

namespace L7436

/-- Leaf 7436 (`c135`, depth 9), cell 42 position 152. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨152, by decide⟩
  hi := CT755Cell42.leafHi ⟨152, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨152, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7436

namespace L7438

/-- Leaf 7438 (`c135`, depth 7), cell 42 position 154. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨154, by decide⟩
  hi := CT755Cell42.leafHi ⟨154, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨154, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7438

namespace L7439

/-- Leaf 7439 (`c135`, depth 9), cell 42 position 155. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨155, by decide⟩
  hi := CT755Cell42.leafHi ⟨155, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨155, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7439

namespace L7441

/-- Leaf 7441 (`c135`, depth 9), cell 42 position 157. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨157, by decide⟩
  hi := CT755Cell42.leafHi ⟨157, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨157, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7441

namespace L7443

/-- Leaf 7443 (`c135`, depth 7), cell 42 position 159. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨159, by decide⟩
  hi := CT755Cell42.leafHi ⟨159, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨159, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7443

namespace L7444

/-- Leaf 7444 (`c135`, depth 9), cell 42 position 160. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨160, by decide⟩
  hi := CT755Cell42.leafHi ⟨160, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨160, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7444

namespace L7446

/-- Leaf 7446 (`c135`, depth 9), cell 42 position 162. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨162, by decide⟩
  hi := CT755Cell42.leafHi ⟨162, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨162, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7446

namespace L7448

/-- Leaf 7448 (`c135`, depth 7), cell 42 position 164. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨164, by decide⟩
  hi := CT755Cell42.leafHi ⟨164, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨164, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7448

namespace L7449

/-- Leaf 7449 (`c135`, depth 9), cell 42 position 165. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨165, by decide⟩
  hi := CT755Cell42.leafHi ⟨165, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨165, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7449

namespace L7451

/-- Leaf 7451 (`c135`, depth 9), cell 42 position 167. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨167, by decide⟩
  hi := CT755Cell42.leafHi ⟨167, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨167, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7451

namespace L7454

/-- Leaf 7454 (`c135`, depth 7), cell 42 position 170. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨170, by decide⟩
  hi := CT755Cell42.leafHi ⟨170, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨170, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7454

namespace L7458

/-- Leaf 7458 (`c135`, depth 9), cell 42 position 174. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨174, by decide⟩
  hi := CT755Cell42.leafHi ⟨174, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨174, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7458

namespace L7463

/-- Leaf 7463 (`c135`, depth 9), cell 42 position 179. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨179, by decide⟩
  hi := CT755Cell42.leafHi ⟨179, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨179, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7463

namespace L7465

/-- Leaf 7465 (`c135`, depth 9), cell 42 position 181. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨181, by decide⟩
  hi := CT755Cell42.leafHi ⟨181, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨181, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7465

namespace L7468

/-- Leaf 7468 (`c135`, depth 9), cell 42 position 184. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨184, by decide⟩
  hi := CT755Cell42.leafHi ⟨184, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨184, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7468

namespace L7470

/-- Leaf 7470 (`c135`, depth 7), cell 42 position 186. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨186, by decide⟩
  hi := CT755Cell42.leafHi ⟨186, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨186, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7470

namespace L7471

/-- Leaf 7471 (`c135`, depth 9), cell 42 position 187. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨187, by decide⟩
  hi := CT755Cell42.leafHi ⟨187, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨187, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7471

namespace L7473

/-- Leaf 7473 (`c135`, depth 9), cell 42 position 189. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨189, by decide⟩
  hi := CT755Cell42.leafHi ⟨189, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨189, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7473

namespace L7475

/-- Leaf 7475 (`c135`, depth 7), cell 42 position 191. -/
def p : Pc135 where
  lo := CT755Cell42.leafLo ⟨191, by decide⟩
  hi := CT755Cell42.leafHi ⟨191, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell42.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨191, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7475

namespace L7478

/-- Leaf 7478 (`c135`, depth 9), cell 43 position 0. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨0, by decide⟩
  hi := CT755Cell43.leafHi ⟨0, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨0, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7478

namespace L7480

/-- Leaf 7480 (`c135`, depth 9), cell 43 position 2. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨2, by decide⟩
  hi := CT755Cell43.leafHi ⟨2, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨2, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7480

namespace L7482

/-- Leaf 7482 (`c135`, depth 7), cell 43 position 4. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨4, by decide⟩
  hi := CT755Cell43.leafHi ⟨4, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨4, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7482

namespace L7483

/-- Leaf 7483 (`c135`, depth 9), cell 43 position 5. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨5, by decide⟩
  hi := CT755Cell43.leafHi ⟨5, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨5, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7483

namespace L7485

/-- Leaf 7485 (`c135`, depth 9), cell 43 position 7. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨7, by decide⟩
  hi := CT755Cell43.leafHi ⟨7, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨7, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7485

namespace L7487

/-- Leaf 7487 (`c135`, depth 7), cell 43 position 9. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨9, by decide⟩
  hi := CT755Cell43.leafHi ⟨9, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨9, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7487

namespace L7500

/-- Leaf 7500 (`c135`, depth 7), cell 43 position 22. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨22, by decide⟩
  hi := CT755Cell43.leafHi ⟨22, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨22, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7500

namespace L7502

/-- Leaf 7502 (`c135`, depth 9), cell 43 position 24. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨24, by decide⟩
  hi := CT755Cell43.leafHi ⟨24, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨24, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7502

namespace L7504

/-- Leaf 7504 (`c135`, depth 7), cell 43 position 26. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨26, by decide⟩
  hi := CT755Cell43.leafHi ⟨26, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨26, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7504

namespace L7520

/-- Leaf 7520 (`c135`, depth 9), cell 43 position 42. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨42, by decide⟩
  hi := CT755Cell43.leafHi ⟨42, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨42, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7520

namespace L7522

/-- Leaf 7522 (`c135`, depth 9), cell 43 position 44. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨44, by decide⟩
  hi := CT755Cell43.leafHi ⟨44, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨44, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7522

namespace L7525

/-- Leaf 7525 (`c135`, depth 7), cell 43 position 47. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨47, by decide⟩
  hi := CT755Cell43.leafHi ⟨47, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨47, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7525

namespace L7526

/-- Leaf 7526 (`c135`, depth 9), cell 43 position 48. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨48, by decide⟩
  hi := CT755Cell43.leafHi ⟨48, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨48, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7526

namespace L7529

/-- Leaf 7529 (`c135`, depth 9), cell 43 position 51. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨51, by decide⟩
  hi := CT755Cell43.leafHi ⟨51, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨51, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7529

namespace L7532

/-- Leaf 7532 (`c135`, depth 7), cell 43 position 54. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨54, by decide⟩
  hi := CT755Cell43.leafHi ⟨54, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨54, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7532

namespace L7548

/-- Leaf 7548 (`c135`, depth 9), cell 43 position 70. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨70, by decide⟩
  hi := CT755Cell43.leafHi ⟨70, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨70, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7548

namespace L7550

/-- Leaf 7550 (`c135`, depth 9), cell 43 position 72. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨72, by decide⟩
  hi := CT755Cell43.leafHi ⟨72, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨72, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7550

namespace L7552

/-- Leaf 7552 (`c135`, depth 7), cell 43 position 74. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨74, by decide⟩
  hi := CT755Cell43.leafHi ⟨74, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨74, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7552

namespace L7553

/-- Leaf 7553 (`c135`, depth 9), cell 43 position 75. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨75, by decide⟩
  hi := CT755Cell43.leafHi ⟨75, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨75, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7553

namespace L7555

/-- Leaf 7555 (`c135`, depth 9), cell 43 position 77. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨77, by decide⟩
  hi := CT755Cell43.leafHi ⟨77, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨77, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7555

namespace L7557

/-- Leaf 7557 (`c135`, depth 7), cell 43 position 79. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨79, by decide⟩
  hi := CT755Cell43.leafHi ⟨79, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨79, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7557

namespace L7583

/-- Leaf 7583 (`c135`, depth 5), cell 43 position 105. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨105, by decide⟩
  hi := CT755Cell43.leafHi ⟨105, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨105, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7583

namespace L7584

/-- Leaf 7584 (`c135`, depth 9), cell 43 position 106. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨106, by decide⟩
  hi := CT755Cell43.leafHi ⟨106, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨106, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7584

namespace L7586

/-- Leaf 7586 (`c135`, depth 9), cell 43 position 108. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨108, by decide⟩
  hi := CT755Cell43.leafHi ⟨108, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨108, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7586

namespace L7588

/-- Leaf 7588 (`c135`, depth 7), cell 43 position 110. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨110, by decide⟩
  hi := CT755Cell43.leafHi ⟨110, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨110, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7588

namespace L7589

/-- Leaf 7589 (`c135`, depth 9), cell 43 position 111. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨111, by decide⟩
  hi := CT755Cell43.leafHi ⟨111, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨111, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7589

namespace L7591

/-- Leaf 7591 (`c135`, depth 9), cell 43 position 113. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨113, by decide⟩
  hi := CT755Cell43.leafHi ⟨113, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨113, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7591

namespace L7593

/-- Leaf 7593 (`c135`, depth 7), cell 43 position 115. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨115, by decide⟩
  hi := CT755Cell43.leafHi ⟨115, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨115, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7593

namespace L7594

/-- Leaf 7594 (`c135`, depth 5), cell 43 position 116. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨116, by decide⟩
  hi := CT755Cell43.leafHi ⟨116, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨116, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7594

namespace L7596

/-- Leaf 7596 (`c135`, depth 7), cell 43 position 118. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨118, by decide⟩
  hi := CT755Cell43.leafHi ⟨118, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨118, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7596

namespace L7598

/-- Leaf 7598 (`c135`, depth 7), cell 43 position 120. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨120, by decide⟩
  hi := CT755Cell43.leafHi ⟨120, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨120, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7598

namespace L7599

/-- Leaf 7599 (`c135`, depth 9), cell 43 position 121. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨121, by decide⟩
  hi := CT755Cell43.leafHi ⟨121, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨121, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7599

namespace L7601

/-- Leaf 7601 (`c135`, depth 9), cell 43 position 123. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨123, by decide⟩
  hi := CT755Cell43.leafHi ⟨123, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨123, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7601

namespace L7603

/-- Leaf 7603 (`c135`, depth 7), cell 43 position 125. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨125, by decide⟩
  hi := CT755Cell43.leafHi ⟨125, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨125, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7603

namespace L7604

/-- Leaf 7604 (`c135`, depth 9), cell 43 position 126. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨126, by decide⟩
  hi := CT755Cell43.leafHi ⟨126, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨126, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7604

namespace L7606

/-- Leaf 7606 (`c135`, depth 9), cell 43 position 128. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨128, by decide⟩
  hi := CT755Cell43.leafHi ⟨128, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨128, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7606

namespace L7608

/-- Leaf 7608 (`c135`, depth 7), cell 43 position 130. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨130, by decide⟩
  hi := CT755Cell43.leafHi ⟨130, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨130, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7608

namespace L7613

/-- Leaf 7613 (`c135`, depth 7), cell 43 position 135. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨135, by decide⟩
  hi := CT755Cell43.leafHi ⟨135, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨135, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7613

namespace L7615

/-- Leaf 7615 (`c135`, depth 7), cell 43 position 137. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨137, by decide⟩
  hi := CT755Cell43.leafHi ⟨137, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨137, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7615

namespace L7617

/-- Leaf 7617 (`c135`, depth 5), cell 43 position 139. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨139, by decide⟩
  hi := CT755Cell43.leafHi ⟨139, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨139, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7617

namespace L7618

/-- Leaf 7618 (`c135`, depth 9), cell 43 position 140. -/
def p : Pc135 where
  lo := CT755Cell43.leafLo ⟨140, by decide⟩
  hi := CT755Cell43.leafHi ⟨140, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell43.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell43.leafB ⟨140, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L7618

end

end P2Lc135B12
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
