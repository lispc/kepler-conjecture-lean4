/-
P2Lc135B9 — lane `t11-222-land-w1` (2026-12-06).

Branch `c135` leaf batch 9: 100 leaves (global indices 4181–5026),
cells [24, 25, 26].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT24
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT25
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT26

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Lc135B9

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

namespace L4181

/-- Leaf 4181 (`c135`, depth 10), cell 24 position 105. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨105, by decide⟩
  hi := CT755Cell24.leafHi ⟨105, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨105, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4181

namespace L4183

/-- Leaf 4183 (`c135`, depth 8), cell 24 position 107. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨107, by decide⟩
  hi := CT755Cell24.leafHi ⟨107, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨107, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4183

namespace L4188

/-- Leaf 4188 (`c135`, depth 8), cell 24 position 112. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨112, by decide⟩
  hi := CT755Cell24.leafHi ⟨112, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨112, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4188

namespace L4190

/-- Leaf 4190 (`c135`, depth 8), cell 24 position 114. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨114, by decide⟩
  hi := CT755Cell24.leafHi ⟨114, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨114, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4190

namespace L4193

/-- Leaf 4193 (`c135`, depth 10), cell 24 position 117. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨117, by decide⟩
  hi := CT755Cell24.leafHi ⟨117, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨117, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4193

namespace L4195

/-- Leaf 4195 (`c135`, depth 8), cell 24 position 119. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨119, by decide⟩
  hi := CT755Cell24.leafHi ⟨119, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨119, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4195

namespace L4204

/-- Leaf 4204 (`c135`, depth 10), cell 24 position 128. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨128, by decide⟩
  hi := CT755Cell24.leafHi ⟨128, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨128, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4204

namespace L4206

/-- Leaf 4206 (`c135`, depth 8), cell 24 position 130. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨130, by decide⟩
  hi := CT755Cell24.leafHi ⟨130, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨130, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4206

namespace L4221

/-- Leaf 4221 (`c135`, depth 8), cell 24 position 145. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨145, by decide⟩
  hi := CT755Cell24.leafHi ⟨145, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨145, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4221

namespace L4223

/-- Leaf 4223 (`c135`, depth 8), cell 24 position 147. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨147, by decide⟩
  hi := CT755Cell24.leafHi ⟨147, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨147, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4223

namespace L4233

/-- Leaf 4233 (`c135`, depth 8), cell 24 position 157. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨157, by decide⟩
  hi := CT755Cell24.leafHi ⟨157, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨157, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4233

namespace L4235

/-- Leaf 4235 (`c135`, depth 8), cell 24 position 159. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨159, by decide⟩
  hi := CT755Cell24.leafHi ⟨159, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨159, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4235

namespace L4255

/-- Leaf 4255 (`c135`, depth 6), cell 24 position 179. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨179, by decide⟩
  hi := CT755Cell24.leafHi ⟨179, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨179, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4255

namespace L4257

/-- Leaf 4257 (`c135`, depth 10), cell 24 position 181. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨181, by decide⟩
  hi := CT755Cell24.leafHi ⟨181, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨181, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4257

namespace L4259

/-- Leaf 4259 (`c135`, depth 8), cell 24 position 183. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨183, by decide⟩
  hi := CT755Cell24.leafHi ⟨183, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨183, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4259

namespace L4261

/-- Leaf 4261 (`c135`, depth 6), cell 24 position 185. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨185, by decide⟩
  hi := CT755Cell24.leafHi ⟨185, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨185, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4261

namespace L4263

/-- Leaf 4263 (`c135`, depth 8), cell 24 position 187. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨187, by decide⟩
  hi := CT755Cell24.leafHi ⟨187, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨187, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4263

namespace L4266

/-- Leaf 4266 (`c135`, depth 10), cell 24 position 190. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨190, by decide⟩
  hi := CT755Cell24.leafHi ⟨190, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨190, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4266

namespace L4268

/-- Leaf 4268 (`c135`, depth 8), cell 24 position 192. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨192, by decide⟩
  hi := CT755Cell24.leafHi ⟨192, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨192, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4268

namespace L4273

/-- Leaf 4273 (`c135`, depth 8), cell 24 position 197. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨197, by decide⟩
  hi := CT755Cell24.leafHi ⟨197, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨197, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4273

namespace L4276

/-- Leaf 4276 (`c135`, depth 6), cell 24 position 200. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨200, by decide⟩
  hi := CT755Cell24.leafHi ⟨200, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨200, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4276

namespace L4277

/-- Leaf 4277 (`c135`, depth 10), cell 24 position 201. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨201, by decide⟩
  hi := CT755Cell24.leafHi ⟨201, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨201, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4277

namespace L4281

/-- Leaf 4281 (`c135`, depth 8), cell 24 position 205. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨205, by decide⟩
  hi := CT755Cell24.leafHi ⟨205, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨205, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4281

namespace L4282

/-- Leaf 4282 (`c135`, depth 10), cell 24 position 206. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨206, by decide⟩
  hi := CT755Cell24.leafHi ⟨206, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨206, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4282

namespace L4286

/-- Leaf 4286 (`c135`, depth 8), cell 24 position 210. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨210, by decide⟩
  hi := CT755Cell24.leafHi ⟨210, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨210, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4286

namespace L4287

/-- Leaf 4287 (`c135`, depth 6), cell 24 position 211. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨211, by decide⟩
  hi := CT755Cell24.leafHi ⟨211, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨211, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4287

namespace L4290

/-- Leaf 4290 (`c135`, depth 8), cell 24 position 214. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨214, by decide⟩
  hi := CT755Cell24.leafHi ⟨214, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨214, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4290

namespace L4292

/-- Leaf 4292 (`c135`, depth 10), cell 24 position 216. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨216, by decide⟩
  hi := CT755Cell24.leafHi ⟨216, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨216, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4292

namespace L4294

/-- Leaf 4294 (`c135`, depth 8), cell 24 position 218. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨218, by decide⟩
  hi := CT755Cell24.leafHi ⟨218, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨218, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4294

namespace L4295

/-- Leaf 4295 (`c135`, depth 10), cell 24 position 219. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨219, by decide⟩
  hi := CT755Cell24.leafHi ⟨219, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨219, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4295

namespace L4297

/-- Leaf 4297 (`c135`, depth 10), cell 24 position 221. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨221, by decide⟩
  hi := CT755Cell24.leafHi ⟨221, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨221, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4297

namespace L4299

/-- Leaf 4299 (`c135`, depth 8), cell 24 position 223. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨223, by decide⟩
  hi := CT755Cell24.leafHi ⟨223, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨223, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4299

namespace L4300

/-- Leaf 4300 (`c135`, depth 10), cell 24 position 224. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨224, by decide⟩
  hi := CT755Cell24.leafHi ⟨224, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨224, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4300

namespace L4302

/-- Leaf 4302 (`c135`, depth 10), cell 24 position 226. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨226, by decide⟩
  hi := CT755Cell24.leafHi ⟨226, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨226, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4302

namespace L4304

/-- Leaf 4304 (`c135`, depth 8), cell 24 position 228. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨228, by decide⟩
  hi := CT755Cell24.leafHi ⟨228, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨228, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4304

namespace L4310

/-- Leaf 4310 (`c135`, depth 10), cell 24 position 234. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨234, by decide⟩
  hi := CT755Cell24.leafHi ⟨234, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨234, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4310

namespace L4314

/-- Leaf 4314 (`c135`, depth 8), cell 24 position 238. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨238, by decide⟩
  hi := CT755Cell24.leafHi ⟨238, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨238, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4314

namespace L4316

/-- Leaf 4316 (`c135`, depth 10), cell 24 position 240. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨240, by decide⟩
  hi := CT755Cell24.leafHi ⟨240, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨240, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4316

namespace L4318

/-- Leaf 4318 (`c135`, depth 8), cell 24 position 242. -/
def p : Pc135 where
  lo := CT755Cell24.leafLo ⟨242, by decide⟩
  hi := CT755Cell24.leafHi ⟨242, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell24.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell24.leafB ⟨242, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4318

namespace L4404

/-- Leaf 4404 (`c135`, depth 10), cell 25 position 84. -/
def p : Pc135 where
  lo := CT755Cell25.leafLo ⟨84, by decide⟩
  hi := CT755Cell25.leafHi ⟨84, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell25.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell25.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell25.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell25.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨84, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4404

namespace L4409

/-- Leaf 4409 (`c135`, depth 10), cell 25 position 89. -/
def p : Pc135 where
  lo := CT755Cell25.leafLo ⟨89, by decide⟩
  hi := CT755Cell25.leafHi ⟨89, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell25.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell25.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell25.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell25.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨89, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4409

namespace L4411

/-- Leaf 4411 (`c135`, depth 10), cell 25 position 91. -/
def p : Pc135 where
  lo := CT755Cell25.leafLo ⟨91, by decide⟩
  hi := CT755Cell25.leafHi ⟨91, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell25.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell25.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell25.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell25.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨91, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4411

namespace L4548

/-- Leaf 4548 (`c135`, depth 10), cell 25 position 228. -/
def p : Pc135 where
  lo := CT755Cell25.leafLo ⟨228, by decide⟩
  hi := CT755Cell25.leafHi ⟨228, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc135 p)) (certc135 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc135 p) = true :=
  checkNLI6_of_packed755K (certc135 p)
    (by intro i; fin_cases i <;> norm_num [certc135, p, Pc135.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell25.leafLo, Pc135.lo, Pc135.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell25.leafHi, Pc135.hi, Pc135.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc135 p).cq i).toQ : ℝ) - (((certc135 p).lo i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell25.leafLo, Pc135.lo, Pc135.cq, Pc135.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc135 p).hi i).toQ : ℝ) - (((certc135 p).cq i).toQ : ℝ) ≤ (((certc135 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc135, p, CT755Cell25.leafHi, Pc135.hi, Pc135.cq, Pc135.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc135 p) :=
  mkCtx (certc135 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc135 p).nodes.map nodeShape = templateShapesc135 :=
  shapec135 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨228, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4548

namespace L4623

/-- Leaf 4623 (`c135`, depth 8), cell 26 position 4. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨4, by decide⟩
  hi := CT755Cell26.leafHi ⟨4, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨4, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4623

namespace L4641

/-- Leaf 4641 (`c135`, depth 10), cell 26 position 22. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨22, by decide⟩
  hi := CT755Cell26.leafHi ⟨22, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨22, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4641

namespace L4644

/-- Leaf 4644 (`c135`, depth 10), cell 26 position 25. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨25, by decide⟩
  hi := CT755Cell26.leafHi ⟨25, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨25, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4644

namespace L4647

/-- Leaf 4647 (`c135`, depth 8), cell 26 position 28. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨28, by decide⟩
  hi := CT755Cell26.leafHi ⟨28, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨28, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4647

namespace L4648

/-- Leaf 4648 (`c135`, depth 10), cell 26 position 29. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨29, by decide⟩
  hi := CT755Cell26.leafHi ⟨29, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨29, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4648

namespace L4651

/-- Leaf 4651 (`c135`, depth 10), cell 26 position 32. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨32, by decide⟩
  hi := CT755Cell26.leafHi ⟨32, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨32, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4651

namespace L4654

/-- Leaf 4654 (`c135`, depth 8), cell 26 position 35. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨35, by decide⟩
  hi := CT755Cell26.leafHi ⟨35, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨35, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4654

namespace L4730

/-- Leaf 4730 (`c135`, depth 8), cell 26 position 111. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨111, by decide⟩
  hi := CT755Cell26.leafHi ⟨111, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨111, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4730

namespace L4732

/-- Leaf 4732 (`c135`, depth 8), cell 26 position 113. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨113, by decide⟩
  hi := CT755Cell26.leafHi ⟨113, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨113, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4732

namespace L4771

/-- Leaf 4771 (`c135`, depth 6), cell 26 position 152. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨152, by decide⟩
  hi := CT755Cell26.leafHi ⟨152, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨152, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4771

namespace L4776

/-- Leaf 4776 (`c135`, depth 8), cell 26 position 157. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨157, by decide⟩
  hi := CT755Cell26.leafHi ⟨157, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨157, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4776

namespace L4781

/-- Leaf 4781 (`c135`, depth 8), cell 26 position 162. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨162, by decide⟩
  hi := CT755Cell26.leafHi ⟨162, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨162, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4781

namespace L4782

/-- Leaf 4782 (`c135`, depth 6), cell 26 position 163. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨163, by decide⟩
  hi := CT755Cell26.leafHi ⟨163, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨163, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4782

namespace L4783

/-- Leaf 4783 (`c135`, depth 10), cell 26 position 164. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨164, by decide⟩
  hi := CT755Cell26.leafHi ⟨164, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨164, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4783

namespace L4785

/-- Leaf 4785 (`c135`, depth 10), cell 26 position 166. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨166, by decide⟩
  hi := CT755Cell26.leafHi ⟨166, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨166, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4785

namespace L4787

/-- Leaf 4787 (`c135`, depth 8), cell 26 position 168. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨168, by decide⟩
  hi := CT755Cell26.leafHi ⟨168, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨168, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4787

namespace L4788

/-- Leaf 4788 (`c135`, depth 10), cell 26 position 169. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨169, by decide⟩
  hi := CT755Cell26.leafHi ⟨169, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨169, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4788

namespace L4790

/-- Leaf 4790 (`c135`, depth 10), cell 26 position 171. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨171, by decide⟩
  hi := CT755Cell26.leafHi ⟨171, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨171, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4790

namespace L4792

/-- Leaf 4792 (`c135`, depth 8), cell 26 position 173. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨173, by decide⟩
  hi := CT755Cell26.leafHi ⟨173, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨173, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4792

namespace L4793

/-- Leaf 4793 (`c135`, depth 10), cell 26 position 174. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨174, by decide⟩
  hi := CT755Cell26.leafHi ⟨174, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨174, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4793

namespace L4796

/-- Leaf 4796 (`c135`, depth 10), cell 26 position 177. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨177, by decide⟩
  hi := CT755Cell26.leafHi ⟨177, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨177, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4796

namespace L4799

/-- Leaf 4799 (`c135`, depth 8), cell 26 position 180. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨180, by decide⟩
  hi := CT755Cell26.leafHi ⟨180, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨180, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4799

namespace L4806

/-- Leaf 4806 (`c135`, depth 10), cell 26 position 187. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨187, by decide⟩
  hi := CT755Cell26.leafHi ⟨187, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨187, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4806

namespace L4808

/-- Leaf 4808 (`c135`, depth 10), cell 26 position 189. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨189, by decide⟩
  hi := CT755Cell26.leafHi ⟨189, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨189, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4808

namespace L4816

/-- Leaf 4816 (`c135`, depth 10), cell 26 position 197. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨197, by decide⟩
  hi := CT755Cell26.leafHi ⟨197, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨197, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4816

namespace L4818

/-- Leaf 4818 (`c135`, depth 10), cell 26 position 199. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨199, by decide⟩
  hi := CT755Cell26.leafHi ⟨199, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨199, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4818

namespace L4821

/-- Leaf 4821 (`c135`, depth 10), cell 26 position 202. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨202, by decide⟩
  hi := CT755Cell26.leafHi ⟨202, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨202, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4821

namespace L4823

/-- Leaf 4823 (`c135`, depth 10), cell 26 position 204. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨204, by decide⟩
  hi := CT755Cell26.leafHi ⟨204, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨204, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4823

namespace L4825

/-- Leaf 4825 (`c135`, depth 8), cell 26 position 206. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨206, by decide⟩
  hi := CT755Cell26.leafHi ⟨206, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨206, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4825

namespace L4826

/-- Leaf 4826 (`c135`, depth 10), cell 26 position 207. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨207, by decide⟩
  hi := CT755Cell26.leafHi ⟨207, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨207, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4826

namespace L4828

/-- Leaf 4828 (`c135`, depth 10), cell 26 position 209. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨209, by decide⟩
  hi := CT755Cell26.leafHi ⟨209, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨209, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4828

namespace L4830

/-- Leaf 4830 (`c135`, depth 8), cell 26 position 211. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨211, by decide⟩
  hi := CT755Cell26.leafHi ⟨211, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨211, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4830

namespace L4837

/-- Leaf 4837 (`c135`, depth 10), cell 26 position 218. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨218, by decide⟩
  hi := CT755Cell26.leafHi ⟨218, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨218, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4837

namespace L4840

/-- Leaf 4840 (`c135`, depth 6), cell 26 position 221. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨221, by decide⟩
  hi := CT755Cell26.leafHi ⟨221, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨221, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4840

namespace L4844

/-- Leaf 4844 (`c135`, depth 8), cell 26 position 225. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨225, by decide⟩
  hi := CT755Cell26.leafHi ⟨225, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨225, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4844

namespace L4849

/-- Leaf 4849 (`c135`, depth 8), cell 26 position 230. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨230, by decide⟩
  hi := CT755Cell26.leafHi ⟨230, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨230, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4849

namespace L4854

/-- Leaf 4854 (`c135`, depth 8), cell 26 position 235. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨235, by decide⟩
  hi := CT755Cell26.leafHi ⟨235, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨235, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4854

namespace L4871

/-- Leaf 4871 (`c135`, depth 10), cell 26 position 252. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨252, by decide⟩
  hi := CT755Cell26.leafHi ⟨252, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨252, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4871

namespace L4876

/-- Leaf 4876 (`c135`, depth 8), cell 26 position 257. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨257, by decide⟩
  hi := CT755Cell26.leafHi ⟨257, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨257, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4876

namespace L4877

/-- Leaf 4877 (`c135`, depth 10), cell 26 position 258. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨258, by decide⟩
  hi := CT755Cell26.leafHi ⟨258, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨258, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4877

namespace L4883

/-- Leaf 4883 (`c135`, depth 8), cell 26 position 264. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨264, by decide⟩
  hi := CT755Cell26.leafHi ⟨264, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨264, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4883

namespace L4887

/-- Leaf 4887 (`c135`, depth 10), cell 26 position 268. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨268, by decide⟩
  hi := CT755Cell26.leafHi ⟨268, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨268, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4887

namespace L4895

/-- Leaf 4895 (`c135`, depth 10), cell 26 position 276. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨276, by decide⟩
  hi := CT755Cell26.leafHi ⟨276, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨276, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4895

namespace L4906

/-- Leaf 4906 (`c135`, depth 10), cell 26 position 287. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨287, by decide⟩
  hi := CT755Cell26.leafHi ⟨287, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨287, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4906

namespace L4909

/-- Leaf 4909 (`c135`, depth 8), cell 26 position 290. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨290, by decide⟩
  hi := CT755Cell26.leafHi ⟨290, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨290, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4909

namespace L4945

/-- Leaf 4945 (`c135`, depth 8), cell 26 position 326. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨326, by decide⟩
  hi := CT755Cell26.leafHi ⟨326, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨326, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4945

namespace L4982

/-- Leaf 4982 (`c135`, depth 8), cell 26 position 363. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨363, by decide⟩
  hi := CT755Cell26.leafHi ⟨363, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨363, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4982

namespace L4984

/-- Leaf 4984 (`c135`, depth 6), cell 26 position 365. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨365, by decide⟩
  hi := CT755Cell26.leafHi ⟨365, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨365, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4984

namespace L4986

/-- Leaf 4986 (`c135`, depth 10), cell 26 position 367. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨367, by decide⟩
  hi := CT755Cell26.leafHi ⟨367, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨367, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4986

namespace L4989

/-- Leaf 4989 (`c135`, depth 8), cell 26 position 370. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨370, by decide⟩
  hi := CT755Cell26.leafHi ⟨370, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨370, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4989

namespace L4998

/-- Leaf 4998 (`c135`, depth 10), cell 26 position 379. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨379, by decide⟩
  hi := CT755Cell26.leafHi ⟨379, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨379, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L4998

namespace L5003

/-- Leaf 5003 (`c135`, depth 10), cell 26 position 384. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨384, by decide⟩
  hi := CT755Cell26.leafHi ⟨384, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨384, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5003

namespace L5006

/-- Leaf 5006 (`c135`, depth 8), cell 26 position 387. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨387, by decide⟩
  hi := CT755Cell26.leafHi ⟨387, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨387, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5006

namespace L5012

/-- Leaf 5012 (`c135`, depth 10), cell 26 position 393. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨393, by decide⟩
  hi := CT755Cell26.leafHi ⟨393, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨393, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5012

namespace L5016

/-- Leaf 5016 (`c135`, depth 6), cell 26 position 397. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨397, by decide⟩
  hi := CT755Cell26.leafHi ⟨397, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨397, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5016

namespace L5021

/-- Leaf 5021 (`c135`, depth 8), cell 26 position 402. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨402, by decide⟩
  hi := CT755Cell26.leafHi ⟨402, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨402, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5021

namespace L5026

/-- Leaf 5026 (`c135`, depth 8), cell 26 position 407. -/
def p : Pc135 where
  lo := CT755Cell26.leafLo ⟨407, by decide⟩
  hi := CT755Cell26.leafHi ⟨407, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨407, by decide⟩).mem x) :
    0 < Fc135.Fcert x :=
  p2_leaf_target_pos_c135 (certc135 p) ctxC leafCheck leafShape x hx

end L5026

end

end P2Lc135B9
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
