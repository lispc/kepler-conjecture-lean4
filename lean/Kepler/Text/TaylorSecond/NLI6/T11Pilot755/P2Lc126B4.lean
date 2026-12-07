/-
P2Lc126B4 — lane `t11-222-land-w1` (2026-12-06).

Branch `c126` leaf batch 4: 100 leaves (global indices 4600–5035),
cells [25, 26].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT25
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT26

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Lc126B4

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

namespace L4600

/-- Leaf 4600 (`c126`, depth 9), cell 25 position 280. -/
def p : Pc126 where
  lo := CT755Cell25.leafLo ⟨280, by decide⟩
  hi := CT755Cell25.leafHi ⟨280, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨280, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4600

namespace L4602

/-- Leaf 4602 (`c126`, depth 9), cell 25 position 282. -/
def p : Pc126 where
  lo := CT755Cell25.leafLo ⟨282, by decide⟩
  hi := CT755Cell25.leafHi ⟨282, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨282, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4602

namespace L4604

/-- Leaf 4604 (`c126`, depth 9), cell 25 position 284. -/
def p : Pc126 where
  lo := CT755Cell25.leafLo ⟨284, by decide⟩
  hi := CT755Cell25.leafHi ⟨284, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨284, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4604

namespace L4606

/-- Leaf 4606 (`c126`, depth 9), cell 25 position 286. -/
def p : Pc126 where
  lo := CT755Cell25.leafLo ⟨286, by decide⟩
  hi := CT755Cell25.leafHi ⟨286, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨286, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4606

namespace L4607

/-- Leaf 4607 (`c126`, depth 10), cell 25 position 287. -/
def p : Pc126 where
  lo := CT755Cell25.leafLo ⟨287, by decide⟩
  hi := CT755Cell25.leafHi ⟨287, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨287, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4607

namespace L4609

/-- Leaf 4609 (`c126`, depth 9), cell 25 position 289. -/
def p : Pc126 where
  lo := CT755Cell25.leafLo ⟨289, by decide⟩
  hi := CT755Cell25.leafHi ⟨289, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨289, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4609

namespace L4616

/-- Leaf 4616 (`c126`, depth 10), cell 25 position 296. -/
def p : Pc126 where
  lo := CT755Cell25.leafLo ⟨296, by decide⟩
  hi := CT755Cell25.leafHi ⟨296, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell25.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell25.leafB ⟨296, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4616

namespace L4619

/-- Leaf 4619 (`c126`, depth 10), cell 26 position 0. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨0, by decide⟩
  hi := CT755Cell26.leafHi ⟨0, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨0, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4619

namespace L4622

/-- Leaf 4622 (`c126`, depth 9), cell 26 position 3. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨3, by decide⟩
  hi := CT755Cell26.leafHi ⟨3, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨3, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4622

namespace L4625

/-- Leaf 4625 (`c126`, depth 10), cell 26 position 6. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨6, by decide⟩
  hi := CT755Cell26.leafHi ⟨6, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨6, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4625

namespace L4626

/-- Leaf 4626 (`c126`, depth 11), cell 26 position 7. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨7, by decide⟩
  hi := CT755Cell26.leafHi ⟨7, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨7, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4626

namespace L4628

/-- Leaf 4628 (`c126`, depth 9), cell 26 position 9. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨9, by decide⟩
  hi := CT755Cell26.leafHi ⟨9, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨9, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4628

namespace L4629

/-- Leaf 4629 (`c126`, depth 10), cell 26 position 10. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨10, by decide⟩
  hi := CT755Cell26.leafHi ⟨10, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨10, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4629

namespace L4630

/-- Leaf 4630 (`c126`, depth 11), cell 26 position 11. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨11, by decide⟩
  hi := CT755Cell26.leafHi ⟨11, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨11, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4630

namespace L4632

/-- Leaf 4632 (`c126`, depth 9), cell 26 position 13. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨13, by decide⟩
  hi := CT755Cell26.leafHi ⟨13, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨13, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4632

namespace L4633

/-- Leaf 4633 (`c126`, depth 10), cell 26 position 14. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨14, by decide⟩
  hi := CT755Cell26.leafHi ⟨14, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨14, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4633

namespace L4634

/-- Leaf 4634 (`c126`, depth 11), cell 26 position 15. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨15, by decide⟩
  hi := CT755Cell26.leafHi ⟨15, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨15, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4634

namespace L4636

/-- Leaf 4636 (`c126`, depth 9), cell 26 position 17. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨17, by decide⟩
  hi := CT755Cell26.leafHi ⟨17, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨17, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4636

namespace L4637

/-- Leaf 4637 (`c126`, depth 10), cell 26 position 18. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨18, by decide⟩
  hi := CT755Cell26.leafHi ⟨18, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨18, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4637

namespace L4638

/-- Leaf 4638 (`c126`, depth 11), cell 26 position 19. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨19, by decide⟩
  hi := CT755Cell26.leafHi ⟨19, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨19, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4638

namespace L4640

/-- Leaf 4640 (`c126`, depth 9), cell 26 position 21. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨21, by decide⟩
  hi := CT755Cell26.leafHi ⟨21, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨21, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4640

namespace L4669

/-- Leaf 4669 (`c126`, depth 11), cell 26 position 50. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨50, by decide⟩
  hi := CT755Cell26.leafHi ⟨50, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨50, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4669

namespace L4699

/-- Leaf 4699 (`c126`, depth 11), cell 26 position 80. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨80, by decide⟩
  hi := CT755Cell26.leafHi ⟨80, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨80, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4699

namespace L4704

/-- Leaf 4704 (`c126`, depth 11), cell 26 position 85. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨85, by decide⟩
  hi := CT755Cell26.leafHi ⟨85, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨85, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4704

namespace L4728

/-- Leaf 4728 (`c126`, depth 5), cell 26 position 109. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨109, by decide⟩
  hi := CT755Cell26.leafHi ⟨109, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨109, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4728

namespace L4734

/-- Leaf 4734 (`c126`, depth 10), cell 26 position 115. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨115, by decide⟩
  hi := CT755Cell26.leafHi ⟨115, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨115, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4734

namespace L4738

/-- Leaf 4738 (`c126`, depth 10), cell 26 position 119. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨119, by decide⟩
  hi := CT755Cell26.leafHi ⟨119, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨119, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4738

namespace L4742

/-- Leaf 4742 (`c126`, depth 10), cell 26 position 123. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨123, by decide⟩
  hi := CT755Cell26.leafHi ⟨123, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨123, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4742

namespace L4744

/-- Leaf 4744 (`c126`, depth 11), cell 26 position 125. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨125, by decide⟩
  hi := CT755Cell26.leafHi ⟨125, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(44407 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨125, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4744

namespace L4748

/-- Leaf 4748 (`c126`, depth 10), cell 26 position 129. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨129, by decide⟩
  hi := CT755Cell26.leafHi ⟨129, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨129, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4748

namespace L4752

/-- Leaf 4752 (`c126`, depth 10), cell 26 position 133. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨133, by decide⟩
  hi := CT755Cell26.leafHi ⟨133, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨133, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4752

namespace L4756

/-- Leaf 4756 (`c126`, depth 11), cell 26 position 137. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨137, by decide⟩
  hi := CT755Cell26.leafHi ⟨137, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨137, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4756

namespace L4761

/-- Leaf 4761 (`c126`, depth 11), cell 26 position 142. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨142, by decide⟩
  hi := CT755Cell26.leafHi ⟨142, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨142, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4761

namespace L4772

/-- Leaf 4772 (`c126`, depth 10), cell 26 position 153. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨153, by decide⟩
  hi := CT755Cell26.leafHi ⟨153, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨153, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4772

namespace L4773

/-- Leaf 4773 (`c126`, depth 11), cell 26 position 154. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨154, by decide⟩
  hi := CT755Cell26.leafHi ⟨154, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨154, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4773

namespace L4775

/-- Leaf 4775 (`c126`, depth 9), cell 26 position 156. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨156, by decide⟩
  hi := CT755Cell26.leafHi ⟨156, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨156, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4775

namespace L4777

/-- Leaf 4777 (`c126`, depth 10), cell 26 position 158. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨158, by decide⟩
  hi := CT755Cell26.leafHi ⟨158, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨158, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4777

namespace L4778

/-- Leaf 4778 (`c126`, depth 11), cell 26 position 159. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨159, by decide⟩
  hi := CT755Cell26.leafHi ⟨159, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨159, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4778

namespace L4780

/-- Leaf 4780 (`c126`, depth 9), cell 26 position 161. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨161, by decide⟩
  hi := CT755Cell26.leafHi ⟨161, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨161, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4780

namespace L4803

/-- Leaf 4803 (`c126`, depth 11), cell 26 position 184. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨184, by decide⟩
  hi := CT755Cell26.leafHi ⟨184, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨184, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4803

namespace L4813

/-- Leaf 4813 (`c126`, depth 11), cell 26 position 194. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨194, by decide⟩
  hi := CT755Cell26.leafHi ⟨194, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨194, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4813

namespace L4839

/-- Leaf 4839 (`c126`, depth 5), cell 26 position 220. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨220, by decide⟩
  hi := CT755Cell26.leafHi ⟨220, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨220, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4839

namespace L4841

/-- Leaf 4841 (`c126`, depth 10), cell 26 position 222. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨222, by decide⟩
  hi := CT755Cell26.leafHi ⟨222, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨222, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4841

namespace L4843

/-- Leaf 4843 (`c126`, depth 9), cell 26 position 224. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨224, by decide⟩
  hi := CT755Cell26.leafHi ⟨224, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨224, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4843

namespace L4845

/-- Leaf 4845 (`c126`, depth 10), cell 26 position 226. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨226, by decide⟩
  hi := CT755Cell26.leafHi ⟨226, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨226, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4845

namespace L4846

/-- Leaf 4846 (`c126`, depth 11), cell 26 position 227. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨227, by decide⟩
  hi := CT755Cell26.leafHi ⟨227, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨227, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4846

namespace L4847

/-- Leaf 4847 (`c126`, depth 11), cell 26 position 228. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨228, by decide⟩
  hi := CT755Cell26.leafHi ⟨228, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(50283 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨228, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4847

namespace L4848

/-- Leaf 4848 (`c126`, depth 9), cell 26 position 229. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨229, by decide⟩
  hi := CT755Cell26.leafHi ⟨229, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨229, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4848

namespace L4850

/-- Leaf 4850 (`c126`, depth 10), cell 26 position 231. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨231, by decide⟩
  hi := CT755Cell26.leafHi ⟨231, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨231, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4850

namespace L4852

/-- Leaf 4852 (`c126`, depth 11), cell 26 position 233. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨233, by decide⟩
  hi := CT755Cell26.leafHi ⟨233, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(44407 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨233, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4852

namespace L4853

/-- Leaf 4853 (`c126`, depth 9), cell 26 position 234. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨234, by decide⟩
  hi := CT755Cell26.leafHi ⟨234, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨234, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4853

namespace L4856

/-- Leaf 4856 (`c126`, depth 10), cell 26 position 237. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨237, by decide⟩
  hi := CT755Cell26.leafHi ⟨237, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨237, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4856

namespace L4858

/-- Leaf 4858 (`c126`, depth 9), cell 26 position 239. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨239, by decide⟩
  hi := CT755Cell26.leafHi ⟨239, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨239, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4858

namespace L4859

/-- Leaf 4859 (`c126`, depth 10), cell 26 position 240. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨240, by decide⟩
  hi := CT755Cell26.leafHi ⟨240, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨240, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4859

namespace L4860

/-- Leaf 4860 (`c126`, depth 11), cell 26 position 241. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨241, by decide⟩
  hi := CT755Cell26.leafHi ⟨241, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨241, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4860

namespace L4861

/-- Leaf 4861 (`c126`, depth 11), cell 26 position 242. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨242, by decide⟩
  hi := CT755Cell26.leafHi ⟨242, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(44407 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨242, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4861

namespace L4862

/-- Leaf 4862 (`c126`, depth 9), cell 26 position 243. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨243, by decide⟩
  hi := CT755Cell26.leafHi ⟨243, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨243, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4862

namespace L4863

/-- Leaf 4863 (`c126`, depth 10), cell 26 position 244. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨244, by decide⟩
  hi := CT755Cell26.leafHi ⟨244, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨244, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4863

namespace L4864

/-- Leaf 4864 (`c126`, depth 11), cell 26 position 245. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨245, by decide⟩
  hi := CT755Cell26.leafHi ⟨245, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨245, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4864

namespace L4865

/-- Leaf 4865 (`c126`, depth 11), cell 26 position 246. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨246, by decide⟩
  hi := CT755Cell26.leafHi ⟨246, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(44407 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨246, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4865

namespace L4866

/-- Leaf 4866 (`c126`, depth 9), cell 26 position 247. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨247, by decide⟩
  hi := CT755Cell26.leafHi ⟨247, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨247, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4866

namespace L4867

/-- Leaf 4867 (`c126`, depth 10), cell 26 position 248. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨248, by decide⟩
  hi := CT755Cell26.leafHi ⟨248, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨248, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4867

namespace L4868

/-- Leaf 4868 (`c126`, depth 11), cell 26 position 249. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨249, by decide⟩
  hi := CT755Cell26.leafHi ⟨249, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨249, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4868

namespace L4869

/-- Leaf 4869 (`c126`, depth 11), cell 26 position 250. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨250, by decide⟩
  hi := CT755Cell26.leafHi ⟨250, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(44407 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨250, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4869

namespace L4870

/-- Leaf 4870 (`c126`, depth 9), cell 26 position 251. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨251, by decide⟩
  hi := CT755Cell26.leafHi ⟨251, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨251, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4870

namespace L4873

/-- Leaf 4873 (`c126`, depth 10), cell 26 position 254. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨254, by decide⟩
  hi := CT755Cell26.leafHi ⟨254, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨254, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4873

namespace L4874

/-- Leaf 4874 (`c126`, depth 11), cell 26 position 255. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨255, by decide⟩
  hi := CT755Cell26.leafHi ⟨255, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨255, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4874

namespace L4880

/-- Leaf 4880 (`c126`, depth 10), cell 26 position 261. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨261, by decide⟩
  hi := CT755Cell26.leafHi ⟨261, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨261, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4880

namespace L4881

/-- Leaf 4881 (`c126`, depth 11), cell 26 position 262. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨262, by decide⟩
  hi := CT755Cell26.leafHi ⟨262, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨262, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4881

namespace L4885

/-- Leaf 4885 (`c126`, depth 10), cell 26 position 266. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨266, by decide⟩
  hi := CT755Cell26.leafHi ⟨266, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨266, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4885

namespace L4889

/-- Leaf 4889 (`c126`, depth 10), cell 26 position 270. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨270, by decide⟩
  hi := CT755Cell26.leafHi ⟨270, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨270, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4889

namespace L4893

/-- Leaf 4893 (`c126`, depth 10), cell 26 position 274. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨274, by decide⟩
  hi := CT755Cell26.leafHi ⟨274, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨274, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4893

namespace L4897

/-- Leaf 4897 (`c126`, depth 10), cell 26 position 278. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨278, by decide⟩
  hi := CT755Cell26.leafHi ⟨278, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨278, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4897

namespace L4901

/-- Leaf 4901 (`c126`, depth 9), cell 26 position 282. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨282, by decide⟩
  hi := CT755Cell26.leafHi ⟨282, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨282, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4901

namespace L4903

/-- Leaf 4903 (`c126`, depth 9), cell 26 position 284. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨284, by decide⟩
  hi := CT755Cell26.leafHi ⟨284, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨284, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4903

namespace L4912

/-- Leaf 4912 (`c126`, depth 11), cell 26 position 293. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨293, by decide⟩
  hi := CT755Cell26.leafHi ⟨293, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨293, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4912

namespace L4916

/-- Leaf 4916 (`c126`, depth 11), cell 26 position 297. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨297, by decide⟩
  hi := CT755Cell26.leafHi ⟨297, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨297, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4916

namespace L4943

/-- Leaf 4943 (`c126`, depth 5), cell 26 position 324. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨324, by decide⟩
  hi := CT755Cell26.leafHi ⟨324, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨324, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4943

namespace L4948

/-- Leaf 4948 (`c126`, depth 10), cell 26 position 329. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨329, by decide⟩
  hi := CT755Cell26.leafHi ⟨329, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨329, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4948

namespace L4949

/-- Leaf 4949 (`c126`, depth 11), cell 26 position 330. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨330, by decide⟩
  hi := CT755Cell26.leafHi ⟨330, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨330, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4949

namespace L4950

/-- Leaf 4950 (`c126`, depth 11), cell 26 position 331. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨331, by decide⟩
  hi := CT755Cell26.leafHi ⟨331, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(50283 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨331, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4950

namespace L4953

/-- Leaf 4953 (`c126`, depth 10), cell 26 position 334. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨334, by decide⟩
  hi := CT755Cell26.leafHi ⟨334, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨334, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4953

namespace L4955

/-- Leaf 4955 (`c126`, depth 11), cell 26 position 336. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨336, by decide⟩
  hi := CT755Cell26.leafHi ⟨336, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(50283 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨336, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4955

namespace L4959

/-- Leaf 4959 (`c126`, depth 10), cell 26 position 340. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨340, by decide⟩
  hi := CT755Cell26.leafHi ⟨340, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨340, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4959

namespace L4961

/-- Leaf 4961 (`c126`, depth 11), cell 26 position 342. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨342, by decide⟩
  hi := CT755Cell26.leafHi ⟨342, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(44407 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨342, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4961

namespace L4981

/-- Leaf 4981 (`c126`, depth 9), cell 26 position 362. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨362, by decide⟩
  hi := CT755Cell26.leafHi ⟨362, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨362, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L4981

namespace L5015

/-- Leaf 5015 (`c126`, depth 5), cell 26 position 396. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨396, by decide⟩
  hi := CT755Cell26.leafHi ⟨396, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11469 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨396, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5015

namespace L5017

/-- Leaf 5017 (`c126`, depth 10), cell 26 position 398. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨398, by decide⟩
  hi := CT755Cell26.leafHi ⟨398, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨398, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5017

namespace L5018

/-- Leaf 5018 (`c126`, depth 11), cell 26 position 399. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨399, by decide⟩
  hi := CT755Cell26.leafHi ⟨399, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨399, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5018

namespace L5019

/-- Leaf 5019 (`c126`, depth 11), cell 26 position 400. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨400, by decide⟩
  hi := CT755Cell26.leafHi ⟨400, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(50283 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨400, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5019

namespace L5020

/-- Leaf 5020 (`c126`, depth 9), cell 26 position 401. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨401, by decide⟩
  hi := CT755Cell26.leafHi ⟨401, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨401, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5020

namespace L5022

/-- Leaf 5022 (`c126`, depth 10), cell 26 position 403. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨403, by decide⟩
  hi := CT755Cell26.leafHi ⟨403, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨403, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5022

namespace L5024

/-- Leaf 5024 (`c126`, depth 11), cell 26 position 405. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨405, by decide⟩
  hi := CT755Cell26.leafHi ⟨405, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(50283 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨405, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5024

namespace L5025

/-- Leaf 5025 (`c126`, depth 9), cell 26 position 406. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨406, by decide⟩
  hi := CT755Cell26.leafHi ⟨406, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨406, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5025

namespace L5028

/-- Leaf 5028 (`c126`, depth 10), cell 26 position 409. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨409, by decide⟩
  hi := CT755Cell26.leafHi ⟨409, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨409, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5028

namespace L5030

/-- Leaf 5030 (`c126`, depth 11), cell 26 position 411. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨411, by decide⟩
  hi := CT755Cell26.leafHi ⟨411, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(44407 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨411, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5030

namespace L5031

/-- Leaf 5031 (`c126`, depth 9), cell 26 position 412. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨412, by decide⟩
  hi := CT755Cell26.leafHi ⟨412, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨412, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5031

namespace L5032

/-- Leaf 5032 (`c126`, depth 10), cell 26 position 413. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨413, by decide⟩
  hi := CT755Cell26.leafHi ⟨413, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨413, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5032

namespace L5034

/-- Leaf 5034 (`c126`, depth 11), cell 26 position 415. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨415, by decide⟩
  hi := CT755Cell26.leafHi ⟨415, by decide⟩
  cq := ![⟨(50283 : Int), 9999⟩, ⟨(44407 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨415, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5034

namespace L5035

/-- Leaf 5035 (`c126`, depth 9), cell 26 position 416. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨416, by decide⟩
  hi := CT755Cell26.leafHi ⟨416, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell26.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨416, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5035

end

end P2Lc126B4
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
