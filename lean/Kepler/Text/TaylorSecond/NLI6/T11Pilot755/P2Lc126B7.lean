/-
P2Lc126B7 — lane `t11-222-land-w1` (2026-12-06).

Branch `c126` leaf batch 7: 28 leaves (global indices 6752–8495),
cells [36, 42, 45, 52, 54].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT36
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT42
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT45
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT52
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT54

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Lc126B7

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

namespace L6752

/-- Leaf 6752 (`c126`, depth 8), cell 36 position 241. -/
def p : Pc126 where
  lo := CT755Cell36.leafLo ⟨241, by decide⟩
  hi := CT755Cell36.leafHi ⟨241, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell36.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell36.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell36.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell36.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨241, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6752

namespace L6755

/-- Leaf 6755 (`c126`, depth 9), cell 36 position 244. -/
def p : Pc126 where
  lo := CT755Cell36.leafLo ⟨244, by decide⟩
  hi := CT755Cell36.leafHi ⟨244, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell36.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell36.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell36.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell36.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨244, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6755

namespace L6760

/-- Leaf 6760 (`c126`, depth 9), cell 36 position 249. -/
def p : Pc126 where
  lo := CT755Cell36.leafLo ⟨249, by decide⟩
  hi := CT755Cell36.leafHi ⟨249, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell36.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell36.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell36.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell36.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨249, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6760

namespace L6766

/-- Leaf 6766 (`c126`, depth 9), cell 36 position 255. -/
def p : Pc126 where
  lo := CT755Cell36.leafLo ⟨255, by decide⟩
  hi := CT755Cell36.leafHi ⟨255, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell36.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell36.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell36.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell36.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨255, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6766

namespace L6771

/-- Leaf 6771 (`c126`, depth 9), cell 36 position 260. -/
def p : Pc126 where
  lo := CT755Cell36.leafLo ⟨260, by decide⟩
  hi := CT755Cell36.leafHi ⟨260, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell36.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell36.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell36.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell36.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell36.leafB ⟨260, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6771

namespace L7337

/-- Leaf 7337 (`c126`, depth 10), cell 42 position 53. -/
def p : Pc126 where
  lo := CT755Cell42.leafLo ⟨53, by decide⟩
  hi := CT755Cell42.leafHi ⟨53, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell42.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell42.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell42.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell42.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨53, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L7337

namespace L7342

/-- Leaf 7342 (`c126`, depth 10), cell 42 position 58. -/
def p : Pc126 where
  lo := CT755Cell42.leafLo ⟨58, by decide⟩
  hi := CT755Cell42.leafHi ⟨58, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell42.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell42.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell42.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell42.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨58, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L7342

namespace L7348

/-- Leaf 7348 (`c126`, depth 10), cell 42 position 64. -/
def p : Pc126 where
  lo := CT755Cell42.leafLo ⟨64, by decide⟩
  hi := CT755Cell42.leafHi ⟨64, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell42.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell42.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell42.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell42.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨64, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L7348

namespace L7724

/-- Leaf 7724 (`c126`, depth 12), cell 45 position 2. -/
def p : Pc126 where
  lo := CT755Cell45.leafLo ⟨2, by decide⟩
  hi := CT755Cell45.leafHi ⟨2, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨2, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L7724

namespace L7725

/-- Leaf 7725 (`c126`, depth 13), cell 45 position 3. -/
def p : Pc126 where
  lo := CT755Cell45.leafLo ⟨3, by decide⟩
  hi := CT755Cell45.leafHi ⟨3, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨3, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L7725

namespace L7729

/-- Leaf 7729 (`c126`, depth 12), cell 45 position 7. -/
def p : Pc126 where
  lo := CT755Cell45.leafLo ⟨7, by decide⟩
  hi := CT755Cell45.leafHi ⟨7, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨7, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L7729

namespace L7730

/-- Leaf 7730 (`c126`, depth 13), cell 45 position 8. -/
def p : Pc126 where
  lo := CT755Cell45.leafLo ⟨8, by decide⟩
  hi := CT755Cell45.leafHi ⟨8, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨8, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L7730

namespace L7734

/-- Leaf 7734 (`c126`, depth 12), cell 45 position 12. -/
def p : Pc126 where
  lo := CT755Cell45.leafLo ⟨12, by decide⟩
  hi := CT755Cell45.leafHi ⟨12, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨12, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L7734

namespace L7738

/-- Leaf 7738 (`c126`, depth 12), cell 45 position 16. -/
def p : Pc126 where
  lo := CT755Cell45.leafLo ⟨16, by decide⟩
  hi := CT755Cell45.leafHi ⟨16, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨16, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L7738

namespace L7770

/-- Leaf 7770 (`c126`, depth 12), cell 45 position 48. -/
def p : Pc126 where
  lo := CT755Cell45.leafLo ⟨48, by decide⟩
  hi := CT755Cell45.leafHi ⟨48, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨48, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L7770

namespace L7771

/-- Leaf 7771 (`c126`, depth 13), cell 45 position 49. -/
def p : Pc126 where
  lo := CT755Cell45.leafLo ⟨49, by decide⟩
  hi := CT755Cell45.leafHi ⟨49, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨49, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L7771

namespace L7775

/-- Leaf 7775 (`c126`, depth 12), cell 45 position 53. -/
def p : Pc126 where
  lo := CT755Cell45.leafLo ⟨53, by decide⟩
  hi := CT755Cell45.leafHi ⟨53, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨53, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L7775

namespace L7776

/-- Leaf 7776 (`c126`, depth 13), cell 45 position 54. -/
def p : Pc126 where
  lo := CT755Cell45.leafLo ⟨54, by decide⟩
  hi := CT755Cell45.leafHi ⟨54, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨54, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L7776

namespace L7780

/-- Leaf 7780 (`c126`, depth 12), cell 45 position 58. -/
def p : Pc126 where
  lo := CT755Cell45.leafLo ⟨58, by decide⟩
  hi := CT755Cell45.leafHi ⟨58, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨58, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L7780

namespace L7784

/-- Leaf 7784 (`c126`, depth 12), cell 45 position 62. -/
def p : Pc126 where
  lo := CT755Cell45.leafLo ⟨62, by decide⟩
  hi := CT755Cell45.leafHi ⟨62, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell45.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨62, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L7784

namespace L8317

/-- Leaf 8317 (`c126`, depth 10), cell 52 position 80. -/
def p : Pc126 where
  lo := CT755Cell52.leafLo ⟨80, by decide⟩
  hi := CT755Cell52.leafHi ⟨80, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell52.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell52.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell52.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell52.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨80, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L8317

namespace L8323

/-- Leaf 8323 (`c126`, depth 10), cell 52 position 86. -/
def p : Pc126 where
  lo := CT755Cell52.leafLo ⟨86, by decide⟩
  hi := CT755Cell52.leafHi ⟨86, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell52.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell52.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell52.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell52.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨86, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L8323

namespace L8331

/-- Leaf 8331 (`c126`, depth 10), cell 52 position 94. -/
def p : Pc126 where
  lo := CT755Cell52.leafLo ⟨94, by decide⟩
  hi := CT755Cell52.leafHi ⟨94, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell52.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell52.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell52.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell52.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨94, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L8331

namespace L8340

/-- Leaf 8340 (`c126`, depth 10), cell 52 position 103. -/
def p : Pc126 where
  lo := CT755Cell52.leafLo ⟨103, by decide⟩
  hi := CT755Cell52.leafHi ⟨103, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell52.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell52.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell52.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell52.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨103, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L8340

namespace L8477

/-- Leaf 8477 (`c126`, depth 9), cell 54 position 35. -/
def p : Pc126 where
  lo := CT755Cell54.leafLo ⟨35, by decide⟩
  hi := CT755Cell54.leafHi ⟨35, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell54.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell54.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell54.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell54.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell54.leafB ⟨35, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L8477

namespace L8483

/-- Leaf 8483 (`c126`, depth 9), cell 54 position 41. -/
def p : Pc126 where
  lo := CT755Cell54.leafLo ⟨41, by decide⟩
  hi := CT755Cell54.leafHi ⟨41, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell54.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell54.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell54.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell54.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell54.leafB ⟨41, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L8483

namespace L8489

/-- Leaf 8489 (`c126`, depth 9), cell 54 position 47. -/
def p : Pc126 where
  lo := CT755Cell54.leafLo ⟨47, by decide⟩
  hi := CT755Cell54.leafHi ⟨47, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell54.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell54.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell54.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell54.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell54.leafB ⟨47, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L8489

namespace L8495

/-- Leaf 8495 (`c126`, depth 9), cell 54 position 53. -/
def p : Pc126 where
  lo := CT755Cell54.leafLo ⟨53, by decide⟩
  hi := CT755Cell54.leafHi ⟨53, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell54.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell54.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell54.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell54.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell54.leafB ⟨53, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L8495

end

end P2Lc126B7
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
