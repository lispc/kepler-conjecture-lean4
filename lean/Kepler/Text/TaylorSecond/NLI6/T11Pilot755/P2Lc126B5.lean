/-
P2Lc126B5 — lane `t11-222-land-w1` (2026-12-06).

Branch `c126` leaf batch 5: 100 leaves (global indices 5040–6308),
cells [26, 27, 28, 31, 32, 33, 34, 35].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT26
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT27
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT28
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT31
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT32
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT33
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT34
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT35

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Lc126B5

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

namespace L5040

/-- Leaf 5040 (`c126`, depth 10), cell 26 position 421. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨421, by decide⟩
  hi := CT755Cell26.leafHi ⟨421, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨421, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5040

namespace L5047

/-- Leaf 5047 (`c126`, depth 10), cell 26 position 428. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨428, by decide⟩
  hi := CT755Cell26.leafHi ⟨428, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨428, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5047

namespace L5051

/-- Leaf 5051 (`c126`, depth 10), cell 26 position 432. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨432, by decide⟩
  hi := CT755Cell26.leafHi ⟨432, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨432, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5051

namespace L5055

/-- Leaf 5055 (`c126`, depth 10), cell 26 position 436. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨436, by decide⟩
  hi := CT755Cell26.leafHi ⟨436, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨436, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5055

namespace L5059

/-- Leaf 5059 (`c126`, depth 10), cell 26 position 440. -/
def p : Pc126 where
  lo := CT755Cell26.leafLo ⟨440, by decide⟩
  hi := CT755Cell26.leafHi ⟨440, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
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
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell26.leafB ⟨440, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5059

namespace L5063

/-- Leaf 5063 (`c126`, depth 13), cell 27 position 2. -/
def p : Pc126 where
  lo := CT755Cell27.leafLo ⟨2, by decide⟩
  hi := CT755Cell27.leafHi ⟨2, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨2, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5063

namespace L5069

/-- Leaf 5069 (`c126`, depth 13), cell 27 position 8. -/
def p : Pc126 where
  lo := CT755Cell27.leafLo ⟨8, by decide⟩
  hi := CT755Cell27.leafHi ⟨8, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨8, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5069

namespace L5073

/-- Leaf 5073 (`c126`, depth 13), cell 27 position 12. -/
def p : Pc126 where
  lo := CT755Cell27.leafLo ⟨12, by decide⟩
  hi := CT755Cell27.leafHi ⟨12, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨12, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5073

namespace L5074

/-- Leaf 5074 (`c126`, depth 14), cell 27 position 13. -/
def p : Pc126 where
  lo := CT755Cell27.leafLo ⟨13, by decide⟩
  hi := CT755Cell27.leafHi ⟨13, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨13, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5074

namespace L5145

/-- Leaf 5145 (`c126`, depth 13), cell 27 position 84. -/
def p : Pc126 where
  lo := CT755Cell27.leafLo ⟨84, by decide⟩
  hi := CT755Cell27.leafHi ⟨84, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨84, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5145

namespace L5149

/-- Leaf 5149 (`c126`, depth 13), cell 27 position 88. -/
def p : Pc126 where
  lo := CT755Cell27.leafLo ⟨88, by decide⟩
  hi := CT755Cell27.leafHi ⟨88, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell27.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell27.leafB ⟨88, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5149

namespace L5362

/-- Leaf 5362 (`c126`, depth 14), cell 28 position 41. -/
def p : Pc126 where
  lo := CT755Cell28.leafLo ⟨41, by decide⟩
  hi := CT755Cell28.leafHi ⟨41, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell28.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell28.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell28.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell28.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨41, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5362

namespace L5705

/-- Leaf 5705 (`c126`, depth 9), cell 31 position 54. -/
def p : Pc126 where
  lo := CT755Cell31.leafLo ⟨54, by decide⟩
  hi := CT755Cell31.leafHi ⟨54, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell31.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell31.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell31.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell31.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell31.leafB ⟨54, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5705

namespace L5709

/-- Leaf 5709 (`c126`, depth 9), cell 31 position 58. -/
def p : Pc126 where
  lo := CT755Cell31.leafLo ⟨58, by decide⟩
  hi := CT755Cell31.leafHi ⟨58, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell31.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell31.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell31.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell31.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell31.leafB ⟨58, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5709

namespace L5713

/-- Leaf 5713 (`c126`, depth 9), cell 31 position 62. -/
def p : Pc126 where
  lo := CT755Cell31.leafLo ⟨62, by decide⟩
  hi := CT755Cell31.leafHi ⟨62, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell31.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell31.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell31.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell31.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell31.leafB ⟨62, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5713

namespace L5717

/-- Leaf 5717 (`c126`, depth 9), cell 31 position 66. -/
def p : Pc126 where
  lo := CT755Cell31.leafLo ⟨66, by decide⟩
  hi := CT755Cell31.leafHi ⟨66, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell31.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell31.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell31.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell31.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell31.leafB ⟨66, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5717

namespace L5767

/-- Leaf 5767 (`c126`, depth 10), cell 32 position 29. -/
def p : Pc126 where
  lo := CT755Cell32.leafLo ⟨29, by decide⟩
  hi := CT755Cell32.leafHi ⟨29, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨29, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5767

namespace L5822

/-- Leaf 5822 (`c126`, depth 10), cell 32 position 84. -/
def p : Pc126 where
  lo := CT755Cell32.leafLo ⟨84, by decide⟩
  hi := CT755Cell32.leafHi ⟨84, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨84, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5822

namespace L5825

/-- Leaf 5825 (`c126`, depth 9), cell 32 position 87. -/
def p : Pc126 where
  lo := CT755Cell32.leafLo ⟨87, by decide⟩
  hi := CT755Cell32.leafHi ⟨87, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨87, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5825

namespace L5829

/-- Leaf 5829 (`c126`, depth 9), cell 32 position 91. -/
def p : Pc126 where
  lo := CT755Cell32.leafLo ⟨91, by decide⟩
  hi := CT755Cell32.leafHi ⟨91, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨91, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5829

namespace L5830

/-- Leaf 5830 (`c126`, depth 10), cell 32 position 92. -/
def p : Pc126 where
  lo := CT755Cell32.leafLo ⟨92, by decide⟩
  hi := CT755Cell32.leafHi ⟨92, by decide⟩
  cq := ![⟨(56159 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨92, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5830

namespace L5832

/-- Leaf 5832 (`c126`, depth 10), cell 32 position 94. -/
def p : Pc126 where
  lo := CT755Cell32.leafLo ⟨94, by decide⟩
  hi := CT755Cell32.leafHi ⟨94, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨94, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5832

namespace L5835

/-- Leaf 5835 (`c126`, depth 9), cell 32 position 97. -/
def p : Pc126 where
  lo := CT755Cell32.leafLo ⟨97, by decide⟩
  hi := CT755Cell32.leafHi ⟨97, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨97, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5835

namespace L5836

/-- Leaf 5836 (`c126`, depth 10), cell 32 position 98. -/
def p : Pc126 where
  lo := CT755Cell32.leafLo ⟨98, by decide⟩
  hi := CT755Cell32.leafHi ⟨98, by decide⟩
  cq := ![⟨(56159 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨98, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5836

namespace L5841

/-- Leaf 5841 (`c126`, depth 9), cell 32 position 103. -/
def p : Pc126 where
  lo := CT755Cell32.leafLo ⟨103, by decide⟩
  hi := CT755Cell32.leafHi ⟨103, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨103, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5841

namespace L5842

/-- Leaf 5842 (`c126`, depth 10), cell 32 position 104. -/
def p : Pc126 where
  lo := CT755Cell32.leafLo ⟨104, by decide⟩
  hi := CT755Cell32.leafHi ⟨104, by decide⟩
  cq := ![⟨(56159 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨104, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5842

namespace L5847

/-- Leaf 5847 (`c126`, depth 9), cell 32 position 109. -/
def p : Pc126 where
  lo := CT755Cell32.leafLo ⟨109, by decide⟩
  hi := CT755Cell32.leafHi ⟨109, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨109, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5847

namespace L5850

/-- Leaf 5850 (`c126`, depth 9), cell 32 position 112. -/
def p : Pc126 where
  lo := CT755Cell32.leafLo ⟨112, by decide⟩
  hi := CT755Cell32.leafHi ⟨112, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨112, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5850

namespace L5853

/-- Leaf 5853 (`c126`, depth 9), cell 32 position 115. -/
def p : Pc126 where
  lo := CT755Cell32.leafLo ⟨115, by decide⟩
  hi := CT755Cell32.leafHi ⟨115, by decide⟩
  cq := ![⟨(53221 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell32.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell32.leafB ⟨115, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L5853

namespace L6014

/-- Leaf 6014 (`c126`, depth 11), cell 33 position 133. -/
def p : Pc126 where
  lo := CT755Cell33.leafLo ⟨133, by decide⟩
  hi := CT755Cell33.leafHi ⟨133, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell33.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell33.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell33.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell33.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨133, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6014

namespace L6018

/-- Leaf 6018 (`c126`, depth 11), cell 33 position 137. -/
def p : Pc126 where
  lo := CT755Cell33.leafLo ⟨137, by decide⟩
  hi := CT755Cell33.leafHi ⟨137, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell33.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell33.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell33.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell33.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell33.leafB ⟨137, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6018

namespace L6096

/-- Leaf 6096 (`c126`, depth 9), cell 34 position 1. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨1, by decide⟩
  hi := CT755Cell34.leafHi ⟨1, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨1, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6096

namespace L6098

/-- Leaf 6098 (`c126`, depth 9), cell 34 position 3. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨3, by decide⟩
  hi := CT755Cell34.leafHi ⟨3, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨3, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6098

namespace L6100

/-- Leaf 6100 (`c126`, depth 9), cell 34 position 5. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨5, by decide⟩
  hi := CT755Cell34.leafHi ⟨5, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨5, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6100

namespace L6102

/-- Leaf 6102 (`c126`, depth 9), cell 34 position 7. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨7, by decide⟩
  hi := CT755Cell34.leafHi ⟨7, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨7, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6102

namespace L6114

/-- Leaf 6114 (`c126`, depth 5), cell 34 position 19. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨19, by decide⟩
  hi := CT755Cell34.leafHi ⟨19, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨19, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6114

namespace L6132

/-- Leaf 6132 (`c126`, depth 10), cell 34 position 37. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨37, by decide⟩
  hi := CT755Cell34.leafHi ⟨37, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨37, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6132

namespace L6134

/-- Leaf 6134 (`c126`, depth 9), cell 34 position 39. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨39, by decide⟩
  hi := CT755Cell34.leafHi ⟨39, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨39, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6134

namespace L6135

/-- Leaf 6135 (`c126`, depth 10), cell 34 position 40. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨40, by decide⟩
  hi := CT755Cell34.leafHi ⟨40, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨40, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6135

namespace L6137

/-- Leaf 6137 (`c126`, depth 9), cell 34 position 42. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨42, by decide⟩
  hi := CT755Cell34.leafHi ⟨42, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨42, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6137

namespace L6138

/-- Leaf 6138 (`c126`, depth 10), cell 34 position 43. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨43, by decide⟩
  hi := CT755Cell34.leafHi ⟨43, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨43, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6138

namespace L6140

/-- Leaf 6140 (`c126`, depth 9), cell 34 position 45. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨45, by decide⟩
  hi := CT755Cell34.leafHi ⟨45, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨45, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6140

namespace L6141

/-- Leaf 6141 (`c126`, depth 10), cell 34 position 46. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨46, by decide⟩
  hi := CT755Cell34.leafHi ⟨46, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨46, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6141

namespace L6143

/-- Leaf 6143 (`c126`, depth 9), cell 34 position 48. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨48, by decide⟩
  hi := CT755Cell34.leafHi ⟨48, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨48, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6143

namespace L6145

/-- Leaf 6145 (`c126`, depth 9), cell 34 position 50. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨50, by decide⟩
  hi := CT755Cell34.leafHi ⟨50, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨50, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6145

namespace L6147

/-- Leaf 6147 (`c126`, depth 9), cell 34 position 52. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨52, by decide⟩
  hi := CT755Cell34.leafHi ⟨52, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨52, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6147

namespace L6149

/-- Leaf 6149 (`c126`, depth 9), cell 34 position 54. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨54, by decide⟩
  hi := CT755Cell34.leafHi ⟨54, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨54, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6149

namespace L6151

/-- Leaf 6151 (`c126`, depth 9), cell 34 position 56. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨56, by decide⟩
  hi := CT755Cell34.leafHi ⟨56, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨56, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6151

namespace L6162

/-- Leaf 6162 (`c126`, depth 5), cell 34 position 67. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨67, by decide⟩
  hi := CT755Cell34.leafHi ⟨67, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨67, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6162

namespace L6164

/-- Leaf 6164 (`c126`, depth 9), cell 34 position 69. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨69, by decide⟩
  hi := CT755Cell34.leafHi ⟨69, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨69, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6164

namespace L6166

/-- Leaf 6166 (`c126`, depth 9), cell 34 position 71. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨71, by decide⟩
  hi := CT755Cell34.leafHi ⟨71, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨71, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6166

namespace L6168

/-- Leaf 6168 (`c126`, depth 9), cell 34 position 73. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨73, by decide⟩
  hi := CT755Cell34.leafHi ⟨73, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨73, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6168

namespace L6170

/-- Leaf 6170 (`c126`, depth 9), cell 34 position 75. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨75, by decide⟩
  hi := CT755Cell34.leafHi ⟨75, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨75, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6170

namespace L6176

/-- Leaf 6176 (`c126`, depth 9), cell 34 position 81. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨81, by decide⟩
  hi := CT755Cell34.leafHi ⟨81, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨81, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6176

namespace L6178

/-- Leaf 6178 (`c126`, depth 9), cell 34 position 83. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨83, by decide⟩
  hi := CT755Cell34.leafHi ⟨83, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨83, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6178

namespace L6180

/-- Leaf 6180 (`c126`, depth 9), cell 34 position 85. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨85, by decide⟩
  hi := CT755Cell34.leafHi ⟨85, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨85, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6180

namespace L6182

/-- Leaf 6182 (`c126`, depth 9), cell 34 position 87. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨87, by decide⟩
  hi := CT755Cell34.leafHi ⟨87, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨87, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6182

namespace L6188

/-- Leaf 6188 (`c126`, depth 9), cell 34 position 93. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨93, by decide⟩
  hi := CT755Cell34.leafHi ⟨93, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨93, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6188

namespace L6189

/-- Leaf 6189 (`c126`, depth 10), cell 34 position 94. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨94, by decide⟩
  hi := CT755Cell34.leafHi ⟨94, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨94, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6189

namespace L6191

/-- Leaf 6191 (`c126`, depth 9), cell 34 position 96. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨96, by decide⟩
  hi := CT755Cell34.leafHi ⟨96, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨96, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6191

namespace L6192

/-- Leaf 6192 (`c126`, depth 10), cell 34 position 97. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨97, by decide⟩
  hi := CT755Cell34.leafHi ⟨97, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨97, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6192

namespace L6194

/-- Leaf 6194 (`c126`, depth 9), cell 34 position 99. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨99, by decide⟩
  hi := CT755Cell34.leafHi ⟨99, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨99, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6194

namespace L6195

/-- Leaf 6195 (`c126`, depth 10), cell 34 position 100. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨100, by decide⟩
  hi := CT755Cell34.leafHi ⟨100, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨100, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6195

namespace L6197

/-- Leaf 6197 (`c126`, depth 9), cell 34 position 102. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨102, by decide⟩
  hi := CT755Cell34.leafHi ⟨102, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨102, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6197

namespace L6202

/-- Leaf 6202 (`c126`, depth 9), cell 34 position 107. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨107, by decide⟩
  hi := CT755Cell34.leafHi ⟨107, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨107, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6202

namespace L6211

/-- Leaf 6211 (`c126`, depth 5), cell 34 position 116. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨116, by decide⟩
  hi := CT755Cell34.leafHi ⟨116, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨116, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6211

namespace L6230

/-- Leaf 6230 (`c126`, depth 10), cell 34 position 135. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨135, by decide⟩
  hi := CT755Cell34.leafHi ⟨135, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨135, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6230

namespace L6232

/-- Leaf 6232 (`c126`, depth 9), cell 34 position 137. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨137, by decide⟩
  hi := CT755Cell34.leafHi ⟨137, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨137, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6232

namespace L6233

/-- Leaf 6233 (`c126`, depth 10), cell 34 position 138. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨138, by decide⟩
  hi := CT755Cell34.leafHi ⟨138, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨138, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6233

namespace L6235

/-- Leaf 6235 (`c126`, depth 9), cell 34 position 140. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨140, by decide⟩
  hi := CT755Cell34.leafHi ⟨140, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨140, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6235

namespace L6236

/-- Leaf 6236 (`c126`, depth 10), cell 34 position 141. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨141, by decide⟩
  hi := CT755Cell34.leafHi ⟨141, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨141, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6236

namespace L6238

/-- Leaf 6238 (`c126`, depth 9), cell 34 position 143. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨143, by decide⟩
  hi := CT755Cell34.leafHi ⟨143, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨143, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6238

namespace L6239

/-- Leaf 6239 (`c126`, depth 10), cell 34 position 144. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨144, by decide⟩
  hi := CT755Cell34.leafHi ⟨144, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨144, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6239

namespace L6241

/-- Leaf 6241 (`c126`, depth 9), cell 34 position 146. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨146, by decide⟩
  hi := CT755Cell34.leafHi ⟨146, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨146, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6241

namespace L6243

/-- Leaf 6243 (`c126`, depth 9), cell 34 position 148. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨148, by decide⟩
  hi := CT755Cell34.leafHi ⟨148, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨148, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6243

namespace L6245

/-- Leaf 6245 (`c126`, depth 9), cell 34 position 150. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨150, by decide⟩
  hi := CT755Cell34.leafHi ⟨150, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨150, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6245

namespace L6247

/-- Leaf 6247 (`c126`, depth 9), cell 34 position 152. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨152, by decide⟩
  hi := CT755Cell34.leafHi ⟨152, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨152, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6247

namespace L6249

/-- Leaf 6249 (`c126`, depth 9), cell 34 position 154. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨154, by decide⟩
  hi := CT755Cell34.leafHi ⟨154, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨154, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6249

namespace L6265

/-- Leaf 6265 (`c126`, depth 5), cell 34 position 170. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨170, by decide⟩
  hi := CT755Cell34.leafHi ⟨170, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨170, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6265

namespace L6267

/-- Leaf 6267 (`c126`, depth 9), cell 34 position 172. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨172, by decide⟩
  hi := CT755Cell34.leafHi ⟨172, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨172, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6267

namespace L6268

/-- Leaf 6268 (`c126`, depth 10), cell 34 position 173. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨173, by decide⟩
  hi := CT755Cell34.leafHi ⟨173, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨173, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6268

namespace L6270

/-- Leaf 6270 (`c126`, depth 9), cell 34 position 175. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨175, by decide⟩
  hi := CT755Cell34.leafHi ⟨175, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨175, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6270

namespace L6272

/-- Leaf 6272 (`c126`, depth 9), cell 34 position 177. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨177, by decide⟩
  hi := CT755Cell34.leafHi ⟨177, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨177, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6272

namespace L6273

/-- Leaf 6273 (`c126`, depth 10), cell 34 position 178. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨178, by decide⟩
  hi := CT755Cell34.leafHi ⟨178, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨178, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6273

namespace L6275

/-- Leaf 6275 (`c126`, depth 9), cell 34 position 180. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨180, by decide⟩
  hi := CT755Cell34.leafHi ⟨180, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨180, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6275

namespace L6280

/-- Leaf 6280 (`c126`, depth 9), cell 34 position 185. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨185, by decide⟩
  hi := CT755Cell34.leafHi ⟨185, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨185, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6280

namespace L6282

/-- Leaf 6282 (`c126`, depth 9), cell 34 position 187. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨187, by decide⟩
  hi := CT755Cell34.leafHi ⟨187, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨187, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6282

namespace L6284

/-- Leaf 6284 (`c126`, depth 9), cell 34 position 189. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨189, by decide⟩
  hi := CT755Cell34.leafHi ⟨189, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨189, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6284

namespace L6286

/-- Leaf 6286 (`c126`, depth 9), cell 34 position 191. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨191, by decide⟩
  hi := CT755Cell34.leafHi ⟨191, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨191, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6286

namespace L6287

/-- Leaf 6287 (`c126`, depth 10), cell 34 position 192. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨192, by decide⟩
  hi := CT755Cell34.leafHi ⟨192, by decide⟩
  cq := ![⟨(9469 : Int), 1999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨192, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6287

namespace L6289

/-- Leaf 6289 (`c126`, depth 9), cell 34 position 194. -/
def p : Pc126 where
  lo := CT755Cell34.leafLo ⟨194, by decide⟩
  hi := CT755Cell34.leafHi ⟨194, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell34.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell34.leafB ⟨194, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6289

namespace L6295

/-- Leaf 6295 (`c126`, depth 9), cell 35 position 0. -/
def p : Pc126 where
  lo := CT755Cell35.leafLo ⟨0, by decide⟩
  hi := CT755Cell35.leafHi ⟨0, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨0, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6295

namespace L6296

/-- Leaf 6296 (`c126`, depth 10), cell 35 position 1. -/
def p : Pc126 where
  lo := CT755Cell35.leafLo ⟨1, by decide⟩
  hi := CT755Cell35.leafHi ⟨1, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨1, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6296

namespace L6298

/-- Leaf 6298 (`c126`, depth 8), cell 35 position 3. -/
def p : Pc126 where
  lo := CT755Cell35.leafLo ⟨3, by decide⟩
  hi := CT755Cell35.leafHi ⟨3, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨3, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6298

namespace L6300

/-- Leaf 6300 (`c126`, depth 9), cell 35 position 5. -/
def p : Pc126 where
  lo := CT755Cell35.leafLo ⟨5, by decide⟩
  hi := CT755Cell35.leafHi ⟨5, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨5, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6300

namespace L6301

/-- Leaf 6301 (`c126`, depth 10), cell 35 position 6. -/
def p : Pc126 where
  lo := CT755Cell35.leafLo ⟨6, by decide⟩
  hi := CT755Cell35.leafHi ⟨6, by decide⟩
  cq := ![⟨(44407 : Int), 9999⟩, ⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨6, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6301

namespace L6303

/-- Leaf 6303 (`c126`, depth 8), cell 35 position 8. -/
def p : Pc126 where
  lo := CT755Cell35.leafLo ⟨8, by decide⟩
  hi := CT755Cell35.leafHi ⟨8, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨8, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6303

namespace L6305

/-- Leaf 6305 (`c126`, depth 9), cell 35 position 10. -/
def p : Pc126 where
  lo := CT755Cell35.leafLo ⟨10, by decide⟩
  hi := CT755Cell35.leafHi ⟨10, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨10, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6305

namespace L6307

/-- Leaf 6307 (`c126`, depth 8), cell 35 position 12. -/
def p : Pc126 where
  lo := CT755Cell35.leafLo ⟨12, by decide⟩
  hi := CT755Cell35.leafHi ⟨12, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨12, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6307

namespace L6308

/-- Leaf 6308 (`c126`, depth 9), cell 35 position 13. -/
def p : Pc126 where
  lo := CT755Cell35.leafLo ⟨13, by decide⟩
  hi := CT755Cell35.leafHi ⟨13, by decide⟩
  cq := ![⟨(41469 : Int), 9999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 9999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certc126 p)) (certc126 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certc126 p) = true :=
  checkNLI6_of_packed755K (certc126 p)
    (by intro i; fin_cases i <;> norm_num [certc126, p, Pc126.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafLo, Pc126.lo, Pc126.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafHi, Pc126.hi, Pc126.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certc126 p).cq i).toQ : ℝ) - (((certc126 p).lo i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafLo, Pc126.lo, Pc126.cq, Pc126.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certc126 p).hi i).toQ : ℝ) - (((certc126 p).cq i).toQ : ℝ) ≤ (((certc126 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certc126, p, CT755Cell35.leafHi, Pc126.hi, Pc126.cq, Pc126.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certc126 p) :=
  mkCtx (certc126 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certc126 p).nodes.map nodeShape = templateShapesc126 :=
  shapec126 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell35.leafB ⟨13, by decide⟩).mem x) :
    0 < Fc126.Fcert x :=
  p2_leaf_target_pos_c126 (certc126 p) ctxC leafCheck leafShape x hx

end L6308

end

end P2Lc126B5
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
