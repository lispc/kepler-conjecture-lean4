/-
P2Ls45B3 — lane `t11-222-land-w1` (2026-12-06).

Branch `s45` leaf batch 3: 54 leaves (global indices 5513–8310),
cells [28, 39, 40, 41, 42, 48, 50, 52].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT28
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT39
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT40
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT41
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT42
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT48
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT50
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT52

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Ls45B3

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

namespace L5513

/-- Leaf 5513 (`s45`, depth 6), cell 28 position 192. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨192, by decide⟩
  hi := CT755Cell28.leafHi ⟨192, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell28.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell28.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell28.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell28.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨192, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5513

namespace L5518

/-- Leaf 5518 (`s45`, depth 4), cell 28 position 197. -/
def p : Ps45 where
  lo := CT755Cell28.leafLo ⟨197, by decide⟩
  hi := CT755Cell28.leafHi ⟨197, by decide⟩
  cq := ![⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(7553259 : Int), 639999⟩, ⟨(3149917 : Int), 319999⟩, ⟨(3149917 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![

    (⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell28.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell28.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell28.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell28.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell28.leafB ⟨197, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L5518

namespace L6946

/-- Leaf 6946 (`s45`, depth 7), cell 39 position 46. -/
def p : Ps45 where
  lo := CT755Cell39.leafLo ⟨46, by decide⟩
  hi := CT755Cell39.leafHi ⟨46, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell39.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell39.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell39.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell39.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell39.leafB ⟨46, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L6946

namespace L6970

/-- Leaf 6970 (`s45`, depth 9), cell 39 position 70. -/
def p : Ps45 where
  lo := CT755Cell39.leafLo ⟨70, by decide⟩
  hi := CT755Cell39.leafHi ⟨70, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell39.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell39.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell39.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell39.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell39.leafB ⟨70, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L6970

namespace L6972

/-- Leaf 6972 (`s45`, depth 7), cell 39 position 72. -/
def p : Ps45 where
  lo := CT755Cell39.leafLo ⟨72, by decide⟩
  hi := CT755Cell39.leafHi ⟨72, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell39.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell39.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell39.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell39.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell39.leafB ⟨72, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L6972

namespace L6975

/-- Leaf 6975 (`s45`, depth 7), cell 39 position 75. -/
def p : Ps45 where
  lo := CT755Cell39.leafLo ⟨75, by decide⟩
  hi := CT755Cell39.leafHi ⟨75, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell39.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell39.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell39.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell39.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell39.leafB ⟨75, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L6975

namespace L6978

/-- Leaf 6978 (`s45`, depth 7), cell 39 position 78. -/
def p : Ps45 where
  lo := CT755Cell39.leafLo ⟨78, by decide⟩
  hi := CT755Cell39.leafHi ⟨78, by decide⟩
  cq := ![⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell39.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell39.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell39.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell39.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell39.leafB ⟨78, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L6978

namespace L7075

/-- Leaf 7075 (`s45`, depth 8), cell 40 position 67. -/
def p : Ps45 where
  lo := CT755Cell40.leafLo ⟨67, by decide⟩
  hi := CT755Cell40.leafHi ⟨67, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨67, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7075

namespace L7079

/-- Leaf 7079 (`s45`, depth 8), cell 40 position 71. -/
def p : Ps45 where
  lo := CT755Cell40.leafLo ⟨71, by decide⟩
  hi := CT755Cell40.leafHi ⟨71, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨71, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7079

namespace L7104

/-- Leaf 7104 (`s45`, depth 8), cell 40 position 96. -/
def p : Ps45 where
  lo := CT755Cell40.leafLo ⟨96, by decide⟩
  hi := CT755Cell40.leafHi ⟨96, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨96, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7104

namespace L7107

/-- Leaf 7107 (`s45`, depth 8), cell 40 position 99. -/
def p : Ps45 where
  lo := CT755Cell40.leafLo ⟨99, by decide⟩
  hi := CT755Cell40.leafHi ⟨99, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨99, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7107

namespace L7110

/-- Leaf 7110 (`s45`, depth 8), cell 40 position 102. -/
def p : Ps45 where
  lo := CT755Cell40.leafLo ⟨102, by decide⟩
  hi := CT755Cell40.leafHi ⟨102, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨102, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7110

namespace L7113

/-- Leaf 7113 (`s45`, depth 8), cell 40 position 105. -/
def p : Ps45 where
  lo := CT755Cell40.leafLo ⟨105, by decide⟩
  hi := CT755Cell40.leafHi ⟨105, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell40.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell40.leafB ⟨105, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7113

namespace L7226

/-- Leaf 7226 (`s45`, depth 7), cell 41 position 49. -/
def p : Ps45 where
  lo := CT755Cell41.leafLo ⟨49, by decide⟩
  hi := CT755Cell41.leafHi ⟨49, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell41.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell41.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell41.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell41.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell41.leafB ⟨49, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7226

namespace L7248

/-- Leaf 7248 (`s45`, depth 9), cell 41 position 71. -/
def p : Ps45 where
  lo := CT755Cell41.leafLo ⟨71, by decide⟩
  hi := CT755Cell41.leafHi ⟨71, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell41.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell41.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell41.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell41.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell41.leafB ⟨71, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7248

namespace L7250

/-- Leaf 7250 (`s45`, depth 7), cell 41 position 73. -/
def p : Ps45 where
  lo := CT755Cell41.leafLo ⟨73, by decide⟩
  hi := CT755Cell41.leafHi ⟨73, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell41.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell41.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell41.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell41.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell41.leafB ⟨73, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7250

namespace L7284

/-- Leaf 7284 (`s45`, depth 8), cell 42 position 0. -/
def p : Ps45 where
  lo := CT755Cell42.leafLo ⟨0, by decide⟩
  hi := CT755Cell42.leafHi ⟨0, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨0, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7284

namespace L7289

/-- Leaf 7289 (`s45`, depth 6), cell 42 position 5. -/
def p : Ps45 where
  lo := CT755Cell42.leafLo ⟨5, by decide⟩
  hi := CT755Cell42.leafHi ⟨5, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨5, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7289

namespace L7290

/-- Leaf 7290 (`s45`, depth 8), cell 42 position 6. -/
def p : Ps45 where
  lo := CT755Cell42.leafLo ⟨6, by decide⟩
  hi := CT755Cell42.leafHi ⟨6, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨6, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7290

namespace L7293

/-- Leaf 7293 (`s45`, depth 8), cell 42 position 9. -/
def p : Ps45 where
  lo := CT755Cell42.leafLo ⟨9, by decide⟩
  hi := CT755Cell42.leafHi ⟨9, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨9, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7293

namespace L7296

/-- Leaf 7296 (`s45`, depth 6), cell 42 position 12. -/
def p : Ps45 where
  lo := CT755Cell42.leafLo ⟨12, by decide⟩
  hi := CT755Cell42.leafHi ⟨12, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨12, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7296

namespace L7297

/-- Leaf 7297 (`s45`, depth 8), cell 42 position 13. -/
def p : Ps45 where
  lo := CT755Cell42.leafLo ⟨13, by decide⟩
  hi := CT755Cell42.leafHi ⟨13, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨13, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7297

namespace L7301

/-- Leaf 7301 (`s45`, depth 6), cell 42 position 17. -/
def p : Ps45 where
  lo := CT755Cell42.leafLo ⟨17, by decide⟩
  hi := CT755Cell42.leafHi ⟨17, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨17, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7301

namespace L7303

/-- Leaf 7303 (`s45`, depth 6), cell 42 position 19. -/
def p : Ps45 where
  lo := CT755Cell42.leafLo ⟨19, by decide⟩
  hi := CT755Cell42.leafHi ⟨19, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨19, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7303

namespace L7304

/-- Leaf 7304 (`s45`, depth 8), cell 42 position 20. -/
def p : Ps45 where
  lo := CT755Cell42.leafLo ⟨20, by decide⟩
  hi := CT755Cell42.leafHi ⟨20, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13853093 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨20, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7304

namespace L7307

/-- Leaf 7307 (`s45`, depth 8), cell 42 position 23. -/
def p : Ps45 where
  lo := CT755Cell42.leafLo ⟨23, by decide⟩
  hi := CT755Cell42.leafHi ⟨23, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨23, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7307

namespace L7310

/-- Leaf 7310 (`s45`, depth 6), cell 42 position 26. -/
def p : Ps45 where
  lo := CT755Cell42.leafLo ⟨26, by decide⟩
  hi := CT755Cell42.leafHi ⟨26, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨26, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7310

namespace L7312

/-- Leaf 7312 (`s45`, depth 6), cell 42 position 28. -/
def p : Ps45 where
  lo := CT755Cell42.leafLo ⟨28, by decide⟩
  hi := CT755Cell42.leafHi ⟨28, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨28, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7312

namespace L7314

/-- Leaf 7314 (`s45`, depth 6), cell 42 position 30. -/
def p : Ps45 where
  lo := CT755Cell42.leafLo ⟨30, by decide⟩
  hi := CT755Cell42.leafHi ⟨30, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨30, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7314

namespace L7400

/-- Leaf 7400 (`s45`, depth 8), cell 42 position 116. -/
def p : Ps45 where
  lo := CT755Cell42.leafLo ⟨116, by decide⟩
  hi := CT755Cell42.leafHi ⟨116, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨116, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7400

namespace L7404

/-- Leaf 7404 (`s45`, depth 6), cell 42 position 120. -/
def p : Ps45 where
  lo := CT755Cell42.leafLo ⟨120, by decide⟩
  hi := CT755Cell42.leafHi ⟨120, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨120, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7404

namespace L7408

/-- Leaf 7408 (`s45`, depth 6), cell 42 position 124. -/
def p : Ps45 where
  lo := CT755Cell42.leafLo ⟨124, by decide⟩
  hi := CT755Cell42.leafHi ⟨124, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨124, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7408

namespace L7409

/-- Leaf 7409 (`s45`, depth 8), cell 42 position 125. -/
def p : Ps45 where
  lo := CT755Cell42.leafLo ⟨125, by decide⟩
  hi := CT755Cell42.leafHi ⟨125, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(14855833 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨125, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7409

namespace L7413

/-- Leaf 7413 (`s45`, depth 6), cell 42 position 129. -/
def p : Ps45 where
  lo := CT755Cell42.leafLo ⟨129, by decide⟩
  hi := CT755Cell42.leafHi ⟨129, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨129, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7413

namespace L7415

/-- Leaf 7415 (`s45`, depth 8), cell 42 position 131. -/
def p : Ps45 where
  lo := CT755Cell42.leafLo ⟨131, by decide⟩
  hi := CT755Cell42.leafHi ⟨131, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(15357203 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨131, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7415

namespace L7417

/-- Leaf 7417 (`s45`, depth 6), cell 42 position 133. -/
def p : Ps45 where
  lo := CT755Cell42.leafLo ⟨133, by decide⟩
  hi := CT755Cell42.leafHi ⟨133, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨133, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7417

namespace L7420

/-- Leaf 7420 (`s45`, depth 6), cell 42 position 136. -/
def p : Ps45 where
  lo := CT755Cell42.leafLo ⟨136, by decide⟩
  hi := CT755Cell42.leafHi ⟨136, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(7553259 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell42.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell42.leafB ⟨136, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L7420

namespace L8058

/-- Leaf 8058 (`s45`, depth 7), cell 48 position 50. -/
def p : Ps45 where
  lo := CT755Cell48.leafLo ⟨50, by decide⟩
  hi := CT755Cell48.leafHi ⟨50, by decide⟩
  cq := ![⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell48.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell48.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell48.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell48.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell48.leafB ⟨50, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L8058

namespace L8159

/-- Leaf 8159 (`s45`, depth 7), cell 50 position 50. -/
def p : Ps45 where
  lo := CT755Cell50.leafLo ⟨50, by decide⟩
  hi := CT755Cell50.leafHi ⟨50, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell50.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell50.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell50.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell50.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell50.leafB ⟨50, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L8159

namespace L8237

/-- Leaf 8237 (`s45`, depth 8), cell 52 position 0. -/
def p : Ps45 where
  lo := CT755Cell52.leafLo ⟨0, by decide⟩
  hi := CT755Cell52.leafHi ⟨0, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨0, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L8237

namespace L8240

/-- Leaf 8240 (`s45`, depth 8), cell 52 position 3. -/
def p : Ps45 where
  lo := CT755Cell52.leafLo ⟨3, by decide⟩
  hi := CT755Cell52.leafHi ⟨3, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨3, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L8240

namespace L8243

/-- Leaf 8243 (`s45`, depth 6), cell 52 position 6. -/
def p : Ps45 where
  lo := CT755Cell52.leafLo ⟨6, by decide⟩
  hi := CT755Cell52.leafHi ⟨6, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨6, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L8243

namespace L8246

/-- Leaf 8246 (`s45`, depth 6), cell 52 position 9. -/
def p : Ps45 where
  lo := CT755Cell52.leafLo ⟨9, by decide⟩
  hi := CT755Cell52.leafHi ⟨9, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨9, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L8246

namespace L8249

/-- Leaf 8249 (`s45`, depth 6), cell 52 position 12. -/
def p : Ps45 where
  lo := CT755Cell52.leafLo ⟨12, by decide⟩
  hi := CT755Cell52.leafHi ⟨12, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨12, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L8249

namespace L8253

/-- Leaf 8253 (`s45`, depth 6), cell 52 position 16. -/
def p : Ps45 where
  lo := CT755Cell52.leafLo ⟨16, by decide⟩
  hi := CT755Cell52.leafHi ⟨16, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨16, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L8253

namespace L8289

/-- Leaf 8289 (`s45`, depth 8), cell 52 position 52. -/
def p : Ps45 where
  lo := CT755Cell52.leafLo ⟨52, by decide⟩
  hi := CT755Cell52.leafHi ⟨52, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨52, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L8289

namespace L8293

/-- Leaf 8293 (`s45`, depth 8), cell 52 position 56. -/
def p : Ps45 where
  lo := CT755Cell52.leafLo ⟨56, by decide⟩
  hi := CT755Cell52.leafHi ⟨56, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨56, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L8293

namespace L8297

/-- Leaf 8297 (`s45`, depth 6), cell 52 position 60. -/
def p : Ps45 where
  lo := CT755Cell52.leafLo ⟨60, by decide⟩
  hi := CT755Cell52.leafHi ⟨60, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨60, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L8297

namespace L8299

/-- Leaf 8299 (`s45`, depth 8), cell 52 position 62. -/
def p : Ps45 where
  lo := CT755Cell52.leafLo ⟨62, by decide⟩
  hi := CT755Cell52.leafHi ⟨62, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨62, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L8299

namespace L8301

/-- Leaf 8301 (`s45`, depth 6), cell 52 position 64. -/
def p : Ps45 where
  lo := CT755Cell52.leafLo ⟨64, by decide⟩
  hi := CT755Cell52.leafHi ⟨64, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨64, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L8301

namespace L8303

/-- Leaf 8303 (`s45`, depth 8), cell 52 position 66. -/
def p : Ps45 where
  lo := CT755Cell52.leafLo ⟨66, by decide⟩
  hi := CT755Cell52.leafHi ⟨66, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨66, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L8303

namespace L8305

/-- Leaf 8305 (`s45`, depth 6), cell 52 position 68. -/
def p : Ps45 where
  lo := CT755Cell52.leafLo ⟨68, by decide⟩
  hi := CT755Cell52.leafHi ⟨68, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨68, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L8305

namespace L8308

/-- Leaf 8308 (`s45`, depth 8), cell 52 position 71. -/
def p : Ps45 where
  lo := CT755Cell52.leafLo ⟨71, by decide⟩
  hi := CT755Cell52.leafHi ⟨71, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨71, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L8308

namespace L8310

/-- Leaf 8310 (`s45`, depth 6), cell 52 position 73. -/
def p : Ps45 where
  lo := CT755Cell52.leafLo ⟨73, by decide⟩
  hi := CT755Cell52.leafHi ⟨73, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs45 p)) (certs45 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs45 p) = true :=
  checkNLI6_of_packed755K (certs45 p)
    (by intro i; fin_cases i <;> norm_num [certs45, p, Ps45.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs45 p).cq i).toQ : ℝ) - (((certs45 p).lo i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafLo, Ps45.lo, Ps45.cq, Ps45.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs45 p).hi i).toQ : ℝ) - (((certs45 p).cq i).toQ : ℝ) ≤ (((certs45 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs45, p, CT755Cell52.leafHi, Ps45.hi, Ps45.cq, Ps45.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs45 p) :=
  mkCtx (certs45 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs45 p).nodes.map nodeShape = templateShapess45 :=
  shapes45 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨73, by decide⟩).mem x) :
    0 < Fs45.Fcert x :=
  p2_leaf_target_pos_s45 (certs45 p) ctxC leafCheck leafShape x hx

end L8310

end

end P2Ls45B3
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
