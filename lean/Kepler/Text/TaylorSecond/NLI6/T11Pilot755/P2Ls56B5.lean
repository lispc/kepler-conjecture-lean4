/-
P2Ls56B5 — lane `t11-222-land-w1` (2026-12-06).

Branch `s56` leaf batch 5: 80 leaves (global indices 7779–8437),
cells [45, 52, 53].
-/
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Templates
import Kepler.Text.TaylorCert.PackedToNLI6LeafKitK
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT45
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT52
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2CT53

namespace Kepler.Text.TaylorSecond.NLI6.T11Pilot755
namespace P2Ls56B5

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

namespace L7779

/-- Leaf 7779 (`s56`, depth 10), cell 45 position 57. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨57, by decide⟩
  hi := CT755Cell45.leafHi ⟨57, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨57, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7779

namespace L7782

/-- Leaf 7782 (`s56`, depth 11), cell 45 position 60. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨60, by decide⟩
  hi := CT755Cell45.leafHi ⟨60, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨60, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7782

namespace L7783

/-- Leaf 7783 (`s56`, depth 10), cell 45 position 61. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨61, by decide⟩
  hi := CT755Cell45.leafHi ⟨61, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨61, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7783

namespace L7786

/-- Leaf 7786 (`s56`, depth 11), cell 45 position 64. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨64, by decide⟩
  hi := CT755Cell45.leafHi ⟨64, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨64, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7786

namespace L7787

/-- Leaf 7787 (`s56`, depth 10), cell 45 position 65. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨65, by decide⟩
  hi := CT755Cell45.leafHi ⟨65, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨65, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7787

namespace L7790

/-- Leaf 7790 (`s56`, depth 11), cell 45 position 68. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨68, by decide⟩
  hi := CT755Cell45.leafHi ⟨68, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨68, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7790

namespace L7791

/-- Leaf 7791 (`s56`, depth 10), cell 45 position 69. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨69, by decide⟩
  hi := CT755Cell45.leafHi ⟨69, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨69, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7791

namespace L7795

/-- Leaf 7795 (`s56`, depth 11), cell 45 position 73. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨73, by decide⟩
  hi := CT755Cell45.leafHi ⟨73, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨73, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7795

namespace L7796

/-- Leaf 7796 (`s56`, depth 10), cell 45 position 74. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨74, by decide⟩
  hi := CT755Cell45.leafHi ⟨74, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨74, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7796

namespace L7798

/-- Leaf 7798 (`s56`, depth 11), cell 45 position 76. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨76, by decide⟩
  hi := CT755Cell45.leafHi ⟨76, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨76, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7798

namespace L7799

/-- Leaf 7799 (`s56`, depth 10), cell 45 position 77. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨77, by decide⟩
  hi := CT755Cell45.leafHi ⟨77, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨77, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7799

namespace L7801

/-- Leaf 7801 (`s56`, depth 11), cell 45 position 79. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨79, by decide⟩
  hi := CT755Cell45.leafHi ⟨79, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨79, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7801

namespace L7802

/-- Leaf 7802 (`s56`, depth 10), cell 45 position 80. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨80, by decide⟩
  hi := CT755Cell45.leafHi ⟨80, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨80, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7802

namespace L7805

/-- Leaf 7805 (`s56`, depth 11), cell 45 position 83. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨83, by decide⟩
  hi := CT755Cell45.leafHi ⟨83, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨83, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7805

namespace L7806

/-- Leaf 7806 (`s56`, depth 10), cell 45 position 84. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨84, by decide⟩
  hi := CT755Cell45.leafHi ⟨84, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨84, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7806

namespace L7810

/-- Leaf 7810 (`s56`, depth 11), cell 45 position 88. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨88, by decide⟩
  hi := CT755Cell45.leafHi ⟨88, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨88, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7810

namespace L7811

/-- Leaf 7811 (`s56`, depth 10), cell 45 position 89. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨89, by decide⟩
  hi := CT755Cell45.leafHi ⟨89, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨89, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7811

namespace L7813

/-- Leaf 7813 (`s56`, depth 11), cell 45 position 91. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨91, by decide⟩
  hi := CT755Cell45.leafHi ⟨91, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨91, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7813

namespace L7814

/-- Leaf 7814 (`s56`, depth 10), cell 45 position 92. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨92, by decide⟩
  hi := CT755Cell45.leafHi ⟨92, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨92, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7814

namespace L7816

/-- Leaf 7816 (`s56`, depth 11), cell 45 position 94. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨94, by decide⟩
  hi := CT755Cell45.leafHi ⟨94, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨94, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7816

namespace L7817

/-- Leaf 7817 (`s56`, depth 10), cell 45 position 95. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨95, by decide⟩
  hi := CT755Cell45.leafHi ⟨95, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨95, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7817

namespace L7819

/-- Leaf 7819 (`s56`, depth 10), cell 45 position 97. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨97, by decide⟩
  hi := CT755Cell45.leafHi ⟨97, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨97, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7819

namespace L7821

/-- Leaf 7821 (`s56`, depth 11), cell 45 position 99. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨99, by decide⟩
  hi := CT755Cell45.leafHi ⟨99, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨99, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7821

namespace L7823

/-- Leaf 7823 (`s56`, depth 5), cell 45 position 101. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨101, by decide⟩
  hi := CT755Cell45.leafHi ⟨101, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨101, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7823

namespace L7824

/-- Leaf 7824 (`s56`, depth 4), cell 45 position 102. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨102, by decide⟩
  hi := CT755Cell45.leafHi ⟨102, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨102, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7824

namespace L7825

/-- Leaf 7825 (`s56`, depth 10), cell 45 position 103. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨103, by decide⟩
  hi := CT755Cell45.leafHi ⟨103, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨103, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7825

namespace L7827

/-- Leaf 7827 (`s56`, depth 11), cell 45 position 105. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨105, by decide⟩
  hi := CT755Cell45.leafHi ⟨105, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨105, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7827

namespace L7828

/-- Leaf 7828 (`s56`, depth 10), cell 45 position 106. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨106, by decide⟩
  hi := CT755Cell45.leafHi ⟨106, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨106, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7828

namespace L7830

/-- Leaf 7830 (`s56`, depth 11), cell 45 position 108. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨108, by decide⟩
  hi := CT755Cell45.leafHi ⟨108, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨108, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7830

namespace L7831

/-- Leaf 7831 (`s56`, depth 10), cell 45 position 109. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨109, by decide⟩
  hi := CT755Cell45.leafHi ⟨109, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨109, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7831

namespace L7833

/-- Leaf 7833 (`s56`, depth 10), cell 45 position 111. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨111, by decide⟩
  hi := CT755Cell45.leafHi ⟨111, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨111, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7833

namespace L7841

/-- Leaf 7841 (`s56`, depth 5), cell 45 position 119. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨119, by decide⟩
  hi := CT755Cell45.leafHi ⟨119, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨119, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7841

namespace L7842

/-- Leaf 7842 (`s56`, depth 4), cell 45 position 120. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨120, by decide⟩
  hi := CT755Cell45.leafHi ⟨120, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨120, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7842

namespace L7843

/-- Leaf 7843 (`s56`, depth 10), cell 45 position 121. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨121, by decide⟩
  hi := CT755Cell45.leafHi ⟨121, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨121, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7843

namespace L7845

/-- Leaf 7845 (`s56`, depth 11), cell 45 position 123. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨123, by decide⟩
  hi := CT755Cell45.leafHi ⟨123, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨123, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7845

namespace L7846

/-- Leaf 7846 (`s56`, depth 10), cell 45 position 124. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨124, by decide⟩
  hi := CT755Cell45.leafHi ⟨124, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨124, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7846

namespace L7848

/-- Leaf 7848 (`s56`, depth 11), cell 45 position 126. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨126, by decide⟩
  hi := CT755Cell45.leafHi ⟨126, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨126, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7848

namespace L7849

/-- Leaf 7849 (`s56`, depth 10), cell 45 position 127. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨127, by decide⟩
  hi := CT755Cell45.leafHi ⟨127, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨127, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7849

namespace L7851

/-- Leaf 7851 (`s56`, depth 10), cell 45 position 129. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨129, by decide⟩
  hi := CT755Cell45.leafHi ⟨129, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(30283 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨129, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7851

namespace L7859

/-- Leaf 7859 (`s56`, depth 5), cell 45 position 137. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨137, by decide⟩
  hi := CT755Cell45.leafHi ⟨137, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨137, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7859

namespace L7860

/-- Leaf 7860 (`s56`, depth 4), cell 45 position 138. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨138, by decide⟩
  hi := CT755Cell45.leafHi ⟨138, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨138, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7860

namespace L7861

/-- Leaf 7861 (`s56`, depth 10), cell 45 position 139. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨139, by decide⟩
  hi := CT755Cell45.leafHi ⟨139, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨139, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7861

namespace L7863

/-- Leaf 7863 (`s56`, depth 10), cell 45 position 141. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨141, by decide⟩
  hi := CT755Cell45.leafHi ⟨141, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨141, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7863

namespace L7872

/-- Leaf 7872 (`s56`, depth 5), cell 45 position 150. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨150, by decide⟩
  hi := CT755Cell45.leafHi ⟨150, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨150, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7872

namespace L7873

/-- Leaf 7873 (`s56`, depth 4), cell 45 position 151. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨151, by decide⟩
  hi := CT755Cell45.leafHi ⟨151, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨151, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7873

namespace L7874

/-- Leaf 7874 (`s56`, depth 10), cell 45 position 152. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨152, by decide⟩
  hi := CT755Cell45.leafHi ⟨152, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨152, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7874

namespace L7876

/-- Leaf 7876 (`s56`, depth 11), cell 45 position 154. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨154, by decide⟩
  hi := CT755Cell45.leafHi ⟨154, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨154, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7876

namespace L7877

/-- Leaf 7877 (`s56`, depth 10), cell 45 position 155. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨155, by decide⟩
  hi := CT755Cell45.leafHi ⟨155, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(7051889 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3168491483537 : Int), 999999999999⟩, ⟨(1584245741769 : Int), 499999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩),
    (⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(829856032789 : Int), 249999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨155, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7877

namespace L7879

/-- Leaf 7879 (`s56`, depth 11), cell 45 position 157. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨157, by decide⟩
  hi := CT755Cell45.leafHi ⟨157, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(5469 : Int), 999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(14354463 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(1674397221297 : Int), 499999999999⟩, ⟨(669758888519 : Int), 199999999999⟩⟩, ⟨⟨(663884826231 : Int), 199999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨157, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7879

namespace L7887

/-- Leaf 7887 (`s56`, depth 5), cell 45 position 165. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨165, by decide⟩
  hi := CT755Cell45.leafHi ⟨165, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(11469 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨165, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7887

namespace L7888

/-- Leaf 7888 (`s56`, depth 4), cell 45 position 166. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨166, by decide⟩
  hi := CT755Cell45.leafHi ⟨166, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨166, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7888

namespace L7894

/-- Leaf 7894 (`s56`, depth 5), cell 45 position 172. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨172, by decide⟩
  hi := CT755Cell45.leafHi ⟨172, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6049149 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨172, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7894

namespace L7895

/-- Leaf 7895 (`s56`, depth 4), cell 45 position 173. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨173, by decide⟩
  hi := CT755Cell45.leafHi ⟨173, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6049149 : Int), 639999⟩, ⟨(3651287 : Int), 319999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 63999⟩]
  sq := ![

    (⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1688954697069 : Int), 499999999999⟩⟩, ⟨⟨(1629944880203 : Int), 499999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨173, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7895

namespace L7901

/-- Leaf 7901 (`s56`, depth 5), cell 45 position 179. -/
def p : Ps56 where
  lo := CT755Cell45.leafLo ⟨179, by decide⟩
  hi := CT755Cell45.leafHi ⟨179, by decide⟩
  cq := ![⟨(11469 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(14407 : Int), 2499⟩, ⟨(6550519 : Int), 639999⟩, ⟨(6550519 : Int), 639999⟩, ⟨(7553259 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(1469 : Int), 2499⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩),
    (⟨⟨(3435399130741 : Int), 999999999999⟩, ⟨(1717699565371 : Int), 499999999999⟩⟩, ⟨⟨(3377909394137 : Int), 999999999999⟩, ⟨(1745971255491 : Int), 499999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell45.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell45.leafB ⟨179, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L7901

namespace L8257

/-- Leaf 8257 (`s56`, depth 7), cell 52 position 20. -/
def p : Ps56 where
  lo := CT755Cell52.leafLo ⟨20, by decide⟩
  hi := CT755Cell52.leafHi ⟨20, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨20, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8257

namespace L8261

/-- Leaf 8261 (`s56`, depth 8), cell 52 position 24. -/
def p : Ps56 where
  lo := CT755Cell52.leafLo ⟨24, by decide⟩
  hi := CT755Cell52.leafHi ⟨24, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(310606551263 : Int), 99999999999⟩, ⟨(3106065512631 : Int), 999999999999⟩⟩, ⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨24, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8261

namespace L8262

/-- Leaf 8262 (`s56`, depth 7), cell 52 position 25. -/
def p : Ps56 where
  lo := CT755Cell52.leafLo ⟨25, by decide⟩
  hi := CT755Cell52.leafHi ⟨25, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨25, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8262

namespace L8266

/-- Leaf 8266 (`s56`, depth 8), cell 52 position 29. -/
def p : Ps56 where
  lo := CT755Cell52.leafLo ⟨29, by decide⟩
  hi := CT755Cell52.leafHi ⟨29, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(310606551263 : Int), 99999999999⟩, ⟨(3106065512631 : Int), 999999999999⟩⟩, ⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨29, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8266

namespace L8267

/-- Leaf 8267 (`s56`, depth 7), cell 52 position 30. -/
def p : Ps56 where
  lo := CT755Cell52.leafLo ⟨30, by decide⟩
  hi := CT755Cell52.leafHi ⟨30, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨30, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8267

namespace L8269

/-- Leaf 8269 (`s56`, depth 8), cell 52 position 32. -/
def p : Ps56 where
  lo := CT755Cell52.leafLo ⟨32, by decide⟩
  hi := CT755Cell52.leafHi ⟨32, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(310606551263 : Int), 99999999999⟩, ⟨(3106065512631 : Int), 999999999999⟩⟩, ⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨32, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8269

namespace L8270

/-- Leaf 8270 (`s56`, depth 7), cell 52 position 33. -/
def p : Ps56 where
  lo := CT755Cell52.leafLo ⟨33, by decide⟩
  hi := CT755Cell52.leafHi ⟨33, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨33, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8270

namespace L8272

/-- Leaf 8272 (`s56`, depth 8), cell 52 position 35. -/
def p : Ps56 where
  lo := CT755Cell52.leafLo ⟨35, by decide⟩
  hi := CT755Cell52.leafHi ⟨35, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(310606551263 : Int), 99999999999⟩, ⟨(3106065512631 : Int), 999999999999⟩⟩, ⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨35, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8272

namespace L8273

/-- Leaf 8273 (`s56`, depth 7), cell 52 position 36. -/
def p : Ps56 where
  lo := CT755Cell52.leafLo ⟨36, by decide⟩
  hi := CT755Cell52.leafHi ⟨36, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨36, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8273

namespace L8275

/-- Leaf 8275 (`s56`, depth 8), cell 52 position 38. -/
def p : Ps56 where
  lo := CT755Cell52.leafLo ⟨38, by decide⟩
  hi := CT755Cell52.leafHi ⟨38, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(310606551263 : Int), 99999999999⟩, ⟨(3106065512631 : Int), 999999999999⟩⟩, ⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨38, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8275

namespace L8276

/-- Leaf 8276 (`s56`, depth 7), cell 52 position 39. -/
def p : Ps56 where
  lo := CT755Cell52.leafLo ⟨39, by decide⟩
  hi := CT755Cell52.leafHi ⟨39, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨39, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8276

namespace L8278

/-- Leaf 8278 (`s56`, depth 8), cell 52 position 41. -/
def p : Ps56 where
  lo := CT755Cell52.leafLo ⟨41, by decide⟩
  hi := CT755Cell52.leafHi ⟨41, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(310606551263 : Int), 99999999999⟩, ⟨(3106065512631 : Int), 999999999999⟩⟩, ⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨41, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8278

namespace L8280

/-- Leaf 8280 (`s56`, depth 7), cell 52 position 43. -/
def p : Ps56 where
  lo := CT755Cell52.leafLo ⟨43, by decide⟩
  hi := CT755Cell52.leafHi ⟨43, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨43, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8280

namespace L8282

/-- Leaf 8282 (`s56`, depth 8), cell 52 position 45. -/
def p : Ps56 where
  lo := CT755Cell52.leafLo ⟨45, by decide⟩
  hi := CT755Cell52.leafHi ⟨45, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12850353 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(310606551263 : Int), 99999999999⟩, ⟨(3106065512631 : Int), 999999999999⟩⟩, ⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨45, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8282

namespace L8283

/-- Leaf 8283 (`s56`, depth 7), cell 52 position 46. -/
def p : Ps56 where
  lo := CT755Cell52.leafLo ⟨46, by decide⟩
  hi := CT755Cell52.leafHi ⟨46, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨46, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8283

namespace L8285

/-- Leaf 8285 (`s56`, depth 8), cell 52 position 48. -/
def p : Ps56 where
  lo := CT755Cell52.leafLo ⟨48, by decide⟩
  hi := CT755Cell52.leafHi ⟨48, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(13351723 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(310606551263 : Int), 99999999999⟩, ⟨(3106065512631 : Int), 999999999999⟩⟩, ⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell52.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell52.leafB ⟨48, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8285

namespace L8418

/-- Leaf 8418 (`s56`, depth 6), cell 53 position 22. -/
def p : Ps56 where
  lo := CT755Cell53.leafLo ⟨22, by decide⟩
  hi := CT755Cell53.leafHi ⟨22, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell53.leafB ⟨22, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8418

namespace L8421

/-- Leaf 8421 (`s56`, depth 7), cell 53 position 25. -/
def p : Ps56 where
  lo := CT755Cell53.leafLo ⟨25, by decide⟩
  hi := CT755Cell53.leafHi ⟨25, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(310606551263 : Int), 99999999999⟩, ⟨(3106065512631 : Int), 999999999999⟩⟩, ⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell53.leafB ⟨25, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8421

namespace L8422

/-- Leaf 8422 (`s56`, depth 6), cell 53 position 26. -/
def p : Ps56 where
  lo := CT755Cell53.leafLo ⟨26, by decide⟩
  hi := CT755Cell53.leafHi ⟨26, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell53.leafB ⟨26, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8422

namespace L8425

/-- Leaf 8425 (`s56`, depth 7), cell 53 position 29. -/
def p : Ps56 where
  lo := CT755Cell53.leafLo ⟨29, by decide⟩
  hi := CT755Cell53.leafHi ⟨29, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(310606551263 : Int), 99999999999⟩, ⟨(3106065512631 : Int), 999999999999⟩⟩, ⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell53.leafB ⟨29, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8425

namespace L8426

/-- Leaf 8426 (`s56`, depth 6), cell 53 position 30. -/
def p : Ps56 where
  lo := CT755Cell53.leafLo ⟨30, by decide⟩
  hi := CT755Cell53.leafHi ⟨30, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell53.leafB ⟨30, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8426

namespace L8428

/-- Leaf 8428 (`s56`, depth 6), cell 53 position 32. -/
def p : Ps56 where
  lo := CT755Cell53.leafLo ⟨32, by decide⟩
  hi := CT755Cell53.leafHi ⟨32, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell53.leafB ⟨32, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8428

namespace L8430

/-- Leaf 8430 (`s56`, depth 7), cell 53 position 34. -/
def p : Ps56 where
  lo := CT755Cell53.leafLo ⟨34, by decide⟩
  hi := CT755Cell53.leafHi ⟨34, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(13351723 : Int), 1279999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩]
  sq := ![

    (⟨⟨(310606551263 : Int), 99999999999⟩, ⟨(3106065512631 : Int), 999999999999⟩⟩, ⟨⟨(19214857647 : Int), 6249999999⟩, ⟨(1568716882121 : Int), 499999999999⟩⟩),
    (⟨⟨(3229711069701 : Int), 999999999999⟩, ⟨(1614855534851 : Int), 499999999999⟩⟩, ⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell53.leafB ⟨34, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8430

namespace L8431

/-- Leaf 8431 (`s56`, depth 6), cell 53 position 35. -/
def p : Ps56 where
  lo := CT755Cell53.leafLo ⟨35, by decide⟩
  hi := CT755Cell53.leafHi ⟨35, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell53.leafB ⟨35, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8431

namespace L8433

/-- Leaf 8433 (`s56`, depth 6), cell 53 position 37. -/
def p : Ps56 where
  lo := CT755Cell53.leafLo ⟨37, by decide⟩
  hi := CT755Cell53.leafHi ⟨37, by decide⟩
  cq := ![⟨(21469 : Int), 4999⟩, ⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell53.leafB ⟨37, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8433

namespace L8437

/-- Leaf 8437 (`s56`, depth 6), cell 53 position 41. -/
def p : Ps56 where
  lo := CT755Cell53.leafLo ⟨41, by decide⟩
  hi := CT755Cell53.leafHi ⟨41, by decide⟩
  cq := ![⟨(24407 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(21469 : Int), 4999⟩, ⟨(12348983 : Int), 1279999⟩, ⟨(11847613 : Int), 1279999⟩, ⟨(6550519 : Int), 639999⟩]
  wq := ![⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(1469 : Int), 4999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 255999⟩, ⟨(50137 : Int), 127999⟩]
  sq := ![

    (⟨⟨(1521179448343 : Int), 499999999999⟩, ⟨(3042358896687 : Int), 999999999999⟩⟩, ⟨⟨(3009999999999 : Int), 999999999999⟩, ⟨(3074377223521 : Int), 999999999999⟩⟩),
    (⟨⟨(3199247714307 : Int), 999999999999⟩, ⟨(799811928577 : Int), 249999999999⟩⟩, ⟨⟨(3137433764241 : Int), 999999999999⟩, ⟨(3259889760407 : Int), 999999999999⟩⟩)
    ]

theorem hpacked : pCheckFuseSymK lit7P755 (wp755 (certs56 p)) (certs56 p) = true := by
  decide +kernel

theorem leafCheck : checkNLI6 preC (certs56 p) = true :=
  checkNLI6_of_packed755K (certs56 p)
    (by intro i; fin_cases i <;> norm_num [certs56, p, Ps56.wq, QR.toQ])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpacked

theorem cq_low (i : Fin 6) : (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).cq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafLo, Ps56.lo, Ps56.cq, QR.toQ]

theorem cq_high (i : Fin 6) : (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).hi i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafHi, Ps56.hi, Ps56.cq, QR.toQ]

theorem w_ge_lo (i : Fin 6) :
    (((certs56 p).cq i).toQ : ℝ) - (((certs56 p).lo i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafLo, Ps56.lo, Ps56.cq, Ps56.wq, QR.toQ]

theorem w_ge_hi (i : Fin 6) :
    (((certs56 p).hi i).toQ : ℝ) - (((certs56 p).cq i).toQ : ℝ) ≤ (((certs56 p).wq i).toQ : ℝ) := by
  fin_cases i <;> norm_num [certs56, p, CT755Cell53.leafHi, Ps56.hi, Ps56.cq, Ps56.wq, QR.toQ]

noncomputable def ctxC : NLCtx (certs56 p) :=
  mkCtx (certs56 p) cq_low cq_high w_ge_lo w_ge_hi

theorem leafShape : (certs56 p).nodes.map nodeShape = templateShapess56 :=
  shapes56 p

/-- The leaf closes (DAG-target positivity; the disjunct is taken in the RT). -/
theorem target_pos (x : Fin 6 → ℝ) (hx : (CT755Cell53.leafB ⟨41, by decide⟩).mem x) :
    0 < Fs56.Fcert x :=
  p2_leaf_target_pos_s56 (certs56 p) ctxC leafCheck leafShape x hx

end L8437

end

end P2Ls56B5
end T11Pilot755
end NLI6
end Kepler.Text.TaylorSecond
